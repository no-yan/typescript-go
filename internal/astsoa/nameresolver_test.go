package astsoa

import (
	"fmt"
	"slices"
	"testing"

	"github.com/microsoft/typescript-go/internal/ast"
	"github.com/microsoft/typescript-go/internal/binder"
	"github.com/microsoft/typescript-go/internal/core"
)

// resolverSnippets exercise scope rules the compiler corpus underuses.
var resolverSnippets = []struct {
	name string
	text string
	kind core.ScriptKind
}{
	{"/r-scopes.ts", `
type T = string;
const value = 1;
function outer<T>(param: T, second = param, third = value): T {
	var hoisted: T;
	let block: typeof param;
	{ let block = 2; const shadow = block; }
	function inner() { return arguments.length + hoisted; }
	const arrow = () => param;
	return param;
}
class K<T> {
	static s = 1;
	field: T = null!;
	constructor(public prop: T, other = prop) {}
	method<U extends T>(u: U): T { return this.field; }
	get acc(): T { return this.field; }
}
interface I<T> { m(x: T): T }
namespace NS { export const inNs = 1; const private_ = 2; export type NT = T; }
enum E { A = 1, B = A + 1 }
const fromEnum = E.A;
const cond: string extends infer U ? U : never = null!;
type Mapped = { [K in keyof I<string>]: K };
const fx = function named(n: number): number { return n > 0 ? named(n - 1) : value; };
const cls = class CX<T> { m(): T { return null!; } static sm() { return CX; } };
const asConst = { a: 1 } as const;
label: for (const iter of [] as T[]) { const useIter = iter; }
try {} catch (err) { const fromCatch = err; }
`, core.ScriptKindTS},
	{"/r-module.ts", `
import { imported, type ImportedType } from "./m";
export const exported = imported;
export default function defFn() { return exported; }
const useDef = defFn;
export { exported as renamed };
export type ET = ImportedType;
namespace Inner { export const x = exported; const y = x; }
declare module "amb" { export const inAmbient: number; }
`, core.ScriptKindTS},
}

// TestNameResolverLockstep resolves every identifier at Value/Type/Namespace
// meanings with both resolvers and requires identical outcomes. Both run
// without globals, callbacks, or diagnostics, so return values are directly
// comparable.
func TestNameResolverLockstep(t *testing.T) {
	cases := corpus(t)
	cases = append(cases, resolverSnippets...)
	options := &core.CompilerOptions{}

	meanings := []struct {
		name    string
		meaning ast.SymbolFlags
	}{
		{"value", ast.SymbolFlagsValue},
		{"type", ast.SymbolFlagsType},
		{"namespace", ast.SymbolFlagsNamespace},
	}

	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			f := parseSource(t, c.name, c.text, c.kind)
			a := FromSourceFile(f)
			idx := buildIndexMap(a, f.AsNode())
			binder.BindSourceFile(f)
			sa := BindArena(a, bindOptionsFor(c.name, f))

			oracle := &binder.NameResolver{CompilerOptions: options}
			ours := NewNameResolver(a, sa, bindOptionsFor(c.name, f), options)

			resolved, nils, skipped := 0, 0, 0
			mismatches := 0
			report := func(format string, args ...any) {
				mismatches++
				if mismatches <= 20 {
					t.Errorf(format, args...)
				}
			}

			for n, i := range idx {
				if n.Kind != ast.KindIdentifier {
					continue
				}
				name := n.Text()
				nameIdx, interned := a.Lookup(name)
				if !interned {
					t.Fatalf("identifier text %q not interned", name)
				}
				for _, m := range meanings {
					want := oracle.Resolve(n, name, m.meaning, nil /*nameNotFoundMessage*/, false /*isUse*/, true /*excludeGlobals*/)
					got := ours.Resolve(i, nameIdx, m.meaning)

					if want == nil || got == 0 {
						if (want == nil) != (got == 0) {
							// A symbol outside the ported subset (JSDoc-reparsed
							// declarations) may resolve on one side only.
							if want != nil && !coveredDecls(want, idx) {
								skipped++
								continue
							}
							report("%q (%s) at %v: oracle %v, port %v", name, m.name, n.Loc, want != nil, got != 0)
						} else {
							nils++
						}
						continue
					}
					resolved++
					if want == oracle.ArgumentsSymbol {
						if got != ours.ArgumentsSymbol {
							report("%q (%s) at %v: oracle resolved arguments, port did not", name, m.name, n.Loc)
						}
						continue
					}
					if got == ours.ArgumentsSymbol {
						report("%q (%s) at %v: port resolved arguments, oracle did not", name, m.name, n.Loc)
						continue
					}
					compareResolved(report, a, sa, idx, name, m.name, n, want, got)
				}
			}
			if mismatches > 20 {
				t.Errorf("... and %d more mismatches", mismatches-20)
			}
			t.Logf("%s: %d resolved, %d both-nil, %d skipped", c.name, resolved, nils, skipped)
		})
	}
}

func coveredDecls(sym *ast.Symbol, idx map[*ast.Node]NodeIndex) bool {
	for _, d := range sym.Declarations {
		if _, ok := idx[d]; !ok {
			return false
		}
	}
	return true
}

// compareResolved requires the two results to denote the same symbol:
// identical flags, normalized name, and declaration sets (mapped through the
// node correspondence).
func compareResolved(report func(string, ...any), a *Arena, sa *SymbolArena, idx map[*ast.Node]NodeIndex, name string, meaning string, at *ast.Node, want *ast.Symbol, got SymbolIndex) {
	sd := sa.Symbols[got]
	what := fmt.Sprintf("%q (%s) at %v", name, meaning, at.Loc)
	if want.Flags != sd.Flags {
		report("%s: flags %v, want %v", what, sd.Flags, want.Flags)
	}
	if normalizePrivateName(want.Name) != normalizePrivateName(a.String(sd.Name)) {
		report("%s: name %q, want %q", what, a.String(sd.Name), want.Name)
	}
	wantDecls := make([]NodeIndex, 0, len(want.Declarations))
	for _, d := range want.Declarations {
		wantDecls = append(wantDecls, idx[d])
	}
	gotDecls := sa.Declarations(got)
	slices.Sort(wantDecls)
	slices.Sort(gotDecls)
	if !slices.Equal(wantDecls, gotDecls) {
		report("%s: declarations %v, want %v", what, gotDecls, wantDecls)
	}
}
