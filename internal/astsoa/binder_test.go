package astsoa

import (
	"fmt"
	"slices"
	"testing"

	"github.com/microsoft/typescript-go/internal/ast"
	"github.com/microsoft/typescript-go/internal/binder"
	"github.com/microsoft/typescript-go/internal/core"
)

// binderCases exercises declaration-layer semantics: default exports, export
// assignment, ambient modules and augmentations, cross-kind merges, and
// destructuring.
const binderCases = `
export default function named() {}
export = should_not_parse; // ignored: export= can't coexist; kept in separate case below
`

var binderSnippets = []struct {
	name string
	text string
	kind core.ScriptKind
}{
	{"/b-defaults.ts", `
const named = 1;
export default named;
`, core.ScriptKindTS},
	{"/b-default-fn.ts", `
export default function f() {}
export const x = 1;
`, core.ScriptKindTS},
	{"/b-default-unnamed.ts", `
export default class {}
`, core.ScriptKindTS},
	{"/b-export-eq.ts", `
namespace N { export const v = 1; }
export = N;
`, core.ScriptKindTS},
	{"/b-ambient.d.ts", `
declare module "mod" { export const a: number; }
declare module "other" { const b: string; export { b }; }
declare global { interface G {} }
`, core.ScriptKindTS},
	{"/b-merges.ts", `
function fn() {}
namespace fn { export const inner = 1; }
enum E { A }
namespace E { export const helper = 2; }
interface I { a: number }
interface I { b: string }
class C {}
namespace C { export type T = 1; }
var v1 = 1;
var v1 = 2;
let l1 = 1;
const enum CE { X }
namespace CE { export type U = 1; }
`, core.ScriptKindTS},
	{"/b-imports.ts", `
import def, { named, type T2, other as renamed } from "./m";
import * as ns from "./m2";
import eq = require("./m3");
import type OnlyType from "./m4";
export { named as reexported };
export * from "./m5";
export * as bundle from "./m6";
export import eqr = ns;
`, core.ScriptKindTS},
	{"/b-destructure.ts", `
const { a, b: renamed, c = 3, ...rest } = obj;
const [x, , [y], ...zs] = arr;
function scope() { var hoisted = 1; { let blockLocal = 2; var alsoHoisted = 3; } }
try {} catch ({ message }) {}
for (const k of items) {}
{ let onlyHere = 1; function g() {} }
`, core.ScriptKindTS},
	{"/b-script.ts", `
var topVar = 1;
function topFn() {}
namespace TopNs { export const q = 1; }
`, core.ScriptKindTS},
}

func bindOptionsFor(name string, f *ast.SourceFile) BindOptions {
	return BindOptions{
		FileName:          name,
		IsExternalModule:  ast.IsExternalModule(f),
		IsCommonJSModule:  f.CommonJSModuleIndicator != nil,
		IsDeclarationFile: f.IsDeclarationFile,
	}
}

// TestBinderLockstep binds each file with the real binder and the arena
// binder and requires the compared symbol tables to be identical: file
// locals, module locals and exports, file-symbol exports, and standalone
// block locals.
func TestBinderLockstep(t *testing.T) {
	cases := corpus(t)
	cases = append(cases, struct {
		name string
		text string
		kind core.ScriptKind
	}{"/modules.ts", moduleCases, core.ScriptKindTS})
	cases = append(cases, binderSnippets...)

	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			f := parseSource(t, c.name, c.text, c.kind)
			// Convert before binding so headers carry parser-pure flags; the
			// arena binder must reproduce binder-written flags itself.
			a := FromSourceFile(f)
			idx := buildIndexMap(a, f.AsNode())
			binder.BindSourceFile(f)
			ab := BindArena(a, bindOptionsFor(c.name, f))

			st := &symbolTableComparer{t: t, a: a, ab: ab, idx: idx, seen: map[*ast.Symbol]bool{}}

			// File locals.
			st.compareTables("file locals", f.Locals, ab.Locals(1))
			// File symbol exports (external modules).
			if f.Symbol != nil {
				st.compareSymbolPair("file symbol", f.Symbol, ab.symbols[1])
			}
			// Module containers and standalone blocks.
			for n, i := range idx {
				switch {
				case ast.IsModuleDeclaration(n):
					st.compareTables(fmt.Sprintf("module locals %v", n.Loc), n.Locals(), ab.Locals(i))
					st.compareSymbolPair(fmt.Sprintf("module symbol %v", n.Loc), n.Symbol(), ab.symbols[i])
				case n.Kind == ast.KindBlock && !ast.IsFunctionLike(n.Parent):
					st.compareTables(fmt.Sprintf("block locals %v", n.Loc), n.Locals(), ab.Locals(i))
				}
			}

			if st.mismatches > 0 {
				t.Errorf("%d mismatches total", st.mismatches)
			}
			t.Logf("%s: %d tables, %d symbols compared, %d keys skipped (%v)",
				c.name, st.tables, st.symbols, st.skipped, st.skippedKeys)
		})
	}
}

type symbolTableComparer struct {
	t           *testing.T
	a           *Arena
	ab          *Binder
	idx         map[*ast.Node]NodeIndex
	seen        map[*ast.Symbol]bool
	tables      int
	symbols     int
	skipped     int
	skippedKeys []string
	mismatches  int
}

func (st *symbolTableComparer) errorf(format string, args ...any) {
	st.mismatches++
	if st.mismatches <= 25 {
		st.t.Errorf(format, args...)
	}
}

// coveredByPort reports whether every declaration of the oracle symbol is a
// node present in the arena (JSDoc-reparsed nodes are not) — the skip rule.
func (st *symbolTableComparer) coveredByPort(sym *ast.Symbol) bool {
	for _, d := range sym.Declarations {
		if _, ok := st.idx[d]; !ok {
			return false
		}
	}
	return true
}

func (st *symbolTableComparer) compareTables(what string, oracle ast.SymbolTable, ours map[string]*Symbol) {
	if oracle == nil && ours == nil {
		return
	}
	st.tables++
	for name, sym := range oracle {
		if !st.coveredByPort(sym) {
			st.skipped++
			st.skippedKeys = append(st.skippedKeys, name)
			if _, ok := ours[name]; ok {
				st.errorf("%s[%q]: present in port but oracle symbol is outside the ported subset", what, name)
			}
			continue
		}
		got, ok := ours[name]
		if !ok {
			st.errorf("%s[%q]: missing in port (oracle flags %v)", what, name, sym.Flags)
			continue
		}
		st.compareSymbol(fmt.Sprintf("%s[%q]", what, name), sym, got)
	}
	for name := range ours {
		if _, ok := oracle[name]; !ok {
			st.errorf("%s[%q]: extra symbol in port", what, name)
		}
	}
}

func (st *symbolTableComparer) compareSymbolPair(what string, oracle *ast.Symbol, got *Symbol) {
	if (oracle == nil) != (got == nil) {
		st.errorf("%s: nil-ness mismatch (oracle %v, port %v)", what, oracle != nil, got != nil)
		return
	}
	if oracle == nil {
		return
	}
	st.compareSymbol(what, oracle, got)
	st.compareTables(what+".exports", oracle.Exports, got.Exports)
}

func (st *symbolTableComparer) compareSymbol(what string, oracle *ast.Symbol, got *Symbol) {
	st.symbols++
	if oracle.Flags != got.Flags {
		st.errorf("%s: flags %v, want %v", what, got.Flags, oracle.Flags)
	}
	if oracle.Name != got.Name {
		st.errorf("%s: name %q, want %q", what, got.Name, oracle.Name)
	}
	wantDecls := make([]NodeIndex, 0, len(oracle.Declarations))
	for _, d := range oracle.Declarations {
		wantDecls = append(wantDecls, st.idx[d])
	}
	gotDecls := slices.Clone(got.Declarations)
	slices.Sort(wantDecls)
	slices.Sort(gotDecls)
	if !slices.Equal(wantDecls, gotDecls) {
		st.errorf("%s: declarations %v, want %v", what, gotDecls, wantDecls)
	}
	var wantValueDecl NodeIndex
	if oracle.ValueDeclaration != nil {
		wantValueDecl = st.idx[oracle.ValueDeclaration]
	}
	if got.ValueDeclaration != wantValueDecl {
		st.errorf("%s: valueDeclaration %d, want %d", what, got.ValueDeclaration, wantValueDecl)
	}
	if (oracle.ExportSymbol != nil) != (got.ExportSymbol != nil) {
		st.errorf("%s: exportSymbol presence %v, want %v", what, got.ExportSymbol != nil, oracle.ExportSymbol != nil)
	} else if oracle.ExportSymbol != nil && oracle.ExportSymbol.Flags != got.ExportSymbol.Flags {
		st.errorf("%s: exportSymbol flags %v, want %v", what, got.ExportSymbol.Flags, oracle.ExportSymbol.Flags)
	}
}

var _ = binderCases // silence unused; retained as documentation of non-goals
