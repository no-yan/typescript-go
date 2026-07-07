package astsoa

import (
	"fmt"
	"slices"
	"strings"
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
			sa := BindArena(a, bindOptionsFor(c.name, f))

			st := &symbolTableComparer{t: t, a: a, sa: sa, idx: idx, seen: map[*ast.Symbol]bool{}}

			// File locals.
			st.compareTables("file locals", f.Locals, sa.LocalsOf(1))
			// File symbol exports (external modules).
			if f.Symbol != nil {
				st.compareSymbolPair("file symbol", f.Symbol, sa.NodeSymbols[1])
			}
			// Every locals container (modules, blocks, function-likes, type
			// aliases, mapped/conditional types, catch/for/case scopes) and
			// every node-attached symbol (members, anonymous type literals,
			// object literals, class expressions, computed names, ...).
			for n, i := range idx {
				if lc := n.LocalsContainerData(); lc != nil {
					st.compareTables(fmt.Sprintf("locals of %v %v", n.Kind, n.Loc), lc.Locals, sa.LocalsOf(i))
				}
				if sym := n.Symbol(); sym != nil {
					if !st.coveredByPort(sym) {
						st.skipped++
						st.skippedKeys = append(st.skippedKeys, fmt.Sprintf("node symbol %v", n.Kind))
						continue
					}
					st.compareSymbolPair(fmt.Sprintf("symbol of %v %v", n.Kind, n.Loc), sym, sa.NodeSymbols[i])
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
	sa          *SymbolArena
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

// normalizePrivateName erases the symbol-ID component of mangled private
// names (`\xFE#<id>@text`): the port uses SymbolIndex where the oracle uses
// the process-global symbol ID, so the numeric part legitimately differs.
func normalizePrivateName(name string) string {
	rest, ok := strings.CutPrefix(name, ast.InternalSymbolNamePrefix+"#")
	if !ok {
		return name
	}
	if _, after, found := strings.Cut(rest, "@"); found {
		return ast.InternalSymbolNamePrefix + "#@" + after
	}
	return name
}

// lookupPortKey finds the port-table entry for an oracle key, matching
// private names by their normalized form.
func (st *symbolTableComparer) lookupPortKey(table map[StrIndex]SymbolIndex, name string) SymbolIndex {
	if nameIdx, interned := st.a.Lookup(name); interned {
		if got := table[nameIdx]; got != 0 {
			return got
		}
	}
	norm := normalizePrivateName(name)
	if norm == name {
		return 0
	}
	for nameIdx, sym := range table {
		if normalizePrivateName(st.a.String(nameIdx)) == norm {
			return sym
		}
	}
	return 0
}

func (st *symbolTableComparer) compareTables(what string, oracle ast.SymbolTable, ours TableIndex) {
	table := st.sa.Table(ours)
	if oracle == nil && table == nil {
		return
	}
	st.tables++
	for name, sym := range oracle {
		got := st.lookupPortKey(table, name)
		if !st.coveredByPort(sym) {
			st.skipped++
			st.skippedKeys = append(st.skippedKeys, name)
			if got != 0 {
				st.errorf("%s[%q]: present in port but oracle symbol is outside the ported subset", what, name)
			}
			continue
		}
		if got == 0 {
			st.errorf("%s[%q]: missing in port (oracle flags %v)", what, name, sym.Flags)
			continue
		}
		st.compareSymbol(fmt.Sprintf("%s[%q]", what, name), sym, got)
	}
	// Extra-key check: every port entry must correspond to an oracle entry.
	oracleNorm := make(map[string]bool, len(oracle))
	for name := range oracle {
		oracleNorm[normalizePrivateName(name)] = true
	}
	for nameIdx := range table {
		if !oracleNorm[normalizePrivateName(st.a.String(nameIdx))] {
			st.errorf("%s[%q]: extra symbol in port", what, st.a.String(nameIdx))
		}
	}
}

func (st *symbolTableComparer) compareSymbolPair(what string, oracle *ast.Symbol, got SymbolIndex) {
	if (oracle == nil) != (got == 0) {
		st.errorf("%s: nil-ness mismatch (oracle %v, port %v)", what, oracle != nil, got != 0)
		return
	}
	if oracle == nil {
		return
	}
	st.compareSymbol(what, oracle, got)
}

func (st *symbolTableComparer) compareSymbol(what string, oracle *ast.Symbol, got SymbolIndex) {
	// Each symbol is fully compared once; Members/Exports recursion below
	// makes revisits common.
	if st.seen[oracle] {
		return
	}
	st.seen[oracle] = true
	st.symbols++
	sd := st.sa.Symbols[got]
	if oracle.Flags != sd.Flags {
		st.errorf("%s: flags %v, want %v", what, sd.Flags, oracle.Flags)
	}
	if normalizePrivateName(oracle.Name) != normalizePrivateName(st.a.String(sd.Name)) {
		st.errorf("%s: name %q, want %q", what, st.a.String(sd.Name), oracle.Name)
	}
	wantDecls := make([]NodeIndex, 0, len(oracle.Declarations))
	for _, d := range oracle.Declarations {
		wantDecls = append(wantDecls, st.idx[d])
	}
	gotDecls := st.sa.Declarations(got)
	slices.Sort(wantDecls)
	slices.Sort(gotDecls)
	if !slices.Equal(wantDecls, gotDecls) {
		st.errorf("%s: declarations %v, want %v", what, gotDecls, wantDecls)
	}
	var wantValueDecl NodeIndex
	if oracle.ValueDeclaration != nil {
		wantValueDecl = st.idx[oracle.ValueDeclaration]
	}
	if sd.ValueDeclaration != wantValueDecl {
		st.errorf("%s: valueDeclaration %d, want %d", what, sd.ValueDeclaration, wantValueDecl)
	}
	if (oracle.ExportSymbol != nil) != (sd.ExportSymbol != 0) {
		st.errorf("%s: exportSymbol presence %v, want %v", what, sd.ExportSymbol != 0, oracle.ExportSymbol != nil)
	} else if oracle.ExportSymbol != nil && oracle.ExportSymbol.Flags != st.sa.Symbols[sd.ExportSymbol].Flags {
		st.errorf("%s: exportSymbol flags %v, want %v", what, st.sa.Symbols[sd.ExportSymbol].Flags, oracle.ExportSymbol.Flags)
	}
	// Recurse into member and export tables so class/interface/enum/object
	// literal members are verified wherever their owner is reachable from.
	st.compareTables(what+".members", oracle.Members, sd.Members)
	st.compareTables(what+".exports", oracle.Exports, sd.Exports)
}

var _ = binderCases // silence unused; retained as documentation of non-goals
