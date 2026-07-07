package astsoa

import (
	"testing"

	"github.com/microsoft/typescript-go/internal/ast"
	"github.com/microsoft/typescript-go/internal/core"
)

// moduleCases exercises the tricky paths: type-only bodies, const-enum-only,
// alias re-exports (including import= targets), nested modules, and cycles.
const moduleCases = `
namespace TypesOnly { export interface I {} export type T = I; }
namespace ConstEnumOnly { export const enum E { A } }
namespace Instantiated { export const x = 1; }
namespace EnumMixed { export const enum E { A } export type T = string; }
namespace AliasTypeOnly { interface I {} export { I as J }; }
namespace AliasValue { const v = 1; export { v as w }; }
namespace AliasImportEquals { import x = Instantiated.x; export { x }; }
namespace Nested { export namespace Inner { export type T = 1; } }
namespace NestedInstantiated { export namespace Inner { export const c = 1; } }
namespace EmptyBodyChain.Deep.Er { export type T = 1; }
declare module "ambient" { export type OnlyType = string; }
namespace CycleA { export { X } ; import X = CycleA.X; }
namespace ImportNoExport { import q = Instantiated.x; }
namespace ExportedImport { export import q = Instantiated.x; }
namespace UnresolvedAlias { export { missing as m }; }
`

// TestModuleInstanceStateLockstep runs the arena port against the original
// on every ModuleDeclaration in the corpus plus the targeted cases above.
func TestModuleInstanceStateLockstep(t *testing.T) {
	cases := corpus(t)
	cases = append(cases, struct {
		name string
		text string
		kind core.ScriptKind
	}{"/modules.ts", moduleCases, core.ScriptKindTS})

	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			f := parseSource(t, c.name, c.text, c.kind)
			a := FromSourceFile(f)
			idx := buildIndexMap(a, f.AsNode())

			checked := 0
			for n, i := range idx {
				if !ast.IsModuleDeclaration(n) {
					continue
				}
				checked++
				want := ast.GetModuleInstanceState(n)
				got := GetModuleInstanceState(a, i)
				if got != want {
					t.Errorf("module %q at %v: got %v, want %v",
						n.AsModuleDeclaration().Name().Text(), n.Loc, got, want)
				}
			}
			t.Logf("%s: %d module declarations checked", c.name, checked)
		})
	}
}
