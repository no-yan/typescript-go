package astsoa

import (
	"fmt"
	"testing"

	"github.com/microsoft/typescript-go/internal/ast"
)

// aliasCases drive the alias-resolution port (alias.go) against the real
// checker over multi-file programs shaped like the compiler corpus: named
// imports, export * chains, namespace imports, local export specifiers, and
// the global-shadowing regression (an imported type must not fall back to a
// same-named global).
const nodenextConfig = `"noLib": true, "target": "es2020", "module": "nodenext", "moduleResolution": "nodenext"`

var aliasCases = []programCase{
	{
		name:   "named-import",
		config: nodenextConfig,
		files: map[string]string{
			"types.ts": `export interface Box { v: number }
export const boxed: Box = { v: 1 };
export function make(): number { return 2; }
`,
			"main.ts": `import { Box, boxed, make } from "./types.js";
let b: Box;
let c = boxed;
let m = make;
export {};
`,
		},
	},
	{
		name:   "export-star-chain",
		config: nodenextConfig,
		files: map[string]string{
			"types.ts": `export interface Box { v: number }
export const boxed: Box = { v: 1 };
`,
			"extra.ts": `export interface Extra { w: string }
`,
			"ns.ts": `export * from "./types.js";
export * from "./extra.js";
`,
			"main.ts": `import { Box, Extra, boxed } from "./ns.js";
let b: Box;
let e: Extra;
let c = boxed;
export {};
`,
		},
	},
	{
		name:   "own-export-wins-over-star",
		config: nodenextConfig,
		files: map[string]string{
			"types.ts": `export interface Box { v: number }
`,
			"ns.ts": `export * from "./types.js";
export interface Box { w: string }
`,
			"main.ts": `import { Box } from "./ns.js";
let b: Box;
export {};
`,
		},
	},
	{
		name:   "local-export-specifier",
		config: nodenextConfig,
		files: map[string]string{
			"types.ts": `interface Inner { v: number }
const innerValue: Inner = { v: 1 };
export { Inner, innerValue };
`,
			"main.ts": `import { Inner, innerValue } from "./types.js";
let b: Inner;
let c = innerValue;
export {};
`,
		},
	},
	{
		name:   "global-shadow-regression",
		config: `"target": "es2020", "lib": ["es2015"], "module": "nodenext", "moduleResolution": "nodenext"`,
		files: map[string]string{
			"types.ts": `export interface Symbol { flags: number; escapedName: string }
`,
			"main.ts": `import { Symbol } from "./types.js";
let s: Symbol;
export {};
`,
		},
	},
}

// TestAliasLockstep compares every variable declaration of every file: the
// symbol's type (alias value path) and the annotation type (alias type
// path). Skips must be zero — an Unsupported result would silently turn a
// wrong resolution into a pass.
func TestAliasLockstep(t *testing.T) {
	for _, pc := range aliasCases {
		t.Run(pc.name, func(t *testing.T) {
			p, c, done := buildOracle(t, pc)
			defer done()
			ps, idxMaps := buildArenaProgram(t, p)
			tr := NewTypeResolver(ps, p.Options())
			NewExprChecker(tr) // wires initializer expression typing

			cc := &cmpCtx{t: t, c: c, tr: tr, memo: map[cmpKey]bool{}, skips: map[string]int{}}
			for fi, f := range p.GetSourceFiles() {
				if _, ours := pc.files[f.FileName()[1:]]; !ours {
					continue // lib files: late binding is out of this probe's scope
				}
				aid := ArenaId(fi + 1)
				bf := ps.Files[aid]
				idx := idxMaps[aid]
				for n, i := range idx {
					if n.Kind != ast.KindVariableDeclaration {
						continue
					}
					decl := n.AsVariableDeclaration()
					if decl.Name().Kind != ast.KindIdentifier {
						continue
					}
					what := fmt.Sprintf("%s: %s at %v", f.FileName(), decl.Name().Text(), n.Loc)
					if sym := n.Symbol(); sym != nil {
						local := SymbolRef{Arena: aid, Sym: bf.Syms.NodeSymbols[i]}
						if local.Sym != 0 {
							cc.compare(what, c.GetTypeOfSymbol(sym), tr.TypeOfSymbol(ps.getMerged(local)))
						}
					}
					if decl.Type != nil {
						ti := idx[decl.Type]
						cc.compare(what+" (annotation)", c.GetTypeAtLocation(decl.Type),
							tr.TypeFromTypeNode(NodeRef{Arena: aid, Node: ti}))
					}
				}
			}
			if len(cc.skips) != 0 {
				t.Errorf("alias probes must resolve fully, got skips: %v", cc.skips)
			}
			if cc.compared == 0 {
				t.Error("no comparisons ran")
			}
			t.Logf("%s: %d types compared", pc.name, cc.compared)
		})
	}
}
