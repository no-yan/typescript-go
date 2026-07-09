package astsoa

import (
	"fmt"
	"slices"
	"testing"

	"github.com/microsoft/typescript-go/internal/ast"
)

// enumCases drive the enum slice: declared enum types (auto, initialized,
// bit-op, string, const, computed), enum value sites, qualified type
// references (namespace- and enum-qualified), and array type nodes.
var enumCases = []programCase{
	{
		name: "enum-values",
		files: map[string]string{
			"main.ts": `enum Auto { A, B, C }
enum Bits { None = 0, One = 1 << 0, Two = 1 << 1, Both = One | Two, Masked = Both & ~One }
enum Str { Up = "UP", Down = "DOWN" }
const enum CE { X = 10, Y = X * 2, Z = Y % 3 }
enum Neg { M = -1, F = 2.5, Sum = M + F }
enum FromConst { A = width, B }
const width = 4;
function f(): number { return 1; }
enum Computed { A = 1, B = f(), C = B }
enum Refs { A = Bits.Two, B = Bits["One"], C = A + 1 }
enum Concat { S = "a" + "b", N = "n" + 1 }
let a1: Auto;
let a2: Auto.B;
const v1 = Auto.A;
let v2 = Auto.B;
let v3 = Str.Up;
const v4 = CE.Y;
const obj = Auto;
const sobj = Str;
let m: Bits = Bits.Masked;
export {};
`,
		},
	},
	{
		name: "enum-qualified",
		files: map[string]string{
			"main.ts": `namespace N {
	export enum Q { X, Y = 3 }
	export namespace Deep { export enum D { K = 7 } }
}
let q: N.Q;
let qx: N.Q.X;
let dk: N.Deep.D;
let dv = N.Deep.D.K;
export {};
`,
		},
	},
	{
		name:   "enum-import",
		config: nodenextConfig,
		files: map[string]string{
			"defs.ts": `export enum Kind { None, Some = 5, More }
export const enum Flag { A = 1, B = A << 3 }
`,
			"main.ts": `import { Kind, Flag } from "./defs.js";
import * as defs from "./defs.js";
let k: Kind = Kind.More;
let kk: Kind.Some;
let f1 = Flag.B;
let dq: defs.Kind;
let dm: defs.Kind.More;
let dv = defs.Flag.A;
export {};
`,
		},
	},
	{
		name:   "array-types",
		config: `"target": "es5", "lib": ["es5"]`,
		files: map[string]string{
			"main.ts": `enum E { A, B }
let nums: number[];
let strs: readonly string[];
let es: E[];
let nested: number[][];
let alt: Array<string>;
export {};
`,
		},
	},
}

// enumProbeExprKind widens checkedExprKind with the reference kinds the enum
// probes exercise end-to-end (identifier and property-access sites resolve to
// enum objects and members).
func enumProbeExprKind(k ast.Kind) bool {
	return checkedExprKind(k) || k == ast.KindIdentifier || k == ast.KindPropertyAccessExpression
}

// TestEnumLockstep compares the enum slice against the oracle: every variable
// declaration's symbol type and annotation, and every expression site of a
// ported kind.
func TestEnumLockstep(t *testing.T) {
	for _, pc := range enumCases {
		t.Run(pc.name, func(t *testing.T) {
			p, c, done := buildOracle(t, pc)
			defer done()
			ps, idxMaps := buildArenaProgram(t, p)
			tr := NewTypeResolver(ps, p.Options())
			ec := NewExprChecker(tr)

			cc := &cmpCtx{t: t, c: c, tr: tr, memo: map[cmpKey]bool{}, skips: map[string]int{}}

			for fi, f := range p.GetSourceFiles() {
				aid := ArenaId(fi + 1)
				if f.IsDeclarationFile {
					continue // lib files: exercised through the array probes' globals
				}
				bf := ps.Files[aid]
				idx := idxMaps[aid]
				for n, i := range idx {
					switch {
					case n.Kind == ast.KindVariableDeclaration:
						decl := n.AsVariableDeclaration()
						if decl.Name().Kind != ast.KindIdentifier {
							continue
						}
						what := fmt.Sprintf("%s: %s at %v", f.FileName(), decl.Name().Text(), n.Loc)
						if sym := n.Symbol(); sym != nil {
							local := SymbolRef{Arena: aid, Sym: bf.Syms.NodeSymbols[i]}
							if local.Sym != 0 {
								cc.compare(what, c.GetTypeOfSymbol(sym), tr.TypeOfVariable(ps.getMerged(local)))
							}
						}
						if decl.Type != nil {
							ti := idx[decl.Type]
							cc.compare(what+" (annotation)", c.GetTypeAtLocation(decl.Type),
								tr.TypeFromTypeNode(NodeRef{Arena: aid, Node: ti}))
						}
					case ast.IsExpressionNode(n) && enumProbeExprKind(n.Kind):
						// Property-access name positions are not expression
						// references (the corpus lockstep excludes them too).
						if ast.IsPropertyAccessExpression(n.Parent) && n.Parent.Name() == n {
							continue
						}
						what := fmt.Sprintf("%s: %s at %v", f.FileName(), n.Kind, n.Loc)
						got := ec.CheckExpression(NodeRef{Arena: aid, Node: i})
						if _, bad := tr.Arena().IsUnsupported(got); !bad {
							got = tr.Arena().GetRegularTypeOfLiteralType(got)
						}
						cc.compare(what, c.GetTypeAtLocation(n), got)
					}
				}
			}
			if cc.mismatches > 20 {
				t.Errorf("... and %d more mismatches", cc.mismatches-20)
			}
			t.Logf("%s: %d compared, skips: %v", pc.name, cc.compared, cc.skips)
			if cc.compared == 0 {
				t.Errorf("no comparisons ran — probe wiring is broken")
			}
			// The probes exist to exercise enum machinery: every skip must be
			// a declared out-of-scope construct, and the main files carry none.
			for reason, n := range cc.skips {
				if !slices.Contains(allowedEnumSkips, reason) {
					t.Errorf("unexpected skip %q ×%d", reason, n)
				}
			}
		})
	}
}

// allowedEnumSkips are declared out-of-scope constructs the probe sources
// reach through lib globals (the array probes resolve members of Array<T>,
// whose lib declarations use unported type nodes).
var allowedEnumSkips = []string{
	"typenode:KindTypePredicate",
	"typenode:KindMappedType",
	"typenode:KindIndexedAccessType",
	"typenode:KindTypeOperator",
	"typenode:KindTupleType",
	"typenode:KindTypeQuery",
	"generic-alias",
	"expr:conditional",
	"conditional-extends",
}
