package astsoa

// exprflow_test.go — lockstep for the flow-narrowing slices. Every
// identifier in expression position is compared against the oracle's
// GetTypeAtLocation (the flow-narrowed type); Unsupported results are
// counted as declared skips per reason and anything else must match
// structurally.

import (
	"fmt"
	"strings"
	"testing"

	"github.com/microsoft/typescript-go/internal/ast"
)

// flowCasesA exercise slice A: truthiness, assignment, loops, aliased
// conditions, closures, reduce labels, and boolean-literal comparisons.
// Equality/typeof/switch/instanceof/in conditions appear only in later
// slices' cases.
var flowCasesA = []programCase{
	{
		name:   "flow-truthiness-strict",
		config: `"noLib": true, "target": "es2020", "strict": true`,
		files: map[string]string{
			"tru.ts": `interface Box { a: number }
let o: Box | null = null;
if (o) {
	const inThen = o;
} else {
	const inElse = o;
}
const after = o;
let s: string | null = null;
if (!s) {
	const empty = s;
} else {
	const nonEmpty = s;
}
function f(p: Box | null, q: string | undefined) {
	if (p && q) {
		const both = p;
		const bothQ = q;
	}
	if (p || q) {
		const some = q;
	}
	const viaAnd = p && p;
	const viaOr = q || q;
}
let lit: 0 | 1 | "" | "x" = 0;
if (lit) {
	const trueLit = lit;
} else {
	const falseLit = lit;
}
`,
		},
	},
	{
		name:   "flow-truthiness-loose",
		config: `"noLib": true, "target": "es2020"`,
		files: map[string]string{
			"trl.ts": `interface Box { a: number }
let o: Box | null = null;
if (o) {
	const inThen = o;
}
let b: boolean = true;
if (b === true) {
	const isTrue = b;
} else {
	const notTrue = b;
}
if (b === false) {
	const isFalse = b;
}
`,
		},
	},
	{
		name:   "flow-assignment",
		config: `"noLib": true, "target": "es2020", "strict": true`,
		files: map[string]string{
			"asg.ts": `let u: string | number = "a";
const s1 = u;
u = 1;
const n1 = u;
u = "b";
const s2 = u;
let lit: 1 | 2 | "x" = 1;
lit = 2;
const two = lit;
let bl: boolean | string = true;
bl = false;
const fal = bl;
let cmp: string | number = 1;
cmp = cmp * 2;
const afterCompound = cmp;
let sh: number | string = 2;
sh = sh << 1 | 3;
const afterShift = sh;
function g(p: string | number) {
	p = "s";
	const inFn = p;
}
let viaEq: string | null = null;
viaEq ??= "d";
const afterCoalesceAssign = viaEq;
`,
		},
	},
	{
		name:   "flow-loops",
		config: `"noLib": true, "target": "es2020", "strict": true`,
		files: map[string]string{
			"loop.ts": `let z: number | null = null;
while (!z) {
	z = 1;
}
const afterLoop = z;
let acc: string | number = "";
for (let i = 0; i < 3; i++) {
	acc = 1;
	const inside = acc;
}
const afterFor = acc;
let d: string | null = "s";
do {
	const inDo = d;
	d = null;
} while (d);
const afterDo = d;
interface Box2 { b: number }
let косвен: Box2 | null = null;
for (const key in косвен) {
	const narrowedByForIn = косвен;
}
`,
		},
	},
	{
		name:   "flow-alias-inline",
		config: `"noLib": true, "target": "es2020", "strict": true`,
		files: map[string]string{
			"alias.ts": `interface Box3 { c: number }
function h(x: Box3 | null) {
	const present = !!x;
	if (present) {
		const viaAlias = x;
	}
	const truthy = x && true;
	if (truthy) {
		const viaAnd = x;
	}
}
`,
		},
	},
	{
		name:   "flow-closures",
		config: `"noLib": true, "target": "es2020", "strict": true`,
		files: map[string]string{
			"clo.ts": `interface Box4 { d: number }
function outer(p: Box4 | null) {
	if (p) {
		const cb = function () {
			const captured = p;
			return captured;
		};
	}
	let m: string | null = "s";
	const cb2 = () => {
		const capturedLet = m;
	};
	m = null;
}
`,
		},
	},
	{
		name:   "flow-try-finally",
		config: `"noLib": true, "target": "es2020", "strict": true`,
		files: map[string]string{
			"tf.ts": `let t: string | null = null;
try {
	t = "in-try";
	const inTry = t;
} finally {
	const inFinally = t;
}
const afterTry = t;
`,
		},
	},
	{
		name:   "flow-early-return",
		config: `"noLib": true, "target": "es2020", "strict": true`,
		files: map[string]string{
			"ret.ts": `interface Box5 { e: number }
function k(x: Box5 | null): number {
	if (!x) {
		return 0;
	}
	const definite = x;
	return definite.e;
}
let uninit: number;
const before = uninit;
uninit = 3;
const afterInit = uninit;
`,
		},
	},
	{
		name:   "flow-param-optionality",
		config: `"noLib": true, "target": "es2020", "strict": true`,
		files: map[string]string{
			"po.ts": `function opt(p: string | undefined = "d", q?: number) {
	const initialized = p;
	const stillMaybe = q;
	if (q) {
		const nonZero = q;
	}
}
`,
		},
	},
}

// TestExprFlowLockstep drives the flow-narrowing lockstep: for every value
// identifier the arena result (flow-narrowed) must match the oracle's
// GetTypeAtLocation; Unsupported markers are declared skips.
func TestExprFlowLockstep(t *testing.T) {
	runFlowLockstep(t, flowCasesA)
}

func runFlowLockstep(t *testing.T, cases []programCase) {
	t.Helper()
	for _, pc := range cases {
		t.Run(pc.name, func(t *testing.T) {
			p, c, done := buildOracle(t, pc)
			defer done()
			ps, idxMaps := buildArenaProgram(t, p)
			tr := NewTypeResolver(ps, p.Options())
			ec := NewExprChecker(tr)

			cc := &cmpCtx{t: t, c: c, tr: tr, memo: map[cmpKey]bool{}, skips: map[string]int{}}
			narrowedCompared := 0

			for fi, f := range p.GetSourceFiles() {
				aid := ArenaId(fi + 1)
				idx := idxMaps[aid]
				for n, i := range idx {
					if n.Kind != ast.KindIdentifier || !ast.IsExpressionNode(n) {
						continue
					}
					// Property-access name positions resolve as members, not values.
					if ast.IsPropertyAccessExpression(n.Parent) && n.Parent.Name() == n {
						continue
					}
					what := fmt.Sprintf("%s: %q at %v", f.FileName(), n.Text(), n.Loc)
					got := ec.CheckExpression(NodeRef{Arena: aid, Node: i})
					if _, bad := tr.Arena().IsUnsupported(got); !bad {
						got = tr.Arena().GetRegularTypeOfLiteralType(got)
					}
					atLoc := c.GetTypeAtLocation(n)
					cc.compare(what, atLoc, got)
					// Count how many compared sites the oracle actually
					// narrowed (structural difference from the declared type).
					if sym := c.ResolveName(n.Text(), n, ast.SymbolFlagsValue|ast.SymbolFlagsExportValue, false); sym != nil {
						if sym.Flags&ast.SymbolFlagsExportValue != 0 && sym.ExportSymbol != nil {
							sym = sym.ExportSymbol
						}
						if _, bad := tr.Arena().IsUnsupported(got); !bad &&
							stripFresh(descOracleType(atLoc)) != stripFresh(descOracleType(c.GetTypeOfSymbol(sym))) {
							narrowedCompared++
						}
					}
				}
			}
			if cc.mismatches > 20 {
				t.Errorf("... and %d more mismatches", cc.mismatches-20)
			}
			t.Logf("%s: %d compared (%d narrowed sites verified), skips: %v", pc.name, cc.compared, narrowedCompared, cc.skips)
			if strings.HasPrefix(pc.name, "flow-") && cc.compared == 0 {
				t.Errorf("no comparisons ran — probe or harness broken")
			}
		})
	}
}
