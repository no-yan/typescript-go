package astsoa

// exprflow_test.go — lockstep for the flow-narrowing slices. Every
// identifier in expression position is compared against the oracle's
// GetTypeAtLocation (the flow-narrowed type); Unsupported results are
// counted as declared skips per reason and anything else must match
// structurally.

import (
	"fmt"
	"os"
	"path/filepath"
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
		config: `"noLib": true, "target": "es2020", "strict": false`,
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

// flowCasesB exercise slice B: typeof, equality, optional-chain containment,
// and discriminant-property narrowing.
var flowCasesB = []programCase{
	{
		name:   "flow-typeof",
		config: `"noLib": true, "target": "es2020", "strict": true`,
		files: map[string]string{
			"to.ts": `function t1(x: string | number, y: string | undefined, z: number | null | boolean) {
	if (typeof x === "string") {
		const s = x;
	} else {
		const n = x;
	}
	if (typeof y !== "undefined") {
		const defined = y;
	}
	if (typeof z == "number") {
		const num = z;
	} else {
		const rest = z;
	}
	if ("boolean" === typeof z) {
		const b = z;
	}
	const anyv = 1 as any;
	if (typeof anyv === "string") {
		const anyNarrow = anyv;
	}
}
interface FnBox { f: number }
function t2(g: FnBox | (() => void) | string) {
	if (typeof g === "function") {
		const fn = g;
	}
	if (typeof g === "object") {
		const ob = g;
	}
	if (typeof g === "symbol") {
		const sym = g;
	}
}
`,
		},
	},
	{
		name:   "flow-typeof-loose",
		config: `"noLib": true, "target": "es2020", "strict": false`,
		files: map[string]string{
			"tol.ts": `function t3(x: string | number | null) {
	if (typeof x === "string") {
		const s = x;
	} else {
		const rest = x;
	}
	if (typeof x === "object") {
		const objOrNull = x;
	}
}
`,
		},
	},
	{
		name:   "flow-equality",
		config: `"noLib": true, "target": "es2020", "strict": true`,
		files: map[string]string{
			"eq.ts": `function e1(x: 1 | 2 | "a", y: string | null, z: number | undefined, w: string | null | undefined) {
	if (x === 1) {
		const one = x;
	} else {
		const notOne = x;
	}
	if (x !== "a") {
		const numOnly = x;
	}
	if (y === null) {
		const isNull = y;
	} else {
		const notNull = y;
	}
	if (z !== undefined) {
		const num = z;
	}
	if (w == null) {
		const nullish = w;
	} else {
		const defined = w;
	}
	const k: 1 | 2 = 1;
	if (x === k) {
		const viaVar = x;
	}
	if (1 === x) {
		const reversed = x;
	}
}
function e2(s: string, lit: "a" | "b") {
	if (s === "hello") {
		const hello = s;
	}
	if (lit === "a") {
		const isA = lit;
	} else {
		const isB = lit;
	}
}
`,
		},
	},
	{
		name:   "flow-equality-loose",
		config: `"noLib": true, "target": "es2020", "strict": false`,
		files: map[string]string{
			"eql.ts": `function e3(x: 1 | 2 | "a", y: string | null) {
	if (x == 1) {
		const one = x;
	}
	if (y != null) {
		const nn = y;
	}
}
`,
		},
	},
	{
		name:   "flow-discriminant",
		config: `"noLib": true, "target": "es2020", "strict": true`,
		files: map[string]string{
			"disc.ts": `interface Circle { kind: "circle"; radius: number }
interface Square { kind: "square"; side: number }
interface Grow { kind: "grow"; rate: number }
type Shape = Circle | Square | Grow;
function area(s: Shape) {
	if (s.kind === "circle") {
		const c = s;
	} else {
		const notC = s;
	}
	const k = s.kind;
	if (k === "square") {
		const sq = s;
	}
}
interface OnFlag { on: true; v: number }
interface OffFlag { on: false; w: string }
function flag(f: OnFlag | OffFlag) {
	if (f.on) {
		const yes = f;
	} else {
		const no = f;
	}
	if (f.on === true) {
		const eq = f;
	}
}
interface WithOpt { tag: "a"; p?: number }
interface Other { tag: "b" }
function opt(o: WithOpt | Other | null) {
	if (o?.tag === "a") {
		const chained = o;
	}
}
`,
		},
	},
}

// flowCasesC exercise slice C: switch narrowing (literal, typeof, true,
// discriminant), exhaustiveness bypass, and the in keyword.
var flowCasesC = []programCase{
	{
		name:   "flow-switch-literal",
		config: `"noLib": true, "target": "es2020", "strict": true`,
		files: map[string]string{
			"sw.ts": `function s1(x: 1 | 2 | 3 | "a") {
	switch (x) {
	case 1:
		const one = x;
		break;
	case 2:
	case 3:
		const twoOrThree = x;
		break;
	default:
		const rest = x;
	}
	const after = x;
}
function s2(y: "p" | "q") {
	switch (y) {
	case "p":
		const isP = y;
		break;
	case "q":
		const isQ = y;
		break;
	}
	const unreachableAfter = y;
}
function s3(z: number | string) {
	switch (z) {
	case 1:
		const isOne = z;
		break;
	}
	const zAfter = z;
}
function s4(x: "a" | "b") {
	let y: string | number = "s";
	switch (x) {
	case "a":
		return;
	case "b":
		return;
	}
	y = 1;
	const afterUnreachableAssign = y;
}
function s5(x: "a" | "b" | "c") {
	let y: string | number = "s";
	switch (x) {
	case "a":
		return;
	case "b":
		return;
	}
	y = 1;
	const afterReachableAssign = y;
}
`,
		},
	},
	{
		name:   "flow-switch-typeof",
		config: `"noLib": true, "target": "es2020", "strict": true`,
		files: map[string]string{
			"swt.ts": `function t1(x: string | number | boolean | undefined) {
	switch (typeof x) {
	case "string":
		const s = x;
		break;
	case "number":
	case "boolean":
		const nb = x;
		break;
	default:
		const rest = x;
	}
}
function t2(y: string | number) {
	switch (typeof y) {
	case "string":
		const onlyS = y;
		break;
	case "number":
		const onlyN = y;
		break;
	}
	const exhausted = y;
}
`,
		},
	},
	{
		name:   "flow-switch-true",
		config: `"noLib": true, "target": "es2020", "strict": true`,
		files: map[string]string{
			"swtr.ts": `interface B1 { v: number }
function st(x: B1 | null, n: number | string) {
	switch (true) {
	case !!x:
		const present = x;
		break;
	case n === 1:
		const one = n;
		break;
	default:
		const absent = x;
	}
}
`,
		},
	},
	{
		name:   "flow-switch-discriminant",
		config: `"noLib": true, "target": "es2020", "strict": true`,
		files: map[string]string{
			"swd.ts": `interface CA { kind: "a"; va: number }
interface CB { kind: "b"; vb: string }
interface CC { kind: "c"; vc: boolean }
type U = CA | CB | CC;
function sd(u: U) {
	switch (u.kind) {
	case "a":
		const isA = u;
		break;
	case "b":
	case "c":
		const isBC = u;
		break;
	}
	const afterExhaustive = u;
}
`,
		},
	},
	{
		name:   "flow-in-keyword",
		config: `"noLib": true, "target": "es2020", "strict": true`,
		files: map[string]string{
			"ink.ts": `interface WithA { a: number; shared: string }
interface WithB { b: number; shared: string }
function ik(x: WithA | WithB) {
	if ("a" in x) {
		const hasA = x;
	} else {
		const noA = x;
	}
	if ("shared" in x) {
		const both = x;
	}
}
interface MaybeOpt { o?: number; req: string }
interface Fixed { fix: boolean }
function ik2(y: MaybeOpt | Fixed) {
	if ("o" in y) {
		const maybe = y;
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
	cases := append(append(append([]programCase{}, flowCasesA...), flowCasesB...), flowCasesC...)
	runFlowLockstep(t, cases)
}

// loadCompilerCorpus reads every .ts file under _submodules/TypeScript's
// src/compiler tree (recursively, including the _namespaces re-export
// barrel) keyed by its path relative to src/compiler with forward
// slashes — the format buildOracle expects (it prepends the leading "/").
// Loading the whole tree, rather than a single file, lets relative imports
// (e.g. "./_namespaces/ts.js") resolve across the corpus.
func loadCompilerCorpus(t *testing.T) map[string]string {
	t.Helper()
	root := filepath.Join("..", "..", "_submodules", "TypeScript", "src", "compiler")
	files := map[string]string{}
	err := filepath.Walk(root, func(path string, info os.FileInfo, err error) error {
		if err != nil {
			return err
		}
		if info.IsDir() || filepath.Ext(path) != ".ts" {
			return nil
		}
		rel, err := filepath.Rel(root, path)
		if err != nil {
			return err
		}
		text, err := os.ReadFile(path)
		if err != nil {
			return err
		}
		files[filepath.ToSlash(rel)] = string(text)
		return nil
	})
	if err != nil {
		t.Skipf("submodule source unavailable: %v", err)
	}
	return files
}

// TestExprFlowCorpusLockstep drives the flow-narrowing lockstep over real
// compiler sources: every value-identifier site either matches the oracle's
// GetTypeAtLocation structurally or resolves to a declared Unsupported skip.
// It also reports how many oracle-narrowed sites (the
// TestNarrowingImpactMeasure population) are now verified.
//
// The oracle program spans the whole src/compiler tree (not just the files
// under comparison) so that relative imports resolve normally instead of
// hitting other-file type names as unresolved-ref skips; comparison sites
// are still restricted to scanner.ts and binder.ts.
func TestExprFlowCorpusLockstep(t *testing.T) {
	if testing.Short() {
		t.Skip("short mode")
	}
	pc := programCase{
		name:   "compiler-corpus",
		config: `"target": "es2020", "lib": ["es2020"], "module": "nodenext", "moduleResolution": "nodenext"`,
		files:  loadCompilerCorpus(t),
	}
	p, c, done := buildOracle(t, pc)
	defer done()
	ps, idxMaps := buildArenaProgram(t, p)
	tr := NewTypeResolver(ps, p.Options())
	ec := NewExprChecker(tr)

	for _, file := range []string{"scanner.ts", "binder.ts"} {
		t.Run(file, func(t *testing.T) {
			cc := &cmpCtx{t: t, c: c, tr: tr, memo: map[cmpKey]bool{}, skips: map[string]int{}}
			sites, aliases, unresolved := 0, 0, 0
			narrowedSites, narrowedCompared := 0, 0

			for fi, f := range p.GetSourceFiles() {
				if f.FileName() != "/"+file {
					continue
				}
				aid := ArenaId(fi + 1)
				idx := idxMaps[aid]
				for n, i := range idx {
					if n.Kind != ast.KindIdentifier || !ast.IsExpressionNode(n) {
						continue
					}
					if ast.IsPropertyAccessExpression(n.Parent) && n.Parent.Name() == n {
						continue
					}
					sym := c.ResolveName(n.Text(), n, ast.SymbolFlagsValue|ast.SymbolFlagsExportValue, false)
					switch {
					case sym == nil:
						unresolved++
						continue
					case sym.Flags&ast.SymbolFlagsAlias != 0:
						// Alias resolution is ported: these sites compare like
						// any other (still counted for reporting).
						aliases++
					}
					sites++
					if sym.Flags&ast.SymbolFlagsExportValue != 0 && sym.ExportSymbol != nil {
						sym = sym.ExportSymbol
					}
					atLoc := c.GetTypeAtLocation(n)
					narrowed := stripFresh(descOracleType(atLoc)) != stripFresh(descOracleType(c.GetTypeOfSymbol(sym)))
					if narrowed {
						narrowedSites++
					}
					got := ec.CheckExpression(NodeRef{Arena: aid, Node: i})
					if _, bad := tr.Arena().IsUnsupported(got); !bad {
						got = tr.Arena().GetRegularTypeOfLiteralType(got)
						if narrowed {
							narrowedCompared++
						}
					}
					what := fmt.Sprintf("%s: %q at %v", f.FileName(), n.Text(), n.Loc)
					cc.compare(what, atLoc, got)
				}
			}
			if cc.mismatches > 20 {
				t.Errorf("... and %d more mismatches", cc.mismatches-20)
			}
			skipTotal := 0
			for _, n := range cc.skips {
				skipTotal += n
			}
			t.Logf("%s: %d value-identifier sites (+%d alias, %d unresolved): %d compared, %d skipped; oracle-narrowed %d, of which %d verified; top skips: %v",
				file, sites, aliases, unresolved, cc.compared, skipTotal, narrowedSites, narrowedCompared, cc.skips)
		})
	}
}

// TestExprFlowLoopCacheDiscipline pins the oracle's flow-loop cache rule:
// expression types computed while a loop analysis is in progress are based
// on incomplete loop types and must not be cached. The after-loop site is
// evaluated first (its loop analysis visits the self-referential comma
// operand mid-loop); the operand site is then compared directly — a stale
// incomplete cache surfaces as a mismatch here.
func TestExprFlowLoopCacheDiscipline(t *testing.T) {
	pc := programCase{
		name:   "loop-cache",
		config: `"noLib": true, "target": "es2020", "strict": true`,
		files: map[string]string{
			"lc.ts": `declare const c: boolean;
let a: 1 | "s" | true = true;
while (c) {
	a = (a, 1);
}
const after = a;
`,
		},
	}
	p, c, done := buildOracle(t, pc)
	defer done()
	ps, idxMaps := buildArenaProgram(t, p)
	tr := NewTypeResolver(ps, p.Options())
	ec := NewExprChecker(tr)
	cc := &cmpCtx{t: t, c: c, tr: tr, memo: map[cmpKey]bool{}, skips: map[string]int{}}

	var afterSite, commaLeftSite *ast.Node
	f := p.GetSourceFiles()[0]
	var walk func(n *ast.Node) bool
	walk = func(n *ast.Node) bool {
		if n.Kind == ast.KindIdentifier && n.Text() == "a" && ast.IsExpressionNode(n) {
			if ast.IsVariableDeclaration(n.Parent) {
				afterSite = n
			}
			if ast.IsBinaryExpression(n.Parent) && n.Parent.AsBinaryExpression().Left == n &&
				n.Parent.AsBinaryExpression().OperatorToken.Kind == ast.KindCommaToken {
				commaLeftSite = n
			}
		}
		n.ForEachChild(walk)
		return false
	}
	f.AsNode().ForEachChild(walk)
	if afterSite == nil || commaLeftSite == nil {
		t.Fatalf("probe sites not found")
	}
	aid := ArenaId(1)
	idx := idxMaps[aid]
	for _, n := range []*ast.Node{afterSite, commaLeftSite} {
		got := ec.CheckExpression(NodeRef{Arena: aid, Node: idx[n]})
		if _, bad := tr.Arena().IsUnsupported(got); !bad {
			got = tr.Arena().GetRegularTypeOfLiteralType(got)
		}
		cc.compare(fmt.Sprintf("lc.ts: %q at %v", n.Text(), n.Loc), c.GetTypeAtLocation(n), got)
	}
	t.Logf("loop-cache: %d compared, skips: %v", cc.compared, cc.skips)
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
