package astsoa

import (
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/microsoft/typescript-go/internal/ast"
	"github.com/microsoft/typescript-go/internal/checker"
)

// exprCases exercise the expression-typing slice: leaf literals, prefix
// folding, parenthesization, assertions, satisfies, non-null, typeof, void,
// and delete. Identifier/property/binary coverage grows with later slices.
var exprCases = []programCase{
	{
		name:   "expr-leaves",
		config: `"noLib": true, "target": "es2020"`,
		files: map[string]string{
			"leaves.ts": `type LitU = 1 | 2;
const a = 1;
const b = "s";
const c = true;
const d = 10n;
const e = null;
const p1 = (1);
const p2 = ((("x")));
const neg = -5;
const negb = -6n;
const pos = +7;
const zero = -0;
const big = 123456789012345678901234567890n;
let tpl = ` + "`plain`" + `;
`,
		},
	},
	{
		name:   "expr-assertions",
		config: `"noLib": true, "target": "es2020"`,
		files: map[string]string{
			"assert.ts": `type LitU = 1 | 2;
let asU = 1 as LitU;
let asConst = "k" as const;
let asConstNum = 42 as const;
let asAny = "z" as any;
let asNum = "q" as unknown as number;
let angle = <LitU>2;
let sat = 5 satisfies number;
let satParen = ("y") satisfies string;
let tof1 = typeof asU;
let tof2 = typeof (1 as any);
let vd = void 0;
let dl = delete (globalThisLike as any).x;
const globalThisLike = {} as any;
`,
		},
	},
	{
		name:   "expr-nonnull-strict",
		config: `"noLib": true, "target": "es2020", "strict": true`,
		files: map[string]string{
			"nn.ts": `type SN = string | null;
type SNU = string | null | undefined;
type LU = 1 | "a" | null | undefined;
let n1 = (1 as SN)!;
let n2 = (1 as SNU)!;
let n3 = (2 as LU)!;
let n4 = (3 as 0 | null)!;
let n5 = ("" as string | undefined)!;
let n6 = (1 as number | void)!;
let n7 = (1 as any)!;
`,
		},
	},
	{
		name:   "expr-nonnull-loose",
		config: `"noLib": true, "target": "es2020"`,
		files: map[string]string{
			"nnl.ts": `type SN = string | null;
let n1 = (1 as SN)!;
let n2 = ("x" as string | undefined)!;
`,
		},
	},
}

// identCases exercise the checkIdentifier declared-type slice.
var identCases = []programCase{
	{
		name:   "expr-identifiers",
		config: `"noLib": true, "target": "es2020"`,
		files: map[string]string{
			"ids.ts": `const a = 1;
let b = "s";
var v = true;
let u: 1 | "a";
const useA = a;
const useB = b;
const useV = v;
const useU = u;
function fn(x: number, y?: string): string { return "r"; }
function overloaded(x: number): void;
function overloaded(x: string): void;
function overloaded(x: any): void {}
function noAnnotation(x: number) { return x; }
const useFn = fn;
const useOv = overloaded;
const useNoAnn = noAnnotation;
namespace NS { export const x = 1; export function f(): number { return 1; } }
const useNS = NS;
function withParams(p: string, q: 1 | 2) {
	const insideP = p;
	const insideQ = q;
	return p;
}
interface I { m: number }
let iv: I;
const useIv = iv;
let undef1 = undefined;
enum E { A }
const useE = E;
class K {}
const useK = K;
`,
			"mod.ts": `export const m = 1;
export function mf(): boolean { return true; }
const useM = m;
const useMf = mf;
`,
		},
	},
	{
		name:   "expr-identifiers-strict",
		config: `"noLib": true, "target": "es2020", "strict": true`,
		files: map[string]string{
			"sids.ts": `function s(p?: number, r: string | undefined = undefined) {
	const ip = p;
	const ir = r;
	return ip;
}
let su: string | undefined;
const useSu = su!;
namespace SNS { export function g(a?: 1): void {} }
const useSNS = SNS;
`,
		},
	},
	{
		name:   "expr-narrowing-probe",
		config: `"noLib": true, "target": "es2020", "strict": true`,
		files: map[string]string{
			"nb.ts": `let x: 1 | "a" = 1;
if (typeof x === "string") {
	const inNarrow = x;
}
const afterAssign = x;
function f(p: number | undefined) {
	if (p !== undefined) {
		const np = p;
	}
	const maybe = p;
}
`,
		},
	},
}

// propCases exercise the property access slice.
var propCases = []programCase{
	{
		name:   "expr-property",
		config: `"noLib": true, "target": "es2020"`,
		files: map[string]string{
			"pa.ts": `interface P { x: number; y?: string; m(a: number): void; readonly r: 1 | 2; }
let pv: P;
const px = pv.x;
const py = pv.y;
const pm = pv.m;
const pr = pv.r;
namespace NS2 {
	export const nx = 1;
	export namespace Inner { export const iy = "s"; }
	export function nf(): void {}
}
const useNX = NS2.nx;
const useIy = NS2.Inner.iy;
const useNf = NS2.nf;
function fnp(): void {}
namespace fnp { export const attached = true; }
const useAttached = fnp.attached;
interface Gen2<T> { v: T; next: Gen2<T>; }
let g2: Gen2<number>;
const gv = g2.v;
const gnext = g2.next;
const gchain = g2.next.next.v;
interface WithIndex { [k: string]: number; named: number; }
let wi: WithIndex;
const wNamed = wi.named;
const wDyn = wi.anything;
const anyProp = (pv as any).whatever;
`,
			"pa2.ts": `interface P { z: boolean }
const pz = pv.z;
`,
		},
	},
	{
		name:   "expr-property-strict",
		config: `"noLib": true, "target": "es2020", "strict": true`,
		files: map[string]string{
			"spa.ts": `interface SP { o?: number; m?(x: string): void; req: string; }
let sp: SP;
const so = sp.o;
const sm = sp.m;
const sq = sp.req;
const viaNonNull = (undefined as unknown as SP | undefined)!.req;
`,
		},
	},
}

// binaryCases exercise the binary/unary operator slice. Operands are
// parameters and literals so no flow narrowing separates the declared path
// from the oracle at these sites.
var binaryCases = []programCase{
	{
		name:   "expr-binary",
		config: `"noLib": true, "target": "es2020"`,
		files: map[string]string{
			"bin.ts": `function bin(n: number, m: number, s: string, b2: boolean, big: bigint, u: 1 | 2, sn: string | number, a: any) {
	const arith1 = n * m;
	const arith2 = n - 2;
	const arith3 = n % m;
	const shift = n << 2;
	const bit = n & m;
	const bigMul = big * 2n;
	const anyArith = a * n;
	const cmp1 = n < m;
	const cmp2 = s >= "a";
	const eq1 = n === m;
	const eq2 = s == "x";
	const neq = b2 !== false;
	const io1 = a instanceof b2;
	const io2 = "k" in a;
	const plusNum = n + m;
	const plusStr = s + "x";
	const plusMixed = s + n;
	const plusLit = 1 + 2;
	const plusBig = big + 1n;
	const plusAny = a + n;
	const plusUnionNum = u + 1;
	const andBB = b2 && b2;
	const andNum = n && m;
	const andStr = s && n;
	const orBB = b2 || b2;
	const orNum = n || m;
	const orStr = s || "fallback";
	const orLit = u || 3;
	const orMixed = sn || "f";
	const comma = (n, s);
	let assignTarget = 0;
	const assignRes = (assignTarget = 5);
	const compound = (assignTarget += 3);
	const not1 = !b2;
	const not2 = !s;
	const notLit = !0;
	const inc = ++assignTarget;
	const dec = assignTarget--;
	const neg = -n;
	const negBig = -big;
	const tilde = ~n;
	const plusUnary = +n;
	return arith1;
}
`,
		},
	},
	{
		name:   "expr-binary-strict",
		config: `"noLib": true, "target": "es2020", "strict": true`,
		files: map[string]string{
			"sbin.ts": `function sbin(s: string | undefined, n: number | null, u: 1 | 2 | undefined, nn: number, b2: boolean) {
	const qq1 = s ?? "d";
	const qq2 = n ?? 0;
	const qq3 = u ?? 5;
	const qq4 = nn ?? 1;
	const orS = s || "d";
	const orU = u || 9;
	const andS = s && nn;
	const andU = u && b2;
	const eqS = s === undefined;
	const notS = !s;
	const notU = !u;
}
function subtypeReduce(u: 1 | undefined, vu: void | undefined) {
	const q = u ?? vu;
}
`,
		},
	},
}

// checkedExprKind reports the expression kinds the ported worker computes
// (rather than returning an Unsupported marker for the whole kind). Used by
// the lockstep to decide comparison scope; individual nodes may still return
// Unsupported (e.g. an unresolved sub-expression), which compare() counts.
func checkedExprKind(k ast.Kind) bool {
	switch k {
	case ast.KindStringLiteral, ast.KindNoSubstitutionTemplateLiteral, ast.KindNumericLiteral,
		ast.KindBigIntLiteral, ast.KindTrueKeyword, ast.KindFalseKeyword, ast.KindNullKeyword,
		ast.KindParenthesizedExpression, ast.KindTypeAssertionExpression, ast.KindAsExpression,
		ast.KindSatisfiesExpression, ast.KindNonNullExpression, ast.KindTypeOfExpression,
		ast.KindVoidExpression, ast.KindDeleteExpression, ast.KindPrefixUnaryExpression,
		ast.KindPostfixUnaryExpression, ast.KindBinaryExpression, ast.KindOmittedExpression:
		return true
	}
	return false
}

// TestExprCheckerLockstep compares the arena expression checker against the
// real checker for every expression node of a ported kind. The oracle value
// is GetTypeAtLocation, which regularizes the top-level literal type, so the
// arena side regularizes symmetrically.
func TestExprCheckerLockstep(t *testing.T) {
	for _, pc := range append(slices.Clone(exprCases), binaryCases...) {
		t.Run(pc.name, func(t *testing.T) {
			p, c, done := buildOracle(t, pc)
			defer done()
			ps, idxMaps := buildArenaProgram(t, p)
			tr := NewTypeResolver(ps, p.Options())
			ec := NewExprChecker(tr)

			cc := &cmpCtx{t: t, c: c, tr: tr, memo: map[cmpKey]bool{}, skips: map[string]int{}}
			kindSkips := map[string]int{}

			for fi, f := range p.GetSourceFiles() {
				aid := ArenaId(fi + 1)
				idx := idxMaps[aid]
				for n, i := range idx {
					if !ast.IsExpressionNode(n) {
						continue
					}
					if !checkedExprKind(n.Kind) {
						kindSkips[n.Kind.String()]++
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
			if cc.mismatches > 20 {
				t.Errorf("... and %d more mismatches", cc.mismatches-20)
			}
			t.Logf("%s: %d compared, node skips: %v, kind skips: %v", pc.name, cc.compared, cc.skips, kindSkips)
		})
	}
}

// stripFresh removes freshness markers from a structural descriptor, for the
// narrowing-impact measurement (GetTypeAtLocation regularizes the top-level
// literal, so a raw comparison against the declared type would overcount).
func stripFresh(desc string) string {
	desc = strings.ReplaceAll(desc, ":fresh", "")
	return strings.ReplaceAll(desc, ":reg", "")
}

// TestExprIdentifierLockstep compares the declared-type identifier path
// symbol-by-symbol: for every identifier in expression position, the arena's
// checkIdentifier result must structurally match the oracle's
// GetTypeOfSymbol for the same resolution. It also measures how many sites
// the oracle narrows (GetTypeAtLocation differing from the declared type) —
// the flow-narrowing slice's workload estimate.
func TestExprIdentifierLockstep(t *testing.T) {
	for _, pc := range append(slices.Clone(exprCases), identCases...) {
		t.Run(pc.name, func(t *testing.T) {
			p, c, done := buildOracle(t, pc)
			defer done()
			ps, idxMaps := buildArenaProgram(t, p)
			tr := NewTypeResolver(ps, p.Options())
			ec := NewExprChecker(tr)

			cc := &cmpCtx{t: t, c: c, tr: tr, memo: map[cmpKey]bool{}, skips: map[string]int{}}
			sites, bothNil, narrowedPtr, narrowedDesc := 0, 0, 0, 0

			for fi, f := range p.GetSourceFiles() {
				aid := ArenaId(fi + 1)
				idx := idxMaps[aid]
				for n, i := range idx {
					if n.Kind != ast.KindIdentifier || !ast.IsExpressionNode(n) {
						continue
					}
					what := fmt.Sprintf("%s: %q at %v", f.FileName(), n.Text(), n.Loc)
					want := c.ResolveName(n.Text(), n, ast.SymbolFlagsValue|ast.SymbolFlagsExportValue, false /*excludeGlobals*/)
					got := ec.declaredTypeOfIdentifier(NodeRef{Arena: aid, Node: i})
					if want == nil {
						if _, bad := tr.Arena().IsUnsupported(got); !bad {
							cc.fail(what, "oracle unresolved, arena resolved a type")
						} else {
							bothNil++
						}
						continue
					}
					sites++
					// Mirror checkIdentifier's getExportSymbolOfValueSymbolIfExported.
					if want.Flags&ast.SymbolFlagsExportValue != 0 && want.ExportSymbol != nil {
						want = want.ExportSymbol
					}
					declared := c.GetTypeOfSymbol(want)
					cc.compare(what, declared, got)

					// Flow layer: the full checkIdentifier result against the
					// oracle's flow type (both regularized).
					flowGot := ec.CheckExpression(NodeRef{Arena: aid, Node: i})
					if _, bad := tr.Arena().IsUnsupported(flowGot); !bad {
						flowGot = tr.Arena().GetRegularTypeOfLiteralType(flowGot)
					}
					cc.compare(what+" (flow)", c.GetTypeAtLocation(n), flowGot)

					atLoc := c.GetTypeAtLocation(n)
					if atLoc != declared {
						narrowedPtr++
					}
					if stripFresh(descOracleType(atLoc)) != stripFresh(descOracleType(declared)) {
						narrowedDesc++
					}
				}
			}
			if cc.mismatches > 20 {
				t.Errorf("... and %d more mismatches", cc.mismatches-20)
			}
			t.Logf("%s: %d identifier sites (%d both-nil), %d compared, skips: %v; narrowing: ptr-diff %d, structural-diff %d",
				pc.name, sites, bothNil, cc.compared, cc.skips, narrowedPtr, narrowedDesc)
		})
	}
}

// TestExprPropertyAccessLockstep compares property accesses symbol-by-symbol:
// the resolved property (name, flags, declarations) and its declared type
// must match the oracle's GetSymbolAtLocation/GetTypeOfSymbol. Index
// signature and any accesses compare the resulting type against
// GetTypeAtLocation instead (no property symbol on either side).
func TestExprPropertyAccessLockstep(t *testing.T) {
	for _, pc := range propCases {
		t.Run(pc.name, func(t *testing.T) {
			p, c, done := buildOracle(t, pc)
			defer done()
			ps, idxMaps := buildArenaProgram(t, p)
			tr := NewTypeResolver(ps, p.Options())
			ec := NewExprChecker(tr)

			cc := &cmpCtx{t: t, c: c, tr: tr, memo: map[cmpKey]bool{}, skips: map[string]int{}}
			propsCompared, indexCompared := 0, 0

			for fi, f := range p.GetSourceFiles() {
				aid := ArenaId(fi + 1)
				idx := idxMaps[aid]
				for n, i := range idx {
					if n.Kind != ast.KindPropertyAccessExpression || !ast.IsExpressionNode(n) {
						continue
					}
					what := fmt.Sprintf("%s: %s at %v", f.FileName(), scannerText(n), n.Loc)
					got, gotType := ec.ResolvePropertyAccess(NodeRef{Arena: aid, Node: i})
					if reason, bad := tr.Arena().IsUnsupported(gotType); bad {
						cc.skips[reason]++
						continue
					}
					oracleProp := c.GetSymbolAtLocation(n)
					if got.Sym == 0 {
						// Index signature or any access: no property symbol
						// (the oracle surfaces the index symbol itself).
						if oracleProp != nil && oracleProp.Name != ast.InternalSymbolNameIndex {
							cc.fail(what, "arena resolved no property, oracle resolved %q", oracleProp.Name)
							continue
						}
						indexCompared++
						cc.compare(what, c.GetTypeAtLocation(n), tr.Arena().GetRegularTypeOfLiteralType(gotType))
						continue
					}
					if oracleProp == nil {
						cc.fail(what, "arena resolved property %q, oracle resolved none", ps.NameOf(got))
						continue
					}
					propsCompared++
					if ps.NameOf(got) != oracleProp.Name {
						cc.fail(what, "prop name %q, want %q", ps.NameOf(got), oracleProp.Name)
					}
					wantFlags := oracleProp.Flags &^ ast.SymbolFlagsTransient
					if ps.FlagsOf(got)&^ast.SymbolFlagsTransient != wantFlags {
						cc.fail(what, "prop flags %v, want %v", ps.FlagsOf(got), wantFlags)
					}
					if oracleProp.CheckFlags&ast.CheckFlagsInstantiated == 0 {
						var wantDecls []NodeRef
						ok := true
						for _, d := range oracleProp.Declarations {
							nr, mapped := mapOracleDecl(p, idxMaps, d)
							if !mapped {
								ok = false
								break
							}
							wantDecls = append(wantDecls, nr)
						}
						if !ok || !slices.Equal(ps.DeclsOf(got), wantDecls) {
							cc.fail(what, "prop declarations %v, want %v", ps.DeclsOf(got), wantDecls)
						}
					}
					cc.compare(what, c.GetTypeOfSymbol(oracleProp), gotType)
				}
			}
			if cc.mismatches > 20 {
				t.Errorf("... and %d more mismatches", cc.mismatches-20)
			}
			t.Logf("%s: %d property symbols, %d index/any accesses, %d type comparisons, skips: %v",
				pc.name, propsCompared, indexCompared, cc.compared, cc.skips)
		})
	}
}

// scannerText renders a short label for a node (best-effort).
func scannerText(n *ast.Node) string {
	if n.Kind == ast.KindPropertyAccessExpression {
		return n.AsPropertyAccessExpression().Name().Text()
	}
	return n.Kind.String()
}

// TestNarrowingImpactMeasure sizes the flow-narrowing slice on real compiler
// sources: for every identifier in expression position, how often does the
// oracle's GetTypeAtLocation differ from the resolved symbol's declared
// type? Measurement only (no lockstep assertion) — imports resolve to
// aliases and are excluded, since alias resolution is unported.
func TestNarrowingImpactMeasure(t *testing.T) {
	if testing.Short() {
		t.Skip("short mode")
	}
	for _, file := range []string{"scanner.ts", "binder.ts"} {
		t.Run(file, func(t *testing.T) {
			text, err := os.ReadFile(filepath.Join("..", "..", "_submodules", "TypeScript", "src", "compiler", file))
			if err != nil {
				t.Skipf("submodule source unavailable: %v", err)
			}
			pc := programCase{
				name:   file,
				config: `"noLib": true, "target": "es2020"`,
				files:  map[string]string{file: string(text)},
			}
			p, c, done := buildOracle(t, pc)
			defer done()

			sites, aliases, unresolved, narrowedPtr, narrowedDesc := 0, 0, 0, 0, 0
			for _, f := range p.GetSourceFiles() {
				var walk func(n *ast.Node) bool
				walk = func(n *ast.Node) bool {
					if n.Kind == ast.KindIdentifier && ast.IsExpressionNode(n) {
						sym := c.ResolveName(n.Text(), n, ast.SymbolFlagsValue|ast.SymbolFlagsExportValue, false)
						switch {
						case sym == nil:
							unresolved++
						case sym.Flags&ast.SymbolFlagsAlias != 0:
							aliases++
						default:
							if sym.Flags&ast.SymbolFlagsExportValue != 0 && sym.ExportSymbol != nil {
								sym = sym.ExportSymbol
							}
							sites++
							declared := c.GetTypeOfSymbol(sym)
							atLoc := c.GetTypeAtLocation(n)
							if atLoc != declared {
								narrowedPtr++
							}
							if stripFresh(descOracleType(atLoc)) != stripFresh(descOracleType(declared)) {
								narrowedDesc++
							}
						}
					}
					n.ForEachChild(walk)
					return false
				}
				f.AsNode().ForEachChild(walk)
			}
			t.Logf("%s: %d value-identifier sites (+%d alias, %d unresolved); narrowed: ptr %d (%.1f%%), structural %d (%.1f%%)",
				file, sites, aliases, unresolved,
				narrowedPtr, 100*float64(narrowedPtr)/float64(max(sites, 1)),
				narrowedDesc, 100*float64(narrowedDesc)/float64(max(sites, 1)))
		})
	}
}

// TestExprCheckerTypeofType pins the typeof result union against the oracle
// (string literal union in typeofNEFacts key order).
func TestExprCheckerTypeofType(t *testing.T) {
	pc := programCase{
		name:   "typeof-type",
		config: `"noLib": true, "target": "es2020"`,
		files:  map[string]string{"t.ts": "const q = typeof (1 as any);\n"},
	}
	p, c, done := buildOracle(t, pc)
	defer done()
	ps, idxMaps := buildArenaProgram(t, p)
	tr := NewTypeResolver(ps, p.Options())
	ec := NewExprChecker(tr)

	cc := &cmpCtx{t: t, c: c, tr: tr, memo: map[cmpKey]bool{}, skips: map[string]int{}}
	found := false
	for fi, f := range p.GetSourceFiles() {
		aid := ArenaId(fi + 1)
		for n, i := range idxMaps[aid] {
			if n.Kind != ast.KindTypeOfExpression {
				continue
			}
			found = true
			cc.compare(f.FileName()+": typeof", c.GetTypeAtLocation(n), ec.CheckExpression(NodeRef{Arena: aid, Node: i}))
		}
	}
	if !found {
		t.Fatal("no typeof expression found")
	}
	if cc.compared == 0 {
		t.Fatalf("typeof comparison skipped: %v", cc.skips)
	}
	_ = checker.TypeFactsNone // keep the checker import for facts-based tests below
}
