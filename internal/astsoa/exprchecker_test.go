package astsoa

import (
	"fmt"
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
		ast.KindOmittedExpression:
		return true
	}
	return false
}

// TestExprCheckerLockstep compares the arena expression checker against the
// real checker for every expression node of a ported kind. The oracle value
// is GetTypeAtLocation, which regularizes the top-level literal type, so the
// arena side regularizes symmetrically.
func TestExprCheckerLockstep(t *testing.T) {
	for _, pc := range exprCases {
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
