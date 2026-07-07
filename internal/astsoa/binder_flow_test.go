package astsoa

import (
	"fmt"
	"testing"

	"github.com/microsoft/typescript-go/internal/ast"
	"github.com/microsoft/typescript-go/internal/binder"
	"github.com/microsoft/typescript-go/internal/core"
)

// flowCases exercises the control-flow constructs: loops with labeled
// break/continue, switch fallthrough, try/catch/finally with return, logical
// and optional chains, assertions-shaped calls, destructuring, and IIFEs.
const flowCases = `
declare function assert(x: unknown): asserts x;
declare const obj: { a?: { b?: { c(): number } }; push(n: number): void; unshift(n: number): void };
declare let cond: boolean, n: number, s: string | number | undefined;

function loops(items: string[]) {
	while (cond) { if (n > 1) break; n++; }
	do { n--; } while (n > 0);
	outer: for (let i = 0; i < items.length; i++) {
		inner: for (const x of items) {
			if (x) continue outer;
			if (n) break inner;
		}
	}
	for (const k in obj) { if (k === "a") continue; }
	unused: { n = 2; }
}

function switches(v: unknown) {
	switch (typeof v) {
	case "string":
	case "number":
		n++;
		// fallthrough
	case "boolean":
		n--;
		break;
	default:
		n = 0;
	}
	switch (n) { case 1: return 1; }
	return 0;
}

function tries(): number {
	try {
		if (cond) throw new Error("x");
		return 1;
	} catch (e) {
		if (e instanceof Error) return 2;
	} finally {
		n = 0;
	}
	try { n = 1; } finally { return 3; }
}

function logic(a?: { b: string }) {
	const x = a && a.b || "d";
	const y = a?.b ?? "e";
	a?.b?.length;
	obj.a?.b?.c();
	cond &&= !!a;
	cond ||= !a;
	s ??= "f";
	const z = cond ? a!.b : y;
	if (!(a && cond)) { n = 1; }
	assert(a);
	obj.push(1), obj.unshift(2);
	delete (obj as any).a;
	return x + y + z;
}

function destructure(arr: number[]) {
	let a = 0, b = 0;
	[a, b] = [b, a];
	({ x: a = 1 } = { x: b });
	const [c = 5, ...rest] = arr;
	const { length: l = 0 } = rest;
	n = a + b + c + l;
	arr[0] = n;
	arr[n]++;
}

const iife = (function named() { return 1; })();
const arrowIife = (() => { if (cond) return 2; return 3; })();
class WithCtor {
	private p = n > 0 ? 1 : 2;
	static { n = 9; }
	constructor(readonly q: number) { if (q) return; n = q; }
	get acc(): number { return n; }
	set acc(v: number) { n = v; }
}
const objLit = {
	m() { return n; },
	get g() { return 1; },
	set g(v: number) { n = v; },
};
async function au() { for await (const x of [] as any) { n++; } }
function* gen2() { yield n; }
`

// collectAoSFlowRoots gathers every flow attachment in the bound AoS tree.
type flowRoots struct {
	flowOf      map[*ast.Node]*ast.FlowNode
	endFlow     map[*ast.Node]*ast.FlowNode
	returnFlow  map[*ast.Node]*ast.FlowNode
	fallThrough map[*ast.Node]*ast.FlowNode
}

func collectAoSFlowRoots(f *ast.SourceFile) flowRoots {
	r := flowRoots{
		flowOf:      map[*ast.Node]*ast.FlowNode{},
		endFlow:     map[*ast.Node]*ast.FlowNode{},
		returnFlow:  map[*ast.Node]*ast.FlowNode{},
		fallThrough: map[*ast.Node]*ast.FlowNode{},
	}
	var walk func(n *ast.Node) bool
	walk = func(n *ast.Node) bool {
		if d := n.FlowNodeData(); d != nil && d.FlowNode != nil {
			r.flowOf[n] = d.FlowNode
		}
		if d := n.BodyData(); d != nil && d.EndFlowNode != nil {
			r.endFlow[n] = d.EndFlowNode
		}
		switch n.Kind {
		case ast.KindConstructor:
			if fn := n.AsConstructorDeclaration().ReturnFlowNode; fn != nil {
				r.returnFlow[n] = fn
			}
		case ast.KindFunctionDeclaration:
			if fn := n.AsFunctionDeclaration().ReturnFlowNode; fn != nil {
				r.returnFlow[n] = fn
			}
		case ast.KindFunctionExpression:
			if fn := n.AsFunctionExpression().ReturnFlowNode; fn != nil {
				r.returnFlow[n] = fn
			}
		case ast.KindClassStaticBlockDeclaration:
			if fn := n.AsClassStaticBlockDeclaration().ReturnFlowNode; fn != nil {
				r.returnFlow[n] = fn
			}
		case ast.KindCaseClause, ast.KindDefaultClause:
			if fn := n.AsCaseOrDefaultClause().FallthroughFlowNode; fn != nil {
				r.fallThrough[n] = fn
			}
		}
		n.ForEachChild(walk)
		return false
	}
	walk(f.AsNode())
	if f.EndFlowNode != nil {
		r.endFlow[f.AsNode()] = f.EndFlowNode
	}
	return r
}

// flowIsomorphism checks that the arena flow graph reachable from a root is
// isomorphic to the AoS one, sharing included (memoized pairing registered
// before recursion to handle loop-label cycles).
type flowChecker struct {
	a      *Arena
	fa     *FlowArena
	idx    map[*ast.Node]NodeIndex
	memo   map[*ast.FlowNode]FlowIndex
	report func(string)
}

func (c *flowChecker) check(want *ast.FlowNode, got FlowIndex, path string) {
	if want == nil || got == 0 {
		if (want == nil) != (got == 0) {
			c.report(fmt.Sprintf("%s: nil-ness mismatch (want %v, got %d)", path, want != nil, got))
		}
		return
	}
	if prev, ok := c.memo[want]; ok {
		if prev != got {
			c.report(fmt.Sprintf("%s: sharing mismatch (want flow already paired with %d, got %d)", path, prev, got))
		}
		return
	}
	c.memo[want] = got
	g := c.fa.Flows[got]
	if want.Flags != g.Flags {
		c.report(fmt.Sprintf("%s: flags %v, want %v", path, g.Flags, want.Flags))
		return
	}
	// Node association
	switch {
	case want.Flags&ast.FlowFlagsSwitchClause != 0:
		wd := want.Node.AsFlowSwitchClauseData()
		gd := c.fa.Switches[g.Aux]
		if c.idx[wd.SwitchStatement] != gd.SwitchStatement || wd.ClauseStart != gd.ClauseStart || wd.ClauseEnd != gd.ClauseEnd {
			c.report(fmt.Sprintf("%s: switch clause data mismatch", path))
		}
	case want.Flags&ast.FlowFlagsReduceLabel != 0:
		wd := want.Node.AsFlowReduceLabelData()
		gd := c.fa.Reduces[g.Aux]
		c.check(wd.Target, gd.Target, path+".target")
		c.checkList(wd.Antecedents, gd.Antecedents, path+".reduceAntecedents")
	default:
		var wantNode NodeIndex
		if want.Node != nil {
			wantNode = c.idx[want.Node]
			if wantNode == 0 {
				c.report(fmt.Sprintf("%s: AoS flow node not in index map (kind %v)", path, want.Node.Kind))
			}
		}
		if wantNode != g.Node {
			c.report(fmt.Sprintf("%s: node %d, want %d", path, g.Node, wantNode))
		}
	}
	c.check(want.Antecedent, g.Antecedent, path+".antecedent")
	c.checkList(want.Antecedents, g.Antecedents, path+".antecedents")
}

func (c *flowChecker) checkList(want *ast.FlowList, got FlowListIndex, path string) {
	i := 0
	for want != nil && got != 0 {
		c.check(want.Flow, c.fa.Lists[got].Flow, fmt.Sprintf("%s[%d]", path, i))
		want = want.Next
		got = c.fa.Lists[got].Next
		i++
	}
	if want != nil || got != 0 {
		c.report(fmt.Sprintf("%s: length mismatch at %d (want more: %v, got more: %v)", path, i, want != nil, got != 0))
	}
}

// TestBinderFlowLockstep binds each corpus file with both binders and
// requires the flow graphs to be isomorphic from every attachment point.
func TestBinderFlowLockstep(t *testing.T) {
	cases := corpus(t)
	cases = append(cases,
		struct {
			name string
			text string
			kind core.ScriptKind
		}{"/flow.ts", flowCases, core.ScriptKindTS},
		struct {
			name string
			text string
			kind core.ScriptKind
		}{"/modules-flow.ts", moduleCases, core.ScriptKindTS},
	)

	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			f := parseSource(t, c.name, c.text, c.kind)
			a := FromSourceFile(f) // convert before AoS bind: pristine parse-time flags
			idx := buildIndexMap(a, f.AsNode())
			binder.BindSourceFile(f)
			sa := BindArena(a, BindOptions{
				FileName:          f.FileName(),
				IsExternalModule:  ast.IsExternalModule(f),
				IsCommonJSModule:  f.CommonJSModuleIndicator != nil,
				IsDeclarationFile: f.IsDeclarationFile,
			})
			fa := sa.Flow
			roots := collectAoSFlowRoots(f)

			mismatches := 0
			report := func(msg string) {
				mismatches++
				if mismatches <= 20 {
					t.Error(msg)
				}
			}
			checker := &flowChecker{a: a, fa: fa, idx: idx, memo: map[*ast.FlowNode]FlowIndex{}, report: report}

			// Every node's FlowNode attachment, both directions, in
			// deterministic (index) order so failures are stable.
			rev := make([]*ast.Node, len(a.Headers))
			for n, i := range idx {
				rev[i] = n
			}
			flowNodes := 0
			for i := NodeIndex(1); int(i) < len(rev); i++ {
				n := rev[i]
				if n == nil {
					continue
				}
				want := roots.flowOf[n]
				got := fa.FlowOf[i]
				if want == nil && got == 0 {
					continue
				}
				flowNodes++
				checker.check(want, got, fmt.Sprintf("flowOf(%v@%d)", n.Kind, n.Pos()))
			}
			for n, want := range roots.endFlow {
				checker.check(want, fa.EndFlow[idx[n]], fmt.Sprintf("endFlow(%v@%d)", n.Kind, n.Pos()))
			}
			for i := range fa.EndFlow {
				if n := rev[i]; n == nil || roots.endFlow[n] == nil {
					report(fmt.Sprintf("endFlow: arena-only entry at node %d (kind %v, pos %d)", i, a.Kind(i), a.Loc(i).Pos()))
				}
			}
			for n, want := range roots.returnFlow {
				checker.check(want, fa.ReturnFlow[idx[n]], fmt.Sprintf("returnFlow(%v@%d)", n.Kind, n.Pos()))
			}
			for n, want := range roots.fallThrough {
				checker.check(want, fa.FallthroughFlow[idx[n]], fmt.Sprintf("fallthrough(%v@%d)", n.Kind, n.Pos()))
			}
			if len(fa.EndFlow) != len(roots.endFlow) {
				report(fmt.Sprintf("endFlow count: arena %d, AoS %d", len(fa.EndFlow), len(roots.endFlow)))
			}
			if len(fa.ReturnFlow) != len(roots.returnFlow) {
				report(fmt.Sprintf("returnFlow count: arena %d, AoS %d", len(fa.ReturnFlow), len(roots.returnFlow)))
			}
			if len(fa.FallthroughFlow) != len(roots.fallThrough) {
				report(fmt.Sprintf("fallthrough count: arena %d, AoS %d", len(fa.FallthroughFlow), len(roots.fallThrough)))
			}
			if mismatches > 20 {
				t.Errorf("... and %d more mismatches", mismatches-20)
			}
			t.Logf("%s: %d flow attachments, %d paired flow nodes, %d arena flows",
				c.name, flowNodes, len(checker.memo), len(fa.Flows)-1)
		})
	}
}

// revIdx is a slow reverse lookup used only for error reporting.
func revIdx(idx map[*ast.Node]NodeIndex, i NodeIndex) *ast.Node {
	for n, v := range idx {
		if v == i {
			return n
		}
	}
	return nil
}
