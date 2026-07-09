package astsoa

// exprflow.go ports checker/flow.go's control-flow type analysis
// (getFlowTypeOfReference and the getTypeAtFlow* walk) over the FlowArena.
// The narrowType family lives in exprnarrow.go. Constructs outside the
// ported slices resolve to Unsupported markers, which propagate out of the
// walk and are counted as declared skips by the lockstep tests.

import (
	"fmt"
	"math"
	"strings"

	"github.com/microsoft/typescript-go/internal/ast"
	"github.com/microsoft/typescript-go/internal/checker"
)

// flowRef names a flow node across arenas (flow graphs are per-file, but
// caches on ExprChecker span the program).
type flowRef struct {
	Arena ArenaId
	Flow  FlowIndex
}

// flowType mirrors checker.FlowType. t==0 plays the role of the nil type
// ("this node does not affect the reference").
type flowType struct {
	t          TypeIndex
	incomplete bool
}

func (ft flowType) isNil() bool { return ft.t == 0 }

type sharedFlowEntry struct {
	flow flowRef
	ft   flowType
}

type flowLoopKey struct {
	flow   flowRef
	refKey string
}

type flowLoopInfo struct {
	key   flowLoopKey
	types []TypeIndex
}

// flowState mirrors checker.FlowState. reference/flowContainer live in aid's
// arena; declaration containers of outer-file symbols never compare equal to
// in-arena containers, matching the oracle's pointer inequality.
type flowState struct {
	aid             ArenaId
	reference       NodeIndex
	declaredType    TypeIndex
	initialType     TypeIndex
	flowContainer   NodeIndex
	refKey          string
	refKeyComputed  bool
	depth           int
	sharedFlowStart int
	reduceLabels    []uint32 // Aux indices into the arena's Reduces slab
}

func (ec *ExprChecker) getFlowState() *flowState {
	if n := len(ec.freeFlowStates); n > 0 {
		f := ec.freeFlowStates[n-1]
		ec.freeFlowStates = ec.freeFlowStates[:n-1]
		return f
	}
	return &flowState{}
}

func (ec *ExprChecker) putFlowState(f *flowState) {
	*f = flowState{reduceLabels: f.reduceLabels[:0]}
	ec.freeFlowStates = append(ec.freeFlowStates, f)
}

func (ec *ExprChecker) flowArena(aid ArenaId) *FlowArena { return ec.ps.Files[aid].Syms.Flow }

func (ec *ExprChecker) newFlowTypeEx(t TypeIndex, incomplete bool) flowType {
	ta := ec.arena()
	if _, bad := ta.IsUnsupported(t); !bad && incomplete && ta.Flags(t)&checker.TypeFlagsNever != 0 {
		t = ec.silentNeverType
	}
	return flowType{t: t, incomplete: incomplete}
}

// resolvedRef memoizes name resolution per identifier node (the oracle's
// getResolvedSymbol cache); flow matching relies on this identity.
func (ec *ExprChecker) resolvedRef(aid ArenaId, node NodeIndex) SymbolRef {
	nr := NodeRef{Arena: aid, Node: node}
	if s, ok := ec.resolvedRefs[nr]; ok {
		return s
	}
	a := ec.tr.fileArena(aid)
	s := ec.tr.resolver(aid).ResolveRef(node, a.AsIdentifier(node).Text, ast.SymbolFlagsValue|ast.SymbolFlagsExportValue)
	ec.resolvedRefs[nr] = s
	return s
}

// valueDeclOf returns a symbol's value declaration as a NodeRef (zero Node
// when absent).
func (ec *ExprChecker) valueDeclOf(sym SymbolRef) NodeRef {
	if sym.Sym == 0 || sym.Arena == 0 {
		return NodeRef{}
	}
	return NodeRef{Arena: sym.Arena, Node: ec.ps.Files[sym.Arena].Syms.Symbols[sym.Sym].ValueDeclaration}
}

// ── checkIdentifier's flow connection (checker.checkIdentifier tail) ───────

// narrowTypeOfIdentifier ports checker.checkIdentifier from the
// getNarrowedTypeOfSymbol call onward. sym is the raw resolution, twin its
// unmerged export twin (the oracle's localOrExportSymbol), t the declared
// type of the merged symbol.
func (ec *ExprChecker) narrowTypeOfIdentifier(nr NodeRef, sym SymbolRef, twin SymbolRef, t TypeIndex) TypeIndex {
	a := ec.tr.fileArena(nr.Arena)
	ta := ec.arena()
	flags := ec.ps.FlagsOf(twin)
	decl := ec.valueDeclOf(twin)
	immediateDeclaration := decl

	// getNarrowedTypeOfSymbol's binding-element and function-expression
	// pseudo-reference narrowing is unported, as is contextual typing of
	// unannotated parameters of function expressions and object methods.
	if decl.Node != 0 {
		da := ec.tr.fileArena(decl.Arena)
		if da.Kind(decl.Node) == ast.KindBindingElement {
			return ta.Unsupported("flow:binding-element")
		}
		if da.Kind(decl.Node) == ast.KindParameter && da.AsParameterDeclaration(decl.Node).Type == 0 {
			fn := ec.functionOrSourceFileAncestor(decl.Arena, da.Parent(decl.Node))
			if fn != 0 {
				switch da.Kind(fn) {
				case ast.KindFunctionExpression, ast.KindArrowFunction, ast.KindMethodDeclaration:
					return ta.Unsupported("flow:contextual-param")
				}
			}
		}
	}

	assignmentKind := ec.getAssignmentTargetKind(nr.Arena, nr.Node)
	if assignmentKind != assignmentKindNone {
		if flags&ast.SymbolFlagsVariable == 0 {
			// checker: assignment to non-variable is an error → errorType.
			return ta.Unsupported("flow:assign-nonvariable")
		}
		if ec.isReadonlySymbolApprox(twin) {
			return ta.Unsupported("flow:assign-readonly")
		}
	}

	// We only narrow variables and parameters in non-assignment positions.
	if flags&ast.SymbolFlagsVariable != 0 {
		if assignmentKind == assignmentKindDefinite {
			if ec.isInCompoundLikeAssignment(nr.Arena, nr.Node) {
				return ec.getBaseTypeOfLiteralType(t)
			}
			return t
		}
	} else {
		// Aliases were already Unsupported upstream; everything else keeps
		// the declared type.
		return t
	}
	if decl.Node == 0 {
		return t
	}

	nt, ok := ec.getNarrowableTypeForReference(t)
	if !ok {
		return ta.Unsupported("flow:narrowable-generic")
	}
	t = nt

	isParameter := false
	{
		da := ec.tr.fileArena(decl.Arena)
		if root := ec.rootDeclaration(decl.Arena, decl.Node); da.Kind(root) == ast.KindParameter {
			isParameter = true
		}
	}
	declarationContainer := ec.controlFlowContainer(decl.Arena, decl.Node)
	flowContainer := ec.controlFlowContainer(nr.Arena, nr.Node)
	isOuterVariable := flowContainer != declarationContainer
	isModuleExports := ec.ps.FlagsOf(sym)&ast.SymbolFlagsModuleExports != 0

	// Extend the flow origin past function-expression containers for
	// captured constants and past-last-assignment locals.
	for flowContainer != declarationContainer && flowContainer.Arena == nr.Arena &&
		(ec.isFunctionExpressionOrArrowFunction(nr.Arena, flowContainer.Node) || ec.isObjectLiteralOrClassExpressionMethodOrAccessor(nr.Arena, flowContainer.Node)) {
		extend := ec.isConstantVariableRef(twin)
		if !extend {
			pastLast, ok := ec.isPastLastAssignment(twin, nr)
			if !ok {
				return ta.Unsupported("flow:assignment-marking")
			}
			extend = ec.isParameterOrMutableLocalVariable(twin) && pastLast
		}
		if !extend {
			break
		}
		flowContainer = ec.controlFlowContainer(nr.Arena, flowContainer.Node)
	}

	isNeverInitialized := false
	if immediateDeclaration.Node != 0 && immediateDeclaration.Arena == decl.Arena {
		da := ec.tr.fileArena(decl.Arena)
		d := immediateDeclaration.Node
		if da.Kind(d) == ast.KindVariableDeclaration {
			vd := da.AsVariableDeclaration(d)
			grand := da.Parent(da.Parent(d))
			if !(da.Kind(grand) == ast.KindForInStatement || da.Kind(grand) == ast.KindForOfStatement) &&
				vd.Initializer == 0 && vd.ExclamationToken == 0 &&
				ec.isMutableLocalVariableDeclaration(decl.Arena, d) {
				definitely, ok := ec.isSymbolAssignedDefinitely(sym)
				if !ok {
					return ta.Unsupported("flow:assignment-marking")
				}
				isNeverInitialized = !definitely
			}
		}
	}
	declFlags := ec.tr.fileArena(decl.Arena).Flags(decl.Node)
	declExclamation := false
	{
		da := ec.tr.fileArena(decl.Arena)
		if da.Kind(decl.Node) == ast.KindVariableDeclaration && da.AsVariableDeclaration(decl.Node).ExclamationToken != 0 {
			declExclamation = true
		}
	}
	parentIsNonNull := a.Kind(a.Parent(nr.Node)) == ast.KindNonNullExpression
	assumeInitialized := isParameter ||
		(isOuterVariable && !isNeverInitialized) ||
		isModuleExports ||
		(!ec.tr.strictNullChecks || ta.Flags(t)&(checker.TypeFlagsAnyOrUnknown|checker.TypeFlagsVoid) != 0 ||
			ec.isInTypeQuery(nr.Arena, nr.Node) || ec.isInAmbientOrTypeNode(nr.Arena, nr.Node) ||
			a.Kind(a.Parent(nr.Node)) == ast.KindExportSpecifier) ||
		parentIsNonNull ||
		declExclamation ||
		declFlags&ast.NodeFlagsAmbient != 0

	var initialType TypeIndex
	switch {
	case assumeInitialized && isParameter:
		it, ok := ec.removeOptionalityFromDeclaredType(t, decl)
		if !ok {
			return ta.Unsupported("flow:param-optionality")
		}
		initialType = it
	case assumeInitialized:
		initialType = t
	default:
		initialType = ta.GetUnionType([]TypeIndex{t, ta.UndefinedType})
	}
	flowTypeIdx := ec.getFlowTypeOfReferenceEx(nr.Arena, nr.Node, t, initialType, flowContainerIn(nr.Arena, flowContainer), 0)
	if _, bad := ta.IsUnsupported(flowTypeIdx); bad {
		return flowTypeIdx
	}
	if !assumeInitialized && !ec.containsUndefinedType(t) && ec.containsUndefinedType(flowTypeIdx) {
		// checker reports used-before-assigned and returns the declared type.
		return t
	}
	if assignmentKind != assignmentKindNone {
		return ec.getBaseTypeOfLiteralType(flowTypeIdx)
	}
	return flowTypeIdx
}

// flowContainerIn keeps only same-arena containers (a cross-arena
// declaration container can never match a Start node's in-arena container,
// mirroring the oracle's pointer inequality).
func flowContainerIn(aid ArenaId, container NodeRef) NodeIndex {
	if container.Arena == aid {
		return container.Node
	}
	return 0
}

// ── getFlowTypeOfReference ──────────────────────────────────────────────────

func (ec *ExprChecker) getFlowTypeOfReferenceEx(aid ArenaId, reference NodeIndex, declaredType, initialType TypeIndex, flowContainer NodeIndex, flowNode FlowIndex) TypeIndex {
	ta := ec.arena()
	fa := ec.flowArena(aid)
	if flowNode == 0 {
		flowNode = fa.FlowOf[reference]
		if flowNode == 0 {
			return declaredType
		}
	}
	f := ec.getFlowState()
	f.aid = aid
	f.reference = reference
	f.declaredType = declaredType
	f.initialType = initialType
	if initialType == 0 {
		f.initialType = declaredType
	}
	f.flowContainer = flowContainer
	f.sharedFlowStart = len(ec.sharedFlows)
	evolvedType := ec.getTypeAtFlowNode(f, flowNode).t
	ec.sharedFlows = ec.sharedFlows[:f.sharedFlowStart]
	ec.putFlowState(f)
	if _, bad := ta.IsUnsupported(evolvedType); bad {
		return evolvedType
	}
	resultType := evolvedType // no evolving array types in the ported slice
	a := ec.tr.fileArena(aid)
	if resultType == ec.unreachableNeverType {
		return declaredType
	}
	if parent := a.Parent(reference); parent != 0 && a.Kind(parent) == ast.KindNonNullExpression && ta.Flags(resultType)&checker.TypeFlagsNever == 0 {
		nn, ok := ec.getTypeWithFacts(resultType, checker.TypeFactsNEUndefinedOrNull)
		if !ok {
			return ta.Unsupported("facts:filter")
		}
		if ta.Flags(nn)&checker.TypeFlagsNever != 0 {
			return declaredType
		}
	}
	return resultType
}

func (ec *ExprChecker) getTypeAtFlowNode(f *flowState, flow FlowIndex) flowType {
	ta := ec.arena()
	fa := ec.flowArena(f.aid)
	if f.depth == 2000 {
		// The oracle disables flow analysis and reports an error here; the
		// port surfaces the site as a skip.
		return flowType{t: ta.Unsupported("flow:depth-limit")}
	}
	f.depth++
	var sharedFlow FlowIndex
	for {
		flags := fa.Flows[flow].Flags
		if flags&ast.FlowFlagsShared != 0 {
			for i := f.sharedFlowStart; i < len(ec.sharedFlows); i++ {
				if ec.sharedFlows[i].flow == (flowRef{Arena: f.aid, Flow: flow}) {
					f.depth--
					return ec.sharedFlows[i].ft
				}
			}
			sharedFlow = flow
		}
		var t flowType
		switch {
		case flags&ast.FlowFlagsAssignment != 0:
			t = ec.getTypeAtFlowAssignment(f, flow)
			if t.isNil() {
				flow = fa.Flows[flow].Antecedent
				continue
			}
		case flags&ast.FlowFlagsCall != 0:
			t = ec.getTypeAtFlowCall(f, flow)
			if t.isNil() {
				flow = fa.Flows[flow].Antecedent
				continue
			}
		case flags&ast.FlowFlagsCondition != 0:
			t = ec.getTypeAtFlowCondition(f, flow)
		case flags&ast.FlowFlagsSwitchClause != 0:
			t = ec.getTypeAtSwitchClause(f, flow)
		case flags&ast.FlowFlagsBranchLabel != 0:
			antecedents := ec.branchLabelAntecedents(f, flow)
			if antecedents != 0 && fa.Lists[antecedents].Next == 0 {
				flow = fa.Lists[antecedents].Flow
				continue
			}
			t = ec.getTypeAtFlowBranchLabel(f, flow, antecedents)
		case flags&ast.FlowFlagsLoopLabel != 0:
			ants := fa.Flows[flow].Antecedents
			if ants != 0 && fa.Lists[ants].Next == 0 {
				flow = fa.Lists[ants].Flow
				continue
			}
			t = ec.getTypeAtFlowLoopLabel(f, flow)
		case flags&ast.FlowFlagsArrayMutation != 0:
			// Only affects auto/evolving-array references, which the port
			// never produces.
			flow = fa.Flows[flow].Antecedent
			continue
		case flags&ast.FlowFlagsReduceLabel != 0:
			f.reduceLabels = append(f.reduceLabels, fa.Flows[flow].Aux)
			t = ec.getTypeAtFlowNode(f, fa.Flows[flow].Antecedent)
			f.reduceLabels = f.reduceLabels[:len(f.reduceLabels)-1]
		case flags&ast.FlowFlagsStart != 0:
			container := fa.Flows[flow].Node
			if container != 0 && container != f.flowContainer &&
				ec.tr.fileArena(f.aid).Kind(f.reference) != ast.KindPropertyAccessExpression &&
				ec.tr.fileArena(f.aid).Kind(f.reference) != ast.KindElementAccessExpression &&
				ec.tr.fileArena(f.aid).Kind(f.reference) != ast.KindThisKeyword {
				flow = fa.FlowOf[container]
				continue
			}
			t = flowType{t: f.initialType}
		default:
			// Unreachable code: the non-auto declared type.
			t = flowType{t: f.declaredType}
		}
		if sharedFlow != 0 {
			ec.sharedFlows = append(ec.sharedFlows, sharedFlowEntry{flow: flowRef{Arena: f.aid, Flow: sharedFlow}, ft: t})
		}
		f.depth--
		return t
	}
}

// branchLabelAntecedents mirrors getBranchLabelAntecedents: reduce labels in
// scope override a target label's antecedent list.
func (ec *ExprChecker) branchLabelAntecedents(f *flowState, flow FlowIndex) FlowListIndex {
	fa := ec.flowArena(f.aid)
	for i := len(f.reduceLabels); i != 0; {
		i--
		data := fa.Reduces[f.reduceLabels[i]]
		if data.Target == flow {
			return data.Antecedents
		}
	}
	return fa.Flows[flow].Antecedents
}

func (ec *ExprChecker) getTypeAtFlowAssignment(f *flowState, flow FlowIndex) flowType {
	ta := ec.arena()
	fa := ec.flowArena(f.aid)
	a := ec.tr.fileArena(f.aid)
	node := fa.Flows[flow].Node
	match, ok := ec.isMatchingReference(f.aid, f.reference, node)
	if !ok {
		return flowType{t: ta.Unsupported("flow:matching-reference")}
	}
	if match {
		reachable, ok := ec.isReachableFlowNode(f, flow)
		if !ok {
			return flowType{t: ta.Unsupported("flow:reachability")}
		}
		if !reachable {
			return flowType{t: ec.unreachableNeverType}
		}
		if ec.getAssignmentTargetKind(f.aid, node) == assignmentKindCompound {
			ft := ec.getTypeAtFlowNode(f, fa.Flows[flow].Antecedent)
			if _, bad := ta.IsUnsupported(ft.t); bad {
				return ft
			}
			return ec.newFlowTypeEx(ec.getBaseTypeOfLiteralType(ft.t), ft.incomplete)
		}
		// declaredType is never auto in the ported slice.
		t := f.declaredType
		if ec.isInCompoundLikeAssignment(f.aid, node) {
			t = ec.getBaseTypeOfLiteralType(t)
		}
		if ta.Flags(t)&checker.TypeFlagsUnion != 0 {
			assigned := ec.getInitialOrAssignedType(f, flow)
			if _, bad := ta.IsUnsupported(assigned); bad {
				return flowType{t: assigned}
			}
			reduced, ok := ec.getAssignmentReducedType(t, assigned)
			if !ok {
				return flowType{t: ta.Unsupported("flow:assignment-reduce")}
			}
			return flowType{t: reduced}
		}
		return flowType{t: t}
	}
	contains, ok := ec.containsMatchingReference(f.aid, f.reference, node)
	if !ok {
		return flowType{t: ta.Unsupported("flow:matching-reference")}
	}
	if contains {
		reachable, ok := ec.isReachableFlowNode(f, flow)
		if !ok {
			return flowType{t: ta.Unsupported("flow:reachability")}
		}
		if !reachable {
			return flowType{t: ec.unreachableNeverType}
		}
		if a.Kind(node) == ast.KindVariableDeclaration && ec.isVarConstLike(f.aid, node) {
			if init := a.AsVariableDeclaration(node).Initializer; init != 0 {
				if k := a.Kind(init); k == ast.KindFunctionExpression || k == ast.KindArrowFunction {
					return ec.getTypeAtFlowNode(f, fa.Flows[flow].Antecedent)
				}
			}
		}
		return flowType{t: f.declaredType}
	}
	// for (const _ in ref) acts as a nonnull on ref.
	if a.Kind(node) == ast.KindVariableDeclaration {
		grand := a.Parent(a.Parent(node))
		if a.Kind(grand) == ast.KindForInStatement {
			expr := a.AsForInOrOfStatement(grand).Expression
			match, ok := ec.isMatchingReference(f.aid, f.reference, expr)
			if !ok {
				return flowType{t: ta.Unsupported("flow:matching-reference")}
			}
			if match {
				ft := ec.getTypeAtFlowNode(f, fa.Flows[flow].Antecedent)
				if _, bad := ta.IsUnsupported(ft.t); bad {
					return ft
				}
				nn, ok := ec.getNonNullableTypeIfNeeded(ft.t)
				if !ok {
					return flowType{t: ta.Unsupported("facts:filter")}
				}
				return flowType{t: nn}
			}
		}
	}
	return flowType{}
}

func (ec *ExprChecker) getInitialOrAssignedType(f *flowState, flow FlowIndex) TypeIndex {
	fa := ec.flowArena(f.aid)
	a := ec.tr.fileArena(f.aid)
	node := fa.Flows[flow].Node
	var t TypeIndex
	if k := a.Kind(node); k == ast.KindVariableDeclaration || k == ast.KindBindingElement {
		t = ec.getInitialType(f.aid, node)
	} else {
		t = ec.getAssignedType(f.aid, node)
	}
	if _, bad := ec.arena().IsUnsupported(t); bad {
		return t
	}
	nt, ok := ec.getNarrowableTypeForReference(t)
	if !ok {
		return ec.arena().Unsupported("flow:narrowable-generic")
	}
	return nt
}

// getInitialType mirrors the oracle for variable declarations; binding
// elements and for-of right-hand sides are unported.
func (ec *ExprChecker) getInitialType(aid ArenaId, node NodeIndex) TypeIndex {
	ta := ec.arena()
	a := ec.tr.fileArena(aid)
	if a.Kind(node) != ast.KindVariableDeclaration {
		return ta.Unsupported("flow:binding-element")
	}
	if init := a.AsVariableDeclaration(node).Initializer; init != 0 {
		return ec.CheckExpression(NodeRef{Arena: aid, Node: init})
	}
	grand := a.Parent(a.Parent(node))
	switch a.Kind(grand) {
	case ast.KindForInStatement:
		return ta.StringType
	case ast.KindForOfStatement:
		return ta.Unsupported("flow:for-of")
	}
	return ta.Unsupported("flow:uninitialized-decl")
}

// getAssignedType mirrors the oracle for direct binary assignments, for-in
// heads, and delete; destructuring shapes are unported.
func (ec *ExprChecker) getAssignedType(aid ArenaId, node NodeIndex) TypeIndex {
	ta := ec.arena()
	a := ec.tr.fileArena(aid)
	parent := a.Parent(node)
	switch a.Kind(parent) {
	case ast.KindForInStatement:
		return ta.StringType
	case ast.KindForOfStatement:
		return ta.Unsupported("flow:for-of")
	case ast.KindBinaryExpression:
		gp := a.Parent(parent)
		if (a.Kind(gp) == ast.KindArrayLiteralExpression) ||
			(a.Kind(gp) == ast.KindPropertyAssignment) {
			return ta.Unsupported("flow:destructuring-assign")
		}
		return ec.CheckExpression(NodeRef{Arena: aid, Node: a.AsBinaryExpression(parent).Right})
	case ast.KindDeleteExpression:
		return ta.UndefinedType
	case ast.KindArrayLiteralExpression, ast.KindSpreadElement,
		ast.KindPropertyAssignment, ast.KindShorthandPropertyAssignment:
		return ta.Unsupported("flow:destructuring-assign")
	}
	return ta.Unsupported("flow:assigned-type")
}

func (ec *ExprChecker) getTypeAtFlowCall(f *flowState, flow FlowIndex) flowType {
	ta := ec.arena()
	fa := ec.flowArena(f.aid)
	effects := ec.getEffectsKind(f.aid, fa.Flows[flow].Node)
	switch effects {
	case effectsUnsupported:
		return flowType{t: ta.Unsupported("flow:call-effects")}
	case effectsNever:
		return flowType{t: ec.unreachableNeverType}
	}
	return flowType{}
}

func (ec *ExprChecker) getTypeAtFlowCondition(f *flowState, flow FlowIndex) flowType {
	ta := ec.arena()
	fa := ec.flowArena(f.aid)
	ft := ec.getTypeAtFlowNode(f, fa.Flows[flow].Antecedent)
	if _, bad := ta.IsUnsupported(ft.t); bad {
		return ft
	}
	if ta.Flags(ft.t)&checker.TypeFlagsNever != 0 {
		return ft
	}
	assumeTrue := fa.Flows[flow].Flags&ast.FlowFlagsTrueCondition != 0
	narrowed := ec.narrowType(f, ft.t, fa.Flows[flow].Node, assumeTrue)
	if narrowed == ft.t {
		return ft
	}
	return ec.newFlowTypeEx(narrowed, ft.incomplete)
}

func (ec *ExprChecker) getTypeAtSwitchClause(f *flowState, flow FlowIndex) flowType {
	return ec.getTypeAtSwitchClauseImpl(f, flow)
}

func (ec *ExprChecker) getTypeAtFlowBranchLabel(f *flowState, flow FlowIndex, antecedents FlowListIndex) flowType {
	ta := ec.arena()
	fa := ec.flowArena(f.aid)
	var antecedentTypes []TypeIndex
	subtypeReduction := false
	seenIncomplete := false
	var bypassFlow FlowIndex
	for list := antecedents; list != 0; list = fa.Lists[list].Next {
		antecedent := fa.Lists[list].Flow
		if bypassFlow == 0 && fa.Flows[antecedent].Flags&ast.FlowFlagsSwitchClause != 0 {
			sw := fa.Switches[fa.Flows[antecedent].Aux]
			if sw.ClauseStart == sw.ClauseEnd {
				bypassFlow = antecedent
				continue
			}
		}
		ft := ec.getTypeAtFlowNode(f, antecedent)
		if _, bad := ta.IsUnsupported(ft.t); bad {
			return ft
		}
		if ft.t == f.declaredType && f.declaredType == f.initialType {
			return flowType{t: ft.t}
		}
		if !contains(antecedentTypes, ft.t) {
			antecedentTypes = append(antecedentTypes, ft.t)
		}
		if !ec.isTypeSubsetOf(ft.t, f.initialType) {
			subtypeReduction = true
		}
		if ft.incomplete {
			seenIncomplete = true
		}
	}
	if bypassFlow != 0 {
		ft := ec.getTypeAtFlowNode(f, bypassFlow)
		if _, bad := ta.IsUnsupported(ft.t); bad {
			return ft
		}
		// Only include the bypass when it contributes a new type and the
		// switch statement is not exhaustive.
		if ta.Flags(ft.t)&checker.TypeFlagsNever == 0 && !contains(antecedentTypes, ft.t) {
			sw := fa.Switches[fa.Flows[bypassFlow].Aux]
			exhaustive, ok := ec.isExhaustiveSwitchStatement(f.aid, sw.SwitchStatement)
			if !ok {
				return flowType{t: ta.Unsupported("flow:exhaustiveness")}
			}
			if !exhaustive {
				if ft.t == f.declaredType && f.declaredType == f.initialType {
					return flowType{t: ft.t}
				}
				antecedentTypes = append(antecedentTypes, ft.t)
				if !ec.isTypeSubsetOf(ft.t, f.initialType) {
					subtypeReduction = true
				}
				if ft.incomplete {
					seenIncomplete = true
				}
			}
		}
	}
	u, ok := ec.flowUnion(antecedentTypes, subtypeReduction)
	if !ok {
		return flowType{t: ta.Unsupported("flow:union")}
	}
	return ec.newFlowTypeEx(u, seenIncomplete)
}

// flowUnion mirrors getUnionOrEvolvingArrayType without evolving arrays:
// literal or subtype union reduction over the antecedent types.
func (ec *ExprChecker) flowUnion(types []TypeIndex, subtypeReduction bool) (TypeIndex, bool) {
	ta := ec.arena()
	if subtypeReduction {
		u := ec.getUnionTypeSubtype(types)
		if _, bad := ta.IsUnsupported(u); bad {
			return 0, false
		}
		return u, true
	}
	return ta.GetUnionType(types), true
}

func (ec *ExprChecker) getTypeAtFlowLoopLabel(f *flowState, flow FlowIndex) flowType {
	ta := ec.arena()
	fa := ec.flowArena(f.aid)
	if !f.refKeyComputed {
		f.refKey = ec.flowReferenceKey(f)
		f.refKeyComputed = true
	}
	if f.refKey == "?" {
		return flowType{t: f.declaredType}
	}
	key := flowLoopKey{flow: flowRef{Arena: f.aid, Flow: flow}, refKey: f.refKey}
	if cached, ok := ec.flowLoopCache[key]; ok {
		return flowType{t: cached}
	}
	for i := range ec.flowLoopStack {
		if ec.flowLoopStack[i].key == key && len(ec.flowLoopStack[i].types) != 0 {
			u, ok := ec.flowUnion(ec.flowLoopStack[i].types, false)
			if !ok {
				return flowType{t: ta.Unsupported("flow:union")}
			}
			return ec.newFlowTypeEx(u, true)
		}
	}
	antecedentTypes := make([]TypeIndex, 0, 4)
	subtypeReduction := false
	var firstAntecedentType flowType
	for list := fa.Flows[flow].Antecedents; list != 0; list = fa.Lists[list].Next {
		var ft flowType
		if firstAntecedentType.isNil() {
			firstAntecedentType = ec.getTypeAtFlowNode(f, fa.Lists[list].Flow)
			ft = firstAntecedentType
		} else {
			ec.flowLoopStack = append(ec.flowLoopStack, flowLoopInfo{key: key, types: antecedentTypes})
			ft = ec.getTypeAtFlowNode(f, fa.Lists[list].Flow)
			ec.flowLoopStack = ec.flowLoopStack[:len(ec.flowLoopStack)-1]
			if cached, ok := ec.flowLoopCache[key]; ok {
				return flowType{t: cached}
			}
		}
		if _, bad := ta.IsUnsupported(ft.t); bad {
			return ft
		}
		if !contains(antecedentTypes, ft.t) {
			antecedentTypes = append(antecedentTypes, ft.t)
		}
		if !ec.isTypeSubsetOf(ft.t, f.initialType) {
			subtypeReduction = true
		}
		if ft.t == f.declaredType {
			break
		}
	}
	u, ok := ec.flowUnion(antecedentTypes, subtypeReduction)
	if !ok {
		return flowType{t: ta.Unsupported("flow:union")}
	}
	if firstAntecedentType.incomplete {
		return ec.newFlowTypeEx(u, true)
	}
	ec.flowLoopCache[key] = u
	return flowType{t: u}
}

// flowReferenceKey mirrors getFlowReferenceKey: "?" marks a non-dotted
// reference (no loop caching).
func (ec *ExprChecker) flowReferenceKey(f *flowState) string {
	var sb strings.Builder
	if ec.writeFlowCacheKey(&sb, f.aid, f.reference, f.declaredType, f.initialType, f.flowContainer) {
		return sb.String()
	}
	return "?"
}

func (ec *ExprChecker) writeFlowCacheKey(sb *strings.Builder, aid ArenaId, node NodeIndex, declaredType, initialType TypeIndex, flowContainer NodeIndex) bool {
	a := ec.tr.fileArena(aid)
	switch a.Kind(node) {
	case ast.KindIdentifier:
		sym := ec.resolvedRef(aid, node)
		if sym.Sym == 0 {
			return false
		}
		fmt.Fprintf(sb, "%d/%d:%d", sym.Arena, sym.Sym, declaredType)
		if initialType != declaredType {
			fmt.Fprintf(sb, "=%d", initialType)
		}
		if flowContainer != 0 {
			fmt.Fprintf(sb, "@%d", flowContainer)
		}
		return true
	case ast.KindNonNullExpression:
		return ec.writeFlowCacheKey(sb, aid, a.AsNonNullExpression(node).Expression, declaredType, initialType, flowContainer)
	case ast.KindParenthesizedExpression:
		return ec.writeFlowCacheKey(sb, aid, a.AsParenthesizedExpression(node).Expression, declaredType, initialType, flowContainer)
	case ast.KindPropertyAccessExpression:
		pa := a.AsPropertyAccessExpression(node)
		if a.Kind(pa.Name) != ast.KindIdentifier {
			return false
		}
		if !ec.writeFlowCacheKey(sb, aid, pa.Expression, declaredType, initialType, flowContainer) {
			return false
		}
		sb.WriteByte('.')
		sb.WriteString(a.String(a.AsIdentifier(pa.Name).Text))
		return true
	}
	return false
}

// ── reachability (isReachableFlowNode) ──────────────────────────────────────

func (ec *ExprChecker) isReachableFlowNode(f *flowState, flow FlowIndex) (bool, bool) {
	result, ok := ec.isReachableFlowNodeWorker(f, flow, false)
	if ok {
		ec.lastFlowNode = flowRef{Arena: f.aid, Flow: flow}
		ec.lastFlowNodeOK = true
		ec.lastFlowReachable = result
	}
	return result, ok
}

func (ec *ExprChecker) isReachableFlowNodeWorker(f *flowState, flow FlowIndex, noCacheCheck bool) (bool, bool) {
	fa := ec.flowArena(f.aid)
	for {
		ref := flowRef{Arena: f.aid, Flow: flow}
		if ec.lastFlowNodeOK && ref == ec.lastFlowNode {
			return ec.lastFlowReachable, true
		}
		flags := fa.Flows[flow].Flags
		if flags&ast.FlowFlagsShared != 0 {
			if !noCacheCheck {
				if reachable, ok := ec.flowReachable[ref]; ok {
					return reachable, true
				}
				reachable, ok := ec.isReachableFlowNodeWorker(f, flow, true)
				if !ok {
					return false, false
				}
				ec.flowReachable[ref] = reachable
				return reachable, true
			}
			noCacheCheck = false
		}
		switch {
		case flags&(ast.FlowFlagsAssignment|ast.FlowFlagsCondition|ast.FlowFlagsArrayMutation) != 0:
			flow = fa.Flows[flow].Antecedent
		case flags&ast.FlowFlagsCall != 0:
			switch ec.getEffectsKind(f.aid, fa.Flows[flow].Node) {
			case effectsUnsupported:
				return false, false
			case effectsNever:
				return false, true
			}
			flow = fa.Flows[flow].Antecedent
		case flags&ast.FlowFlagsBranchLabel != 0:
			for list := ec.branchLabelAntecedents(f, flow); list != 0; list = fa.Lists[list].Next {
				reachable, ok := ec.isReachableFlowNodeWorker(f, fa.Lists[list].Flow, false)
				if !ok {
					return false, false
				}
				if reachable {
					return true, true
				}
			}
			return false, true
		case flags&ast.FlowFlagsLoopLabel != 0:
			if fa.Flows[flow].Antecedents == 0 {
				return false, true
			}
			flow = fa.Lists[fa.Flows[flow].Antecedents].Flow
		case flags&ast.FlowFlagsSwitchClause != 0:
			sw := fa.Switches[fa.Flows[flow].Aux]
			if sw.ClauseStart == sw.ClauseEnd {
				exhaustive, ok := ec.isExhaustiveSwitchStatement(f.aid, sw.SwitchStatement)
				if !ok {
					return false, false
				}
				if exhaustive {
					return false, true
				}
			}
			flow = fa.Flows[flow].Antecedent
		case flags&ast.FlowFlagsReduceLabel != 0:
			ec.lastFlowNodeOK = false
			f.reduceLabels = append(f.reduceLabels, fa.Flows[flow].Aux)
			result, ok := ec.isReachableFlowNodeWorker(f, fa.Flows[flow].Antecedent, false)
			f.reduceLabels = f.reduceLabels[:len(f.reduceLabels)-1]
			return result, ok
		default:
			return flags&ast.FlowFlagsUnreachable == 0, true
		}
	}
}

// ── effects signatures (getEffectsSignature approximation) ─────────────────

type effectsKind int

const (
	effectsNone effectsKind = iota
	effectsNever
	effectsUnsupported
)

// getEffectsKind approximates getEffectsSignature: it decides whether a call
// has no flow effects, definitely returns never (from its annotation), or
// needs unported machinery (type predicates, overloads, unresolvable
// callees). Predicates are detected syntactically via the declared return
// type node, so `x is T` and `asserts x` never silently degrade.
func (ec *ExprChecker) getEffectsKind(aid ArenaId, node NodeIndex) effectsKind {
	ta := ec.arena()
	a := ec.tr.fileArena(aid)
	if a.Kind(node) != ast.KindCallExpression {
		// FlowCall nodes for instanceof (hasInstance) are unported.
		return effectsUnsupported
	}
	call := a.AsCallExpression(node)
	var funcType TypeIndex
	if a.Kind(a.Parent(node)) == ast.KindExpressionStatement {
		t, ok := ec.typeOfDottedName(aid, call.Expression)
		if !ok {
			return effectsUnsupported
		}
		funcType = t // 0 = unresolvable dotted name → no effects
	} else if a.Kind(call.Expression) != ast.KindSuperKeyword {
		if a.Flags(node)&ast.NodeFlagsOptionalChain != 0 {
			return effectsUnsupported
		}
		funcType = ec.CheckExpression(NodeRef{Arena: aid, Node: call.Expression})
		if _, bad := ta.IsUnsupported(funcType); bad {
			return effectsUnsupported
		}
	}
	if funcType == 0 {
		return effectsNone
	}
	if !ta.IsObject(funcType) {
		if ta.Flags(funcType)&(checker.TypeFlagsInstantiable|checker.TypeFlagsUnionOrIntersection) != 0 {
			return effectsUnsupported
		}
		// Primitives and any/unknown have no call signatures.
		return effectsNone
	}
	ec.tr.ResolveMembers(funcType)
	sigs := ta.CallSignatures(funcType)
	if len(sigs) == 0 {
		return effectsNone
	}
	if len(sigs) > 1 {
		// Overloaded effects need getResolvedSignature; bail only when some
		// overload has a predicate or never return.
		for _, s := range sigs {
			pred, never := ec.sigPredicateOrNever(s)
			if pred || never {
				return effectsUnsupported
			}
		}
		return effectsNone
	}
	pred, never := ec.sigPredicateOrNever(sigs[0])
	switch {
	case pred:
		return effectsUnsupported
	case never:
		return effectsNever
	}
	return effectsNone
}

// sigPredicateOrNever reports whether the signature's declared return type
// is a type predicate or (annotated) never.
func (ec *ExprChecker) sigPredicateOrNever(s SigIndex) (predicate bool, never bool) {
	ta := ec.arena()
	sig := ta.Sigs[s]
	if sig.Decl.Node == 0 {
		return false, false
	}
	rt := ec.tr.declReturnTypeNode(sig.Decl)
	if rt == 0 {
		return false, false
	}
	da := ec.tr.fileArena(sig.Decl.Arena)
	if da.Kind(rt) == ast.KindTypePredicate {
		return true, false
	}
	t := ec.tr.TypeFromTypeNode(NodeRef{Arena: sig.Decl.Arena, Node: rt})
	if _, bad := ta.IsUnsupported(t); bad {
		return true, false // unresolvable annotation: treat as effectful
	}
	return false, ta.Flags(t)&checker.TypeFlagsNever != 0
}

// typeOfDottedName mirrors getTypeOfDottedName: only explicitly-typed
// symbols resolve, so control flow analysis cannot recurse into itself.
// ok=false means unported machinery; t==0 with ok means "not resolvable"
// (the oracle returns nil and the call has no effects).
func (ec *ExprChecker) typeOfDottedName(aid ArenaId, node NodeIndex) (TypeIndex, bool) {
	ta := ec.arena()
	a := ec.tr.fileArena(aid)
	if a.Flags(node)&ast.NodeFlagsInWithStatement != 0 {
		return 0, true
	}
	switch a.Kind(node) {
	case ast.KindIdentifier:
		sym := ec.resolvedRef(aid, node)
		if sym.Sym == 0 {
			return 0, true
		}
		return ec.explicitTypeOfSymbol(ec.getExportSymbolOfValueSymbolIfExported(sym))
	case ast.KindPropertyAccessExpression:
		pa := a.AsPropertyAccessExpression(node)
		if a.Kind(pa.Name) != ast.KindIdentifier {
			return 0, false
		}
		t, ok := ec.typeOfDottedName(aid, pa.Expression)
		if !ok || t == 0 {
			return t, ok
		}
		if !ta.IsObject(t) {
			return 0, true
		}
		ec.tr.ResolveMembers(t)
		name := ec.ps.GStr(aid, a.AsIdentifier(pa.Name).Text)
		for _, p := range ta.Props(t) {
			if ec.ps.nameOf(p) == name {
				return ec.explicitTypeOfSymbol(p)
			}
		}
		return 0, true
	case ast.KindParenthesizedExpression:
		return ec.typeOfDottedName(aid, a.AsParenthesizedExpression(node).Expression)
	}
	// this/super dotted names are unported.
	return 0, a.Kind(node) != ast.KindThisKeyword && a.Kind(node) != ast.KindSuperKeyword
}

// explicitTypeOfSymbol mirrors getExplicitTypeOfSymbol for the ported
// symbol categories.
func (ec *ExprChecker) explicitTypeOfSymbol(sym SymbolRef) (TypeIndex, bool) {
	ta := ec.arena()
	// getExplicitTypeOfSymbol starts with resolveSymbol: chase non-local
	// aliases (e.g. a namespace import used as a dotted-name root).
	if ec.ps.isNonLocalAlias(sym) {
		target := ec.ps.ResolveAlias(sym)
		if target.Sym == 0 {
			return 0, false // unresolvable alias: never silently "no effects"
		}
		sym = ec.ps.getMerged(target)
	}
	flags := ec.ps.FlagsOf(sym)
	if flags&(ast.SymbolFlagsFunction|ast.SymbolFlagsMethod|ast.SymbolFlagsClass|ast.SymbolFlagsValueModule) != 0 {
		t := ec.tr.TypeOfSymbol(sym)
		if _, bad := ta.IsUnsupported(t); bad {
			return 0, false
		}
		return t, true
	}
	if flags&(ast.SymbolFlagsVariable|ast.SymbolFlagsProperty) != 0 {
		decl := ec.valueDeclOf(sym)
		if decl.Node == 0 {
			return 0, true
		}
		da := ec.tr.fileArena(decl.Arena)
		var typeNode NodeIndex
		switch da.Kind(decl.Node) {
		case ast.KindVariableDeclaration:
			typeNode = da.AsVariableDeclaration(decl.Node).Type
		case ast.KindPropertyDeclaration:
			typeNode = da.AsPropertyDeclaration(decl.Node).Type
		case ast.KindPropertySignature:
			typeNode = da.AsPropertySignatureDeclaration(decl.Node).Type
		case ast.KindParameter:
			typeNode = da.AsParameterDeclaration(decl.Node).Type
		}
		if typeNode == 0 {
			return 0, true
		}
		t := ec.tr.TypeOfSymbol(sym)
		if _, bad := ta.IsUnsupported(t); bad {
			return 0, false
		}
		return t, true
	}
	return 0, true
}

// ── small shared helpers ────────────────────────────────────────────────────

// isTypeSubsetOf mirrors the oracle's identity-based subset test (interning
// makes TypeIndex identity equivalent to the oracle's pointer identity).
func (ec *ExprChecker) isTypeSubsetOf(s, t TypeIndex) bool {
	ta := ec.arena()
	if s == t {
		return true
	}
	if ta.Flags(t)&checker.TypeFlagsUnion == 0 {
		return false
	}
	members := ta.UnionMembers(t)
	if ta.Flags(s)&checker.TypeFlagsUnion != 0 {
		for _, m := range ta.UnionMembers(s) {
			if !contains(members, m) {
				return false
			}
		}
		return true
	}
	return contains(members, s)
}

func (ec *ExprChecker) containsUndefinedType(t TypeIndex) bool {
	ta := ec.arena()
	if ta.Flags(t)&checker.TypeFlagsUnion != 0 {
		return ta.Flags(ta.UnionMembers(t)[0])&checker.TypeFlagsUndefined != 0
	}
	return ta.Flags(t)&checker.TypeFlagsUndefined != 0
}

// getNonNullableTypeIfNeeded mirrors the checker helper.
func (ec *ExprChecker) getNonNullableTypeIfNeeded(t TypeIndex) (TypeIndex, bool) {
	facts, ok := ec.typeFacts(t, checker.TypeFactsIsUndefinedOrNull)
	if !ok {
		return 0, false
	}
	if facts != 0 {
		nn := ec.getNonNullableType(t)
		if _, bad := ec.arena().IsUnsupported(nn); bad {
			return 0, false
		}
		return nn, true
	}
	return t, true
}

// removeOptionalityFromDeclaredType removes undefined from an initialized
// parameter's annotated type when the initializer cannot be undefined.
func (ec *ExprChecker) removeOptionalityFromDeclaredType(t TypeIndex, decl NodeRef) (TypeIndex, bool) {
	if !ec.tr.strictNullChecks {
		return t, true
	}
	da := ec.tr.fileArena(decl.Arena)
	if da.Kind(decl.Node) != ast.KindParameter {
		return t, true
	}
	init := da.AsParameterDeclaration(decl.Node).Initializer
	if init == 0 {
		return t, true
	}
	facts, ok := ec.typeFacts(t, checker.TypeFactsIsUndefined)
	if !ok {
		return 0, false
	}
	if facts == 0 {
		return t, true
	}
	initType := ec.CheckExpression(NodeRef{Arena: decl.Arena, Node: init})
	if _, bad := ec.arena().IsUnsupported(initType); bad {
		return 0, false
	}
	initFacts, ok := ec.typeFacts(initType, checker.TypeFactsIsUndefined)
	if !ok {
		return 0, false
	}
	if initFacts != 0 {
		return t, true
	}
	return ec.getTypeWithFacts(t, checker.TypeFactsNEUndefined)
}

// getNarrowableTypeForReference bails when the reference's type contains an
// instantiable with a union constraint (constraint substitution and
// contextual types are unported); everything concrete passes through.
func (ec *ExprChecker) getNarrowableTypeForReference(t TypeIndex) (TypeIndex, bool) {
	if ec.containsGenericWithUnionConstraint(t) {
		return 0, false
	}
	return t, true
}

func (ec *ExprChecker) containsGenericWithUnionConstraint(t TypeIndex) bool {
	ta := ec.arena()
	if ta.Flags(t)&checker.TypeFlagsUnion != 0 {
		for _, m := range ta.UnionMembers(t) {
			if ec.containsGenericWithUnionConstraint(m) {
				return true
			}
		}
		return false
	}
	if ta.Flags(t)&checker.TypeFlagsInstantiable == 0 {
		return false
	}
	c := ec.tr.ConstraintOfTypeParameter(t)
	if c == 0 {
		return false
	}
	return ta.Flags(c)&(checker.TypeFlagsNullable|checker.TypeFlagsUnion) != 0
}

// ── symbol classification & assignment marking ─────────────────────────────

func (ec *ExprChecker) isVarConstLike(aid ArenaId, decl NodeIndex) bool {
	a := ec.tr.fileArena(aid)
	return a.Kind(decl) == ast.KindVariableDeclaration &&
		ec.varDeclListFlags(aid, decl)&ast.NodeFlagsConstant != 0
}

func (ec *ExprChecker) varDeclListFlags(aid ArenaId, decl NodeIndex) ast.NodeFlags {
	a := ec.tr.fileArena(aid)
	parent := a.Parent(decl)
	if parent == 0 || a.Kind(parent) != ast.KindVariableDeclarationList {
		return 0
	}
	return a.AsVariableDeclarationList(parent).Flags
}

func (ec *ExprChecker) isConstantVariableRef(sym SymbolRef) bool {
	if ec.ps.FlagsOf(sym)&ast.SymbolFlagsVariable == 0 {
		return false
	}
	decl := ec.valueDeclOf(sym)
	if decl.Node == 0 {
		return false
	}
	root := ec.rootDeclaration(decl.Arena, decl.Node)
	return ec.varDeclListFlags(decl.Arena, root)&ast.NodeFlagsConstant != 0
}

func (ec *ExprChecker) isParameterOrMutableLocalVariable(sym SymbolRef) bool {
	decl := ec.valueDeclOf(sym)
	if decl.Node == 0 {
		return false
	}
	a := ec.tr.fileArena(decl.Arena)
	root := ec.rootDeclaration(decl.Arena, decl.Node)
	if a.Kind(root) == ast.KindParameter {
		return true
	}
	if a.Kind(root) != ast.KindVariableDeclaration {
		return false
	}
	if a.Kind(a.Parent(root)) == ast.KindCatchClause {
		return true
	}
	return ec.isMutableLocalVariableDeclaration(decl.Arena, root)
}

func (ec *ExprChecker) isMutableLocalVariableDeclaration(aid ArenaId, decl NodeIndex) bool {
	a := ec.tr.fileArena(aid)
	if ec.varDeclListFlags(aid, decl)&ast.NodeFlagsLet == 0 {
		return false
	}
	if ec.combinedModifierFlags(aid, decl)&ast.ModifierFlagsExport != 0 {
		return false
	}
	list := a.Parent(decl)
	stmt := a.Parent(list)
	if a.Kind(stmt) == ast.KindVariableStatement && a.Kind(a.Parent(stmt)) == ast.KindSourceFile &&
		!ec.ps.Files[aid].Opts.IsExternalModule && !ec.ps.Files[aid].Opts.IsCommonJSModule {
		return false
	}
	return true
}

// combinedModifierFlags: variable declarations inherit the statement's
// modifiers (ast.GetCombinedModifierFlags subset for the shapes we walk).
func (ec *ExprChecker) combinedModifierFlags(aid ArenaId, decl NodeIndex) ast.ModifierFlags {
	a := ec.tr.fileArena(aid)
	if a.Kind(decl) != ast.KindVariableDeclaration {
		return 0
	}
	list := a.Parent(decl)
	if list == 0 {
		return 0
	}
	stmt := a.Parent(list)
	if stmt == 0 || a.Kind(stmt) != ast.KindVariableStatement {
		return 0
	}
	return a.ListModifierFlags(a.AsVariableStatement(stmt).Modifiers)
}

// rootDeclaration walks out of binding elements (ast.GetRootDeclaration).
func (ec *ExprChecker) rootDeclaration(aid ArenaId, node NodeIndex) NodeIndex {
	a := ec.tr.fileArena(aid)
	for a.Kind(node) == ast.KindBindingElement {
		node = a.Parent(a.Parent(node))
	}
	return node
}

// isSymbolAssigned / isPastLastAssignment / isSymbolAssignedDefinitely mirror
// the checker's single-walk assignment marking.
func (ec *ExprChecker) isSymbolAssigned(sym SymbolRef) (bool, bool) {
	if !ec.ensureAssignmentsMarked(sym) {
		return false, false
	}
	return ec.lastAssignmentPos[sym] != 0, true
}

func (ec *ExprChecker) isSymbolAssignedDefinitely(sym SymbolRef) (bool, bool) {
	if !ec.ensureAssignmentsMarked(sym) {
		return false, false
	}
	return ec.definiteAssignment[sym], true
}

func (ec *ExprChecker) isPastLastAssignment(sym SymbolRef, location NodeRef) (bool, bool) {
	if !ec.ensureAssignmentsMarked(sym) {
		return false, false
	}
	pos := ec.lastAssignmentPos[sym]
	if pos == 0 {
		return true, true
	}
	if location.Node == 0 {
		return false, true
	}
	loc := ec.tr.fileArena(location.Arena).Loc(location.Node)
	return int32(loc.Pos()) > pos, true
}

func (ec *ExprChecker) ensureAssignmentsMarked(sym SymbolRef) bool {
	if ec.lastAssignmentPos[sym] != 0 {
		return true
	}
	decl := ec.valueDeclOf(sym)
	if decl.Node == 0 {
		return true
	}
	container := ec.functionOrSourceFileAncestor(decl.Arena, decl.Node)
	if container == 0 {
		return true
	}
	cref := NodeRef{Arena: decl.Arena, Node: container}
	if _, done := ec.assignmentsMarked[cref]; done {
		return true
	}
	// hasParentWithAssignmentsMarked: an enclosing marked container already
	// covered this subtree.
	a := ec.tr.fileArena(decl.Arena)
	for p := a.Parent(container); p != 0; p = a.Parent(p) {
		if ec.isFunctionOrSourceFile(decl.Arena, p) {
			if _, done := ec.assignmentsMarked[NodeRef{Arena: decl.Arena, Node: p}]; done {
				ec.assignmentsMarked[cref] = struct{}{}
				return true
			}
		}
	}
	ec.assignmentsMarked[cref] = struct{}{}
	return ec.markNodeAssignments(decl.Arena, container)
}

func (ec *ExprChecker) markNodeAssignments(aid ArenaId, node NodeIndex) bool {
	a := ec.tr.fileArena(aid)
	ok := true
	var walk func(i NodeIndex) bool
	walk = func(i NodeIndex) bool {
		switch a.Kind(i) {
		case ast.KindIdentifier:
			if ec.getAssignmentTargetKind(aid, i) != assignmentKindNone {
				sym := ec.resolvedRef(aid, i)
				if sym.Sym != 0 && ec.isParameterOrMutableLocalVariable(sym) {
					if pos := ec.lastAssignmentPos[sym]; pos == 0 || pos != math.MaxInt32 {
						referencingFn := ec.functionOrSourceFileAncestor(aid, i)
						decl := ec.valueDeclOf(sym)
						declaringFn := NodeIndex(0)
						if decl.Arena == aid {
							declaringFn = ec.functionOrSourceFileAncestor(aid, decl.Node)
						}
						if referencingFn == declaringFn && declaringFn != 0 {
							ec.lastAssignmentPos[sym] = int32(ec.extendAssignmentPosition(aid, i, decl.Node))
						} else {
							ec.lastAssignmentPos[sym] = math.MaxInt32
						}
					}
					if ec.getAssignmentTargetKind(aid, i) == assignmentKindDefinite {
						ec.definiteAssignment[sym] = true
					}
				}
			}
			return false
		case ast.KindExportSpecifier:
			// Local value re-exports pin the symbol as assigned-everywhere.
			// The shapes the probes use resolve through the local name.
			spec := a.AsExportSpecifier(i)
			name := spec.PropertyName
			if name == 0 {
				name = spec.Name
			}
			if a.Kind(name) == ast.KindIdentifier {
				sym := ec.resolvedRef(aid, name)
				if sym.Sym != 0 && ec.isParameterOrMutableLocalVariable(sym) {
					ec.lastAssignmentPos[sym] = math.MaxInt32
				}
			}
			return false
		case ast.KindInterfaceDeclaration, ast.KindTypeAliasDeclaration, ast.KindEnumDeclaration:
			return false
		}
		if k := a.Kind(i); k >= ast.KindFirstTypeNode && k <= ast.KindLastTypeNode {
			return false
		}
		return a.ForEachChild(i, walk)
	}
	a.ForEachChild(node, walk)
	return ok
}

func (ec *ExprChecker) extendAssignmentPosition(aid ArenaId, node NodeIndex, declaration NodeIndex) int {
	a := ec.tr.fileArena(aid)
	pos := a.Loc(node).Pos()
	declPos := a.Loc(declaration).Pos()
	for node != 0 && a.Loc(node).Pos() > declPos {
		switch a.Kind(node) {
		case ast.KindVariableStatement, ast.KindExpressionStatement, ast.KindIfStatement, ast.KindDoStatement,
			ast.KindWhileStatement, ast.KindForStatement, ast.KindForInStatement, ast.KindForOfStatement,
			ast.KindWithStatement, ast.KindSwitchStatement, ast.KindTryStatement, ast.KindClassDeclaration:
			pos = a.Loc(node).End()
		}
		node = a.Parent(node)
	}
	return pos
}

// isReadonlySymbolApprox covers the assignment-error path: const variables
// (readonly properties etc. never reach checkIdentifier's variable arm).
func (ec *ExprChecker) isReadonlySymbolApprox(sym SymbolRef) bool {
	return ec.isConstantVariableRef(sym)
}

// ── containers and node classification ──────────────────────────────────────

func (ec *ExprChecker) isFunctionOrSourceFile(aid ArenaId, node NodeIndex) bool {
	k := ec.tr.fileArena(aid).Kind(node)
	return k == ast.KindSourceFile || ast.IsFunctionLikeKind(k)
}

func (ec *ExprChecker) functionOrSourceFileAncestor(aid ArenaId, node NodeIndex) NodeIndex {
	a := ec.tr.fileArena(aid)
	for i := node; i != 0; i = a.Parent(i) {
		if ec.isFunctionOrSourceFile(aid, i) {
			return i
		}
	}
	return 0
}

// controlFlowContainer mirrors getControlFlowContainer.
func (ec *ExprChecker) controlFlowContainer(aid ArenaId, node NodeIndex) NodeRef {
	a := ec.tr.fileArena(aid)
	for i := a.Parent(node); i != 0; i = a.Parent(i) {
		k := a.Kind(i)
		if (ast.IsFunctionLikeKind(k) && ec.immediatelyInvokedFunctionExpression(aid, i) == 0) ||
			k == ast.KindModuleBlock || k == ast.KindSourceFile || k == ast.KindPropertyDeclaration {
			return NodeRef{Arena: aid, Node: i}
		}
	}
	return NodeRef{}
}

// immediatelyInvokedFunctionExpression mirrors
// ast.GetImmediatelyInvokedFunctionExpression.
func (ec *ExprChecker) immediatelyInvokedFunctionExpression(aid ArenaId, fn NodeIndex) NodeIndex {
	a := ec.tr.fileArena(aid)
	k := a.Kind(fn)
	if k != ast.KindFunctionExpression && k != ast.KindArrowFunction {
		return 0
	}
	prev := fn
	parent := a.Parent(fn)
	for a.Kind(parent) == ast.KindParenthesizedExpression {
		prev = parent
		parent = a.Parent(parent)
	}
	if a.Kind(parent) == ast.KindCallExpression && a.AsCallExpression(parent).Expression == prev {
		return parent
	}
	return 0
}

func (ec *ExprChecker) isFunctionExpressionOrArrowFunction(aid ArenaId, node NodeIndex) bool {
	k := ec.tr.fileArena(aid).Kind(node)
	return k == ast.KindFunctionExpression || k == ast.KindArrowFunction
}

func (ec *ExprChecker) isObjectLiteralOrClassExpressionMethodOrAccessor(aid ArenaId, node NodeIndex) bool {
	a := ec.tr.fileArena(aid)
	switch a.Kind(node) {
	case ast.KindMethodDeclaration, ast.KindGetAccessor, ast.KindSetAccessor:
		pk := a.Kind(a.Parent(node))
		return pk == ast.KindObjectLiteralExpression || pk == ast.KindClassExpression
	}
	return false
}

func (ec *ExprChecker) isInTypeQuery(aid ArenaId, node NodeIndex) bool {
	a := ec.tr.fileArena(aid)
	for i := node; i != 0; i = a.Parent(i) {
		if a.Kind(i) == ast.KindTypeQuery {
			return true
		}
	}
	return false
}

func (ec *ExprChecker) isInAmbientOrTypeNode(aid ArenaId, node NodeIndex) bool {
	a := ec.tr.fileArena(aid)
	if a.Flags(node)&ast.NodeFlagsAmbient != 0 {
		return true
	}
	for i := node; i != 0; i = a.Parent(i) {
		switch a.Kind(i) {
		case ast.KindInterfaceDeclaration, ast.KindTypeAliasDeclaration, ast.KindTypeLiteral:
			return true
		}
	}
	return false
}

// ── assignment targets (ast.GetAssignmentTarget port) ──────────────────────

type assignmentKind int32

const (
	assignmentKindNone assignmentKind = iota
	assignmentKindDefinite
	assignmentKindCompound
)

func (ec *ExprChecker) getAssignmentTargetKind(aid ArenaId, node NodeIndex) assignmentKind {
	target := ec.getAssignmentTarget(aid, node)
	if target == 0 {
		return assignmentKindNone
	}
	a := ec.tr.fileArena(aid)
	switch a.Kind(target) {
	case ast.KindBinaryExpression:
		op := a.Kind(a.AsBinaryExpression(target).OperatorToken)
		if op == ast.KindEqualsToken || ast.IsLogicalOrCoalescingAssignmentOperator(op) {
			return assignmentKindDefinite
		}
		return assignmentKindCompound
	case ast.KindPrefixUnaryExpression, ast.KindPostfixUnaryExpression:
		return assignmentKindCompound
	case ast.KindForInStatement, ast.KindForOfStatement:
		return assignmentKindDefinite
	}
	return assignmentKindNone
}

// getAssignmentTarget mirrors ast.GetAssignmentTarget's walk.
func (ec *ExprChecker) getAssignmentTarget(aid ArenaId, node NodeIndex) NodeIndex {
	a := ec.tr.fileArena(aid)
	for {
		parent := a.Parent(node)
		if parent == 0 {
			return 0
		}
		switch a.Kind(parent) {
		case ast.KindBinaryExpression:
			bin := a.AsBinaryExpression(parent)
			if ast.IsAssignmentOperator(a.Kind(bin.OperatorToken)) && bin.Left == node {
				return parent
			}
			return 0
		case ast.KindPrefixUnaryExpression:
			p := a.AsPrefixUnaryExpression(parent)
			if p.Operator == ast.KindPlusPlusToken || p.Operator == ast.KindMinusMinusToken {
				return parent
			}
			return 0
		case ast.KindPostfixUnaryExpression:
			p := a.AsPostfixUnaryExpression(parent)
			if p.Operator == ast.KindPlusPlusToken || p.Operator == ast.KindMinusMinusToken {
				return parent
			}
			return 0
		case ast.KindForInStatement:
			if a.AsForInOrOfStatement(parent).Initializer == node {
				return parent
			}
			return 0
		case ast.KindForOfStatement:
			if a.AsForInOrOfStatement(parent).Initializer == node {
				return parent
			}
			return 0
		case ast.KindParenthesizedExpression, ast.KindArrayLiteralExpression, ast.KindSpreadElement, ast.KindNonNullExpression:
			node = parent
		case ast.KindSpreadAssignment:
			node = a.Parent(parent)
		case ast.KindShorthandPropertyAssignment:
			if a.AsShorthandPropertyAssignment(parent).Name != node {
				return 0
			}
			node = a.Parent(parent)
		case ast.KindPropertyAssignment:
			if a.AsPropertyAssignment(parent).Name == node {
				return 0
			}
			node = a.Parent(parent)
		default:
			return 0
		}
	}
}

func (ec *ExprChecker) isInCompoundLikeAssignment(aid ArenaId, node NodeIndex) bool {
	target := ec.getAssignmentTarget(aid, node)
	if target == 0 {
		return false
	}
	a := ec.tr.fileArena(aid)
	if a.Kind(target) != ast.KindBinaryExpression || a.Kind(a.AsBinaryExpression(target).OperatorToken) != ast.KindEqualsToken {
		return false
	}
	right := ec.skipParens(aid, a.AsBinaryExpression(target).Right)
	return a.Kind(right) == ast.KindBinaryExpression && isShiftOperatorOrHigherKind(a.Kind(a.AsBinaryExpression(right).OperatorToken))
}

func isShiftOperatorOrHigherKind(k ast.Kind) bool {
	switch k {
	case ast.KindLessThanLessThanToken, ast.KindGreaterThanGreaterThanToken, ast.KindGreaterThanGreaterThanGreaterThanToken,
		ast.KindPlusToken, ast.KindMinusToken,
		ast.KindAsteriskToken, ast.KindSlashToken, ast.KindPercentToken, ast.KindAsteriskAsteriskToken:
		return true
	}
	return false
}

func (ec *ExprChecker) skipParens(aid ArenaId, node NodeIndex) NodeIndex {
	a := ec.tr.fileArena(aid)
	for a.Kind(node) == ast.KindParenthesizedExpression {
		node = a.AsParenthesizedExpression(node).Expression
	}
	return node
}
