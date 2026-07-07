package astsoa

import (
	"github.com/microsoft/typescript-go/internal/ast"
	"github.com/microsoft/typescript-go/internal/core"
)

// This file ports the control-flow-graph construction of
// internal/binder/binder.go. Function structure and order mirror the
// original. Diagnostics and strict-mode checks are elided (they have no
// effect on the graph); flag writes on nodes are applied to arena headers.

// activeLabel mirrors binder.ActiveLabel. It is transient binder scaffolding
// (pointer-linked), not part of the arena output.
type activeLabel struct {
	next           *activeLabel
	breakTarget    FlowIndex
	continueTarget FlowIndex
	name           StrIndex
	referenced     bool
}

func (l *activeLabel) BreakTarget() FlowIndex    { return l.breakTarget }
func (l *activeLabel) ContinueTarget() FlowIndex { return l.continueTarget }

// ── flow node creation (Binder methods that consult binder state) ──────────

func (b *Binder) createLoopLabel() FlowIndex   { return b.fa.newFlowNode(ast.FlowFlagsLoopLabel) }
func (b *Binder) createBranchLabel() FlowIndex { return b.fa.newFlowNode(ast.FlowFlagsBranchLabel) }

func (b *Binder) createReduceLabel(target FlowIndex, antecedents FlowListIndex, antecedent FlowIndex) FlowIndex {
	i := b.fa.newFlowNodeEx(ast.FlowFlagsReduceLabel, 0, antecedent)
	b.fa.Flows[i].Aux = uint32(len(b.fa.Reduces))
	b.fa.Reduces = append(b.fa.Reduces, flowReduceData{Target: target, Antecedents: antecedents})
	return i
}

func (b *Binder) createFlowCondition(flags ast.FlowFlags, antecedent FlowIndex, expression NodeIndex) FlowIndex {
	if b.fa.Flows[antecedent].Flags&ast.FlowFlagsUnreachable != 0 {
		return antecedent
	}
	if expression == 0 {
		if flags&ast.FlowFlagsTrueCondition != 0 {
			return antecedent
		}
		return b.unreachableFlow
	}
	if (b.a.Kind(expression) == ast.KindTrueKeyword && flags&ast.FlowFlagsFalseCondition != 0 ||
		b.a.Kind(expression) == ast.KindFalseKeyword && flags&ast.FlowFlagsTrueCondition != 0) &&
		!b.isExpressionOfOptionalChainRoot(expression) && !b.isNullishCoalesce(b.a.Parent(expression)) {
		return b.unreachableFlow
	}
	if !b.isNarrowingExpression(expression) {
		return antecedent
	}
	b.fa.setFlowNodeReferenced(antecedent)
	return b.fa.newFlowNodeEx(flags, expression, antecedent)
}

func (b *Binder) createFlowMutation(flags ast.FlowFlags, antecedent FlowIndex, node NodeIndex) FlowIndex {
	b.fa.setFlowNodeReferenced(antecedent)
	b.hasFlowEffects = true
	result := b.fa.newFlowNodeEx(flags, node, antecedent)
	if b.currentExceptionTarget != 0 {
		b.fa.addAntecedent(b.currentExceptionTarget, result)
	}
	return result
}

func (b *Binder) createFlowSwitchClause(antecedent FlowIndex, switchStatement NodeIndex, clauseStart int, clauseEnd int) FlowIndex {
	b.fa.setFlowNodeReferenced(antecedent)
	i := b.fa.newFlowNodeEx(ast.FlowFlagsSwitchClause, 0, antecedent)
	b.fa.Flows[i].Aux = uint32(len(b.fa.Switches))
	b.fa.Switches = append(b.fa.Switches, flowSwitchData{SwitchStatement: switchStatement, ClauseStart: int32(clauseStart), ClauseEnd: int32(clauseEnd)})
	return i
}

func (b *Binder) createFlowCall(antecedent FlowIndex, node NodeIndex) FlowIndex {
	b.fa.setFlowNodeReferenced(antecedent)
	b.hasFlowEffects = true
	return b.fa.newFlowNodeEx(ast.FlowFlagsCall, node, antecedent)
}

func (b *Binder) setFlowNode(node NodeIndex, flow FlowIndex) {
	if b.hasFlowNodeData(b.a.Kind(node)) {
		b.fa.FlowOf[node] = flow
	}
}

func (b *Binder) finishFlowLabel(label FlowIndex) FlowIndex {
	return b.fa.finishFlowLabel(label, b.unreachableFlow)
}

// ── children traversal (Binder.bindChildren and friends) ───────────────────

func (b *Binder) bindChildren(node NodeIndex) {
	saveInAssignmentPattern := b.inAssignmentPattern
	b.inAssignmentPattern = false

	if b.currentFlow == b.unreachableFlow {
		if b.hasFlowNodeData(b.a.Kind(node)) {
			b.fa.FlowOf[node] = 0
		}
		if b.isPotentiallyExecutableNode(node) {
			b.a.Headers[node].Flags |= ast.NodeFlagsUnreachable
		}
		b.bindEachChild(node)
		b.inAssignmentPattern = saveInAssignmentPattern
		return
	}

	if k := b.a.Kind(node); ast.KindFirstStatement <= k && k <= ast.KindLastStatement && b.hasFlowNodeData(k) {
		b.fa.FlowOf[node] = b.currentFlow
	}

	switch b.a.Kind(node) {
	case ast.KindWhileStatement:
		b.bindWhileStatement(node)
	case ast.KindDoStatement:
		b.bindDoStatement(node)
	case ast.KindForStatement:
		b.bindForStatement(node)
	case ast.KindForInStatement, ast.KindForOfStatement:
		b.bindForInOrForOfStatement(node)
	case ast.KindIfStatement:
		b.bindIfStatement(node)
	case ast.KindReturnStatement:
		b.bindReturnStatement(node)
	case ast.KindThrowStatement:
		b.bindThrowStatement(node)
	case ast.KindBreakStatement:
		b.bindBreakStatement(node)
	case ast.KindContinueStatement:
		b.bindContinueStatement(node)
	case ast.KindTryStatement:
		b.bindTryStatement(node)
	case ast.KindSwitchStatement:
		b.bindSwitchStatement(node)
	case ast.KindCaseBlock:
		b.bindCaseBlock(node)
	case ast.KindCaseClause, ast.KindDefaultClause:
		b.bindCaseOrDefaultClause(node)
	case ast.KindExpressionStatement:
		b.bindExpressionStatement(node)
	case ast.KindLabeledStatement:
		b.bindLabeledStatement(node)
	case ast.KindPrefixUnaryExpression:
		b.bindPrefixUnaryExpressionFlow(node)
	case ast.KindPostfixUnaryExpression:
		b.bindPostfixUnaryExpressionFlow(node)
	case ast.KindBinaryExpression:
		if b.isDestructuringAssignment(node) {
			b.inAssignmentPattern = saveInAssignmentPattern
			b.bindDestructuringAssignmentFlow(node)
			return
		}
		b.bindBinaryExpressionFlow(node)
	case ast.KindDeleteExpression:
		b.bindDeleteExpressionFlow(node)
	case ast.KindConditionalExpression:
		b.bindConditionalExpressionFlow(node)
	case ast.KindVariableDeclaration:
		b.bindVariableDeclarationFlow(node)
	case ast.KindPropertyAccessExpression, ast.KindElementAccessExpression:
		b.bindAccessExpressionFlow(node)
	case ast.KindCallExpression:
		b.bindCallExpressionFlow(node)
	case ast.KindNonNullExpression:
		b.bindNonNullExpressionFlow(node)
	case ast.KindSourceFile:
		b.bindEachStatementFunctionsFirst(b.a.ListNodes(b.a.AsSourceFile(node).Statements))
		b.bind(b.a.AsSourceFile(node).EndOfFileToken)
	case ast.KindBlock:
		b.bindEachStatementFunctionsFirst(b.a.ListNodes(b.a.AsBlock(node).Statements))
	case ast.KindModuleBlock:
		b.bindEachStatementFunctionsFirst(b.a.ListNodes(b.a.AsModuleBlock(node).Statements))
	case ast.KindBindingElement:
		b.bindBindingElementFlow(node)
	case ast.KindParameter:
		b.bindParameterFlow(node)
	case ast.KindObjectLiteralExpression, ast.KindArrayLiteralExpression, ast.KindPropertyAssignment, ast.KindSpreadElement:
		b.inAssignmentPattern = saveInAssignmentPattern
		b.bindEachChild(node)
	default:
		b.bindEachChild(node)
	}
	b.inAssignmentPattern = saveInAssignmentPattern
}

func (b *Binder) bindEachChild(node NodeIndex) {
	b.a.ForEachChild(node, b.bindFunc)
}

func (b *Binder) bindEach(nodes []NodeIndex) {
	for _, node := range nodes {
		b.bind(node)
	}
}

func (b *Binder) bindNodeList(list ListIndex) {
	if list != 0 {
		b.bindEach(b.a.ListNodes(list))
	}
}

func (b *Binder) setContinueTarget(node NodeIndex, target FlowIndex) FlowIndex {
	label := b.activeLabelList
	for label != nil && b.a.Kind(b.a.Parent(node)) == ast.KindLabeledStatement {
		label.continueTarget = target
		label = label.next
		node = b.a.Parent(node)
	}
	return target
}

func (b *Binder) doWithConditionalBranches(action func(b *Binder, value NodeIndex) bool, value NodeIndex, trueTarget FlowIndex, falseTarget FlowIndex) {
	savedTrueTarget := b.currentTrueTarget
	savedFalseTarget := b.currentFalseTarget
	b.currentTrueTarget = trueTarget
	b.currentFalseTarget = falseTarget
	action(b, value)
	b.currentTrueTarget = savedTrueTarget
	b.currentFalseTarget = savedFalseTarget
}

func (b *Binder) bindCondition(node NodeIndex, trueTarget FlowIndex, falseTarget FlowIndex) {
	b.doWithConditionalBranches((*Binder).bind, node, trueTarget, falseTarget)
	if node == 0 || !b.isLogicalAssignmentExpression(node) && !b.isLogicalExpression(node) && !(b.isOptionalChain(node) && b.isOutermostOptionalChain(node)) {
		b.fa.addAntecedent(trueTarget, b.createFlowCondition(ast.FlowFlagsTrueCondition, b.currentFlow, node))
		b.fa.addAntecedent(falseTarget, b.createFlowCondition(ast.FlowFlagsFalseCondition, b.currentFlow, node))
	}
}

func (b *Binder) bindIterativeStatement(node NodeIndex, breakTarget FlowIndex, continueTarget FlowIndex) {
	saveBreakTarget := b.currentBreakTarget
	saveContinueTarget := b.currentContinueTarget
	b.currentBreakTarget = breakTarget
	b.currentContinueTarget = continueTarget
	b.bind(node)
	b.currentBreakTarget = saveBreakTarget
	b.currentContinueTarget = saveContinueTarget
}

func (b *Binder) bindAssignmentTargetFlow(node NodeIndex) {
	switch b.a.Kind(node) {
	case ast.KindArrayLiteralExpression:
		for _, e := range b.a.ListNodes(b.a.AsArrayLiteralExpression(node).Elements) {
			if b.a.Kind(e) == ast.KindSpreadElement {
				b.bindAssignmentTargetFlow(b.a.AsSpreadElement(e).Expression)
			} else {
				b.bindDestructuringTargetFlow(e)
			}
		}
	case ast.KindObjectLiteralExpression:
		for _, p := range b.a.ListNodes(b.a.AsObjectLiteralExpression(node).Properties) {
			switch b.a.Kind(p) {
			case ast.KindPropertyAssignment:
				b.bindDestructuringTargetFlow(b.a.AsPropertyAssignment(p).Initializer)
			case ast.KindShorthandPropertyAssignment:
				b.bindAssignmentTargetFlow(b.a.AsShorthandPropertyAssignment(p).Name)
			case ast.KindSpreadAssignment:
				b.bindAssignmentTargetFlow(b.a.AsSpreadAssignment(p).Expression)
			}
		}
	default:
		if b.isNarrowableReference(node) {
			b.currentFlow = b.createFlowMutation(ast.FlowFlagsAssignment, b.currentFlow, node)
		}
	}
}

func (b *Binder) bindDestructuringTargetFlow(node NodeIndex) {
	if b.a.Kind(node) == ast.KindBinaryExpression && b.a.Kind(b.a.AsBinaryExpression(node).OperatorToken) == ast.KindEqualsToken {
		b.bindAssignmentTargetFlow(b.a.AsBinaryExpression(node).Left)
	} else {
		b.bindAssignmentTargetFlow(node)
	}
}

func (b *Binder) bindWhileStatement(node NodeIndex) {
	stmt := b.a.AsWhileStatement(node)
	preWhileLabel := b.setContinueTarget(node, b.createLoopLabel())
	preBodyLabel := b.createBranchLabel()
	postWhileLabel := b.createBranchLabel()
	b.fa.addAntecedent(preWhileLabel, b.currentFlow)
	b.currentFlow = preWhileLabel
	b.bindCondition(stmt.Expression, preBodyLabel, postWhileLabel)
	b.currentFlow = b.finishFlowLabel(preBodyLabel)
	b.bindIterativeStatement(stmt.Statement, postWhileLabel, preWhileLabel)
	b.fa.addAntecedent(preWhileLabel, b.currentFlow)
	b.currentFlow = b.finishFlowLabel(postWhileLabel)
}

func (b *Binder) bindDoStatement(node NodeIndex) {
	stmt := b.a.AsDoStatement(node)
	preDoLabel := b.createLoopLabel()
	preConditionLabel := b.setContinueTarget(node, b.createBranchLabel())
	postDoLabel := b.createBranchLabel()
	b.fa.addAntecedent(preDoLabel, b.currentFlow)
	b.currentFlow = preDoLabel
	b.bindIterativeStatement(stmt.Statement, postDoLabel, preConditionLabel)
	b.fa.addAntecedent(preConditionLabel, b.currentFlow)
	b.currentFlow = b.finishFlowLabel(preConditionLabel)
	b.bindCondition(stmt.Expression, preDoLabel, postDoLabel)
	b.currentFlow = b.finishFlowLabel(postDoLabel)
}

func (b *Binder) bindForStatement(node NodeIndex) {
	stmt := b.a.AsForStatement(node)
	preLoopLabel := b.setContinueTarget(node, b.createLoopLabel())
	preBodyLabel := b.createBranchLabel()
	preIncrementorLabel := b.createBranchLabel()
	postLoopLabel := b.createBranchLabel()
	b.bind(stmt.Initializer)
	b.fa.addAntecedent(preLoopLabel, b.currentFlow)
	b.currentFlow = preLoopLabel
	b.bindCondition(stmt.Condition, preBodyLabel, postLoopLabel)
	b.currentFlow = b.finishFlowLabel(preBodyLabel)
	b.bindIterativeStatement(stmt.Statement, postLoopLabel, preIncrementorLabel)
	b.fa.addAntecedent(preIncrementorLabel, b.currentFlow)
	b.currentFlow = b.finishFlowLabel(preIncrementorLabel)
	b.bind(stmt.Incrementor)
	b.fa.addAntecedent(preLoopLabel, b.currentFlow)
	b.currentFlow = b.finishFlowLabel(postLoopLabel)
}

func (b *Binder) bindForInOrForOfStatement(node NodeIndex) {
	stmt := b.a.AsForInOrOfStatement(node)
	preLoopLabel := b.setContinueTarget(node, b.createLoopLabel())
	postLoopLabel := b.createBranchLabel()
	b.bind(stmt.Expression)
	b.fa.addAntecedent(preLoopLabel, b.currentFlow)
	b.currentFlow = preLoopLabel
	if b.a.Kind(node) == ast.KindForOfStatement {
		b.bind(stmt.AwaitModifier)
	}
	b.fa.addAntecedent(postLoopLabel, b.currentFlow)
	b.bind(stmt.Initializer)
	if b.a.Kind(stmt.Initializer) != ast.KindVariableDeclarationList {
		b.bindAssignmentTargetFlow(stmt.Initializer)
	}
	b.bindIterativeStatement(stmt.Statement, postLoopLabel, preLoopLabel)
	b.fa.addAntecedent(preLoopLabel, b.currentFlow)
	b.currentFlow = b.finishFlowLabel(postLoopLabel)
}

func (b *Binder) bindIfStatement(node NodeIndex) {
	stmt := b.a.AsIfStatement(node)
	thenLabel := b.createBranchLabel()
	elseLabel := b.createBranchLabel()
	postIfLabel := b.createBranchLabel()
	b.bindCondition(stmt.Expression, thenLabel, elseLabel)
	b.currentFlow = b.finishFlowLabel(thenLabel)
	b.bind(stmt.ThenStatement)
	b.fa.addAntecedent(postIfLabel, b.currentFlow)
	b.currentFlow = b.finishFlowLabel(elseLabel)
	b.bind(stmt.ElseStatement)
	b.fa.addAntecedent(postIfLabel, b.currentFlow)
	b.currentFlow = b.finishFlowLabel(postIfLabel)
}

func (b *Binder) bindReturnStatement(node NodeIndex) {
	b.bind(b.a.AsReturnStatement(node).Expression)
	if b.currentReturnTarget != 0 {
		b.fa.addAntecedent(b.currentReturnTarget, b.currentFlow)
	}
	b.currentFlow = b.unreachableFlow
	b.hasExplicitReturn = true
	b.hasFlowEffects = true
}

func (b *Binder) bindThrowStatement(node NodeIndex) {
	b.bind(b.a.AsThrowStatement(node).Expression)
	b.currentFlow = b.unreachableFlow
	b.hasFlowEffects = true
}

func (b *Binder) bindBreakStatement(node NodeIndex) {
	b.bindBreakOrContinueStatement(b.a.AsBreakStatement(node).Label, b.currentBreakTarget, (*activeLabel).BreakTarget)
}

func (b *Binder) bindContinueStatement(node NodeIndex) {
	b.bindBreakOrContinueStatement(b.a.AsContinueStatement(node).Label, b.currentContinueTarget, (*activeLabel).ContinueTarget)
}

func (b *Binder) bindBreakOrContinueStatement(label NodeIndex, currentTarget FlowIndex, getTarget func(*activeLabel) FlowIndex) {
	b.bind(label)
	if label != 0 {
		active := b.findActiveLabel(b.a.AsIdentifier(label).Text)
		if active != nil {
			active.referenced = true
			b.bindBreakOrContinueFlow(getTarget(active))
		}
	} else {
		b.bindBreakOrContinueFlow(currentTarget)
	}
}

func (b *Binder) findActiveLabel(name StrIndex) *activeLabel {
	for label := b.activeLabelList; label != nil; label = label.next {
		if label.name == name {
			return label
		}
	}
	return nil
}

func (b *Binder) bindBreakOrContinueFlow(flowLabel FlowIndex) {
	if flowLabel != 0 {
		b.fa.addAntecedent(flowLabel, b.currentFlow)
		b.currentFlow = b.unreachableFlow
		b.hasFlowEffects = true
	}
}

func (b *Binder) bindTryStatement(node NodeIndex) {
	stmt := b.a.AsTryStatement(node)
	saveReturnTarget := b.currentReturnTarget
	saveExceptionTarget := b.currentExceptionTarget
	normalExitLabel := b.createBranchLabel()
	returnLabel := b.createBranchLabel()
	exceptionLabel := b.createBranchLabel()
	if stmt.FinallyBlock != 0 {
		b.currentReturnTarget = returnLabel
	}
	b.fa.addAntecedent(exceptionLabel, b.currentFlow)
	b.currentExceptionTarget = exceptionLabel
	b.bind(stmt.TryBlock)
	b.fa.addAntecedent(normalExitLabel, b.currentFlow)
	if stmt.CatchClause != 0 {
		b.currentFlow = b.finishFlowLabel(exceptionLabel)
		exceptionLabel = b.createBranchLabel()
		b.fa.addAntecedent(exceptionLabel, b.currentFlow)
		b.currentExceptionTarget = exceptionLabel
		b.bind(stmt.CatchClause)
		b.fa.addAntecedent(normalExitLabel, b.currentFlow)
	}
	b.currentReturnTarget = saveReturnTarget
	b.currentExceptionTarget = saveExceptionTarget
	if stmt.FinallyBlock != 0 {
		finallyLabel := b.createBranchLabel()
		b.fa.Flows[finallyLabel].Antecedents = b.fa.combineFlowLists(b.fa.Flows[normalExitLabel].Antecedents,
			b.fa.combineFlowLists(b.fa.Flows[exceptionLabel].Antecedents, b.fa.Flows[returnLabel].Antecedents))
		b.currentFlow = finallyLabel
		b.bind(stmt.FinallyBlock)
		if b.fa.Flows[b.currentFlow].Flags&ast.FlowFlagsUnreachable != 0 {
			b.currentFlow = b.unreachableFlow
		} else {
			if b.currentReturnTarget != 0 && b.fa.Flows[returnLabel].Antecedents != 0 {
				b.fa.addAntecedent(b.currentReturnTarget, b.createReduceLabel(finallyLabel, b.fa.Flows[returnLabel].Antecedents, b.currentFlow))
			}
			if b.currentExceptionTarget != 0 && b.fa.Flows[exceptionLabel].Antecedents != 0 {
				b.fa.addAntecedent(b.currentExceptionTarget, b.createReduceLabel(finallyLabel, b.fa.Flows[exceptionLabel].Antecedents, b.currentFlow))
			}
			if b.fa.Flows[normalExitLabel].Antecedents != 0 {
				b.currentFlow = b.createReduceLabel(finallyLabel, b.fa.Flows[normalExitLabel].Antecedents, b.currentFlow)
			} else {
				b.currentFlow = b.unreachableFlow
			}
		}
	} else {
		b.currentFlow = b.finishFlowLabel(normalExitLabel)
	}
}

func (b *Binder) bindSwitchStatement(node NodeIndex) {
	stmt := b.a.AsSwitchStatement(node)
	postSwitchLabel := b.createBranchLabel()
	b.bind(stmt.Expression)
	saveBreakTarget := b.currentBreakTarget
	savePreSwitchCaseFlow := b.preSwitchCaseFlow
	b.currentBreakTarget = postSwitchLabel
	b.preSwitchCaseFlow = b.currentFlow
	b.bind(stmt.CaseBlock)
	b.fa.addAntecedent(postSwitchLabel, b.currentFlow)
	clauses := b.a.ListNodes(b.a.AsCaseBlock(stmt.CaseBlock).Clauses)
	hasDefault := core.Some(clauses, func(c NodeIndex) bool {
		return b.a.Kind(c) == ast.KindDefaultClause
	})
	if !hasDefault {
		b.fa.addAntecedent(postSwitchLabel, b.createFlowSwitchClause(b.preSwitchCaseFlow, node, 0, 0))
	}
	b.currentBreakTarget = saveBreakTarget
	b.preSwitchCaseFlow = savePreSwitchCaseFlow
	b.currentFlow = b.finishFlowLabel(postSwitchLabel)
}

func (b *Binder) bindCaseBlock(node NodeIndex) {
	switchStatement := b.a.Parent(node)
	clauses := b.a.ListNodes(b.a.AsCaseBlock(node).Clauses)
	switchExpr := b.a.AsSwitchStatement(switchStatement).Expression
	isNarrowingSwitch := b.a.Kind(switchExpr) == ast.KindTrueKeyword || b.isNarrowingExpression(switchExpr)
	fallthroughFlow := b.unreachableFlow
	for i := 0; i < len(clauses); i++ {
		clauseStart := i
		for len(b.a.ListNodes(b.a.AsCaseOrDefaultClause(clauses[i]).Statements)) == 0 && i+1 < len(clauses) {
			if fallthroughFlow == b.unreachableFlow {
				b.currentFlow = b.preSwitchCaseFlow
			}
			b.bind(clauses[i])
			i++
		}
		preCaseLabel := b.createBranchLabel()
		preCaseFlow := b.preSwitchCaseFlow
		if isNarrowingSwitch {
			preCaseFlow = b.createFlowSwitchClause(b.preSwitchCaseFlow, switchStatement, clauseStart, i+1)
		}
		b.fa.addAntecedent(preCaseLabel, preCaseFlow)
		b.fa.addAntecedent(preCaseLabel, fallthroughFlow)
		b.currentFlow = b.finishFlowLabel(preCaseLabel)
		clause := clauses[i]
		b.bind(clause)
		fallthroughFlow = b.currentFlow
		if b.fa.Flows[b.currentFlow].Flags&ast.FlowFlagsUnreachable == 0 && i != len(clauses)-1 {
			b.fa.FallthroughFlow[clause] = b.currentFlow
		}
	}
}

func (b *Binder) bindCaseOrDefaultClause(node NodeIndex) {
	clause := b.a.AsCaseOrDefaultClause(node)
	if clause.Expression != 0 {
		saveCurrentFlow := b.currentFlow
		b.currentFlow = b.preSwitchCaseFlow
		b.bind(clause.Expression)
		b.currentFlow = saveCurrentFlow
	}
	b.bindEach(b.a.ListNodes(clause.Statements))
}

func (b *Binder) bindExpressionStatement(node NodeIndex) {
	stmt := b.a.AsExpressionStatement(node)
	b.bind(stmt.Expression)
	b.maybeBindExpressionFlowIfCall(stmt.Expression)
}

func (b *Binder) maybeBindExpressionFlowIfCall(node NodeIndex) {
	if b.a.Kind(node) == ast.KindCallExpression {
		expr := b.a.AsCallExpression(node).Expression
		if b.a.Kind(expr) != ast.KindSuperKeyword && b.isDottedName(expr) {
			b.currentFlow = b.createFlowCall(b.currentFlow, node)
		}
	}
}

func (b *Binder) bindLabeledStatement(node NodeIndex) {
	stmt := b.a.AsLabeledStatement(node)
	postStatementLabel := b.createBranchLabel()
	b.activeLabelList = &activeLabel{
		next:           b.activeLabelList,
		name:           b.a.AsIdentifier(stmt.Label).Text,
		breakTarget:    postStatementLabel,
		continueTarget: 0,
		referenced:     false,
	}
	b.bind(stmt.Label)
	b.bind(stmt.Statement)
	if !b.activeLabelList.referenced {
		b.a.Headers[stmt.Label].Flags |= ast.NodeFlagsUnreachable
	}
	b.activeLabelList = b.activeLabelList.next
	b.fa.addAntecedent(postStatementLabel, b.currentFlow)
	b.currentFlow = b.finishFlowLabel(postStatementLabel)
}

func (b *Binder) bindPrefixUnaryExpressionFlow(node NodeIndex) {
	expr := b.a.AsPrefixUnaryExpression(node)
	if expr.Operator == ast.KindExclamationToken {
		saveTrueTarget := b.currentTrueTarget
		b.currentTrueTarget = b.currentFalseTarget
		b.currentFalseTarget = saveTrueTarget
		b.bindEachChild(node)
		b.currentFalseTarget = b.currentTrueTarget
		b.currentTrueTarget = saveTrueTarget
	} else {
		b.bindEachChild(node)
		if expr.Operator == ast.KindPlusPlusToken || expr.Operator == ast.KindMinusMinusToken {
			b.bindAssignmentTargetFlow(expr.Operand)
		}
	}
}

func (b *Binder) bindPostfixUnaryExpressionFlow(node NodeIndex) {
	expr := b.a.AsPostfixUnaryExpression(node)
	b.bindEachChild(node)
	if expr.Operator == ast.KindPlusPlusToken || expr.Operator == ast.KindMinusMinusToken {
		b.bindAssignmentTargetFlow(expr.Operand)
	}
}

func (b *Binder) bindDestructuringAssignmentFlow(node NodeIndex) {
	expr := b.a.AsBinaryExpression(node)
	if b.inAssignmentPattern {
		b.inAssignmentPattern = false
		b.bind(expr.OperatorToken)
		b.bind(expr.Right)
		b.inAssignmentPattern = true
		b.bind(expr.Left)
		b.bind(expr.Type)
	} else {
		b.inAssignmentPattern = true
		b.bind(expr.Left)
		b.bind(expr.Type)
		b.inAssignmentPattern = false
		b.bind(expr.OperatorToken)
		b.bind(expr.Right)
	}
	b.bindAssignmentTargetFlow(expr.Left)
}

func (b *Binder) bindBinaryExpressionFlow(node NodeIndex) {
	expr := b.a.AsBinaryExpression(node)
	operator := b.a.Kind(expr.OperatorToken)
	if ast.IsLogicalOrCoalescingBinaryOperator(operator) || ast.IsLogicalOrCoalescingAssignmentOperator(operator) {
		if b.isTopLevelLogicalExpression(node) {
			postExpressionLabel := b.createBranchLabel()
			saveCurrentFlow := b.currentFlow
			saveHasFlowEffects := b.hasFlowEffects
			b.hasFlowEffects = false
			b.bindLogicalLikeExpression(node, postExpressionLabel, postExpressionLabel)
			if b.hasFlowEffects {
				b.currentFlow = b.finishFlowLabel(postExpressionLabel)
			} else {
				b.currentFlow = saveCurrentFlow
			}
			b.hasFlowEffects = b.hasFlowEffects || saveHasFlowEffects
		} else {
			b.bindLogicalLikeExpression(node, b.currentTrueTarget, b.currentFalseTarget)
		}
	} else {
		b.bind(expr.Left)
		b.bind(expr.Type)
		if operator == ast.KindCommaToken {
			b.maybeBindExpressionFlowIfCall(expr.Left)
		}
		b.bind(expr.OperatorToken)
		b.bind(expr.Right)
		if operator == ast.KindCommaToken {
			b.maybeBindExpressionFlowIfCall(expr.Right)
		}
		if ast.IsAssignmentOperator(operator) && !b.isAssignmentTarget(node) {
			b.bindAssignmentTargetFlow(expr.Left)
			if operator == ast.KindEqualsToken && b.a.Kind(expr.Left) == ast.KindElementAccessExpression {
				elementAccess := b.a.AsElementAccessExpression(expr.Left)
				if b.isNarrowableOperand(elementAccess.Expression) {
					b.currentFlow = b.createFlowMutation(ast.FlowFlagsArrayMutation, b.currentFlow, node)
				}
			}
		}
	}
}

func (b *Binder) bindLogicalLikeExpression(node NodeIndex, trueTarget FlowIndex, falseTarget FlowIndex) {
	expr := b.a.AsBinaryExpression(node)
	preRightLabel := b.createBranchLabel()
	operator := b.a.Kind(expr.OperatorToken)
	if operator == ast.KindAmpersandAmpersandToken || operator == ast.KindAmpersandAmpersandEqualsToken {
		b.bindCondition(expr.Left, preRightLabel, falseTarget)
	} else {
		b.bindCondition(expr.Left, trueTarget, preRightLabel)
	}
	b.currentFlow = b.finishFlowLabel(preRightLabel)
	b.bind(expr.OperatorToken)
	if ast.IsLogicalOrCoalescingAssignmentOperator(operator) {
		b.doWithConditionalBranches((*Binder).bind, expr.Right, trueTarget, falseTarget)
		b.bindAssignmentTargetFlow(expr.Left)
		b.fa.addAntecedent(trueTarget, b.createFlowCondition(ast.FlowFlagsTrueCondition, b.currentFlow, node))
		b.fa.addAntecedent(falseTarget, b.createFlowCondition(ast.FlowFlagsFalseCondition, b.currentFlow, node))
	} else {
		b.bindCondition(expr.Right, trueTarget, falseTarget)
	}
}

func (b *Binder) bindDeleteExpressionFlow(node NodeIndex) {
	expr := b.a.AsDeleteExpression(node)
	b.bindEachChild(node)
	if b.a.Kind(expr.Expression) == ast.KindPropertyAccessExpression {
		b.bindAssignmentTargetFlow(expr.Expression)
	}
}

func (b *Binder) bindConditionalExpressionFlow(node NodeIndex) {
	expr := b.a.AsConditionalExpression(node)
	trueLabel := b.createBranchLabel()
	falseLabel := b.createBranchLabel()
	postExpressionLabel := b.createBranchLabel()
	saveCurrentFlow := b.currentFlow
	saveHasFlowEffects := b.hasFlowEffects
	b.hasFlowEffects = false
	b.bindCondition(expr.Condition, trueLabel, falseLabel)
	b.currentFlow = b.finishFlowLabel(trueLabel)
	b.bind(expr.QuestionToken)
	b.bind(expr.WhenTrue)
	b.fa.addAntecedent(postExpressionLabel, b.currentFlow)
	b.currentFlow = b.finishFlowLabel(falseLabel)
	b.bind(expr.ColonToken)
	b.bind(expr.WhenFalse)
	b.fa.addAntecedent(postExpressionLabel, b.currentFlow)
	if b.hasFlowEffects {
		b.currentFlow = b.finishFlowLabel(postExpressionLabel)
	} else {
		b.currentFlow = saveCurrentFlow
	}
	b.hasFlowEffects = b.hasFlowEffects || saveHasFlowEffects
}

func (b *Binder) bindVariableDeclarationFlow(node NodeIndex) {
	b.bindEachChild(node)
	if b.a.AsVariableDeclaration(node).Initializer != 0 || b.isForInOrOfStatementKind(b.a.Kind(b.a.Parent(b.a.Parent(node)))) {
		b.bindInitializedVariableFlow(node)
	}
}

func (b *Binder) isForInOrOfStatementKind(k ast.Kind) bool {
	return k == ast.KindForInStatement || k == ast.KindForOfStatement
}

func (b *Binder) bindInitializedVariableFlow(node NodeIndex) {
	var name NodeIndex
	switch b.a.Kind(node) {
	case ast.KindVariableDeclaration:
		name = b.a.AsVariableDeclaration(node).Name
	case ast.KindBindingElement:
		name = b.a.AsBindingElement(node).Name
	}
	if name != 0 && b.isBindingPattern(name) {
		for _, child := range b.a.ListNodes(b.a.AsBindingPattern(name).Elements) {
			b.bindInitializedVariableFlow(child)
		}
	} else {
		b.currentFlow = b.createFlowMutation(ast.FlowFlagsAssignment, b.currentFlow, node)
	}
}

func (b *Binder) bindAccessExpressionFlow(node NodeIndex) {
	if b.isOptionalChain(node) {
		b.bindOptionalChainFlow(node)
	} else {
		b.bindEachChild(node)
	}
}

func (b *Binder) bindOptionalChainFlow(node NodeIndex) {
	if b.isTopLevelLogicalExpression(node) {
		postExpressionLabel := b.createBranchLabel()
		saveCurrentFlow := b.currentFlow
		saveHasFlowEffects := b.hasFlowEffects
		b.bindOptionalChain(node, postExpressionLabel, postExpressionLabel)
		if b.hasFlowEffects {
			b.currentFlow = b.finishFlowLabel(postExpressionLabel)
		} else {
			b.currentFlow = saveCurrentFlow
		}
		b.hasFlowEffects = b.hasFlowEffects || saveHasFlowEffects
	} else {
		b.bindOptionalChain(node, b.currentTrueTarget, b.currentFalseTarget)
	}
}

func (b *Binder) bindOptionalChain(node NodeIndex, trueTarget FlowIndex, falseTarget FlowIndex) {
	var preChainLabel FlowIndex
	if b.isOptionalChainRoot(node) {
		preChainLabel = b.createBranchLabel()
	}
	b.bindOptionalExpression(b.expressionOf(node), core.IfElse(preChainLabel != 0, preChainLabel, trueTarget), falseTarget)
	if preChainLabel != 0 {
		b.currentFlow = b.finishFlowLabel(preChainLabel)
	}
	b.doWithConditionalBranches((*Binder).bindOptionalChainRest, node, trueTarget, falseTarget)
	if b.isOutermostOptionalChain(node) {
		b.fa.addAntecedent(trueTarget, b.createFlowCondition(ast.FlowFlagsTrueCondition, b.currentFlow, node))
		b.fa.addAntecedent(falseTarget, b.createFlowCondition(ast.FlowFlagsFalseCondition, b.currentFlow, node))
	}
}

func (b *Binder) bindOptionalExpression(node NodeIndex, trueTarget FlowIndex, falseTarget FlowIndex) {
	b.doWithConditionalBranches((*Binder).bind, node, trueTarget, falseTarget)
	if !b.isOptionalChain(node) || b.isOutermostOptionalChain(node) {
		b.fa.addAntecedent(trueTarget, b.createFlowCondition(ast.FlowFlagsTrueCondition, b.currentFlow, node))
		b.fa.addAntecedent(falseTarget, b.createFlowCondition(ast.FlowFlagsFalseCondition, b.currentFlow, node))
	}
}

func (b *Binder) bindOptionalChainRest(node NodeIndex) bool {
	switch b.a.Kind(node) {
	case ast.KindPropertyAccessExpression:
		p := b.a.AsPropertyAccessExpression(node)
		b.bind(p.QuestionDotToken)
		b.bind(p.Name)
	case ast.KindElementAccessExpression:
		e := b.a.AsElementAccessExpression(node)
		b.bind(e.QuestionDotToken)
		b.bind(e.ArgumentExpression)
	case ast.KindCallExpression:
		c := b.a.AsCallExpression(node)
		b.bind(c.QuestionDotToken)
		b.bindNodeList(c.TypeArguments)
		b.bindEach(b.a.ListNodes(c.Arguments))
	}
	return false
}

func (b *Binder) bindCallExpressionFlow(node NodeIndex) {
	call := b.a.AsCallExpression(node)
	if b.isOptionalChain(node) {
		b.bindOptionalChainFlow(node)
	} else {
		expr := b.skipParentheses(call.Expression)
		if k := b.a.Kind(expr); k == ast.KindFunctionExpression || k == ast.KindArrowFunction {
			b.bindNodeList(call.TypeArguments)
			b.bindEach(b.a.ListNodes(call.Arguments))
			b.bind(call.Expression)
		} else {
			b.bindEachChild(node)
			if b.a.Kind(call.Expression) == ast.KindSuperKeyword {
				b.currentFlow = b.createFlowCall(b.currentFlow, node)
			}
		}
	}
	if b.a.Kind(call.Expression) == ast.KindPropertyAccessExpression {
		access := b.a.AsPropertyAccessExpression(call.Expression)
		if b.a.Kind(access.Name) == ast.KindIdentifier && b.isNarrowableOperand(access.Expression) && b.isPushOrUnshiftIdentifier(access.Name) {
			b.currentFlow = b.createFlowMutation(ast.FlowFlagsArrayMutation, b.currentFlow, node)
		}
	}
}

func (b *Binder) bindNonNullExpressionFlow(node NodeIndex) {
	if b.isOptionalChain(node) {
		b.bindOptionalChainFlow(node)
	} else {
		b.bindEachChild(node)
	}
}

func (b *Binder) bindBindingElementFlow(node NodeIndex) {
	elem := b.a.AsBindingElement(node)
	b.bind(elem.DotDotDotToken)
	b.bind(elem.PropertyName)
	b.bindInitializer(elem.Initializer)
	b.bind(elem.Name)
}

func (b *Binder) bindParameterFlow(node NodeIndex) {
	param := b.a.AsParameterDeclaration(node)
	b.bindNodeList(param.Modifiers)
	b.bind(param.DotDotDotToken)
	b.bind(param.QuestionToken)
	b.bind(param.Type)
	b.bindInitializer(param.Initializer)
	b.bind(param.Name)
}

func (b *Binder) bindInitializer(node NodeIndex) {
	if node == 0 {
		return
	}
	entryFlow := b.currentFlow
	b.bind(node)
	if entryFlow == b.unreachableFlow || entryFlow == b.currentFlow {
		return
	}
	exitFlow := b.createBranchLabel()
	b.fa.addAntecedent(exitFlow, entryFlow)
	b.fa.addAntecedent(exitFlow, b.currentFlow)
	b.currentFlow = b.finishFlowLabel(exitFlow)
}

func (b *Binder) setReturnFlowNode(node NodeIndex, returnFlow FlowIndex) {
	switch b.a.Kind(node) {
	case ast.KindConstructor, ast.KindFunctionDeclaration, ast.KindFunctionExpression, ast.KindClassStaticBlockDeclaration:
		b.fa.ReturnFlow[node] = returnFlow
	}
}

// ── predicates (ports of binder.go locals and ast utilities) ───────────────

// hasFlowNodeData reports whether the AoS node type embeds FlowNodeBase
// (computed from _scripts/ast.json: definitions extending FlowNodeBase).
func (b *Binder) hasFlowNodeData(k ast.Kind) bool {
	switch k {
	case ast.KindArrowFunction, ast.KindBindingElement, ast.KindBlock, ast.KindBreakStatement,
		ast.KindClassDeclaration, ast.KindContinueStatement, ast.KindDebuggerStatement, ast.KindDoStatement,
		ast.KindElementAccessExpression, ast.KindEmptyStatement, ast.KindEnumDeclaration, ast.KindExportAssignment,
		ast.KindExportDeclaration, ast.KindExpressionStatement, ast.KindForInStatement,
		ast.KindForOfStatement, ast.KindForStatement, ast.KindFunctionDeclaration, ast.KindFunctionExpression,
		ast.KindGetAccessor, ast.KindIdentifier, ast.KindIfStatement, ast.KindImportDeclaration,
		ast.KindJSImportDeclaration, ast.KindImportEqualsDeclaration, ast.KindInterfaceDeclaration,
		ast.KindLabeledStatement, ast.KindMetaProperty, ast.KindMethodDeclaration, ast.KindMissingDeclaration,
		ast.KindModuleBlock, ast.KindModuleDeclaration, ast.KindNamespaceExportDeclaration, ast.KindNotEmittedStatement,
		ast.KindPropertyAccessExpression, ast.KindQualifiedName, ast.KindReturnStatement, ast.KindSetAccessor,
		ast.KindSwitchStatement, ast.KindThrowStatement, ast.KindTryStatement, ast.KindTypeAliasDeclaration,
		ast.KindJSTypeAliasDeclaration, ast.KindVariableStatement, ast.KindWhileStatement, ast.KindWithStatement,
		// KeywordExpression kinds
		ast.KindThisKeyword, ast.KindSuperKeyword, ast.KindNullKeyword, ast.KindTrueKeyword, ast.KindFalseKeyword,
		ast.KindImportKeyword:
		return true
	}
	return false
}

func (b *Binder) expressionOf(node NodeIndex) NodeIndex {
	switch b.a.Kind(node) {
	case ast.KindPropertyAccessExpression:
		return b.a.AsPropertyAccessExpression(node).Expression
	case ast.KindElementAccessExpression:
		return b.a.AsElementAccessExpression(node).Expression
	case ast.KindCallExpression:
		return b.a.AsCallExpression(node).Expression
	case ast.KindNonNullExpression:
		return b.a.AsNonNullExpression(node).Expression
	case ast.KindParenthesizedExpression:
		return b.a.AsParenthesizedExpression(node).Expression
	case ast.KindTypeOfExpression:
		return b.a.AsTypeOfExpression(node).Expression
	}
	return 0
}

func (b *Binder) skipParentheses(node NodeIndex) NodeIndex {
	for b.a.Kind(node) == ast.KindParenthesizedExpression {
		node = b.a.AsParenthesizedExpression(node).Expression
	}
	return node
}

func (b *Binder) isOptionalChain(node NodeIndex) bool {
	if b.a.Flags(node)&ast.NodeFlagsOptionalChain != 0 {
		switch b.a.Kind(node) {
		case ast.KindPropertyAccessExpression, ast.KindElementAccessExpression, ast.KindCallExpression, ast.KindNonNullExpression:
			return true
		}
	}
	return false
}

func (b *Binder) questionDotTokenOf(node NodeIndex) NodeIndex {
	switch b.a.Kind(node) {
	case ast.KindPropertyAccessExpression:
		return b.a.AsPropertyAccessExpression(node).QuestionDotToken
	case ast.KindElementAccessExpression:
		return b.a.AsElementAccessExpression(node).QuestionDotToken
	case ast.KindCallExpression:
		return b.a.AsCallExpression(node).QuestionDotToken
	}
	return 0
}

func (b *Binder) isOptionalChainRoot(node NodeIndex) bool {
	return b.isOptionalChain(node) && b.a.Kind(node) != ast.KindNonNullExpression && b.questionDotTokenOf(node) != 0
}

func (b *Binder) isOutermostOptionalChain(node NodeIndex) bool {
	parent := b.a.Parent(node)
	return !b.isOptionalChain(parent) ||
		b.isOptionalChainRoot(parent) ||
		node != b.expressionOf(parent)
}

func (b *Binder) isExpressionOfOptionalChainRoot(node NodeIndex) bool {
	parent := b.a.Parent(node)
	return parent != 0 && b.isOptionalChainRoot(parent) && b.expressionOf(parent) == node
}

func (b *Binder) isNullishCoalesce(node NodeIndex) bool {
	return node != 0 && b.a.Kind(node) == ast.KindBinaryExpression &&
		b.a.Kind(b.a.AsBinaryExpression(node).OperatorToken) == ast.KindQuestionQuestionToken
}

func (b *Binder) isLogicalAssignmentExpression(node NodeIndex) bool {
	node = b.skipParentheses(node)
	return b.a.Kind(node) == ast.KindBinaryExpression &&
		ast.IsLogicalOrCoalescingAssignmentOperator(b.a.Kind(b.a.AsBinaryExpression(node).OperatorToken))
}

func (b *Binder) isLogicalExpression(node NodeIndex) bool {
	for {
		switch b.a.Kind(node) {
		case ast.KindParenthesizedExpression:
			node = b.a.AsParenthesizedExpression(node).Expression
		case ast.KindPrefixUnaryExpression:
			if b.a.AsPrefixUnaryExpression(node).Operator == ast.KindExclamationToken {
				node = b.a.AsPrefixUnaryExpression(node).Operand
				continue
			}
			return false
		default:
			return b.a.Kind(node) == ast.KindBinaryExpression &&
				ast.IsLogicalOrCoalescingBinaryOperator(b.a.Kind(b.a.AsBinaryExpression(node).OperatorToken))
		}
	}
}

func (b *Binder) isStatementCondition(node NodeIndex) bool {
	parent := b.a.Parent(node)
	switch b.a.Kind(parent) {
	case ast.KindIfStatement:
		return b.a.AsIfStatement(parent).Expression == node
	case ast.KindWhileStatement:
		return b.a.AsWhileStatement(parent).Expression == node
	case ast.KindDoStatement:
		return b.a.AsDoStatement(parent).Expression == node
	case ast.KindForStatement:
		return b.a.AsForStatement(parent).Condition == node
	case ast.KindConditionalExpression:
		return b.a.AsConditionalExpression(parent).Condition == node
	}
	return false
}

func (b *Binder) isTopLevelLogicalExpression(node NodeIndex) bool {
	for {
		parent := b.a.Parent(node)
		if b.a.Kind(parent) == ast.KindParenthesizedExpression ||
			b.a.Kind(parent) == ast.KindPrefixUnaryExpression && b.a.AsPrefixUnaryExpression(parent).Operator == ast.KindExclamationToken {
			node = parent
			continue
		}
		break
	}
	parent := b.a.Parent(node)
	return !b.isStatementCondition(node) && !b.isLogicalExpression(parent) &&
		!(b.isOptionalChain(parent) && b.expressionOf(parent) == node)
}

func (b *Binder) isDestructuringAssignment(node NodeIndex) bool {
	// ast.IsAssignmentExpression(node, true): binary, operator '=', left is LHS expression.
	if b.a.Kind(node) != ast.KindBinaryExpression {
		return false
	}
	expr := b.a.AsBinaryExpression(node)
	if b.a.Kind(expr.OperatorToken) != ast.KindEqualsToken || !b.isLeftHandSideExpression(expr.Left) {
		return false
	}
	k := b.a.Kind(expr.Left)
	return k == ast.KindObjectLiteralExpression || k == ast.KindArrayLiteralExpression
}

func (b *Binder) isLeftHandSideExpression(node NodeIndex) bool {
	switch b.a.Kind(node) {
	case ast.KindPropertyAccessExpression, ast.KindElementAccessExpression, ast.KindNewExpression, ast.KindCallExpression,
		ast.KindJsxElement, ast.KindJsxSelfClosingElement, ast.KindJsxFragment, ast.KindTaggedTemplateExpression, ast.KindArrayLiteralExpression,
		ast.KindParenthesizedExpression, ast.KindObjectLiteralExpression, ast.KindClassExpression, ast.KindFunctionExpression, ast.KindIdentifier,
		ast.KindPrivateIdentifier, ast.KindRegularExpressionLiteral, ast.KindNumericLiteral, ast.KindBigIntLiteral, ast.KindStringLiteral,
		ast.KindNoSubstitutionTemplateLiteral, ast.KindTemplateExpression, ast.KindFalseKeyword, ast.KindNullKeyword, ast.KindThisKeyword,
		ast.KindTrueKeyword, ast.KindSuperKeyword, ast.KindNonNullExpression, ast.KindExpressionWithTypeArguments, ast.KindMetaProperty,
		ast.KindImportKeyword, ast.KindMissingDeclaration:
		return true
	}
	return false
}

// isAssignmentTarget ports ast.GetAssignmentTarget != nil.
func (b *Binder) isAssignmentTarget(node NodeIndex) bool {
	for {
		parent := b.a.Parent(node)
		switch b.a.Kind(parent) {
		case ast.KindBinaryExpression:
			be := b.a.AsBinaryExpression(parent)
			return ast.IsAssignmentOperator(b.a.Kind(be.OperatorToken)) && be.Left == node
		case ast.KindPrefixUnaryExpression:
			op := b.a.AsPrefixUnaryExpression(parent).Operator
			return op == ast.KindPlusPlusToken || op == ast.KindMinusMinusToken
		case ast.KindPostfixUnaryExpression:
			op := b.a.AsPostfixUnaryExpression(parent).Operator
			return op == ast.KindPlusPlusToken || op == ast.KindMinusMinusToken
		case ast.KindForInStatement, ast.KindForOfStatement:
			return b.a.AsForInOrOfStatement(parent).Initializer == node
		case ast.KindParenthesizedExpression, ast.KindArrayLiteralExpression, ast.KindSpreadElement, ast.KindNonNullExpression:
			node = parent
		case ast.KindSpreadAssignment:
			node = b.a.Parent(parent)
		case ast.KindShorthandPropertyAssignment:
			if b.a.AsShorthandPropertyAssignment(parent).Name != node {
				return false
			}
			node = b.a.Parent(parent)
		case ast.KindPropertyAssignment:
			if b.a.AsPropertyAssignment(parent).Name == node {
				return false
			}
			node = b.a.Parent(parent)
		default:
			return false
		}
	}
}

func (b *Binder) isDottedName(node NodeIndex) bool {
	switch b.a.Kind(node) {
	case ast.KindIdentifier, ast.KindThisKeyword, ast.KindSuperKeyword, ast.KindMetaProperty:
		return true
	case ast.KindPropertyAccessExpression:
		return b.isDottedName(b.a.AsPropertyAccessExpression(node).Expression)
	case ast.KindParenthesizedExpression:
		return b.isDottedName(b.a.AsParenthesizedExpression(node).Expression)
	}
	return false
}

func (b *Binder) isPushOrUnshiftIdentifier(node NodeIndex) bool {
	text := b.a.String(b.a.AsIdentifier(node).Text)
	return text == "push" || text == "unshift"
}

func (b *Binder) isPartOfTypeQuery(node NodeIndex) bool {
	for b.a.Kind(node) == ast.KindQualifiedName || b.a.Kind(node) == ast.KindIdentifier {
		node = b.a.Parent(node)
	}
	return b.a.Kind(node) == ast.KindTypeQuery
}

func (b *Binder) isStringOrNumericLiteralLike(node NodeIndex) bool {
	switch b.a.Kind(node) {
	case ast.KindStringLiteral, ast.KindNoSubstitutionTemplateLiteral, ast.KindNumericLiteral:
		return true
	}
	return false
}

func (b *Binder) isBooleanLiteral(node NodeIndex) bool {
	k := b.a.Kind(node)
	return k == ast.KindTrueKeyword || k == ast.KindFalseKeyword
}

func (b *Binder) isStringLiteralLike(node NodeIndex) bool {
	k := b.a.Kind(node)
	return k == ast.KindStringLiteral || k == ast.KindNoSubstitutionTemplateLiteral
}

// ── narrowing predicates (ports of binder.go isNarrowing*) ─────────────────

func (b *Binder) isNarrowingExpression(expr NodeIndex) bool {
	switch b.a.Kind(expr) {
	case ast.KindIdentifier, ast.KindThisKeyword:
		return true
	case ast.KindPropertyAccessExpression, ast.KindElementAccessExpression:
		return b.containsNarrowableReference(expr)
	case ast.KindCallExpression:
		return b.hasNarrowableArgument(expr)
	case ast.KindParenthesizedExpression, ast.KindNonNullExpression, ast.KindTypeOfExpression:
		return b.isNarrowingExpression(b.expressionOf(expr))
	case ast.KindBinaryExpression:
		return b.isNarrowingBinaryExpression(expr)
	case ast.KindPrefixUnaryExpression:
		return b.a.AsPrefixUnaryExpression(expr).Operator == ast.KindExclamationToken && b.isNarrowingExpression(b.a.AsPrefixUnaryExpression(expr).Operand)
	}
	return false
}

func (b *Binder) containsNarrowableReference(expr NodeIndex) bool {
	if b.isNarrowableReference(expr) {
		return true
	}
	if b.a.Flags(expr)&ast.NodeFlagsOptionalChain != 0 {
		switch b.a.Kind(expr) {
		case ast.KindPropertyAccessExpression, ast.KindElementAccessExpression, ast.KindCallExpression, ast.KindNonNullExpression:
			return b.containsNarrowableReference(b.expressionOf(expr))
		}
	}
	return false
}

func (b *Binder) isNarrowableReference(node NodeIndex) bool {
	switch b.a.Kind(node) {
	case ast.KindIdentifier, ast.KindThisKeyword, ast.KindSuperKeyword, ast.KindMetaProperty:
		return true
	case ast.KindPropertyAccessExpression, ast.KindParenthesizedExpression, ast.KindNonNullExpression:
		return b.isNarrowableReference(b.expressionOf(node))
	case ast.KindElementAccessExpression:
		expr := b.a.AsElementAccessExpression(node)
		return b.isStringOrNumericLiteralLike(expr.ArgumentExpression) ||
			b.isEntityNameExpression(expr.ArgumentExpression) && b.isNarrowableReference(expr.Expression)
	case ast.KindBinaryExpression:
		expr := b.a.AsBinaryExpression(node)
		return b.a.Kind(expr.OperatorToken) == ast.KindCommaToken && b.isNarrowableReference(expr.Right) ||
			ast.IsAssignmentOperator(b.a.Kind(expr.OperatorToken)) && b.isLeftHandSideExpression(expr.Left)
	}
	return false
}

func (b *Binder) hasNarrowableArgument(expr NodeIndex) bool {
	call := b.a.AsCallExpression(expr)
	for _, argument := range b.a.ListNodes(call.Arguments) {
		if b.containsNarrowableReference(argument) {
			return true
		}
	}
	if b.a.Kind(call.Expression) == ast.KindPropertyAccessExpression {
		if b.containsNarrowableReference(b.a.AsPropertyAccessExpression(call.Expression).Expression) {
			return true
		}
	}
	return false
}

func (b *Binder) isNarrowingBinaryExpression(node NodeIndex) bool {
	expr := b.a.AsBinaryExpression(node)
	switch b.a.Kind(expr.OperatorToken) {
	case ast.KindEqualsToken, ast.KindBarBarEqualsToken, ast.KindAmpersandAmpersandEqualsToken, ast.KindQuestionQuestionEqualsToken:
		return b.containsNarrowableReference(expr.Left)
	case ast.KindEqualsEqualsToken, ast.KindExclamationEqualsToken, ast.KindEqualsEqualsEqualsToken, ast.KindExclamationEqualsEqualsToken:
		left := b.skipParentheses(expr.Left)
		right := b.skipParentheses(expr.Right)
		return b.isNarrowableOperand(left) || b.isNarrowableOperand(right) ||
			b.isNarrowingTypeOfOperands(right, left) || b.isNarrowingTypeOfOperands(left, right) ||
			(b.isBooleanLiteral(right) && b.isNarrowingExpression(left) || b.isBooleanLiteral(left) && b.isNarrowingExpression(right))
	case ast.KindInstanceOfKeyword:
		return b.isNarrowableOperand(expr.Left)
	case ast.KindInKeyword:
		return b.isNarrowingExpression(expr.Right)
	case ast.KindCommaToken:
		return b.isNarrowingExpression(expr.Right)
	}
	return false
}

func (b *Binder) isNarrowableOperand(expr NodeIndex) bool {
	switch b.a.Kind(expr) {
	case ast.KindParenthesizedExpression:
		return b.isNarrowableOperand(b.a.AsParenthesizedExpression(expr).Expression)
	case ast.KindBinaryExpression:
		binary := b.a.AsBinaryExpression(expr)
		switch b.a.Kind(binary.OperatorToken) {
		case ast.KindEqualsToken:
			return b.isNarrowableOperand(binary.Left)
		case ast.KindCommaToken:
			return b.isNarrowableOperand(binary.Right)
		}
	}
	return b.containsNarrowableReference(expr)
}

func (b *Binder) isNarrowingTypeOfOperands(expr1 NodeIndex, expr2 NodeIndex) bool {
	return b.a.Kind(expr1) == ast.KindTypeOfExpression && b.isNarrowableOperand(b.a.AsTypeOfExpression(expr1).Expression) && b.isStringLiteralLike(expr2)
}

// ── container-related predicates ────────────────────────────────────────────

func (b *Binder) isObjectLiteralOrClassExpressionMethodOrAccessor(node NodeIndex) bool {
	kind := b.a.Kind(node)
	if kind != ast.KindMethodDeclaration && kind != ast.KindGetAccessor && kind != ast.KindSetAccessor {
		return false
	}
	pk := b.a.Kind(b.a.Parent(node))
	return pk == ast.KindObjectLiteralExpression || pk == ast.KindClassExpression
}

// getImmediatelyInvokedFunctionExpression ports the ast utility.
func (b *Binder) getImmediatelyInvokedFunctionExpression(fn NodeIndex) NodeIndex {
	k := b.a.Kind(fn)
	if k == ast.KindFunctionExpression || k == ast.KindArrowFunction {
		prev := fn
		parent := b.a.Parent(fn)
		for b.a.Kind(parent) == ast.KindParenthesizedExpression {
			prev = parent
			parent = b.a.Parent(parent)
		}
		if b.a.Kind(parent) == ast.KindCallExpression && b.a.AsCallExpression(parent).Expression == prev {
			return parent
		}
	}
	return 0
}

func (b *Binder) isGeneratorFunctionExpression(node NodeIndex) bool {
	return b.a.Kind(node) == ast.KindFunctionExpression && b.a.AsFunctionExpression(node).AsteriskToken != 0
}

// bodyAndAsteriskOf returns the Body and AsteriskToken for function-like
// kinds carrying a body (FunctionLikeWithBodyBase embedders).
func (b *Binder) bodyAndAsteriskOf(node NodeIndex) (body NodeIndex, asterisk NodeIndex, ok bool) {
	switch b.a.Kind(node) {
	case ast.KindFunctionDeclaration:
		d := b.a.AsFunctionDeclaration(node)
		return d.Body, d.AsteriskToken, true
	case ast.KindFunctionExpression:
		d := b.a.AsFunctionExpression(node)
		return d.Body, d.AsteriskToken, true
	case ast.KindArrowFunction:
		return b.a.AsArrowFunction(node).Body, 0, true
	case ast.KindMethodDeclaration:
		d := b.a.AsMethodDeclaration(node)
		return d.Body, d.AsteriskToken, true
	case ast.KindConstructor:
		return b.a.AsConstructorDeclaration(node).Body, 0, true
	case ast.KindGetAccessor:
		return b.a.AsGetAccessorDeclaration(node).Body, 0, true
	case ast.KindSetAccessor:
		return b.a.AsSetAccessorDeclaration(node).Body, 0, true
		// Note: ClassStaticBlockDeclaration has a Body field but does NOT embed
		// BodyBase in the AoS AST, so BodyData() is nil there and it never gets
		// an EndFlowNode. Mirror that by excluding it here.
	}
	return 0, 0, false
}

func (b *Binder) nodeIsPresent(node NodeIndex) bool {
	if node == 0 {
		return false
	}
	loc := b.a.Loc(node)
	return !(loc.Pos() == loc.End() && loc.Pos() >= 0 && b.a.Kind(node) != ast.KindEndOfFile)
}

func (b *Binder) isAsyncFunction(node NodeIndex) bool {
	switch b.a.Kind(node) {
	case ast.KindFunctionDeclaration, ast.KindFunctionExpression, ast.KindArrowFunction, ast.KindMethodDeclaration:
		body, asterisk, _ := b.bodyAndAsteriskOf(node)
		return body != 0 && asterisk == 0 && b.hasSyntacticModifier(node, ast.ModifierFlagsAsync)
	}
	return false
}

// isPotentiallyExecutableNode ports the ast utility (for unreachable marking).
func (b *Binder) isPotentiallyExecutableNode(node NodeIndex) bool {
	k := b.a.Kind(node)
	if ast.KindFirstStatement <= k && k <= ast.KindLastStatement {
		if k == ast.KindVariableStatement {
			declarationList := b.a.AsVariableStatement(node).DeclarationList
			if b.getCombinedNodeFlags(declarationList)&ast.NodeFlagsBlockScoped != 0 {
				return true
			}
			for _, d := range b.a.ListNodes(b.a.AsVariableDeclarationList(declarationList).Declarations) {
				if b.a.AsVariableDeclaration(d).Initializer != 0 {
					return true
				}
			}
			return false
		}
		return true
	}
	return k == ast.KindClassDeclaration || k == ast.KindEnumDeclaration || k == ast.KindModuleDeclaration
}
