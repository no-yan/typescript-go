package astsoa

// exprnarrow.go ports the narrowType family from checker/flow.go. Slice A
// covers truthiness, assignment, optionality, aliased &&/||/!, and
// boolean-literal comparisons; the equality/typeof/discriminant arms
// (slice B) and switch/instanceof/in arms (slice C) currently resolve to
// Unsupported markers, but only when the analyzed condition actually
// involves the reference — uninvolved conditions pass through unchanged,
// exactly like the oracle.

import (
	"github.com/microsoft/typescript-go/internal/ast"
	"github.com/microsoft/typescript-go/internal/checker"
)

// narrowType mirrors checker.narrowType. Unsupported markers propagate to
// the caller (never silently degrade to "no narrowing").
func (ec *ExprChecker) narrowType(f *flowState, t TypeIndex, expr NodeIndex, assumeTrue bool) TypeIndex {
	ta := ec.arena()
	a := ec.tr.fileArena(f.aid)
	if _, bad := ta.IsUnsupported(t); bad {
		return t
	}
	if ec.isExpressionOfOptionalChainRoot(f.aid, expr) || ec.isNullishCoalescingLeft(f.aid, expr) {
		return ec.narrowTypeByOptionality(f, t, expr, assumeTrue)
	}
	switch a.Kind(expr) {
	case ast.KindIdentifier:
		// Inline up to five levels of aliased conditions declared as const.
		if ec.inlineLevel < 5 {
			match, ok := ec.isMatchingReference(f.aid, f.reference, expr)
			if !ok {
				return ta.Unsupported("flow:matching-reference")
			}
			if !match {
				sym := ec.resolvedRef(f.aid, expr)
				if sym.Sym != 0 && ec.isConstantVariableRef(sym) {
					decl := ec.valueDeclOf(sym)
					da := ec.tr.fileArena(decl.Arena)
					if decl.Node != 0 && decl.Arena == f.aid && da.Kind(decl.Node) == ast.KindVariableDeclaration {
						vd := da.AsVariableDeclaration(decl.Node)
						if vd.Type == 0 && vd.Initializer != 0 {
							constRef, ok := ec.isConstantReference(f.aid, f.reference)
							if !ok {
								return ta.Unsupported("flow:constant-reference")
							}
							if constRef {
								ec.inlineLevel++
								result := ec.narrowType(f, t, vd.Initializer, assumeTrue)
								ec.inlineLevel--
								return result
							}
						}
					}
				}
			}
		}
		return ec.narrowTypeByTruthiness(f, t, expr, assumeTrue)
	case ast.KindThisKeyword, ast.KindSuperKeyword, ast.KindPropertyAccessExpression, ast.KindElementAccessExpression:
		return ec.narrowTypeByTruthiness(f, t, expr, assumeTrue)
	case ast.KindCallExpression:
		return ec.narrowTypeByCallExpression(f, t, expr, assumeTrue)
	case ast.KindParenthesizedExpression:
		return ec.narrowType(f, t, a.AsParenthesizedExpression(expr).Expression, assumeTrue)
	case ast.KindNonNullExpression:
		return ec.narrowType(f, t, a.AsNonNullExpression(expr).Expression, assumeTrue)
	case ast.KindSatisfiesExpression:
		return ec.narrowType(f, t, a.AsSatisfiesExpression(expr).Expression, assumeTrue)
	case ast.KindBinaryExpression:
		return ec.narrowTypeByBinaryExpression(f, t, expr, assumeTrue)
	case ast.KindPrefixUnaryExpression:
		if a.AsPrefixUnaryExpression(expr).Operator == ast.KindExclamationToken {
			return ec.narrowType(f, t, a.AsPrefixUnaryExpression(expr).Operand, !assumeTrue)
		}
	}
	return t
}

// isExpressionOfOptionalChainRoot mirrors ast.IsExpressionOfOptionalChainRoot.
func (ec *ExprChecker) isExpressionOfOptionalChainRoot(aid ArenaId, expr NodeIndex) bool {
	a := ec.tr.fileArena(aid)
	parent := a.Parent(expr)
	if parent == 0 {
		return false
	}
	switch a.Kind(parent) {
	case ast.KindPropertyAccessExpression:
		pa := a.AsPropertyAccessExpression(parent)
		return pa.QuestionDotToken != 0 && pa.Expression == expr
	case ast.KindElementAccessExpression:
		el := a.AsElementAccessExpression(parent)
		return el.QuestionDotToken != 0 && el.Expression == expr
	case ast.KindCallExpression:
		call := a.AsCallExpression(parent)
		return call.QuestionDotToken != 0 && call.Expression == expr
	}
	return false
}

// isNullishCoalescingLeft: `expr ?? …` / `expr ??= …` narrows expr like a
// presence test.
func (ec *ExprChecker) isNullishCoalescingLeft(aid ArenaId, expr NodeIndex) bool {
	a := ec.tr.fileArena(aid)
	parent := a.Parent(expr)
	if parent == 0 || a.Kind(parent) != ast.KindBinaryExpression {
		return false
	}
	bin := a.AsBinaryExpression(parent)
	op := a.Kind(bin.OperatorToken)
	return (op == ast.KindQuestionQuestionToken || op == ast.KindQuestionQuestionEqualsToken) && bin.Left == expr
}

func (ec *ExprChecker) narrowTypeByOptionality(f *flowState, t TypeIndex, expr NodeIndex, assumePresent bool) TypeIndex {
	ta := ec.arena()
	match, ok := ec.isMatchingReference(f.aid, f.reference, expr)
	if !ok {
		return ta.Unsupported("flow:matching-reference")
	}
	if match {
		facts := checker.TypeFactsEQUndefinedOrNull
		if assumePresent {
			facts = checker.TypeFactsNEUndefinedOrNull
		}
		adjusted, ok := ec.getAdjustedTypeWithFacts(t, facts)
		if !ok {
			return ta.Unsupported("facts:adjust")
		}
		return adjusted
	}
	return ec.discriminantOrUnchanged(f, t, expr)
}

func (ec *ExprChecker) narrowTypeByTruthiness(f *flowState, t TypeIndex, expr NodeIndex, assumeTrue bool) TypeIndex {
	ta := ec.arena()
	match, ok := ec.isMatchingReference(f.aid, f.reference, expr)
	if !ok {
		return ta.Unsupported("flow:matching-reference")
	}
	if match {
		facts := checker.TypeFactsFalsy
		if assumeTrue {
			facts = checker.TypeFactsTruthy
		}
		adjusted, ok := ec.getAdjustedTypeWithFacts(t, facts)
		if !ok {
			return ta.Unsupported("facts:adjust")
		}
		return adjusted
	}
	if ec.tr.strictNullChecks && assumeTrue {
		chained, ok := ec.optionalChainContainsReference(f.aid, expr, f.reference)
		if !ok {
			return ta.Unsupported("flow:matching-reference")
		}
		if chained {
			adjusted, ok := ec.getAdjustedTypeWithFacts(t, checker.TypeFactsNEUndefinedOrNull)
			if !ok {
				return ta.Unsupported("facts:adjust")
			}
			t = adjusted
		}
	}
	return ec.discriminantOrUnchanged(f, t, expr)
}

// discriminantOrUnchanged returns t unchanged unless the expression is a
// discriminant-property candidate for the reference, which is slice-B
// machinery.
func (ec *ExprChecker) discriminantOrUnchanged(f *flowState, t TypeIndex, expr NodeIndex) TypeIndex {
	ta := ec.arena()
	candidate, ok := ec.hasDiscriminantCandidate(f, t, expr)
	if !ok {
		return ta.Unsupported("flow:discriminant-detect")
	}
	if candidate {
		return ta.Unsupported("flow:discriminant")
	}
	return t
}

// hasDiscriminantCandidate mirrors getDiscriminantPropertyAccess's candidate
// detection (getCandidateDiscriminantPropertyAccess) without the
// isDiscriminantProperty relation: any candidate is reported to the caller,
// which treats the site as out of scope.
func (ec *ExprChecker) hasDiscriminantCandidate(f *flowState, computedType TypeIndex, expr NodeIndex) (bool, bool) {
	ta := ec.arena()
	a := ec.tr.fileArena(f.aid)
	if ta.Flags(f.declaredType)&checker.TypeFlagsUnion == 0 && ta.Flags(computedType)&checker.TypeFlagsUnion == 0 {
		return false, true
	}
	switch a.Kind(expr) {
	case ast.KindPropertyAccessExpression, ast.KindElementAccessExpression:
		var inner NodeIndex
		if a.Kind(expr) == ast.KindPropertyAccessExpression {
			inner = a.AsPropertyAccessExpression(expr).Expression
		} else {
			inner = a.AsElementAccessExpression(expr).Expression
		}
		return ec.isMatchingReference(f.aid, f.reference, inner)
	case ast.KindIdentifier:
		sym := ec.resolvedRef(f.aid, expr)
		if sym.Sym == 0 || !ec.isConstantVariableRef(sym) {
			return false, true
		}
		decl := ec.valueDeclOf(sym)
		if decl.Node == 0 || decl.Arena != f.aid {
			return false, true
		}
		da := ec.tr.fileArena(decl.Arena)
		switch da.Kind(decl.Node) {
		case ast.KindVariableDeclaration:
			init := da.AsVariableDeclaration(decl.Node).Initializer
			if init == 0 {
				return false, true
			}
			if k := da.Kind(init); k != ast.KindPropertyAccessExpression && k != ast.KindElementAccessExpression {
				return false, true
			}
			var inner NodeIndex
			if da.Kind(init) == ast.KindPropertyAccessExpression {
				inner = da.AsPropertyAccessExpression(init).Expression
			} else {
				inner = da.AsElementAccessExpression(init).Expression
			}
			return ec.isMatchingReference(f.aid, f.reference, inner)
		case ast.KindBindingElement:
			// `const { kind: x } = obj` aliasing is unported.
			return false, false
		}
	}
	return false, true
}

func (ec *ExprChecker) narrowTypeByCallExpression(f *flowState, t TypeIndex, call NodeIndex, assumeTrue bool) TypeIndex {
	ta := ec.arena()
	hasArg, ok := ec.hasMatchingArgument(f, call)
	if !ok {
		return ta.Unsupported("flow:matching-reference")
	}
	if hasArg {
		a := ec.tr.fileArena(f.aid)
		isChain := a.Flags(call)&ast.NodeFlagsOptionalChain != 0
		if assumeTrue || !isChain {
			if ec.getEffectsKind(f.aid, call) == effectsUnsupported {
				return ta.Unsupported("flow:call-effects")
			}
			// No predicate (predicates are effectsUnsupported): no narrowing.
		}
	}
	// The hasOwnProperty arm requires missing types (exactOptionalPropertyTypes),
	// which the ported slice never produces.
	return t
}

func (ec *ExprChecker) narrowTypeByBinaryExpression(f *flowState, t TypeIndex, expr NodeIndex, assumeTrue bool) TypeIndex {
	ta := ec.arena()
	a := ec.tr.fileArena(f.aid)
	bin := a.AsBinaryExpression(expr)
	switch a.Kind(bin.OperatorToken) {
	case ast.KindEqualsToken, ast.KindBarBarEqualsToken, ast.KindAmpersandAmpersandEqualsToken, ast.KindQuestionQuestionEqualsToken:
		inner := ec.narrowType(f, t, bin.Right, assumeTrue)
		if _, bad := ta.IsUnsupported(inner); bad {
			return inner
		}
		return ec.narrowTypeByTruthiness(f, inner, bin.Left, assumeTrue)
	case ast.KindEqualsEqualsToken, ast.KindExclamationEqualsToken, ast.KindEqualsEqualsEqualsToken, ast.KindExclamationEqualsEqualsToken:
		return ec.narrowTypeByEqualityLike(f, t, expr, assumeTrue)
	case ast.KindInstanceOfKeyword:
		return ec.narrowTypeByInstanceofDetect(f, t, expr)
	case ast.KindInKeyword:
		return ec.narrowTypeByInDetect(f, t, expr)
	case ast.KindCommaToken:
		return ec.narrowType(f, t, bin.Right, assumeTrue)
	case ast.KindAmpersandAmpersandToken:
		if assumeTrue {
			left := ec.narrowType(f, t, bin.Left, true)
			if _, bad := ta.IsUnsupported(left); bad {
				return left
			}
			return ec.narrowType(f, left, bin.Right, true)
		}
		left := ec.narrowType(f, t, bin.Left, false)
		right := ec.narrowType(f, t, bin.Right, false)
		if u := firstUnsupported(ta, left, right); u != 0 {
			return u
		}
		return ta.GetUnionType([]TypeIndex{left, right})
	case ast.KindBarBarToken:
		if assumeTrue {
			left := ec.narrowType(f, t, bin.Left, true)
			right := ec.narrowType(f, t, bin.Right, true)
			if u := firstUnsupported(ta, left, right); u != 0 {
				return u
			}
			return ta.GetUnionType([]TypeIndex{left, right})
		}
		left := ec.narrowType(f, t, bin.Left, false)
		if _, bad := ta.IsUnsupported(left); bad {
			return left
		}
		return ec.narrowType(f, left, bin.Right, false)
	}
	return t
}

// narrowTypeByEqualityLike implements the ==/!=/===/!== arm's reference
// involvement analysis. Actual equality narrowing is slice B: any involved
// pattern resolves to an Unsupported marker; uninvolved comparisons pass
// through, and boolean-literal comparisons recurse like the oracle.
func (ec *ExprChecker) narrowTypeByEqualityLike(f *flowState, t TypeIndex, expr NodeIndex, assumeTrue bool) TypeIndex {
	ta := ec.arena()
	a := ec.tr.fileArena(f.aid)
	bin := a.AsBinaryExpression(expr)
	operator := a.Kind(bin.OperatorToken)
	left := ec.getReferenceCandidate(f.aid, bin.Left)
	right := ec.getReferenceCandidate(f.aid, bin.Right)

	if a.Kind(left) == ast.KindTypeOfExpression && isStringLiteralLikeKind(a.Kind(right)) {
		return ec.narrowTypeByTypeofDetect(f, t, left)
	}
	if a.Kind(right) == ast.KindTypeOfExpression && isStringLiteralLikeKind(a.Kind(left)) {
		return ec.narrowTypeByTypeofDetect(f, t, right)
	}
	for _, side := range [2]NodeIndex{left, right} {
		match, ok := ec.isMatchingReference(f.aid, f.reference, side)
		if !ok {
			return ta.Unsupported("flow:matching-reference")
		}
		if match {
			return ta.Unsupported("flow:equality")
		}
	}
	if ec.tr.strictNullChecks {
		for _, side := range [2]NodeIndex{left, right} {
			chained, ok := ec.optionalChainContainsReference(f.aid, side, f.reference)
			if !ok {
				return ta.Unsupported("flow:matching-reference")
			}
			if chained {
				return ta.Unsupported("flow:equality")
			}
		}
	}
	for _, side := range [2]NodeIndex{left, right} {
		candidate, ok := ec.hasDiscriminantCandidate(f, t, side)
		if !ok {
			return ta.Unsupported("flow:discriminant-detect")
		}
		if candidate {
			return ta.Unsupported("flow:discriminant")
		}
	}
	for _, pair := range [2][2]NodeIndex{{left, right}, {right, left}} {
		ctor, ok := ec.isMatchingConstructorReference(f, pair[0])
		if !ok {
			return ta.Unsupported("flow:matching-reference")
		}
		if ctor {
			return ta.Unsupported("flow:constructor-narrow")
		}
	}
	if isBooleanLiteralKind(a.Kind(right)) && !isAccessExpressionKind(a.Kind(left)) {
		return ec.narrowTypeByBooleanComparison(f, t, left, right, operator, assumeTrue)
	}
	if isBooleanLiteralKind(a.Kind(left)) && !isAccessExpressionKind(a.Kind(right)) {
		return ec.narrowTypeByBooleanComparison(f, t, right, left, operator, assumeTrue)
	}
	return t
}

func (ec *ExprChecker) narrowTypeByBooleanComparison(f *flowState, t TypeIndex, expr NodeIndex, boolValue NodeIndex, operator ast.Kind, assumeTrue bool) TypeIndex {
	a := ec.tr.fileArena(f.aid)
	assumeTrue = (assumeTrue != (a.Kind(boolValue) == ast.KindTrueKeyword)) !=
		(operator == ast.KindEqualsEqualsToken || operator == ast.KindEqualsEqualsEqualsToken)
	return ec.narrowType(f, t, expr, assumeTrue)
}

// narrowTypeByTypeofDetect: typeof narrowing is slice B; only conditions
// whose typeof target (or optional chain / discriminant) involves the
// reference are out of scope.
func (ec *ExprChecker) narrowTypeByTypeofDetect(f *flowState, t TypeIndex, typeofExpr NodeIndex) TypeIndex {
	ta := ec.arena()
	a := ec.tr.fileArena(f.aid)
	target := ec.getReferenceCandidate(f.aid, a.AsTypeOfExpression(typeofExpr).Expression)
	match, ok := ec.isMatchingReference(f.aid, f.reference, target)
	if !ok {
		return ta.Unsupported("flow:matching-reference")
	}
	if match {
		return ta.Unsupported("flow:typeof")
	}
	if ec.tr.strictNullChecks {
		chained, ok := ec.optionalChainContainsReference(f.aid, target, f.reference)
		if !ok {
			return ta.Unsupported("flow:matching-reference")
		}
		if chained {
			return ta.Unsupported("flow:typeof")
		}
	}
	return ec.discriminantOrUnchanged(f, t, target)
}

func (ec *ExprChecker) narrowTypeByInstanceofDetect(f *flowState, t TypeIndex, expr NodeIndex) TypeIndex {
	ta := ec.arena()
	a := ec.tr.fileArena(f.aid)
	left := ec.getReferenceCandidate(f.aid, a.AsBinaryExpression(expr).Left)
	match, ok := ec.isMatchingReference(f.aid, f.reference, left)
	if !ok {
		return ta.Unsupported("flow:matching-reference")
	}
	if match {
		return ta.Unsupported("flow:instanceof")
	}
	chained, ok := ec.optionalChainContainsReference(f.aid, left, f.reference)
	if !ok {
		return ta.Unsupported("flow:matching-reference")
	}
	if chained {
		return ta.Unsupported("flow:instanceof")
	}
	return t
}

func (ec *ExprChecker) narrowTypeByInDetect(f *flowState, t TypeIndex, expr NodeIndex) TypeIndex {
	ta := ec.arena()
	a := ec.tr.fileArena(f.aid)
	bin := a.AsBinaryExpression(expr)
	if a.Kind(bin.Left) == ast.KindPrivateIdentifier {
		return ta.Unsupported("flow:in-private")
	}
	target := ec.getReferenceCandidate(f.aid, bin.Right)
	match, ok := ec.isMatchingReference(f.aid, f.reference, target)
	if !ok {
		return ta.Unsupported("flow:matching-reference")
	}
	if match {
		return ta.Unsupported("flow:in-narrow")
	}
	return t
}

// isMatchingConstructorReference detects `ref.constructor === C` patterns.
func (ec *ExprChecker) isMatchingConstructorReference(f *flowState, expr NodeIndex) (bool, bool) {
	a := ec.tr.fileArena(f.aid)
	if a.Kind(expr) != ast.KindPropertyAccessExpression {
		return false, true
	}
	pa := a.AsPropertyAccessExpression(expr)
	if a.Kind(pa.Name) != ast.KindIdentifier || a.String(a.AsIdentifier(pa.Name).Text) != "constructor" {
		return false, true
	}
	return ec.isMatchingReference(f.aid, f.reference, pa.Expression)
}

// ── reference matching ──────────────────────────────────────────────────────

// isMatchingReference mirrors the oracle. ok=false marks shapes whose
// matching needs unported machinery (element access names via constants).
func (ec *ExprChecker) isMatchingReference(aid ArenaId, source, target NodeIndex) (bool, bool) {
	a := ec.tr.fileArena(aid)
	switch a.Kind(target) {
	case ast.KindParenthesizedExpression:
		return ec.isMatchingReference(aid, source, a.AsParenthesizedExpression(target).Expression)
	case ast.KindNonNullExpression:
		return ec.isMatchingReference(aid, source, a.AsNonNullExpression(target).Expression)
	case ast.KindBinaryExpression:
		bin := a.AsBinaryExpression(target)
		if ast.IsAssignmentOperator(a.Kind(bin.OperatorToken)) {
			return ec.isMatchingReference(aid, source, bin.Left)
		}
		if a.Kind(bin.OperatorToken) == ast.KindCommaToken {
			return ec.isMatchingReference(aid, source, bin.Right)
		}
		return false, true
	}
	switch a.Kind(source) {
	case ast.KindIdentifier, ast.KindPrivateIdentifier:
		if a.Kind(target) == ast.KindIdentifier {
			s := ec.resolvedRef(aid, source)
			t := ec.resolvedRef(aid, target)
			return s.Sym != 0 && s == t, true
		}
		if k := a.Kind(target); k == ast.KindVariableDeclaration || k == ast.KindBindingElement {
			s := ec.resolvedRef(aid, source)
			if s.Sym == 0 {
				return false, true
			}
			declSym := ec.ps.Files[aid].Syms.NodeSymbols[target]
			if declSym == 0 {
				return false, true
			}
			lhs := ec.ps.getMerged(ec.exportTwin(s))
			rhs := ec.ps.getMerged(SymbolRef{Arena: aid, Sym: declSym})
			return lhs == rhs, true
		}
		return false, true
	case ast.KindThisKeyword:
		return a.Kind(target) == ast.KindThisKeyword, true
	case ast.KindSuperKeyword:
		return a.Kind(target) == ast.KindSuperKeyword, true
	case ast.KindNonNullExpression:
		return ec.isMatchingReference(aid, a.AsNonNullExpression(source).Expression, target)
	case ast.KindParenthesizedExpression:
		return ec.isMatchingReference(aid, a.AsParenthesizedExpression(source).Expression, target)
	case ast.KindSatisfiesExpression:
		return ec.isMatchingReference(aid, a.AsSatisfiesExpression(source).Expression, target)
	case ast.KindPropertyAccessExpression, ast.KindElementAccessExpression:
		srcName, found, ok := ec.accessedPropertyName(aid, source)
		if !ok {
			return false, false
		}
		if found && isAccessExpressionKind(a.Kind(target)) {
			tgtName, tfound, ok := ec.accessedPropertyName(aid, target)
			if !ok {
				return false, false
			}
			if tfound {
				if srcName != tgtName {
					return false, true
				}
				return ec.isMatchingReference(aid, accessExpressionOf(a, source), accessExpressionOf(a, target))
			}
		}
		if a.Kind(source) == ast.KindElementAccessExpression && a.Kind(target) == ast.KindElementAccessExpression {
			// Matching by constant index identity is unported.
			return false, false
		}
		return false, true
	case ast.KindBinaryExpression:
		bin := a.AsBinaryExpression(source)
		if a.Kind(bin.OperatorToken) == ast.KindCommaToken {
			return ec.isMatchingReference(aid, bin.Right, target)
		}
		return false, true
	}
	return false, true
}

func accessExpressionOf(a *Arena, node NodeIndex) NodeIndex {
	if a.Kind(node) == ast.KindPropertyAccessExpression {
		return a.AsPropertyAccessExpression(node).Expression
	}
	return a.AsElementAccessExpression(node).Expression
}

// accessedPropertyName mirrors getAccessedPropertyName for access
// expressions. found=false: no static name; ok=false: needs unported
// machinery (entity-name element accesses).
func (ec *ExprChecker) accessedPropertyName(aid ArenaId, node NodeIndex) (string, bool, bool) {
	a := ec.tr.fileArena(aid)
	switch a.Kind(node) {
	case ast.KindPropertyAccessExpression:
		name := a.AsPropertyAccessExpression(node).Name
		switch a.Kind(name) {
		case ast.KindIdentifier:
			return a.String(a.AsIdentifier(name).Text), true, true
		case ast.KindPrivateIdentifier:
			return a.String(a.AsPrivateIdentifier(name).Text), true, true
		}
		return "", false, true
	case ast.KindElementAccessExpression:
		arg := a.AsElementAccessExpression(node).ArgumentExpression
		switch a.Kind(arg) {
		case ast.KindStringLiteral:
			return a.String(a.AsStringLiteral(arg).Text), true, true
		case ast.KindNoSubstitutionTemplateLiteral:
			return a.String(a.AsNoSubstitutionTemplateLiteral(arg).Text), true, true
		case ast.KindNumericLiteral:
			return a.String(a.AsNumericLiteral(arg).Text), true, true
		case ast.KindIdentifier, ast.KindPropertyAccessExpression:
			// tryGetNameFromEntityNameExpression: unported.
			return "", false, false
		}
		return "", false, true
	}
	return "", false, true
}

func (ec *ExprChecker) containsMatchingReference(aid ArenaId, source, target NodeIndex) (bool, bool) {
	a := ec.tr.fileArena(aid)
	for isAccessExpressionKind(a.Kind(source)) {
		source = accessExpressionOf(a, source)
		match, ok := ec.isMatchingReference(aid, source, target)
		if !ok {
			return false, false
		}
		if match {
			return true, true
		}
	}
	return false, true
}

func (ec *ExprChecker) optionalChainContainsReference(aid ArenaId, source, target NodeIndex) (bool, bool) {
	a := ec.tr.fileArena(aid)
	for ec.isOptionalChainNode(aid, source) {
		source = chainExpressionOf(a, source)
		match, ok := ec.isMatchingReference(aid, source, target)
		if !ok {
			return false, false
		}
		if match {
			return true, true
		}
	}
	return false, true
}

func (ec *ExprChecker) isOptionalChainNode(aid ArenaId, node NodeIndex) bool {
	a := ec.tr.fileArena(aid)
	switch a.Kind(node) {
	case ast.KindPropertyAccessExpression, ast.KindElementAccessExpression, ast.KindCallExpression, ast.KindNonNullExpression:
		return a.Flags(node)&ast.NodeFlagsOptionalChain != 0
	}
	return false
}

func chainExpressionOf(a *Arena, node NodeIndex) NodeIndex {
	switch a.Kind(node) {
	case ast.KindPropertyAccessExpression:
		return a.AsPropertyAccessExpression(node).Expression
	case ast.KindElementAccessExpression:
		return a.AsElementAccessExpression(node).Expression
	case ast.KindCallExpression:
		return a.AsCallExpression(node).Expression
	default:
		return a.AsNonNullExpression(node).Expression
	}
}

func (ec *ExprChecker) getReferenceCandidate(aid ArenaId, node NodeIndex) NodeIndex {
	a := ec.tr.fileArena(aid)
	switch a.Kind(node) {
	case ast.KindParenthesizedExpression:
		return ec.getReferenceCandidate(aid, a.AsParenthesizedExpression(node).Expression)
	case ast.KindBinaryExpression:
		bin := a.AsBinaryExpression(node)
		switch a.Kind(bin.OperatorToken) {
		case ast.KindEqualsToken, ast.KindBarBarEqualsToken, ast.KindAmpersandAmpersandEqualsToken, ast.KindQuestionQuestionEqualsToken:
			return ec.getReferenceCandidate(aid, bin.Left)
		case ast.KindCommaToken:
			return ec.getReferenceCandidate(aid, bin.Right)
		}
	}
	return node
}

// isConstantReference mirrors the oracle for identifier references (the only
// reference shape the ported slice narrows).
func (ec *ExprChecker) isConstantReference(aid ArenaId, node NodeIndex) (bool, bool) {
	a := ec.tr.fileArena(aid)
	switch a.Kind(node) {
	case ast.KindThisKeyword:
		return true, true
	case ast.KindIdentifier:
		sym := ec.resolvedRef(aid, node)
		if sym.Sym == 0 {
			return false, true
		}
		if ec.isConstantVariableRef(sym) {
			return true, true
		}
		if ec.isParameterOrMutableLocalVariable(sym) {
			assigned, ok := ec.isSymbolAssigned(sym)
			if !ok {
				return false, false
			}
			return !assigned, true
		}
		decl := ec.valueDeclOf(sym)
		if decl.Node != 0 && ec.tr.fileArena(decl.Arena).Kind(decl.Node) == ast.KindFunctionExpression {
			return true, true
		}
		return false, true
	case ast.KindPropertyAccessExpression, ast.KindElementAccessExpression:
		// Requires resolved property symbols (readonly check): unported.
		return false, false
	}
	return false, true
}

func (ec *ExprChecker) hasMatchingArgument(f *flowState, call NodeIndex) (bool, bool) {
	a := ec.tr.fileArena(f.aid)
	c := a.AsCallExpression(call)
	for _, arg := range a.ListNodes(c.Arguments) {
		match, ok := ec.isMatchingReference(f.aid, f.reference, arg)
		if !ok {
			return false, false
		}
		if !match {
			contains, ok := ec.containsMatchingReference(f.aid, arg, f.reference)
			if !ok {
				return false, false
			}
			match = contains
		}
		if !match {
			chained, ok := ec.optionalChainContainsReference(f.aid, arg, f.reference)
			if !ok {
				return false, false
			}
			match = chained
		}
		if match {
			return true, true
		}
	}
	if a.Kind(c.Expression) == ast.KindPropertyAccessExpression {
		inner := a.AsPropertyAccessExpression(c.Expression).Expression
		match, ok := ec.isMatchingReference(f.aid, f.reference, inner)
		if !ok {
			return false, false
		}
		if !match {
			contains, ok := ec.containsMatchingReference(f.aid, inner, f.reference)
			if !ok {
				return false, false
			}
			match = contains
		}
		if match {
			return true, true
		}
	}
	return false, true
}

// ── type facts adjustment ───────────────────────────────────────────────────

// getTypeWithFacts mirrors the oracle: keep constituents having any of the
// requested facts.
func (ec *ExprChecker) getTypeWithFacts(t TypeIndex, include checker.TypeFacts) (TypeIndex, bool) {
	ta := ec.arena()
	result := ec.filterType(t, func(m TypeIndex) (bool, bool) {
		facts, ok := ec.typeFacts(m, include)
		return facts != 0, ok
	})
	if _, bad := ta.IsUnsupported(result); bad {
		return 0, false
	}
	return result, true
}

// getAdjustedTypeWithFacts mirrors the oracle's strict-mode adjustments for
// the concrete-type world; unknown and instantiable inputs are out of scope.
func (ec *ExprChecker) getAdjustedTypeWithFacts(t TypeIndex, facts checker.TypeFacts) (TypeIndex, bool) {
	ta := ec.arena()
	strict := ec.tr.strictNullChecks
	if strict && ta.Flags(t)&checker.TypeFlagsUnknown != 0 {
		return 0, false
	}
	reduced, ok := ec.getTypeWithFacts(t, facts)
	if !ok {
		return 0, false
	}
	if strict {
		switch facts {
		case checker.TypeFactsNEUndefined:
			return ec.removeNullableByIntersectionApprox(reduced, checker.TypeFactsEQUndefined)
		case checker.TypeFactsNENull:
			return ec.removeNullableByIntersectionApprox(reduced, checker.TypeFactsEQNull)
		case checker.TypeFactsNEUndefinedOrNull, checker.TypeFactsTruthy:
			return ec.mapConcreteMembers(reduced, checker.TypeFactsEQUndefinedOrNull)
		}
	}
	return reduced, true
}

// removeNullableByIntersectionApprox: constituents that can still compare
// equal to the removed nullable need NonNullable<T> intersections, which
// only arise for instantiables and any. any passes through (the oracle's
// intersection with any is any); anything else with the fact bails.
func (ec *ExprChecker) removeNullableByIntersectionApprox(t TypeIndex, targetFacts checker.TypeFacts) (TypeIndex, bool) {
	facts, ok := ec.typeFacts(t, targetFacts)
	if !ok {
		return 0, false
	}
	if facts&targetFacts == 0 {
		return t, true
	}
	return ec.mapConcreteMembers(t, targetFacts)
}

// mapConcreteMembers keeps any/never-free concrete members unchanged and
// bails when a member has the given fact (those need NonNullable
// instantiation in the oracle); any is its own fixed point.
func (ec *ExprChecker) mapConcreteMembers(t TypeIndex, bailFacts checker.TypeFacts) (TypeIndex, bool) {
	ta := ec.arena()
	check := func(m TypeIndex) bool {
		if ta.Flags(m)&checker.TypeFlagsAny != 0 {
			return true
		}
		facts, ok := ec.typeFacts(m, bailFacts)
		return ok && facts == 0
	}
	if ta.Flags(t)&checker.TypeFlagsUnion != 0 {
		for _, m := range ta.UnionMembers(t) {
			if !check(m) {
				return 0, false
			}
		}
		return t, true
	}
	if !check(t) {
		return 0, false
	}
	return t, true
}

// ── assignment narrowing (getAssignmentReducedType) ────────────────────────

func (ec *ExprChecker) getAssignmentReducedType(declaredType, assignedType TypeIndex) (TypeIndex, bool) {
	ta := ec.arena()
	if declaredType == assignedType {
		return declaredType, true
	}
	if ta.Flags(assignedType)&checker.TypeFlagsNever != 0 {
		return assignedType, true
	}
	filtered := ec.filterType(declaredType, func(m TypeIndex) (bool, bool) {
		return ec.typeMaybeAssignableTo(assignedType, m)
	})
	if _, bad := ta.IsUnsupported(filtered); bad {
		return 0, false
	}
	reducedType := filtered
	if ta.Flags(assignedType)&checker.TypeFlagsBooleanLiteral != 0 && ta.isFresh(assignedType) {
		reducedType = ec.mapType(filtered, ta.GetFreshTypeOfLiteralType)
	}
	assignable, ok := ec.isAssignableApprox(assignedType, reducedType)
	if !ok {
		return 0, false
	}
	if assignable {
		return reducedType, true
	}
	return declaredType, true
}

func (ec *ExprChecker) typeMaybeAssignableTo(source, target TypeIndex) (bool, bool) {
	ta := ec.arena()
	if ta.Flags(source)&checker.TypeFlagsUnion == 0 {
		return ec.isAssignableApprox(source, target)
	}
	for _, m := range ta.UnionMembers(source) {
		assignable, ok := ec.isAssignableApprox(m, target)
		if !ok {
			return false, false
		}
		if assignable {
			return true, true
		}
	}
	return false, true
}

// assignablePrimitiveMask covers the world where the approximation is exact.
const assignablePrimitiveMask = checker.TypeFlagsAnyOrUnknown | checker.TypeFlagsString | checker.TypeFlagsNumber |
	checker.TypeFlagsBigInt | checker.TypeFlagsBoolean | checker.TypeFlagsESSymbol |
	checker.TypeFlagsStringLiteral | checker.TypeFlagsNumberLiteral | checker.TypeFlagsBigIntLiteral |
	checker.TypeFlagsBooleanLiteral | checker.TypeFlagsUndefined | checker.TypeFlagsNull |
	checker.TypeFlagsVoid | checker.TypeFlagsNever | checker.TypeFlagsUnion

// isAssignableApprox decides assignability within the primitive world;
// structured, enum, and instantiable inputs bail (ok=false).
func (ec *ExprChecker) isAssignableApprox(s, t TypeIndex) (bool, bool) {
	ta := ec.arena()
	if s == t {
		return true, true
	}
	sf, tf := ta.Flags(s), ta.Flags(t)
	if sf&checker.TypeFlagsEnumLike != 0 || tf&checker.TypeFlagsEnumLike != 0 {
		return false, false
	}
	// Strict null/undefined sources are assignable to no object-like target;
	// this is the one structured-target case with no exceptions.
	if ec.tr.strictNullChecks && sf&checker.TypeFlagsNullable != 0 &&
		tf&(checker.TypeFlagsObject|checker.TypeFlagsNonPrimitive) != 0 {
		return false, true
	}
	if sf&^assignablePrimitiveMask != 0 || tf&^assignablePrimitiveMask != 0 {
		return false, false
	}
	if sf&checker.TypeFlagsNever != 0 {
		return true, true
	}
	if sf&checker.TypeFlagsAnyOrUnknown != 0 && sf&checker.TypeFlagsUnknown == 0 {
		// any is assignable to everything (never was handled above).
		return true, true
	}
	if tf&checker.TypeFlagsAnyOrUnknown != 0 {
		return true, true
	}
	if sf&checker.TypeFlagsUnknown != 0 {
		return false, true
	}
	if sf&checker.TypeFlagsUnion != 0 {
		for _, m := range ta.UnionMembers(s) {
			assignable, ok := ec.isAssignableApprox(m, t)
			if !ok {
				return false, false
			}
			if !assignable {
				return false, true
			}
		}
		return true, true
	}
	if tf&checker.TypeFlagsUnion != 0 {
		for _, m := range ta.UnionMembers(t) {
			assignable, ok := ec.isAssignableApprox(s, m)
			if !ok {
				return false, false
			}
			if assignable {
				return true, true
			}
		}
		return false, true
	}
	if !ec.tr.strictNullChecks && sf&checker.TypeFlagsNullable != 0 {
		return true, true
	}
	switch {
	case sf&checker.TypeFlagsStringLiteral != 0:
		if tf&checker.TypeFlagsString != 0 {
			return true, true
		}
		return tf&checker.TypeFlagsStringLiteral != 0 &&
			ta.GetRegularTypeOfLiteralType(s) == ta.GetRegularTypeOfLiteralType(t), true
	case sf&checker.TypeFlagsNumberLiteral != 0:
		if tf&checker.TypeFlagsNumber != 0 {
			return true, true
		}
		return tf&checker.TypeFlagsNumberLiteral != 0 &&
			ta.GetRegularTypeOfLiteralType(s) == ta.GetRegularTypeOfLiteralType(t), true
	case sf&checker.TypeFlagsBigIntLiteral != 0:
		if tf&checker.TypeFlagsBigInt != 0 {
			return true, true
		}
		return tf&checker.TypeFlagsBigIntLiteral != 0 &&
			ta.GetRegularTypeOfLiteralType(s) == ta.GetRegularTypeOfLiteralType(t), true
	case sf&checker.TypeFlagsBooleanLiteral != 0:
		if tf&checker.TypeFlagsBoolean != 0 {
			return true, true
		}
		return tf&checker.TypeFlagsBooleanLiteral != 0 &&
			ta.GetRegularTypeOfLiteralType(s) == ta.GetRegularTypeOfLiteralType(t), true
	case sf&checker.TypeFlagsUndefined != 0:
		return tf&(checker.TypeFlagsUndefined|checker.TypeFlagsVoid) != 0, true
	case sf&checker.TypeFlagsNull != 0:
		return tf&checker.TypeFlagsNull != 0, true
	}
	// Distinct primitives (string vs number, string vs "a", void vs null…).
	return false, true
}

// ── small kind predicates ───────────────────────────────────────────────────

func isStringLiteralLikeKind(k ast.Kind) bool {
	return k == ast.KindStringLiteral || k == ast.KindNoSubstitutionTemplateLiteral
}

func isBooleanLiteralKind(k ast.Kind) bool {
	return k == ast.KindTrueKeyword || k == ast.KindFalseKeyword
}

func isAccessExpressionKind(k ast.Kind) bool {
	return k == ast.KindPropertyAccessExpression || k == ast.KindElementAccessExpression
}
