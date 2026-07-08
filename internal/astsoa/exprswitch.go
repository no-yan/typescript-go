package astsoa

// exprswitch.go — slice C of the flow-narrowing port: switch-clause
// narrowing (on the reference, on typeof, on true, and on discriminant
// properties), switch exhaustiveness, and the in-keyword arm. instanceof
// stays a declared skip when the reference is involved: its right-hand
// sides are class values, which the declared-type slice does not produce
// yet.

import (
	"github.com/microsoft/typescript-go/internal/ast"
	"github.com/microsoft/typescript-go/internal/checker"
)

// switchClauses returns the clause nodes of a switch statement.
func (ec *ExprChecker) switchClauses(aid ArenaId, switchNode NodeIndex) []NodeIndex {
	a := ec.tr.fileArena(aid)
	cb := a.AsSwitchStatement(switchNode).CaseBlock
	return a.ListNodes(a.AsCaseBlock(cb).Clauses)
}

// getSwitchClauseTypes mirrors the oracle: the regular type of each case
// expression, neverType for default clauses. A clause outside the ported
// expression world poisons the whole list (callers bail).
func (ec *ExprChecker) getSwitchClauseTypes(aid ArenaId, switchNode NodeIndex) ([]TypeIndex, bool) {
	nr := NodeRef{Arena: aid, Node: switchNode}
	if types, done := ec.switchTypes[nr]; done {
		return types, types != nil
	}
	ta := ec.arena()
	a := ec.tr.fileArena(aid)
	clauses := ec.switchClauses(aid, switchNode)
	types := make([]TypeIndex, len(clauses))
	for i, clause := range clauses {
		if a.Kind(clause) == ast.KindCaseClause {
			t := ec.CheckExpression(NodeRef{Arena: aid, Node: a.AsCaseOrDefaultClause(clause).Expression})
			if _, bad := ta.IsUnsupported(t); bad {
				ec.switchTypes[nr] = nil
				return nil, false
			}
			types[i] = ta.GetRegularTypeOfLiteralType(t)
		} else {
			types[i] = ta.NeverType
		}
	}
	ec.switchTypes[nr] = types
	return types, true
}

// getSwitchClauseTypeOfWitnesses mirrors the oracle: nil when any case
// expression is not a string literal.
func (ec *ExprChecker) getSwitchClauseTypeOfWitnesses(aid ArenaId, switchNode NodeIndex) []string {
	nr := NodeRef{Arena: aid, Node: switchNode}
	if w, done := ec.switchWitnesses[nr]; done {
		return w
	}
	a := ec.tr.fileArena(aid)
	clauses := ec.switchClauses(aid, switchNode)
	witnesses := make([]string, len(clauses))
	for i, clause := range clauses {
		if a.Kind(clause) != ast.KindCaseClause {
			continue
		}
		expr := a.AsCaseOrDefaultClause(clause).Expression
		var text string
		switch a.Kind(expr) {
		case ast.KindStringLiteral:
			text = a.String(a.AsStringLiteral(expr).Text)
		case ast.KindNoSubstitutionTemplateLiteral:
			text = a.String(a.AsNoSubstitutionTemplateLiteral(expr).Text)
		default:
			witnesses = nil
		}
		if witnesses == nil {
			break
		}
		duplicate := false
		for j := range i {
			if witnesses[j] == text {
				duplicate = true
				break
			}
		}
		if !duplicate {
			witnesses[i] = text
		}
	}
	ec.switchWitnesses[nr] = witnesses
	return witnesses
}

func (ec *ExprChecker) hasDefaultClauseIn(aid ArenaId, switchNode NodeIndex, clauseStart, clauseEnd int32) bool {
	a := ec.tr.fileArena(aid)
	clauses := ec.switchClauses(aid, switchNode)
	defaultIndex := int32(-1)
	for i, clause := range clauses {
		if a.Kind(clause) == ast.KindDefaultClause {
			defaultIndex = int32(i)
			break
		}
	}
	return clauseStart == clauseEnd || (defaultIndex >= clauseStart && defaultIndex < clauseEnd)
}

// ── getTypeAtSwitchClause ───────────────────────────────────────────────────

func (ec *ExprChecker) getTypeAtSwitchClauseImpl(f *flowState, flow FlowIndex) flowType {
	ta := ec.arena()
	fa := ec.flowArena(f.aid)
	a := ec.tr.fileArena(f.aid)
	data := fa.Switches[fa.Flows[flow].Aux]
	expr := ec.skipParens(f.aid, a.AsSwitchStatement(data.SwitchStatement).Expression)
	ft := ec.getTypeAtFlowNode(f, fa.Flows[flow].Antecedent)
	if _, bad := ta.IsUnsupported(ft.t); bad {
		return ft
	}
	t := ft.t
	match, ok := ec.isMatchingReference(f.aid, f.reference, expr)
	if !ok {
		return flowType{t: ta.Unsupported("flow:matching-reference")}
	}
	switch {
	case match:
		t = ec.narrowTypeBySwitchOnDiscriminant(f.aid, t, data)
	case a.Kind(expr) == ast.KindTypeOfExpression:
		inner := a.AsTypeOfExpression(expr).Expression
		innerMatch, ok := ec.isMatchingReference(f.aid, f.reference, inner)
		if !ok {
			return flowType{t: ta.Unsupported("flow:matching-reference")}
		}
		if innerMatch {
			t = ec.narrowTypeBySwitchOnTypeOf(f.aid, t, data)
			break
		}
		if ec.tr.strictNullChecks {
			chained, ok := ec.optionalChainContainsReference(f.aid, inner, f.reference)
			if !ok {
				return flowType{t: ta.Unsupported("flow:matching-reference")}
			}
			if chained {
				nt, ok := ec.narrowSwitchOptionalChainContainment(f.aid, t, data, func(ct TypeIndex) bool {
					return ta.Flags(ct)&(checker.TypeFlagsStringLiteral) == 0 ||
						ec.ps.GString(ta.Literal(ct).Str) != "undefined"
				})
				if !ok {
					return flowType{t: ta.Unsupported("facts:filter")}
				}
				t = nt
			}
		}
		t = ec.switchDiscriminantOrUnchanged(f, t, inner, data)
	case a.Kind(expr) == ast.KindTrueKeyword:
		t = ec.narrowTypeBySwitchOnTrue(f, t, data)
	default:
		if ec.tr.strictNullChecks {
			chained, ok := ec.optionalChainContainsReference(f.aid, expr, f.reference)
			if !ok {
				return flowType{t: ta.Unsupported("flow:matching-reference")}
			}
			if chained {
				nt, ok := ec.narrowSwitchOptionalChainContainment(f.aid, t, data, func(ct TypeIndex) bool {
					return ta.Flags(ct)&(checker.TypeFlagsUndefined|checker.TypeFlagsNever) == 0
				})
				if !ok {
					return flowType{t: ta.Unsupported("facts:filter")}
				}
				t = nt
			}
		}
		t = ec.switchDiscriminantOrUnchanged(f, t, expr, data)
	}
	if _, bad := ta.IsUnsupported(t); bad {
		return flowType{t: t}
	}
	return ec.newFlowTypeEx(t, ft.incomplete)
}

// switchDiscriminantOrUnchanged applies the discriminant-property arm of
// getTypeAtSwitchClause.
func (ec *ExprChecker) switchDiscriminantOrUnchanged(f *flowState, t TypeIndex, expr NodeIndex, data flowSwitchData) TypeIndex {
	ta := ec.arena()
	access, ok := ec.getDiscriminantPropertyAccess(f, t, expr)
	if !ok {
		return ta.Unsupported("flow:discriminant-detect")
	}
	if access == 0 {
		return t
	}
	return ec.narrowTypeBySwitchOnDiscriminantProperty(f, t, access, data)
}

func (ec *ExprChecker) narrowSwitchOptionalChainContainment(aid ArenaId, t TypeIndex, data flowSwitchData, clauseCheck func(TypeIndex) bool) (TypeIndex, bool) {
	if data.ClauseStart == data.ClauseEnd {
		return t, true
	}
	clauseTypes, ok := ec.getSwitchClauseTypes(aid, data.SwitchStatement)
	if !ok {
		return 0, false
	}
	for _, ct := range clauseTypes[data.ClauseStart:data.ClauseEnd] {
		if !clauseCheck(ct) {
			return t, true
		}
	}
	return ec.getAdjustedTypeWithFacts(t, checker.TypeFactsNEUndefinedOrNull)
}

func (ec *ExprChecker) narrowTypeBySwitchOnDiscriminant(aid ArenaId, t TypeIndex, data flowSwitchData) TypeIndex {
	ta := ec.arena()
	switchTypes, ok := ec.getSwitchClauseTypes(aid, data.SwitchStatement)
	if !ok {
		return ta.Unsupported("flow:switch-clause-type")
	}
	if len(switchTypes) == 0 {
		return t
	}
	clauseTypes := switchTypes[data.ClauseStart:data.ClauseEnd]
	hasDefaultClause := data.ClauseStart == data.ClauseEnd || contains(clauseTypes, ta.NeverType)
	if ta.Flags(t)&checker.TypeFlagsUnknown != 0 && !hasDefaultClause {
		return ta.Unsupported("flow:switch-unknown")
	}
	discriminantType := ta.GetUnionType(clauseTypes)
	var caseType TypeIndex
	if ta.Flags(discriminantType)&checker.TypeFlagsNever != 0 {
		caseType = ta.NeverType
	} else {
		filtered := ec.filterType(t, func(m TypeIndex) (bool, bool) {
			return ec.areTypesComparableApprox(discriminantType, m)
		})
		if _, bad := ta.IsUnsupported(filtered); bad {
			return filtered
		}
		caseType = ec.replacePrimitivesWithLiterals(filtered, discriminantType)
	}
	if !hasDefaultClause {
		return caseType
	}
	defaultType := ec.filterType(t, func(m TypeIndex) (bool, bool) {
		if ta.Flags(m)&checker.TypeFlagsInstantiable != 0 {
			return false, false // isUnitLikeType consults the constraint
		}
		if ta.Flags(m)&checker.TypeFlagsUnit == 0 {
			return true, true
		}
		u := ta.UndefinedType
		if ta.Flags(m)&checker.TypeFlagsUndefined == 0 {
			u = ta.GetRegularTypeOfLiteralType(m)
		}
		for _, st := range switchTypes {
			if ta.Flags(st)&checker.TypeFlagsUnit == 0 {
				continue
			}
			comparable, ok := ec.areTypesComparableApprox(st, u)
			if !ok {
				return false, false
			}
			if comparable {
				return false, true
			}
		}
		return true, true
	})
	if _, bad := ta.IsUnsupported(defaultType); bad {
		return defaultType
	}
	if ta.Flags(caseType)&checker.TypeFlagsNever != 0 {
		return defaultType
	}
	return ta.GetUnionType([]TypeIndex{caseType, defaultType})
}

func (ec *ExprChecker) narrowTypeBySwitchOnTypeOf(aid ArenaId, t TypeIndex, data flowSwitchData) TypeIndex {
	ta := ec.arena()
	witnesses := ec.getSwitchClauseTypeOfWitnesses(aid, data.SwitchStatement)
	if witnesses == nil {
		return t
	}
	if ec.hasDefaultClauseIn(aid, data.SwitchStatement, data.ClauseStart, data.ClauseEnd) {
		notEqualFacts := notEqualFactsFromTypeofSwitch(int(data.ClauseStart), int(data.ClauseEnd), witnesses)
		return ec.filterType(t, func(m TypeIndex) (bool, bool) {
			facts, ok := ec.typeFacts(m, notEqualFacts)
			return facts == notEqualFacts, ok
		})
	}
	clauseWitnesses := witnesses[data.ClauseStart:data.ClauseEnd]
	parts := make([]TypeIndex, 0, len(clauseWitnesses))
	for _, text := range clauseWitnesses {
		if text != "" {
			parts = append(parts, ec.narrowTypeByTypeName(t, text))
		} else {
			parts = append(parts, ta.NeverType)
		}
	}
	if u := firstUnsupported(ta, parts...); u != 0 {
		return u
	}
	return ta.GetUnionType(parts)
}

func notEqualFactsFromTypeofSwitch(start, end int, witnesses []string) checker.TypeFacts {
	facts := checker.TypeFactsNone
	for i, witness := range witnesses {
		if (i < start || i >= end) && witness != "" {
			f, ok := typeofNEFactsArena[witness]
			if !ok {
				f = checker.TypeFactsTypeofNEHostObject
			}
			facts |= f
		}
	}
	return facts
}

func (ec *ExprChecker) narrowTypeBySwitchOnTrue(f *flowState, t TypeIndex, data flowSwitchData) TypeIndex {
	ta := ec.arena()
	a := ec.tr.fileArena(f.aid)
	clauses := ec.switchClauses(f.aid, data.SwitchStatement)
	hasDefaultClause := ec.hasDefaultClauseIn(f.aid, data.SwitchStatement, data.ClauseStart, data.ClauseEnd)
	// Narrow away all cases preceding this clause set.
	for i := int32(0); i < data.ClauseStart; i++ {
		clause := clauses[i]
		if a.Kind(clause) == ast.KindCaseClause {
			t = ec.narrowType(f, t, a.AsCaseOrDefaultClause(clause).Expression, false)
			if _, bad := ta.IsUnsupported(t); bad {
				return t
			}
		}
	}
	if hasDefaultClause {
		for i := int(data.ClauseEnd); i < len(clauses); i++ {
			clause := clauses[i]
			if a.Kind(clause) == ast.KindCaseClause {
				t = ec.narrowType(f, t, a.AsCaseOrDefaultClause(clause).Expression, false)
				if _, bad := ta.IsUnsupported(t); bad {
					return t
				}
			}
		}
		return t
	}
	parts := make([]TypeIndex, 0, data.ClauseEnd-data.ClauseStart)
	for i := data.ClauseStart; i < data.ClauseEnd; i++ {
		clause := clauses[i]
		if a.Kind(clause) == ast.KindCaseClause {
			parts = append(parts, ec.narrowType(f, t, a.AsCaseOrDefaultClause(clause).Expression, true))
		} else {
			parts = append(parts, ta.NeverType)
		}
	}
	if u := firstUnsupported(ta, parts...); u != 0 {
		return u
	}
	return ta.GetUnionType(parts)
}

func (ec *ExprChecker) narrowTypeBySwitchOnDiscriminantProperty(f *flowState, t TypeIndex, access NodeIndex, data flowSwitchData) TypeIndex {
	ta := ec.arena()
	if data.ClauseStart < data.ClauseEnd && ta.Flags(t)&checker.TypeFlagsUnion != 0 {
		members := ta.UnionMembers(t)
		objCount := 0
		for _, m := range members {
			if ta.IsObject(m) {
				objCount++
			}
		}
		if len(members) >= 10 && objCount >= 10 {
			return ta.Unsupported("flow:key-property")
		}
	}
	return ec.narrowTypeByDiscriminant(f, t, access, func(pt TypeIndex) TypeIndex {
		return ec.narrowTypeBySwitchOnDiscriminant(f.aid, pt, data)
	})
}

// ── exhaustiveness ──────────────────────────────────────────────────────────

type exhaustiveState int8

const (
	exhaustiveUnknown exhaustiveState = iota
	exhaustiveComputing
	exhaustiveTrue
	exhaustiveFalse
	exhaustiveUnsupported
)

// isExhaustiveSwitchStatement mirrors the oracle's cached computation;
// circularity resolves to false. ok=false marks unported inputs.
func (ec *ExprChecker) isExhaustiveSwitchStatement(aid ArenaId, switchNode NodeIndex) (bool, bool) {
	nr := NodeRef{Arena: aid, Node: switchNode}
	switch ec.exhaustiveStates[nr] {
	case exhaustiveTrue:
		return true, true
	case exhaustiveFalse:
		return false, true
	case exhaustiveUnsupported:
		return false, false
	case exhaustiveComputing:
		ec.exhaustiveStates[nr] = exhaustiveFalse
		return false, true
	}
	ec.exhaustiveStates[nr] = exhaustiveComputing
	result, ok := ec.computeExhaustiveSwitchStatement(aid, switchNode)
	if !ok {
		ec.exhaustiveStates[nr] = exhaustiveUnsupported
		return false, false
	}
	if ec.exhaustiveStates[nr] == exhaustiveComputing {
		if result {
			ec.exhaustiveStates[nr] = exhaustiveTrue
		} else {
			ec.exhaustiveStates[nr] = exhaustiveFalse
		}
	}
	return ec.exhaustiveStates[nr] == exhaustiveTrue, true
}

func (ec *ExprChecker) computeExhaustiveSwitchStatement(aid ArenaId, switchNode NodeIndex) (bool, bool) {
	ta := ec.arena()
	a := ec.tr.fileArena(aid)
	exprNode := a.AsSwitchStatement(switchNode).Expression
	if a.Kind(exprNode) == ast.KindTypeOfExpression {
		witnesses := ec.getSwitchClauseTypeOfWitnesses(aid, switchNode)
		if witnesses == nil {
			return false, true
		}
		operand := ec.CheckExpression(NodeRef{Arena: aid, Node: a.AsTypeOfExpression(exprNode).Expression})
		if _, bad := ta.IsUnsupported(operand); bad {
			return false, false
		}
		if ta.IsTypeParameter(operand) {
			c := ec.tr.ConstraintOfTypeParameter(operand)
			if c == 0 {
				return false, false
			}
			operand = c
		}
		notEqualFacts := notEqualFactsFromTypeofSwitch(0, 0, witnesses)
		if ta.Flags(operand)&checker.TypeFlagsAnyOrUnknown != 0 {
			return checker.TypeFactsAllTypeofNE&notEqualFacts == checker.TypeFactsAllTypeofNE, true
		}
		some := false
		bail := false
		forEachMember(ta, operand, func(m TypeIndex) {
			facts, ok := ec.typeFacts(m, notEqualFacts)
			if !ok {
				bail = true
				return
			}
			if facts == notEqualFacts {
				some = true
			}
		})
		if bail {
			return false, false
		}
		return !some, true
	}
	t := ec.CheckExpression(NodeRef{Arena: aid, Node: exprNode})
	if _, bad := ta.IsUnsupported(t); bad {
		return false, false
	}
	if ta.IsTypeParameter(t) {
		c := ec.tr.ConstraintOfTypeParameter(t)
		if c == 0 {
			return false, false
		}
		t = c
	}
	if !isLiteralTypeIdx(ta, t) {
		return false, true
	}
	switchTypes, ok := ec.getSwitchClauseTypes(aid, switchNode)
	if !ok {
		return false, false
	}
	if len(switchTypes) == 0 {
		return false, true
	}
	for _, st := range switchTypes {
		if ta.Flags(st)&(checker.TypeFlagsUnit|checker.TypeFlagsNever) == 0 {
			return false, true
		}
	}
	regular := ec.mapType(t, ta.GetRegularTypeOfLiteralType)
	if ta.Flags(regular)&checker.TypeFlagsUnion != 0 {
		for _, m := range ta.UnionMembers(regular) {
			if !contains(switchTypes, m) {
				return false, true
			}
		}
		return true, true
	}
	return contains(switchTypes, regular), true
}

func forEachMember(ta *TypeArena, t TypeIndex, fn func(TypeIndex)) {
	if ta.Flags(t)&checker.TypeFlagsUnion != 0 {
		for _, m := range ta.UnionMembers(t) {
			fn(m)
		}
		return
	}
	fn(t)
}

func isLiteralTypeIdx(ta *TypeArena, t TypeIndex) bool {
	if ta.Flags(t)&checker.TypeFlagsBoolean != 0 {
		return true
	}
	if ta.Flags(t)&checker.TypeFlagsUnion != 0 {
		if ta.Flags(t)&checker.TypeFlagsEnumLiteral != 0 {
			return true
		}
		for _, m := range ta.UnionMembers(t) {
			if ta.Flags(m)&checker.TypeFlagsUnit == 0 {
				return false
			}
		}
		return true
	}
	return ta.Flags(t)&checker.TypeFlagsUnit != 0
}

// ── instanceof / in ─────────────────────────────────────────────────────────

// narrowTypeByInstanceofImpl: the involved-reference arms need class value
// types (unported); the strict optional-chain adjustment is faithful.
func (ec *ExprChecker) narrowTypeByInstanceofImpl(f *flowState, t TypeIndex, expr NodeIndex, assumeTrue bool) TypeIndex {
	ta := ec.arena()
	a := ec.tr.fileArena(f.aid)
	left := ec.getReferenceCandidate(f.aid, a.AsBinaryExpression(expr).Left)
	match, ok := ec.isMatchingReference(f.aid, f.reference, left)
	if !ok {
		return ta.Unsupported("flow:matching-reference")
	}
	if !match {
		if assumeTrue && ec.tr.strictNullChecks {
			chained, ok := ec.optionalChainContainsReference(f.aid, left, f.reference)
			if !ok {
				return ta.Unsupported("flow:matching-reference")
			}
			if chained {
				adjusted, ok := ec.getAdjustedTypeWithFacts(t, checker.TypeFactsNEUndefinedOrNull)
				if !ok {
					return ta.Unsupported("facts:adjust")
				}
				return adjusted
			}
		}
		return t
	}
	return ta.Unsupported("flow:instanceof")
}

// narrowTypeByInImpl ports the in-keyword arm for object-membered unions.
func (ec *ExprChecker) narrowTypeByInImpl(f *flowState, t TypeIndex, expr NodeIndex, assumeTrue bool) TypeIndex {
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
	if !match {
		return t
	}
	leftType := ec.CheckExpression(NodeRef{Arena: f.aid, Node: bin.Left})
	if _, bad := ta.IsUnsupported(leftType); bad {
		return leftType
	}
	regular := ta.GetRegularTypeOfLiteralType(leftType)
	if ta.Flags(regular)&(checker.TypeFlagsStringLiteral|checker.TypeFlagsNumberLiteral) == 0 {
		// Not usable as a property name in the ported world.
		return t
	}
	var name string
	if ta.Flags(regular)&checker.TypeFlagsStringLiteral != 0 {
		name = ec.ps.GString(ta.Literal(regular).Str)
	} else {
		name = ta.numberLiteralValue(regular).String()
	}
	isKnown := false
	bail := false
	forEachMember(ta, t, func(m TypeIndex) {
		possible, ok := ec.typePresencePossible(m, name, true)
		if !ok {
			bail = true
			return
		}
		if possible {
			isKnown = true
		}
	})
	if bail {
		return ta.Unsupported("flow:in-presence")
	}
	if isKnown {
		return ec.filterType(t, func(m TypeIndex) (bool, bool) {
			return ec.typePresencePossible(m, name, assumeTrue)
		})
	}
	if assumeTrue {
		// Unknown property: the oracle intersects with Record<X, unknown>.
		return ta.Unsupported("flow:in-record")
	}
	return t
}

func (ec *ExprChecker) typePresencePossible(t TypeIndex, name string, assumeTrue bool) (bool, bool) {
	ta := ec.arena()
	if !ta.IsObject(t) {
		if ta.Flags(t)&checker.TypeFlagsNullable != 0 {
			// null/undefined have no properties or index signatures.
			return !assumeTrue, true
		}
		return false, false // primitives need apparent-type members
	}
	_, found, ok := ec.propertyTypeOfObject(t, name)
	if !ok {
		return false, false
	}
	if found {
		// Optionality would allow presence either way; the ported member
		// tables keep the optional flag on the symbol.
		for _, p := range ta.Props(t) {
			if ec.ps.GString(ec.ps.nameOf(p)) == name {
				if ec.ps.FlagsOf(p)&ast.SymbolFlagsOptional != 0 {
					return true, true
				}
				break
			}
		}
		return assumeTrue, true
	}
	numeric := isNumericLiteralName(name)
	for _, info := range ta.IndexInfos(t) {
		if info.Key == ta.StringType || (numeric && info.Key == ta.NumberType) {
			return true, true
		}
	}
	return !assumeTrue, true
}
