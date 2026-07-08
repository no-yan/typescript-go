package astsoa

import (
	"github.com/microsoft/typescript-go/internal/ast"
	"github.com/microsoft/typescript-go/internal/checker"
	"github.com/microsoft/typescript-go/internal/jsnum"
)

// This file ports checker.checkBinaryLikeExpression for the operator subset
// whose result types don't require the assignability relation: arithmetic,
// comparisons, equality, instanceof/in, logical and coalescing operators,
// simple and compound assignment, and comma. Destructuring assignment
// targets are declared out of scope.

func (ec *ExprChecker) checkBinaryExpression(nr NodeRef) TypeIndex {
	a := ec.tr.fileArena(nr.Arena)
	ta := ec.arena()
	b := a.AsBinaryExpression(nr.Node)
	operator := a.Kind(b.OperatorToken)

	if operator == ast.KindEqualsToken {
		if k := a.Kind(b.Left); k == ast.KindObjectLiteralExpression || k == ast.KindArrayLiteralExpression {
			return ta.Unsupported("expr:destructuring-assignment")
		}
	}
	leftType := ec.CheckExpression(NodeRef{Arena: nr.Arena, Node: b.Left})
	rightType := ec.CheckExpression(NodeRef{Arena: nr.Arena, Node: b.Right})

	switch operator {
	case ast.KindAsteriskToken, ast.KindAsteriskAsteriskToken, ast.KindAsteriskEqualsToken, ast.KindAsteriskAsteriskEqualsToken,
		ast.KindSlashToken, ast.KindSlashEqualsToken, ast.KindPercentToken, ast.KindPercentEqualsToken, ast.KindMinusToken,
		ast.KindMinusEqualsToken, ast.KindLessThanLessThanToken, ast.KindLessThanLessThanEqualsToken, ast.KindGreaterThanGreaterThanToken,
		ast.KindGreaterThanGreaterThanEqualsToken, ast.KindGreaterThanGreaterThanGreaterThanToken, ast.KindGreaterThanGreaterThanGreaterThanEqualsToken,
		ast.KindBarToken, ast.KindBarEqualsToken, ast.KindCaretToken, ast.KindCaretEqualsToken, ast.KindAmpersandToken, ast.KindAmpersandEqualsToken:
		if bad := firstUnsupported(ta, leftType, rightType); bad != 0 {
			return bad
		}
		// The boolean-operand suggestion path returns numberType, matching
		// the general case; checkNonNullType effects are diagnostics.
		bothAnyish := ta.Flags(leftType)&checker.TypeFlagsAnyOrUnknown != 0 && ta.Flags(rightType)&checker.TypeFlagsAnyOrUnknown != 0
		if bothAnyish || !ec.maybeTypeOfKind(leftType, checker.TypeFlagsBigIntLike) && !ec.maybeTypeOfKind(rightType, checker.TypeFlagsBigIntLike) {
			return ta.NumberType
		}
		if ec.bothAreBigIntLike(leftType, rightType) {
			// >>> on bigints is an error, but the checker still assigns
			// bigintType as the result.
			return ta.BigintType
		}
		return ta.Unsupported("expr:bigint-mix") // checker: operator error → errorType

	case ast.KindPlusToken, ast.KindPlusEqualsToken:
		if bad := firstUnsupported(ta, leftType, rightType); bad != 0 {
			return bad
		}
		leftNum, ok1 := ec.isTypeAssignableToKindStrict(leftType, checker.TypeFlagsNumberLike)
		rightNum, ok2 := ec.isTypeAssignableToKindStrict(rightType, checker.TypeFlagsNumberLike)
		leftBig, ok3 := ec.isTypeAssignableToKindStrict(leftType, checker.TypeFlagsBigIntLike)
		rightBig, ok4 := ec.isTypeAssignableToKindStrict(rightType, checker.TypeFlagsBigIntLike)
		leftStr, ok5 := ec.isTypeAssignableToKindStrict(leftType, checker.TypeFlagsStringLike)
		rightStr, ok6 := ec.isTypeAssignableToKindStrict(rightType, checker.TypeFlagsStringLike)
		if !(ok1 && ok2 && ok3 && ok4 && ok5 && ok6) {
			return ta.Unsupported("expr:plus-operands")
		}
		switch {
		case leftNum && rightNum:
			return ta.NumberType
		case leftBig && rightBig:
			return ta.BigintType
		case leftStr || rightStr:
			return ta.StringType
		case ta.Flags(leftType)&checker.TypeFlagsAny != 0 || ta.Flags(rightType)&checker.TypeFlagsAny != 0:
			return ta.AnyType
		}
		return ta.Unsupported("expr:plus-mismatch") // checker: operator error → anyType

	case ast.KindLessThanToken, ast.KindGreaterThanToken, ast.KindLessThanEqualsToken, ast.KindGreaterThanEqualsToken,
		ast.KindEqualsEqualsToken, ast.KindExclamationEqualsToken, ast.KindEqualsEqualsEqualsToken, ast.KindExclamationEqualsEqualsToken,
		ast.KindInstanceOfKeyword, ast.KindInKeyword:
		if bad := firstUnsupported(ta, leftType, rightType); bad != 0 {
			return bad
		}
		return ta.BooleanType

	case ast.KindAmpersandAmpersandToken, ast.KindAmpersandAmpersandEqualsToken:
		if bad := firstUnsupported(ta, leftType, rightType); bad != 0 {
			return bad
		}
		facts, ok := ec.typeFacts(leftType, checker.TypeFactsTruthy)
		if !ok {
			return ta.Unsupported("facts:filter")
		}
		resultType := leftType
		if facts != 0 {
			t := leftType
			if !ec.tr.strictNullChecks {
				t = ec.getBaseTypeOfLiteralType(rightType)
			}
			falsy := ec.extractDefinitelyFalsyTypes(t)
			if bad := firstUnsupported(ta, falsy); bad != 0 {
				return bad
			}
			resultType = ta.GetUnionType([]TypeIndex{falsy, rightType})
		}
		return resultType

	case ast.KindBarBarToken, ast.KindBarBarEqualsToken:
		if bad := firstUnsupported(ta, leftType, rightType); bad != 0 {
			return bad
		}
		facts, ok := ec.typeFacts(leftType, checker.TypeFactsFalsy)
		if !ok {
			return ta.Unsupported("facts:filter")
		}
		resultType := leftType
		if facts != 0 {
			truthyLeft := ec.getNonNullableType(ec.removeDefinitelyFalsyTypes(leftType))
			if bad := firstUnsupported(ta, truthyLeft); bad != 0 {
				return bad
			}
			resultType = ec.getUnionTypeSubtype([]TypeIndex{truthyLeft, rightType})
		}
		return resultType

	case ast.KindQuestionQuestionToken, ast.KindQuestionQuestionEqualsToken:
		if bad := firstUnsupported(ta, leftType, rightType); bad != 0 {
			return bad
		}
		facts, ok := ec.typeFacts(leftType, checker.TypeFactsEQUndefinedOrNull)
		if !ok {
			return ta.Unsupported("facts:filter")
		}
		resultType := leftType
		if facts != 0 {
			nonNullLeft := ec.getNonNullableType(leftType)
			if bad := firstUnsupported(ta, nonNullLeft); bad != 0 {
				return bad
			}
			resultType = ec.getUnionTypeSubtype([]TypeIndex{nonNullLeft, rightType})
		}
		return resultType

	case ast.KindEqualsToken, ast.KindCommaToken:
		if bad := firstUnsupported(ta, leftType, rightType); bad != 0 {
			return bad
		}
		return rightType
	}
	return ta.Unsupported("expr:binary-" + operator.String())
}

func firstUnsupported(ta *TypeArena, types ...TypeIndex) TypeIndex {
	for _, t := range types {
		if _, bad := ta.IsUnsupported(t); bad {
			return t
		}
	}
	return 0
}

func (ec *ExprChecker) bothAreBigIntLike(left, right TypeIndex) bool {
	f := checker.TypeFlagsBigIntLike | checker.TypeFlagsAnyOrUnknown
	return ec.isTypeAssignableToKindApprox(left, f) && ec.isTypeAssignableToKindApprox(right, f)
}

// isTypeAssignableToKindApprox covers the flags shortcut plus the primitive
// relation cases this slice needs (literal/union sources against primitive
// kind targets); never is assignable to everything.
func (ec *ExprChecker) isTypeAssignableToKindApprox(t TypeIndex, kind checker.TypeFlags) bool {
	ok, valid := ec.isTypeAssignableToKindEx(t, kind, false)
	return valid && ok
}

func (ec *ExprChecker) isTypeAssignableToKindStrict(t TypeIndex, kind checker.TypeFlags) (bool, bool) {
	return ec.isTypeAssignableToKindEx(t, kind, true)
}

// isTypeAssignableToKindEx mirrors checker.isTypeAssignableToKindEx with an
// approximated relation fallback: unions distribute over members, literal
// flags fall inside the *Like masks directly, never is assignable to
// everything, and structured/instantiable sources report not-ported.
func (ec *ExprChecker) isTypeAssignableToKindEx(t TypeIndex, kind checker.TypeFlags, strict bool) (bool, bool) {
	ta := ec.arena()
	flags := ta.Flags(t)
	if flags&kind != 0 {
		return true, true
	}
	if strict && flags&(checker.TypeFlagsAnyOrUnknown|checker.TypeFlagsVoid|checker.TypeFlagsUndefined|checker.TypeFlagsNull) != 0 {
		return false, true
	}
	switch {
	case flags&checker.TypeFlagsNever != 0:
		return true, true
	case flags&checker.TypeFlagsUnion != 0:
		for _, m := range ta.UnionMembers(t) {
			ok, valid := ec.isTypeAssignableToKindEx(m, kind, strict)
			if !valid {
				return false, false
			}
			if !ok {
				return false, true
			}
		}
		return true, true
	case flags&(checker.TypeFlagsObject|checker.TypeFlagsNonPrimitive) != 0:
		// Objects are only assignable to the NonPrimitive kind (handled by
		// the flags check above when requested).
		return false, true
	case flags&checker.TypeFlagsAnyOrUnknown != 0:
		// Non-strict: any/unknown → relation says yes for any primitive kind.
		return flags&checker.TypeFlagsAny != 0, true
	case flags&(checker.TypeFlagsPrimitive|checker.TypeFlagsLiteral) != 0:
		// Primitive/literal source against a kind it doesn't intersect.
		return false, true
	}
	return false, false // enums, type parameters, intersections: not ported
}

// ── literal base types and falsy decomposition ─────────────────────────────

// getBaseTypeOfLiteralType mirrors the checker (enum-likes are unported).
func (ec *ExprChecker) getBaseTypeOfLiteralType(t TypeIndex) TypeIndex {
	ta := ec.arena()
	flags := ta.Flags(t)
	switch {
	case flags&checker.TypeFlagsEnumLike != 0:
		return ta.Unsupported("expr:enum-literal")
	case flags&(checker.TypeFlagsStringLiteral|checker.TypeFlagsTemplateLiteral|checker.TypeFlagsStringMapping) != 0:
		return ta.StringType
	case flags&checker.TypeFlagsNumberLiteral != 0:
		return ta.NumberType
	case flags&checker.TypeFlagsBigIntLiteral != 0:
		return ta.BigintType
	case flags&checker.TypeFlagsBooleanLiteral != 0:
		return ta.BooleanType
	case flags&checker.TypeFlagsUnion != 0:
		return ec.mapType(t, ec.getBaseTypeOfLiteralType)
	}
	return t
}

// mapType mirrors the checker's union-distributing mapType (literal-reduction
// union). Unsupported member results propagate.
func (ec *ExprChecker) mapType(t TypeIndex, f func(TypeIndex) TypeIndex) TypeIndex {
	ta := ec.arena()
	if ta.Flags(t)&checker.TypeFlagsUnion == 0 {
		return f(t)
	}
	members := ta.UnionMembers(t)
	mapped := make([]TypeIndex, len(members))
	for i, m := range members {
		mapped[i] = f(m)
		if _, bad := ta.IsUnsupported(mapped[i]); bad {
			return mapped[i]
		}
	}
	return ta.GetUnionType(mapped)
}

func (ec *ExprChecker) removeDefinitelyFalsyTypes(t TypeIndex) TypeIndex {
	return ec.filterType(t, func(m TypeIndex) (bool, bool) {
		facts, ok := ec.typeFacts(m, checker.TypeFactsTruthy)
		return facts != 0, ok
	})
}

func (ec *ExprChecker) extractDefinitelyFalsyTypes(t TypeIndex) TypeIndex {
	return ec.mapType(t, ec.getDefinitelyFalsyPartOfType)
}

func (ec *ExprChecker) getDefinitelyFalsyPartOfType(t TypeIndex) TypeIndex {
	ta := ec.arena()
	flags := ta.Flags(t)
	switch {
	case flags&checker.TypeFlagsString != 0:
		return ec.getEmptyStringType()
	case flags&checker.TypeFlagsNumber != 0:
		return ec.getZeroType()
	case flags&checker.TypeFlagsBigInt != 0:
		return ec.getZeroBigIntType()
	case t == ta.RegularFalseType || t == ta.FalseType ||
		flags&(checker.TypeFlagsVoid|checker.TypeFlagsUndefined|checker.TypeFlagsNull|checker.TypeFlagsAnyOrUnknown) != 0 ||
		flags&checker.TypeFlagsStringLiteral != 0 && ec.ps.GString(ta.Literal(t).Str) == "" ||
		flags&checker.TypeFlagsNumberLiteral != 0 && ta.numberLiteralValue(t) == 0 ||
		flags&checker.TypeFlagsBigIntLiteral != 0 && !ta.Literal(t).Neg && ec.ps.GString(ta.Literal(t).Str) == "0":
		return t
	}
	return ta.NeverType
}

func (ec *ExprChecker) getEmptyStringType() TypeIndex {
	if ec.emptyString == 0 {
		ec.emptyString = ec.arena().GetStringLiteralType("")
	}
	return ec.emptyString
}

func (ec *ExprChecker) getZeroType() TypeIndex {
	if ec.zeroType == 0 {
		ec.zeroType = ec.arena().GetNumberLiteralType(0)
	}
	return ec.zeroType
}

func (ec *ExprChecker) getZeroBigIntType() TypeIndex {
	if ec.zeroBigInt == 0 {
		ec.zeroBigInt = ec.arena().GetBigIntLiteralType(jsnum.PseudoBigInt{Negative: false, Base10Value: "0"})
	}
	return ec.zeroBigInt
}

// ── subtype-reduced unions (getUnionTypeEx UnionReductionSubtype subset) ───

// getUnionTypeSubtype mirrors getUnionTypeEx with UnionReductionSubtype for
// primitive and literal members: a member is dropped when another member is
// a proper supertype (literal vs its base primitive, undefined vs void), and
// mutual subtypes (fresh/regular twins, duplicates) keep the first
// occurrence. Structured members would need the full relation: unions
// containing distinct object types are declared out of scope.
func (ec *ExprChecker) getUnionTypeSubtype(types []TypeIndex) TypeIndex {
	ta := ec.arena()
	// Flatten and de-duplicate via the literal-reduction union first
	// (mirrors addTypesToUnion; any/unknown/never collapse happens there).
	flat := ta.GetUnionType(types)
	if ta.Flags(flat)&checker.TypeFlagsUnion == 0 {
		return flat
	}
	set := ta.UnionMembers(flat)

	var kept []TypeIndex
	for i, t := range set {
		redundant := false
		for j, u := range set {
			if i == j {
				continue
			}
			tu, ok1 := ec.isSubtypeOfApprox(t, u)
			ut, ok2 := ec.isSubtypeOfApprox(u, t)
			if !ok1 || !ok2 {
				return ta.Unsupported("union:subtype-relation")
			}
			if tu && (!ut || j < i) {
				redundant = true
				break
			}
		}
		if !redundant {
			kept = append(kept, t)
		}
	}
	if len(kept) == len(set) {
		return flat
	}
	return ta.GetUnionType(kept)
}

// isSubtypeOfApprox decides subtype-ness for the primitive world: identical
// types, fresh/regular twins, literals against their base primitive, and
// undefined against void. Pairs needing the structural relation report
// not-ported.
func (ec *ExprChecker) isSubtypeOfApprox(s, t TypeIndex) (bool, bool) {
	ta := ec.arena()
	if s == t {
		return true, true
	}
	sf, tf := ta.Flags(s), ta.Flags(t)
	// Fresh/regular twins of the same literal.
	if sf&checker.TypeFlagsFreshable != 0 && tf&checker.TypeFlagsFreshable != 0 &&
		ta.GetRegularTypeOfLiteralType(s) == ta.GetRegularTypeOfLiteralType(t) {
		return true, true
	}
	switch {
	case sf&(checker.TypeFlagsStringLiteral|checker.TypeFlagsTemplateLiteral|checker.TypeFlagsStringMapping) != 0 && tf&checker.TypeFlagsString != 0,
		sf&checker.TypeFlagsNumberLiteral != 0 && tf&checker.TypeFlagsNumber != 0,
		sf&checker.TypeFlagsBigIntLiteral != 0 && tf&checker.TypeFlagsBigInt != 0,
		sf&checker.TypeFlagsBooleanLiteral != 0 && tf&checker.TypeFlagsBoolean != 0,
		sf&checker.TypeFlagsUndefined != 0 && tf&checker.TypeFlagsVoid != 0:
		return true, true
	}
	// Distinct primitives/literals of unrelated kinds are never subtypes.
	prim := checker.TypeFlagsPrimitive | checker.TypeFlagsLiteral | checker.TypeFlagsVoid
	if sf&prim != 0 && tf&prim != 0 {
		return false, true
	}
	// One structured member against primitives: primitives are not subtypes
	// of object types in general only when the object is non-empty — that
	// distinction needs the relation, except for the reverse direction:
	// an object type is never a subtype of a primitive.
	if ta.IsObject(s) && tf&prim != 0 {
		return false, true
	}
	// null/undefined against object-like targets: decidable in both modes.
	if sf&checker.TypeFlagsNullable != 0 && (ta.IsObject(t) || tf&checker.TypeFlagsNonPrimitive != 0) {
		return !ec.tr.strictNullChecks, true
	}
	if ta.IsObject(s) && ta.IsObject(t) {
		return ec.disproveObjectSubtype(s, t)
	}
	return false, false
}

// disproveObjectSubtype applies the sound object-object refutations: a
// required property of t missing from s, or a shared property whose types
// are provably non-assignable (the discriminated-union case). Anything else
// still needs the full structural relation and reports not-ported.
func (ec *ExprChecker) disproveObjectSubtype(s, t TypeIndex) (bool, bool) {
	ta := ec.arena()
	ec.tr.ResolveMembers(s)
	ec.tr.ResolveMembers(t)
	for _, tp := range ta.Props(t) {
		name := ec.ps.nameOf(tp)
		var sp SymbolRef
		for _, p := range ta.Props(s) {
			if ec.ps.nameOf(p) == name {
				sp = p
				break
			}
		}
		if sp.Sym == 0 {
			if ec.ps.FlagsOf(tp)&ast.SymbolFlagsOptional == 0 {
				return false, true
			}
			continue
		}
		spt := ec.tr.TypeOfSymbol(sp)
		tpt := ec.tr.TypeOfSymbol(tp)
		if _, bad := ta.IsUnsupported(spt); bad {
			continue
		}
		if _, bad := ta.IsUnsupported(tpt); bad {
			continue
		}
		assignable, ok := ec.isAssignableApprox(spt, tpt)
		if ok && !assignable {
			return false, true
		}
	}
	return false, false
}
