package astsoa

// exprequality.go — slice B of the flow-narrowing port: equality narrowing
// (narrowTypeByEquality), typeof narrowing (narrowTypeByTypeof /
// narrowTypeByTypeName / narrowTypeByTypeFacts), optional-chain containment,
// and discriminant-property narrowing. The comparable/subtype decisions stay
// within the primitive+object-membership world; anything needing the full
// structural relations bails with ok=false and surfaces as a lockstep skip.

import (
	"github.com/microsoft/typescript-go/internal/ast"
	"github.com/microsoft/typescript-go/internal/checker"
)

// ── equality (narrowTypeByEquality) ─────────────────────────────────────────

func (ec *ExprChecker) narrowTypeByEquality(f *flowState, t TypeIndex, operator ast.Kind, value NodeIndex, assumeTrue bool) TypeIndex {
	ta := ec.arena()
	if ta.Flags(t)&checker.TypeFlagsAny != 0 {
		return t
	}
	if operator == ast.KindExclamationEqualsToken || operator == ast.KindExclamationEqualsEqualsToken {
		assumeTrue = !assumeTrue
	}
	valueType := ec.CheckExpression(NodeRef{Arena: f.aid, Node: value})
	if _, bad := ta.IsUnsupported(valueType); bad {
		return valueType
	}
	doubleEquals := operator == ast.KindEqualsEqualsToken || operator == ast.KindExclamationEqualsToken
	if ta.Flags(valueType)&checker.TypeFlagsNullable != 0 {
		if !ec.tr.strictNullChecks {
			return t
		}
		var facts checker.TypeFacts
		switch {
		case doubleEquals:
			if assumeTrue {
				facts = checker.TypeFactsEQUndefinedOrNull
			} else {
				facts = checker.TypeFactsNEUndefinedOrNull
			}
		case ta.Flags(valueType)&checker.TypeFlagsNull != 0:
			if assumeTrue {
				facts = checker.TypeFactsEQNull
			} else {
				facts = checker.TypeFactsNENull
			}
		default:
			if assumeTrue {
				facts = checker.TypeFactsEQUndefined
			} else {
				facts = checker.TypeFactsNEUndefined
			}
		}
		adjusted, ok := ec.getAdjustedTypeWithFacts(t, facts)
		if !ok {
			return ta.Unsupported("facts:adjust")
		}
		return adjusted
	}
	if assumeTrue {
		if !doubleEquals {
			if ta.Flags(t)&checker.TypeFlagsUnknown != 0 {
				return ta.Unsupported("flow:unknown-equality")
			}
			someEmpty, ok := ec.someEmptyAnonymousObject(t)
			if !ok {
				return ta.Unsupported("flow:empty-object")
			}
			if someEmpty {
				return ta.Unsupported("flow:empty-object")
			}
		}
		filtered := ec.filterType(t, func(m TypeIndex) (bool, bool) {
			comparable, ok := ec.areTypesComparableApprox(m, valueType)
			if !ok {
				return false, false
			}
			if comparable {
				return true, true
			}
			return doubleEquals && isCoercibleUnderDoubleEqualsFlags(ta.Flags(m), ta.Flags(valueType)), true
		})
		if _, bad := ta.IsUnsupported(filtered); bad {
			return filtered
		}
		return ec.replacePrimitivesWithLiterals(filtered, valueType)
	}
	if ta.Flags(valueType)&checker.TypeFlagsUnit != 0 {
		return ec.filterType(t, func(m TypeIndex) (bool, bool) {
			if ta.Flags(m)&checker.TypeFlagsInstantiable != 0 {
				// isUnitLikeType consults the constraint: unported.
				return false, false
			}
			if ta.Flags(m)&checker.TypeFlagsUnit == 0 {
				return true, true
			}
			comparable, ok := ec.areTypesComparableApprox(m, valueType)
			if !ok {
				return false, false
			}
			return !comparable, true
		})
	}
	return t
}

func (ec *ExprChecker) narrowTypeByOptionalChainContainment(f *flowState, t TypeIndex, operator ast.Kind, value NodeIndex, assumeTrue bool) TypeIndex {
	ta := ec.arena()
	equalsOperator := operator == ast.KindEqualsEqualsToken || operator == ast.KindEqualsEqualsEqualsToken
	nullableFlags := checker.TypeFlagsUndefined
	if operator == ast.KindEqualsEqualsToken || operator == ast.KindExclamationEqualsToken {
		nullableFlags = checker.TypeFlagsNullable
	}
	valueType := ec.CheckExpression(NodeRef{Arena: f.aid, Node: value})
	if _, bad := ta.IsUnsupported(valueType); bad {
		return valueType
	}
	removeNullable := equalsOperator != assumeTrue && ec.everyTypeFlags(valueType, func(fl checker.TypeFlags) bool { return fl&nullableFlags != 0 }) ||
		equalsOperator == assumeTrue && ec.everyTypeFlags(valueType, func(fl checker.TypeFlags) bool {
			return fl&(checker.TypeFlagsAnyOrUnknown|nullableFlags) == 0
		})
	if removeNullable {
		adjusted, ok := ec.getAdjustedTypeWithFacts(t, checker.TypeFactsNEUndefinedOrNull)
		if !ok {
			return ta.Unsupported("facts:adjust")
		}
		return adjusted
	}
	return t
}

func (ec *ExprChecker) everyTypeFlags(t TypeIndex, pred func(checker.TypeFlags) bool) bool {
	ta := ec.arena()
	if ta.Flags(t)&checker.TypeFlagsUnion != 0 {
		for _, m := range ta.UnionMembers(t) {
			if !pred(ta.Flags(m)) {
				return false
			}
		}
		return true
	}
	return pred(ta.Flags(t))
}

// ── typeof narrowing ────────────────────────────────────────────────────────

var typeofNEFactsArena = map[string]checker.TypeFacts{
	"string":    checker.TypeFactsTypeofNEString,
	"number":    checker.TypeFactsTypeofNENumber,
	"bigint":    checker.TypeFactsTypeofNEBigInt,
	"boolean":   checker.TypeFactsTypeofNEBoolean,
	"symbol":    checker.TypeFactsTypeofNESymbol,
	"undefined": checker.TypeFactsNEUndefined,
	"object":    checker.TypeFactsTypeofNEObject,
	"function":  checker.TypeFactsTypeofNEFunction,
}

func (ec *ExprChecker) narrowTypeByTypeof(f *flowState, t TypeIndex, typeofExpr NodeIndex, operator ast.Kind, literal NodeIndex, assumeTrue bool) TypeIndex {
	ta := ec.arena()
	a := ec.tr.fileArena(f.aid)
	if operator == ast.KindExclamationEqualsToken || operator == ast.KindExclamationEqualsEqualsToken {
		assumeTrue = !assumeTrue
	}
	var literalText string
	if a.Kind(literal) == ast.KindStringLiteral {
		literalText = a.String(a.AsStringLiteral(literal).Text)
	} else {
		literalText = a.String(a.AsNoSubstitutionTemplateLiteral(literal).Text)
	}
	target := ec.getReferenceCandidate(f.aid, a.AsTypeOfExpression(typeofExpr).Expression)
	match, ok := ec.isMatchingReference(f.aid, f.reference, target)
	if !ok {
		return ta.Unsupported("flow:matching-reference")
	}
	if !match {
		if ec.tr.strictNullChecks {
			chained, ok := ec.optionalChainContainsReference(f.aid, target, f.reference)
			if !ok {
				return ta.Unsupported("flow:matching-reference")
			}
			if chained && assumeTrue == (literalText != "undefined") {
				adjusted, ok := ec.getAdjustedTypeWithFacts(t, checker.TypeFactsNEUndefinedOrNull)
				if !ok {
					return ta.Unsupported("facts:adjust")
				}
				t = adjusted
			}
		}
		access, ok := ec.getDiscriminantPropertyAccess(f, t, target)
		if !ok {
			return ta.Unsupported("flow:discriminant-detect")
		}
		if access != 0 {
			return ec.narrowTypeByDiscriminant(f, t, access, func(pt TypeIndex) TypeIndex {
				return ec.narrowTypeByLiteralExpression(pt, literalText, assumeTrue)
			})
		}
		return t
	}
	return ec.narrowTypeByLiteralExpression(t, literalText, assumeTrue)
}

func (ec *ExprChecker) narrowTypeByLiteralExpression(t TypeIndex, literalText string, assumeTrue bool) TypeIndex {
	ta := ec.arena()
	if assumeTrue {
		return ec.narrowTypeByTypeName(t, literalText)
	}
	facts, found := typeofNEFactsArena[literalText]
	if !found {
		facts = checker.TypeFactsTypeofNEHostObject
	}
	adjusted, ok := ec.getAdjustedTypeWithFacts(t, facts)
	if !ok {
		return ta.Unsupported("facts:adjust")
	}
	return adjusted
}

// impliedTypeKind names the implied type of a typeof witness; the Function
// case stands in for globalFunctionType (membership decided by call/construct
// signatures instead of a structural relation).
type impliedTypeKind int

const (
	impliedString impliedTypeKind = iota
	impliedNumber
	impliedBigInt
	impliedBoolean
	impliedSymbol
	impliedNonPrimitive
	impliedNull
	impliedUndefined
	impliedFunction
)

func (ec *ExprChecker) narrowTypeByTypeName(t TypeIndex, typeName string) TypeIndex {
	ta := ec.arena()
	switch typeName {
	case "string":
		return ec.narrowTypeByTypeFacts(t, impliedString, checker.TypeFactsTypeofEQString)
	case "number":
		return ec.narrowTypeByTypeFacts(t, impliedNumber, checker.TypeFactsTypeofEQNumber)
	case "bigint":
		return ec.narrowTypeByTypeFacts(t, impliedBigInt, checker.TypeFactsTypeofEQBigInt)
	case "boolean":
		return ec.narrowTypeByTypeFacts(t, impliedBoolean, checker.TypeFactsTypeofEQBoolean)
	case "symbol":
		return ec.narrowTypeByTypeFacts(t, impliedSymbol, checker.TypeFactsTypeofEQSymbol)
	case "object":
		if ta.Flags(t)&checker.TypeFlagsAny != 0 {
			return t
		}
		obj := ec.narrowTypeByTypeFacts(t, impliedNonPrimitive, checker.TypeFactsTypeofEQObject)
		nul := ec.narrowTypeByTypeFacts(t, impliedNull, checker.TypeFactsEQNull)
		if u := firstUnsupported(ta, obj, nul); u != 0 {
			return u
		}
		return ta.GetUnionType([]TypeIndex{obj, nul})
	case "function":
		if ta.Flags(t)&checker.TypeFlagsAny != 0 {
			return t
		}
		return ec.narrowTypeByTypeFacts(t, impliedFunction, checker.TypeFactsTypeofEQFunction)
	case "undefined":
		return ec.narrowTypeByTypeFacts(t, impliedUndefined, checker.TypeFactsEQUndefined)
	}
	return ec.narrowTypeByTypeFacts(t, impliedNonPrimitive, checker.TypeFactsTypeofEQHostObject)
}

// narrowTypeByTypeFacts mirrors the oracle's mapType over constituents:
// members related to the implied type keep-or-drop by facts; unrelated
// members with the facts would need intersections (unported) and bail.
func (ec *ExprChecker) narrowTypeByTypeFacts(t TypeIndex, implied impliedTypeKind, facts checker.TypeFacts) TypeIndex {
	ta := ec.arena()
	mapped, ok := ec.mapTypeOK(t, func(m TypeIndex) (TypeIndex, bool) {
		mf := ta.Flags(m)
		if mf&checker.TypeFlagsAnyOrUnknown != 0 {
			// The strict subtype relation has no any-source shortcut, so the
			// oracle reaches isTypeSubtypeOf(implied, any/unknown) and
			// returns the implied type.
			return ec.impliedTypeIndex(implied)
		}
		related, ok := ec.relatedToImpliedType(m, implied)
		if !ok {
			return 0, false
		}
		if related {
			mFacts, ok := ec.typeFacts(m, facts)
			if !ok {
				return 0, false
			}
			if mFacts != 0 {
				return m, true
			}
			return ta.NeverType, true
		}
		// isTypeSubtypeOf(implied, member): outside strict mode the nullable
		// implied types are subtypes of every non-never member.
		if !ec.tr.strictNullChecks {
			switch implied {
			case impliedNull:
				return ta.NullType, true
			case impliedUndefined:
				return ta.UndefinedType, true
			}
		}
		// The oracle's remaining arms produce the implied type (when it is a
		// subtype of the member) or an intersection; both need structural
		// relations. The only concrete member where either can fire is an
		// (empty) object-like member, which relatedToImpliedType bailed on.
		mFacts, ok := ec.typeFacts(m, facts)
		if !ok {
			return 0, false
		}
		if mFacts != 0 {
			// The oracle intersects here. null/undefined against any implied
			// domain reduces to never (e.g. null & object); anything else is
			// unported.
			if mf&checker.TypeFlagsNullable != 0 {
				return ta.NeverType, true
			}
			return 0, false
		}
		return ta.NeverType, true
	})
	if !ok {
		return ta.Unsupported("flow:typeof-facts")
	}
	return mapped
}

// impliedTypeIndex resolves an implied kind to its arena type; the Function
// stand-in has no arena representation (globalFunctionType) and bails.
func (ec *ExprChecker) impliedTypeIndex(implied impliedTypeKind) (TypeIndex, bool) {
	ta := ec.arena()
	switch implied {
	case impliedString:
		return ta.StringType, true
	case impliedNumber:
		return ta.NumberType, true
	case impliedBigInt:
		return ta.BigintType, true
	case impliedBoolean:
		return ta.BooleanType, true
	case impliedSymbol:
		return ta.ESSymbolType, true
	case impliedNonPrimitive:
		return ta.NonPrimitiveType, true
	case impliedNull:
		return ta.NullType, true
	case impliedUndefined:
		return ta.UndefinedType, true
	}
	return 0, false
}

// relatedToImpliedType approximates isTypeRelatedTo(m, implied,
// strictSubtypeRelation) for the implied types typeof produces.
func (ec *ExprChecker) relatedToImpliedType(m TypeIndex, implied impliedTypeKind) (bool, bool) {
	ta := ec.arena()
	mf := ta.Flags(m)
	if mf&(checker.TypeFlagsInstantiable|checker.TypeFlagsIntersection|checker.TypeFlagsEnumLike) != 0 {
		return false, false
	}
	// Outside strict mode null/undefined are subtypes of every implied type;
	// the facts then decide keep-or-drop, mirroring the oracle.
	if !ec.tr.strictNullChecks && mf&checker.TypeFlagsNullable != 0 {
		return true, true
	}
	if ta.IsObject(m) {
		empty, ok := ec.isEmptyAnonymousObject(m)
		if !ok {
			return false, false
		}
		if empty {
			// Primitives are subtypes of {}: the oracle returns the implied
			// type for such members. Unported.
			return false, false
		}
	}
	switch implied {
	case impliedString:
		return mf&(checker.TypeFlagsString|checker.TypeFlagsStringLiteral) != 0, true
	case impliedNumber:
		return mf&(checker.TypeFlagsNumber|checker.TypeFlagsNumberLiteral) != 0, true
	case impliedBigInt:
		return mf&(checker.TypeFlagsBigInt|checker.TypeFlagsBigIntLiteral) != 0, true
	case impliedBoolean:
		return mf&(checker.TypeFlagsBoolean|checker.TypeFlagsBooleanLiteral) != 0, true
	case impliedSymbol:
		return mf&checker.TypeFlagsESSymbolLike != 0, true
	case impliedNull:
		return mf&checker.TypeFlagsNull != 0, true
	case impliedUndefined:
		return mf&checker.TypeFlagsUndefined != 0, true
	case impliedNonPrimitive:
		return mf&checker.TypeFlagsNonPrimitive != 0 || ta.IsObject(m), true
	case impliedFunction:
		if mf&checker.TypeFlagsNonPrimitive != 0 {
			// object (the keyword) ⊉ Function but Function ⊑ object: the
			// oracle produces globalFunctionType here. Unported.
			return false, false
		}
		if !ta.IsObject(m) {
			return false, true
		}
		ec.tr.ResolveMembers(m)
		return len(ta.CallSignatures(m)) != 0 || len(ta.ConstructSignatures(m)) != 0, true
	}
	return false, false
}

// ── comparability (areTypesComparable approximation) ───────────────────────

func (ec *ExprChecker) areTypesComparableApprox(a, b TypeIndex) (bool, bool) {
	ab, ok := ec.comparableToApprox(a, b)
	if !ok {
		return false, false
	}
	if ab {
		return true, true
	}
	return ec.comparableToApprox(b, a)
}

// comparableToApprox approximates isTypeComparableTo(source, target) in the
// primitive world. Directionally conservative: areTypesComparableApprox
// restores the symmetric closure.
func (ec *ExprChecker) comparableToApprox(s, t TypeIndex) (bool, bool) {
	ta := ec.arena()
	if s == t {
		return true, true
	}
	sf, tf := ta.Flags(s), ta.Flags(t)
	if sf&checker.TypeFlagsAnyOrUnknown != 0 && sf&checker.TypeFlagsUnknown == 0 {
		return true, true
	}
	if tf&checker.TypeFlagsAnyOrUnknown != 0 {
		return true, true
	}
	if sf&checker.TypeFlagsNever != 0 {
		return true, true
	}
	if (sf|tf)&(checker.TypeFlagsEnumLike|checker.TypeFlagsInstantiable|checker.TypeFlagsIntersection) != 0 {
		return false, false
	}
	if sf&checker.TypeFlagsUnion != 0 {
		for _, m := range ta.UnionMembers(s) {
			comparable, ok := ec.comparableToApprox(m, t)
			if !ok {
				return false, false
			}
			if !comparable {
				return false, true
			}
		}
		return true, true
	}
	if tf&checker.TypeFlagsUnion != 0 {
		for _, m := range ta.UnionMembers(t) {
			comparable, ok := ec.comparableToApprox(s, m)
			if !ok {
				return false, false
			}
			if comparable {
				return true, true
			}
		}
		return false, true
	}
	// Structured operands need the real relation, except that primitives
	// never compare to object types (and vice versa) outside {} — which the
	// empty check rules out.
	if ta.IsObject(s) || ta.IsObject(t) || (sf|tf)&checker.TypeFlagsNonPrimitive != 0 {
		if ta.IsObject(s) && ta.IsObject(t) {
			return false, false
		}
		if (sf&checker.TypeFlagsNonPrimitive != 0 && ta.IsObject(t)) || (tf&checker.TypeFlagsNonPrimitive != 0 && ta.IsObject(s)) {
			return true, true // object keyword vs object type: comparable
		}
		other := s
		if ta.IsObject(s) || sf&checker.TypeFlagsNonPrimitive != 0 {
			other = t
		}
		if of := ta.Flags(other); of&(checker.TypeFlagsUndefined|checker.TypeFlagsNull|checker.TypeFlagsVoid) != 0 {
			return !ec.tr.strictNullChecks, true
		}
		empty := false
		if ta.IsObject(s) {
			e, ok := ec.isEmptyAnonymousObject(s)
			if !ok {
				return false, false
			}
			empty = e
		}
		if ta.IsObject(t) {
			e, ok := ec.isEmptyAnonymousObject(t)
			if !ok {
				return false, false
			}
			empty = empty || e
		}
		if empty {
			return false, false
		}
		return false, true
	}
	if !ec.tr.strictNullChecks && (sf|tf)&checker.TypeFlagsNullable != 0 {
		return true, true
	}
	switch {
	case sf&(checker.TypeFlagsString|checker.TypeFlagsStringLiteral) != 0:
		if tf&checker.TypeFlagsString != 0 {
			return true, true
		}
		if sf&checker.TypeFlagsString != 0 && tf&checker.TypeFlagsStringLiteral != 0 {
			return true, true
		}
		return tf&checker.TypeFlagsStringLiteral != 0 &&
			ta.GetRegularTypeOfLiteralType(s) == ta.GetRegularTypeOfLiteralType(t), true
	case sf&(checker.TypeFlagsNumber|checker.TypeFlagsNumberLiteral) != 0:
		if tf&checker.TypeFlagsNumber != 0 {
			return true, true
		}
		if sf&checker.TypeFlagsNumber != 0 && tf&checker.TypeFlagsNumberLiteral != 0 {
			return true, true
		}
		return tf&checker.TypeFlagsNumberLiteral != 0 &&
			ta.GetRegularTypeOfLiteralType(s) == ta.GetRegularTypeOfLiteralType(t), true
	case sf&(checker.TypeFlagsBigInt|checker.TypeFlagsBigIntLiteral) != 0:
		if tf&checker.TypeFlagsBigInt != 0 {
			return true, true
		}
		if sf&checker.TypeFlagsBigInt != 0 && tf&checker.TypeFlagsBigIntLiteral != 0 {
			return true, true
		}
		return tf&checker.TypeFlagsBigIntLiteral != 0 &&
			ta.GetRegularTypeOfLiteralType(s) == ta.GetRegularTypeOfLiteralType(t), true
	case sf&(checker.TypeFlagsBoolean|checker.TypeFlagsBooleanLiteral) != 0:
		if tf&checker.TypeFlagsBoolean != 0 {
			return true, true
		}
		if sf&checker.TypeFlagsBoolean != 0 && tf&checker.TypeFlagsBooleanLiteral != 0 {
			return true, true
		}
		return tf&checker.TypeFlagsBooleanLiteral != 0 &&
			ta.GetRegularTypeOfLiteralType(s) == ta.GetRegularTypeOfLiteralType(t), true
	case sf&checker.TypeFlagsUndefined != 0:
		return tf&(checker.TypeFlagsUndefined|checker.TypeFlagsVoid) != 0, true
	case sf&checker.TypeFlagsVoid != 0:
		return tf&checker.TypeFlagsVoid != 0, true
	case sf&checker.TypeFlagsNull != 0:
		return tf&checker.TypeFlagsNull != 0, true
	case sf&checker.TypeFlagsESSymbolLike != 0:
		return tf&checker.TypeFlagsESSymbolLike != 0, true
	}
	return false, true
}

func isCoercibleUnderDoubleEqualsFlags(sf, tf checker.TypeFlags) bool {
	return sf&(checker.TypeFlagsNumber|checker.TypeFlagsString|checker.TypeFlagsBooleanLiteral) != 0 &&
		tf&(checker.TypeFlagsNumber|checker.TypeFlagsString|checker.TypeFlagsBoolean) != 0
}

// ── literal replacement (replacePrimitivesWithLiterals) ────────────────────

func (ec *ExprChecker) replacePrimitivesWithLiterals(typeWithPrimitives, typeWithLiterals TypeIndex) TypeIndex {
	ta := ec.arena()
	if ec.maybeTypeOfKind(typeWithPrimitives, checker.TypeFlagsString|checker.TypeFlagsNumber|checker.TypeFlagsBigInt) &&
		ec.maybeTypeOfKind(typeWithLiterals, checker.TypeFlagsStringLiteral|checker.TypeFlagsNumberLiteral|checker.TypeFlagsBigIntLiteral) {
		return ec.mapType(typeWithPrimitives, func(m TypeIndex) TypeIndex {
			mf := ta.Flags(m)
			switch {
			case mf&checker.TypeFlagsString != 0:
				return ec.extractTypesOfKind(typeWithLiterals, checker.TypeFlagsString|checker.TypeFlagsStringLiteral)
			case mf&checker.TypeFlagsNumber != 0:
				return ec.extractTypesOfKind(typeWithLiterals, checker.TypeFlagsNumber|checker.TypeFlagsNumberLiteral)
			case mf&checker.TypeFlagsBigInt != 0:
				return ec.extractTypesOfKind(typeWithLiterals, checker.TypeFlagsBigInt|checker.TypeFlagsBigIntLiteral)
			}
			return m
		})
	}
	return typeWithPrimitives
}

func (ec *ExprChecker) extractTypesOfKind(t TypeIndex, kind checker.TypeFlags) TypeIndex {
	ta := ec.arena()
	return ec.filterType(t, func(m TypeIndex) (bool, bool) {
		return ta.Flags(m)&kind != 0, true
	})
}

// ── discriminant properties ─────────────────────────────────────────────────

// getDiscriminantPropertyAccess mirrors the oracle: returns the candidate
// access node (0 when none) once the accessed property is a discriminant of
// the union.
func (ec *ExprChecker) getDiscriminantPropertyAccess(f *flowState, computedType TypeIndex, expr NodeIndex) (NodeIndex, bool) {
	ta := ec.arena()
	declaredIsUnion := ta.Flags(f.declaredType)&checker.TypeFlagsUnion != 0
	if !declaredIsUnion && ta.Flags(computedType)&checker.TypeFlagsUnion == 0 {
		return 0, true
	}
	access, ok := ec.candidateDiscriminantPropertyAccess(f, expr)
	if !ok {
		return 0, false
	}
	if access == 0 {
		return 0, true
	}
	name, found, ok := ec.accessedPropertyName(f.aid, access)
	if !ok {
		return 0, false
	}
	if !found {
		return 0, true
	}
	t := computedType
	if declaredIsUnion && ec.isTypeSubsetOf(computedType, f.declaredType) {
		t = f.declaredType
	}
	disc, ok := ec.isDiscriminantPropertyApprox(t, name)
	if !ok {
		return 0, false
	}
	if !disc {
		return 0, true
	}
	return access, true
}

// candidateDiscriminantPropertyAccess ports
// getCandidateDiscriminantPropertyAccess for identifier references.
func (ec *ExprChecker) candidateDiscriminantPropertyAccess(f *flowState, expr NodeIndex) (NodeIndex, bool) {
	a := ec.tr.fileArena(f.aid)
	switch a.Kind(expr) {
	case ast.KindPropertyAccessExpression, ast.KindElementAccessExpression:
		match, ok := ec.isMatchingReference(f.aid, f.reference, accessExpressionOf(a, expr))
		if !ok {
			return 0, false
		}
		if match {
			return expr, true
		}
	case ast.KindIdentifier:
		sym := ec.resolvedRef(f.aid, expr)
		if sym.Sym == 0 || !ec.isConstantVariableRef(sym) {
			return 0, true
		}
		decl := ec.valueDeclOf(sym)
		if decl.Node == 0 || decl.Arena != f.aid {
			return 0, true
		}
		da := ec.tr.fileArena(decl.Arena)
		switch da.Kind(decl.Node) {
		case ast.KindVariableDeclaration:
			init := da.AsVariableDeclaration(decl.Node).Initializer
			if init == 0 || !isAccessExpressionKind(da.Kind(init)) {
				return 0, true
			}
			match, ok := ec.isMatchingReference(f.aid, f.reference, accessExpressionOf(da, init))
			if !ok {
				return 0, false
			}
			if match {
				return init, true
			}
		case ast.KindBindingElement:
			// `const { kind: x } = obj` aliasing is unported.
			return 0, false
		}
	}
	return 0, true
}

// isDiscriminantPropertyApprox mirrors isDiscriminantProperty: the union
// property must exist in every constituent, be non-uniform, include a
// literal type, and not be generic. Members missing the property make the
// oracle's later property lookup nil (no narrowing), so they report
// non-discriminant here for the same outcome.
func (ec *ExprChecker) isDiscriminantPropertyApprox(t TypeIndex, name string) (bool, bool) {
	ta := ec.arena()
	if ta.Flags(t)&checker.TypeFlagsUnion == 0 {
		return false, true
	}
	var propTypes []TypeIndex
	for _, m := range ta.UnionMembers(t) {
		if ta.Flags(m)&(checker.TypeFlagsInstantiable|checker.TypeFlagsIntersection) != 0 {
			return false, false
		}
		if !ta.IsObject(m) {
			// Nullable members contribute no property but leave the union
			// property synthetic-partial (still a discriminant candidate);
			// other primitives would need apparent-type members.
			if ta.Flags(m)&checker.TypeFlagsNullable != 0 {
				continue
			}
			return false, true
		}
		pt, found, ok := ec.propertyTypeOfObject(m, name)
		if !ok {
			return false, false
		}
		if !found {
			return false, true
		}
		propTypes = append(propTypes, pt)
	}
	if len(propTypes) == 0 {
		return false, true
	}
	nonUniform := false
	hasLiteral := false
	for _, pt := range propTypes {
		if pt != propTypes[0] {
			nonUniform = true
		}
		if ta.Flags(pt)&checker.TypeFlagsInstantiable != 0 {
			return false, false
		}
		// CheckFlagsHasLiteralType mirrors checker.isLiteralType: a union
		// counts only when every member is a unit type (enum-literal unions
		// count as-is), a non-union only when it is itself a unit type.
		if isLiteralTypeArena(ta, pt) {
			hasLiteral = true
		}
	}
	return nonUniform && hasLiteral, true
}

// isLiteralTypeArena ports checker.isLiteralType over arena types.
func isLiteralTypeArena(ta *TypeArena, t TypeIndex) bool {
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

// propertyTypeOfObject resolves an object type's named property type.
func (ec *ExprChecker) propertyTypeOfObject(t TypeIndex, name string) (TypeIndex, bool, bool) {
	ta := ec.arena()
	ec.tr.ResolveMembers(t)
	for _, p := range ta.Props(t) {
		if ec.ps.GString(ec.ps.nameOf(p)) == name {
			pt := ec.tr.TypeOfSymbol(p)
			if _, bad := ta.IsUnsupported(pt); bad {
				return 0, false, false
			}
			return pt, true, true
		}
	}
	return 0, false, true
}

// getTypeOfPropertyOfTypeApprox mirrors getTypeOfPropertyOfType: objects
// resolve directly; unions need the property in every constituent.
func (ec *ExprChecker) getTypeOfPropertyOfTypeApprox(t TypeIndex, name string) (TypeIndex, bool) {
	ta := ec.arena()
	if ta.IsObject(t) {
		pt, found, ok := ec.propertyTypeOfObject(t, name)
		if !ok {
			return 0, false
		}
		if !found {
			return 0, true
		}
		return pt, true
	}
	if ta.Flags(t)&checker.TypeFlagsUnion != 0 {
		var parts []TypeIndex
		for _, m := range ta.UnionMembers(t) {
			if !ta.IsObject(m) {
				return 0, true // partial property: the oracle reads nil
			}
			pt, found, ok := ec.propertyTypeOfObject(m, name)
			if !ok {
				return 0, false
			}
			if !found {
				return 0, true
			}
			parts = append(parts, pt)
		}
		return ta.GetUnionType(parts), true
	}
	return 0, true
}

// getTypeOfPropertyOrIndexSignatureApprox additionally consults index
// signatures (value | undefined, mirroring addOptionality).
func (ec *ExprChecker) getTypeOfPropertyOrIndexSignatureApprox(t TypeIndex, name string) (TypeIndex, bool) {
	ta := ec.arena()
	pt, ok := ec.getTypeOfPropertyOfTypeApprox(t, name)
	if !ok {
		return 0, false
	}
	if pt != 0 {
		return pt, true
	}
	if !ta.IsObject(t) {
		return 0, true
	}
	numeric := isNumericLiteralName(name)
	var stringIndex TypeIndex
	for _, info := range ta.IndexInfos(t) {
		if numeric && info.Key == ta.NumberType {
			return ta.GetUnionType([]TypeIndex{info.Value, ta.UndefinedType}), true
		}
		if info.Key == ta.StringType && stringIndex == 0 {
			stringIndex = info.Value
		}
	}
	if stringIndex != 0 {
		return ta.GetUnionType([]TypeIndex{stringIndex, ta.UndefinedType}), true
	}
	return 0, true
}

// narrowTypeByDiscriminant mirrors the oracle.
func (ec *ExprChecker) narrowTypeByDiscriminant(f *flowState, t TypeIndex, access NodeIndex, narrow func(TypeIndex) TypeIndex) TypeIndex {
	ta := ec.arena()
	a := ec.tr.fileArena(f.aid)
	propName, found, ok := ec.accessedPropertyName(f.aid, access)
	if !ok {
		return ta.Unsupported("flow:discriminant-detect")
	}
	if !found {
		return t
	}
	optionalChain := ec.isOptionalChainNode(f.aid, access)
	parentNonNull := a.Kind(a.Parent(access)) == ast.KindNonNullExpression
	removeNullable := ec.tr.strictNullChecks && (optionalChain || parentNonNull) && ec.maybeTypeOfKind(t, checker.TypeFlagsNullable)
	nonNullType := t
	if removeNullable {
		nn, ok := ec.getTypeWithFacts(t, checker.TypeFactsNEUndefinedOrNull)
		if !ok {
			return ta.Unsupported("facts:filter")
		}
		nonNullType = nn
	}
	propType, ok := ec.getTypeOfPropertyOfTypeApprox(nonNullType, propName)
	if !ok {
		return ta.Unsupported("flow:discriminant-prop")
	}
	if propType == 0 {
		return t
	}
	if removeNullable && optionalChain {
		propType = ta.GetUnionType([]TypeIndex{propType, ta.UndefinedType})
	}
	narrowedPropType := narrow(propType)
	if _, bad := ta.IsUnsupported(narrowedPropType); bad {
		return narrowedPropType
	}
	return ec.filterType(t, func(m TypeIndex) (bool, bool) {
		discriminantType, ok := ec.getTypeOfPropertyOrIndexSignatureApprox(m, propName)
		if !ok {
			return false, false
		}
		if discriminantType == 0 {
			// The oracle substitutes unknownType, which is comparable to
			// everything: keep the member.
			return ta.Flags(narrowedPropType)&checker.TypeFlagsNever == 0, true
		}
		if ta.Flags(discriminantType)&checker.TypeFlagsNever != 0 || ta.Flags(narrowedPropType)&checker.TypeFlagsNever != 0 {
			return false, true
		}
		return ec.areTypesComparableApprox(narrowedPropType, discriminantType)
	})
}

// narrowTypeByDiscriminantProperty mirrors the oracle; the key-property fast
// path (unions of 10+ object constituents) is unported and bails.
func (ec *ExprChecker) narrowTypeByDiscriminantProperty(f *flowState, t TypeIndex, access NodeIndex, operator ast.Kind, value NodeIndex, assumeTrue bool) TypeIndex {
	ta := ec.arena()
	if (operator == ast.KindEqualsEqualsEqualsToken || operator == ast.KindExclamationEqualsEqualsToken) &&
		ta.Flags(t)&checker.TypeFlagsUnion != 0 {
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
		return ec.narrowTypeByEquality(f, pt, operator, value, assumeTrue)
	})
}

// ── helpers ─────────────────────────────────────────────────────────────────

// mapTypeOK is mapType with an unported-input escape hatch.
func (ec *ExprChecker) mapTypeOK(t TypeIndex, fn func(TypeIndex) (TypeIndex, bool)) (TypeIndex, bool) {
	ta := ec.arena()
	if ta.Flags(t)&checker.TypeFlagsNever != 0 {
		return t, true
	}
	if ta.Flags(t)&checker.TypeFlagsUnion == 0 {
		return fn(t)
	}
	members := ta.UnionMembers(t)
	mapped := make([]TypeIndex, 0, len(members))
	changed := false
	for _, m := range members {
		r, ok := fn(m)
		if !ok {
			return 0, false
		}
		if r != m {
			changed = true
		}
		mapped = append(mapped, r)
	}
	if !changed {
		return t, true
	}
	return ta.GetUnionType(mapped), true
}

func (ec *ExprChecker) isEmptyAnonymousObject(t TypeIndex) (bool, bool) {
	ta := ec.arena()
	if !ta.IsObject(t) {
		return false, true
	}
	if ta.Types[t].ObjectFlags&checker.ObjectFlagsAnonymous == 0 {
		return false, true
	}
	ec.tr.ResolveMembers(t)
	return len(ta.Props(t)) == 0 && len(ta.CallSignatures(t)) == 0 &&
		len(ta.ConstructSignatures(t)) == 0 && len(ta.IndexInfos(t)) == 0, true
}

func (ec *ExprChecker) someEmptyAnonymousObject(t TypeIndex) (bool, bool) {
	ta := ec.arena()
	if ta.Flags(t)&checker.TypeFlagsUnion != 0 {
		for _, m := range ta.UnionMembers(t) {
			empty, ok := ec.isEmptyAnonymousObject(m)
			if !ok {
				return false, false
			}
			if empty {
				return true, true
			}
		}
		return false, true
	}
	return ec.isEmptyAnonymousObject(t)
}
