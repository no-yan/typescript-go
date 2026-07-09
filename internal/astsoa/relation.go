package astsoa

// Relation core: the isTypeAssignableTo/isTypeRelatedTo machinery ported from
// relater.go over arena types. The port keeps the checker's structure —
// isSimpleTypeRelatedTo fast paths, union/intersection decomposition, the
// maybe-stack recursion guard with relation caches, structuredTypeRelatedTo
// over properties/signatures/index infos — with two declared deviations:
//   - the variance fast path for same-target references is skipped (variance
//     is computed to agree with the structural fallback, which we always take)
//   - verdicts that would depend on unported machinery (intersections,
//     inference-instantiated generic signatures, type predicates, …) mark the
//     Relater unsupported instead of guessing; lockstep counts them as skips.

import (
	"slices"

	"github.com/microsoft/typescript-go/internal/ast"
	"github.com/microsoft/typescript-go/internal/checker"
	"github.com/microsoft/typescript-go/internal/jsnum"
)

// RelationKind selects the relation table (checker's assignableRelation etc.).
type RelationKind uint8

const (
	RelationAssignable RelationKind = iota
	RelationComparable
	RelationSubtype
	RelationStrictSubtype
	relationKindCount
)

type relKey struct {
	s, t  TypeIndex
	state uint8 // IntersectionState
}

const (
	relResultSucceeded uint8 = 1
	relResultFailed    uint8 = 2
)

// Relater mirrors checker.Relater for one top-level relation check.
type Relater struct {
	ec   *ExprChecker
	kind RelationKind

	maybeKeys   []relKey
	maybeSet    map[relKey]struct{}
	sourceStack []TypeIndex
	targetStack []TypeIndex
	expanding   uint8 // bit1 = source, bit2 = target
	overflow    bool
	count       int

	// unsupported marks that the verdict depended on unported machinery;
	// callers must discard the result (lockstep counts a skip).
	unsupported bool
}

// IsTypeRelatedTo mirrors checker.isTypeRelatedTo. ok is false when the
// verdict touched unported machinery and must not be trusted.
func (ec *ExprChecker) IsTypeRelatedTo(source, target TypeIndex, kind RelationKind) (verdict bool, ok bool) {
	ta := ec.arena()
	if _, bad := ta.IsUnsupported(source); bad {
		return false, false
	}
	if _, bad := ta.IsUnsupported(target); bad {
		return false, false
	}
	if ec.relCaches[kind] == nil {
		ec.relCaches[kind] = make(map[relKey]uint8)
	}
	r := &Relater{ec: ec, kind: kind, maybeSet: map[relKey]struct{}{}, count: 1_000_000}
	if ta.isFresh(source) {
		source = ta.GetRegularTypeOfLiteralType(source)
	}
	if ta.isFresh(target) {
		target = ta.GetRegularTypeOfLiteralType(target)
	}
	if source == target {
		return true, true
	}
	if kind == RelationComparable && ta.Flags(target)&checker.TypeFlagsNever == 0 && r.isSimpleTypeRelatedTo(target, source) ||
		r.isSimpleTypeRelatedTo(source, target) {
		return true, !r.unsupported
	}
	if ta.Flags(source)&checker.TypeFlagsStructuredOrInstantiable != 0 || ta.Flags(target)&checker.TypeFlagsStructuredOrInstantiable != 0 {
		res := r.isRelatedToEx(source, target, recursionBoth, checker.IntersectionStateNone)
		return res != checker.TernaryFalse, !r.unsupported
	}
	return false, !r.unsupported
}

// IsTypeAssignableTo mirrors checker.isTypeAssignableTo.
func (ec *ExprChecker) IsTypeAssignableTo(source, target TypeIndex) (bool, bool) {
	return ec.IsTypeRelatedTo(source, target, RelationAssignable)
}

func (r *Relater) fail() checker.Ternary {
	r.unsupported = true
	return checker.TernaryFalse
}

// ── simple relations ────────────────────────────────────────────────────────

// isSimpleTypeRelatedTo mirrors checker.isSimpleTypeRelatedTo.
func (r *Relater) isSimpleTypeRelatedTo(source, target TypeIndex) bool {
	ec := r.ec
	ta := ec.arena()
	s := ta.Flags(source)
	t := ta.Flags(target)
	if t&checker.TypeFlagsAny != 0 || s&checker.TypeFlagsNever != 0 {
		return true
	}
	if t&checker.TypeFlagsUnknown != 0 && !(r.kind == RelationStrictSubtype && s&checker.TypeFlagsAny != 0) {
		return true
	}
	if t&checker.TypeFlagsNever != 0 {
		return false
	}
	if s&checker.TypeFlagsStringLike != 0 && t&checker.TypeFlagsString != 0 {
		return true
	}
	if s&checker.TypeFlagsStringLiteral != 0 && s&checker.TypeFlagsEnumLiteral != 0 &&
		t&checker.TypeFlagsStringLiteral != 0 && t&checker.TypeFlagsEnumLiteral == 0 &&
		ta.Literal(source).Str == ta.Literal(target).Str {
		return true
	}
	if s&checker.TypeFlagsNumberLike != 0 && t&checker.TypeFlagsNumber != 0 {
		return true
	}
	if s&checker.TypeFlagsNumberLiteral != 0 && s&checker.TypeFlagsEnumLiteral != 0 &&
		t&checker.TypeFlagsNumberLiteral != 0 && t&checker.TypeFlagsEnumLiteral == 0 &&
		ta.Literal(source).NumBits == ta.Literal(target).NumBits {
		return true
	}
	if s&checker.TypeFlagsBigIntLike != 0 && t&checker.TypeFlagsBigInt != 0 {
		return true
	}
	if s&checker.TypeFlagsBooleanLike != 0 && t&checker.TypeFlagsBoolean != 0 {
		return true
	}
	if s&checker.TypeFlagsESSymbolLike != 0 && t&checker.TypeFlagsESSymbol != 0 {
		return true
	}
	if s&checker.TypeFlagsEnum != 0 && t&checker.TypeFlagsEnum != 0 &&
		ec.ps.nameOf(ta.Types[source].Symbol) == ec.ps.nameOf(ta.Types[target].Symbol) &&
		r.isEnumTypeRelatedTo(ta.Types[source].Symbol, ta.Types[target].Symbol) {
		return true
	}
	if s&checker.TypeFlagsEnumLiteral != 0 && t&checker.TypeFlagsEnumLiteral != 0 {
		if s&checker.TypeFlagsUnion != 0 && t&checker.TypeFlagsUnion != 0 &&
			r.isEnumTypeRelatedTo(ta.Types[source].Symbol, ta.Types[target].Symbol) {
			return true
		}
		if s&checker.TypeFlagsLiteral != 0 && t&checker.TypeFlagsLiteral != 0 &&
			ta.Literal(source).Kind == ta.Literal(target).Kind &&
			ta.Literal(source).NumBits == ta.Literal(target).NumBits &&
			ta.Literal(source).Str == ta.Literal(target).Str &&
			r.isEnumTypeRelatedTo(ta.Types[source].Symbol, ta.Types[target].Symbol) {
			return true
		}
	}
	if s&checker.TypeFlagsUndefined != 0 &&
		(!ec.tr.strictNullChecks && t&checker.TypeFlagsUnionOrIntersection == 0 || t&(checker.TypeFlagsUndefined|checker.TypeFlagsVoid) != 0) {
		return true
	}
	if s&checker.TypeFlagsNull != 0 &&
		(!ec.tr.strictNullChecks && t&checker.TypeFlagsUnionOrIntersection == 0 || t&checker.TypeFlagsNull != 0) {
		return true
	}
	if s&checker.TypeFlagsObject != 0 && t&checker.TypeFlagsNonPrimitive != 0 &&
		!(r.kind == RelationStrictSubtype && r.isEmptyAnonymousObjectType(source) && ta.Types[source].ObjectFlags&checker.ObjectFlagsFreshLiteral == 0) {
		return true
	}
	if r.kind == RelationAssignable || r.kind == RelationComparable {
		if s&checker.TypeFlagsAny != 0 {
			return true
		}
		if s&checker.TypeFlagsNumber != 0 && (t&checker.TypeFlagsEnum != 0 || t&checker.TypeFlagsNumberLiteral != 0 && t&checker.TypeFlagsEnumLiteral != 0) {
			return true
		}
		if s&checker.TypeFlagsNumberLiteral != 0 && s&checker.TypeFlagsEnumLiteral == 0 &&
			(t&checker.TypeFlagsEnum != 0 ||
				t&checker.TypeFlagsNumberLiteral != 0 && t&checker.TypeFlagsEnumLiteral != 0 &&
					ta.Literal(source).NumBits == ta.Literal(target).NumBits) {
			return true
		}
		if r.isUnknownLikeUnionType(target) {
			return true
		}
	}
	return false
}

// isEnumTypeRelatedTo mirrors checker.isEnumTypeRelatedTo (merged-enum
// member-wise value compatibility, cached per symbol pair).
func (r *Relater) isEnumTypeRelatedTo(source, target SymbolRef) bool {
	ec := r.ec
	ps := ec.ps
	sourceSymbol := source
	if ps.FlagsOf(source)&ast.SymbolFlagsEnumMember != 0 {
		sourceSymbol = ps.getMerged(ps.parentOf(source))
	}
	targetSymbol := target
	if ps.FlagsOf(target)&ast.SymbolFlagsEnumMember != 0 {
		targetSymbol = ps.getMerged(ps.parentOf(target))
	}
	if sourceSymbol == targetSymbol {
		return true
	}
	if ps.nameOf(sourceSymbol) != ps.nameOf(targetSymbol) ||
		ps.FlagsOf(sourceSymbol)&ast.SymbolFlagsRegularEnum == 0 || ps.FlagsOf(targetSymbol)&ast.SymbolFlagsRegularEnum == 0 {
		return false
	}
	key := [2]SymbolRef{sourceSymbol, targetSymbol}
	if entry, okc := ec.enumRelCache[key]; okc {
		return entry
	}
	related := r.enumTypeRelatedToWorker(sourceSymbol, targetSymbol)
	ec.enumRelCache[key] = related
	return related
}

func (r *Relater) enumTypeRelatedToWorker(sourceSymbol, targetSymbol SymbolRef) bool {
	ec := r.ec
	tr := ec.tr
	ps := ec.ps
	targetType := tr.TypeOfSymbol(targetSymbol)
	if _, bad := ec.arena().IsUnsupported(targetType); bad {
		r.unsupported = true
		return false
	}
	tr.ResolveMembers(targetType)
	sourceType := tr.TypeOfSymbol(sourceSymbol)
	if _, bad := ec.arena().IsUnsupported(sourceType); bad {
		r.unsupported = true
		return false
	}
	tr.ResolveMembers(sourceType)
	for _, sourceProp := range ec.arena().Props(sourceType) {
		if ps.FlagsOf(sourceProp)&ast.SymbolFlagsEnumMember == 0 {
			continue
		}
		targetProp := r.propertyOfObjectType(targetType, ps.nameOf(sourceProp))
		if targetProp.Sym == 0 || ps.FlagsOf(targetProp)&ast.SymbolFlagsEnumMember == 0 {
			return false
		}
		sv := tr.getEnumMemberValue(ps.ValueDeclOf(sourceProp))
		tv := tr.getEnumMemberValue(ps.ValueDeclOf(targetProp))
		if sv != tv {
			if sv.kind != evalNone && tv.kind != evalNone {
				return false
			}
			if sv.kind == evalStr || tv.kind == evalStr {
				return false
			}
		}
	}
	return true
}

// isUnknownLikeUnionType mirrors checker.isUnknownLikeUnionType.
func (r *Relater) isUnknownLikeUnionType(t TypeIndex) bool {
	ec := r.ec
	ta := ec.arena()
	if !ec.tr.strictNullChecks || ta.Flags(t)&checker.TypeFlagsUnion == 0 {
		return false
	}
	types := ta.UnionMembers(t)
	if len(types) >= 3 && ta.Flags(types[0])&checker.TypeFlagsUndefined != 0 && ta.Flags(types[1])&checker.TypeFlagsNull != 0 {
		for _, m := range types {
			if r.isEmptyAnonymousObjectType(m) {
				return true
			}
		}
	}
	return false
}

// isEmptyAnonymousObjectType mirrors checker.IsEmptyAnonymousObjectType.
func (r *Relater) isEmptyAnonymousObjectType(t TypeIndex) bool {
	ta := r.ec.arena()
	if !ta.IsObject(t) || ta.Types[t].ObjectFlags&checker.ObjectFlagsAnonymous == 0 {
		return false
	}
	r.ec.tr.ResolveMembers(t)
	o := ta.Object(t)
	return o.PropsCount == 0 && o.CallCount == 0 && o.CtorCount == 0 && o.IndexCount == 0
}

// ── recursion machinery ─────────────────────────────────────────────────────

type recursionFlags uint8

const (
	recursionSource recursionFlags = 1
	recursionTarget recursionFlags = 2
	recursionBoth                  = recursionSource | recursionTarget
)

// isRelatedToEx mirrors Relater.isRelatedToEx (error reporting elided).
func (r *Relater) isRelatedToEx(originalSource, originalTarget TypeIndex, recursion recursionFlags, intersectionState checker.IntersectionState) checker.Ternary {
	ec := r.ec
	ta := ec.arena()
	if _, bad := ta.IsUnsupported(originalSource); bad {
		return r.fail()
	}
	if _, bad := ta.IsUnsupported(originalTarget); bad {
		return r.fail()
	}
	if originalSource == originalTarget {
		return checker.TernaryTrue
	}
	if ta.Flags(originalSource)&checker.TypeFlagsObject != 0 && ta.Flags(originalTarget)&checker.TypeFlagsPrimitive != 0 {
		if r.kind == RelationComparable && ta.Flags(originalTarget)&checker.TypeFlagsNever == 0 && r.isSimpleTypeRelatedTo(originalTarget, originalSource) ||
			r.isSimpleTypeRelatedTo(originalSource, originalTarget) {
			return checker.TernaryTrue
		}
		return checker.TernaryFalse
	}
	// getNormalizedType: the arena has no deferred references, simplifiable
	// types, or substitutions — freshness is the only normalization.
	source := ta.GetRegularTypeOfLiteralType(originalSource)
	target := ta.GetRegularTypeOfLiteralType(originalTarget)
	if source == target {
		return checker.TernaryTrue
	}
	if ta.Types[source].Kind == typeKindTypeParameter && ec.tr.ConstraintOfTypeParameter(source) == target {
		return checker.TernaryTrue
	}
	// Definitely-non-nullable source vs nullable-union target: strip the
	// nullable members when a single candidate remains.
	if ta.Flags(source)&checker.TypeFlagsDefinitelyNonNullable != 0 && ta.Flags(target)&checker.TypeFlagsUnion != 0 {
		types := ta.UnionMembers(target)
		var candidate TypeIndex
		switch {
		case len(types) == 2 && ta.Flags(types[0])&checker.TypeFlagsNullable != 0:
			candidate = types[1]
		case len(types) == 3 && ta.Flags(types[0])&checker.TypeFlagsNullable != 0 && ta.Flags(types[1])&checker.TypeFlagsNullable != 0:
			candidate = types[2]
		}
		if candidate != 0 && ta.Flags(candidate)&checker.TypeFlagsNullable == 0 {
			target = ta.GetRegularTypeOfLiteralType(candidate)
			if source == target {
				return checker.TernaryTrue
			}
		}
	}
	if r.kind == RelationComparable && ta.Flags(target)&checker.TypeFlagsNever == 0 && r.isSimpleTypeRelatedTo(target, source) ||
		r.isSimpleTypeRelatedTo(source, target) {
		return checker.TernaryTrue
	}
	if ta.Flags(source)&checker.TypeFlagsStructuredOrInstantiable != 0 || ta.Flags(target)&checker.TypeFlagsStructuredOrInstantiable != 0 {
		// Excess-property checks apply to fresh object literals only; the
		// arena produces none (expr:object-literal is unported). The
		// common-property check against weak targets is verdict-bearing for
		// all sources and is ported below.
		isPerformingCommonPropertyChecks := (r.kind != RelationComparable || ta.Flags(source)&checker.TypeFlagsUnit != 0) &&
			intersectionState&checker.IntersectionStateTarget == 0 &&
			ta.Flags(source)&(checker.TypeFlagsPrimitive|checker.TypeFlagsObject|checker.TypeFlagsIntersection) != 0 &&
			ta.Flags(target)&(checker.TypeFlagsObject|checker.TypeFlagsIntersection) != 0
		if isPerformingCommonPropertyChecks {
			weak, okw := r.isWeakType(target)
			if !okw {
				return r.fail()
			}
			shaped, oks := r.sourceHasRelatableShape(source)
			if !oks {
				return r.fail()
			}
			if weak && shaped {
				common, okc := r.hasCommonProperties(source, target)
				if !okc {
					return r.fail()
				}
				if !common {
					return checker.TernaryFalse
				}
			}
		}
		skipCaching := ta.Flags(source)&checker.TypeFlagsUnion != 0 && len(ta.UnionMembers(source)) < 4 && ta.Flags(target)&checker.TypeFlagsUnion == 0 ||
			ta.Flags(target)&checker.TypeFlagsUnion != 0 && len(ta.UnionMembers(target)) < 4 && ta.Flags(source)&checker.TypeFlagsStructuredOrInstantiable == 0
		var result checker.Ternary
		if skipCaching {
			result = r.unionOrIntersectionRelatedTo(source, target, intersectionState)
		} else {
			result = r.recursiveTypeRelatedTo(source, target, intersectionState, recursion)
		}
		if result != checker.TernaryFalse {
			return result
		}
	}
	return checker.TernaryFalse
}

// unionOrIntersectionRelatedTo mirrors Relater.unionOrIntersectionRelatedTo.
// The arena builds no intersection types, so those arms mark unsupported.
func (r *Relater) unionOrIntersectionRelatedTo(source, target TypeIndex, intersectionState checker.IntersectionState) checker.Ternary {
	ta := r.ec.arena()
	if ta.Flags(source)&checker.TypeFlagsIntersection != 0 || ta.Flags(target)&checker.TypeFlagsIntersection != 0 {
		return r.fail()
	}
	if ta.Flags(source)&checker.TypeFlagsUnion != 0 {
		if r.kind == RelationComparable {
			return r.someTypeRelatedToType(source, target, intersectionState)
		}
		return r.eachTypeRelatedToType(source, target, intersectionState)
	}
	if ta.Flags(target)&checker.TypeFlagsUnion != 0 {
		return r.typeRelatedToSomeType(source, target, intersectionState)
	}
	return r.fail()
}

func (r *Relater) someTypeRelatedToType(source, target TypeIndex, intersectionState checker.IntersectionState) checker.Ternary {
	ta := r.ec.arena()
	sourceTypes := ta.UnionMembers(source)
	if containsTypeIndex(sourceTypes, target) {
		return checker.TernaryTrue
	}
	for _, t := range sourceTypes {
		related := r.isRelatedToEx(t, target, recursionSource, intersectionState)
		if related != checker.TernaryFalse {
			return related
		}
	}
	return checker.TernaryFalse
}

func (r *Relater) eachTypeRelatedToType(source, target TypeIndex, intersectionState checker.IntersectionState) checker.Ternary {
	ta := r.ec.arena()
	result := checker.TernaryTrue
	for _, sourceType := range ta.UnionMembers(source) {
		related := r.isRelatedToEx(sourceType, target, recursionSource, intersectionState)
		if related == checker.TernaryFalse {
			return checker.TernaryFalse
		}
		result &= related
	}
	return result
}

func (r *Relater) typeRelatedToSomeType(source, target TypeIndex, intersectionState checker.IntersectionState) checker.Ternary {
	ta := r.ec.arena()
	targetTypes := ta.UnionMembers(target)
	if containsTypeIndex(targetTypes, source) {
		return checker.TernaryTrue
	}
	// Literal-vs-primitive-union fast path (verdict-bearing: definite false
	// when the union contains neither the base primitive nor the literal).
	if r.kind != RelationComparable && ta.Types[target].ObjectFlags&checker.ObjectFlagsPrimitiveUnion != 0 &&
		ta.Flags(source)&checker.TypeFlagsEnumLiteral == 0 &&
		(ta.Flags(source)&(checker.TypeFlagsStringLiteral|checker.TypeFlagsBooleanLiteral|checker.TypeFlagsBigIntLiteral) != 0 ||
			(r.kind == RelationSubtype || r.kind == RelationStrictSubtype) && ta.Flags(source)&checker.TypeFlagsNumberLiteral != 0) {
		var alternateForm TypeIndex
		if ta.Types[source].Kind == typeKindLiteral {
			if ta.isFresh(source) {
				alternateForm = ta.Literal(source).Regular
			} else {
				alternateForm = ta.Literal(source).Fresh
			}
		}
		var primitive TypeIndex
		switch {
		case ta.Flags(source)&checker.TypeFlagsStringLiteral != 0:
			primitive = ta.StringType
		case ta.Flags(source)&checker.TypeFlagsNumberLiteral != 0:
			primitive = ta.NumberType
		case ta.Flags(source)&checker.TypeFlagsBigIntLiteral != 0:
			primitive = ta.BigintType
		}
		if primitive != 0 && containsTypeIndex(targetTypes, primitive) || alternateForm != 0 && containsTypeIndex(targetTypes, alternateForm) {
			return checker.TernaryTrue
		}
		return checker.TernaryFalse
	}
	for _, t := range targetTypes {
		related := r.isRelatedToEx(source, t, recursionTarget, intersectionState)
		if related != checker.TernaryFalse {
			return related
		}
	}
	return checker.TernaryFalse
}

// recursiveTypeRelatedTo mirrors Relater.recursiveTypeRelatedTo: relation
// cache, maybe stack, and expansion depth limits. The constrained-key
// broadening is skipped (the arena key is the exact type pair).
func (r *Relater) recursiveTypeRelatedTo(source, target TypeIndex, intersectionState checker.IntersectionState, recursion recursionFlags) checker.Ternary {
	ec := r.ec
	if r.overflow {
		return checker.TernaryFalse
	}
	id := relKey{s: source, t: target, state: uint8(intersectionState)}
	if entry := ec.relCaches[r.kind][id]; entry != 0 {
		if entry&relResultSucceeded != 0 {
			return checker.TernaryTrue
		}
		return checker.TernaryFalse
	}
	if r.count <= 0 {
		r.overflow = true
		return checker.TernaryFalse
	}
	if _, has := r.maybeSet[id]; has {
		return checker.TernaryMaybe
	}
	if len(r.sourceStack) == 100 || len(r.targetStack) == 100 {
		r.overflow = true
		return checker.TernaryFalse
	}
	maybeStart := len(r.maybeKeys)
	r.maybeKeys = append(r.maybeKeys, id)
	r.maybeSet[id] = struct{}{}
	saveExpanding := r.expanding
	if recursion&recursionSource != 0 {
		r.sourceStack = append(r.sourceStack, source)
		if r.expanding&1 == 0 && r.isDeeplyNestedType(source, r.sourceStack, 3) {
			r.expanding |= 1
		}
	}
	if recursion&recursionTarget != 0 {
		r.targetStack = append(r.targetStack, target)
		if r.expanding&2 == 0 && r.isDeeplyNestedType(target, r.targetStack, 3) {
			r.expanding |= 2
		}
	}
	var result checker.Ternary
	if r.expanding == 3 {
		result = checker.TernaryMaybe
	} else {
		result = r.structuredTypeRelatedTo(source, target, intersectionState)
	}
	if recursion&recursionSource != 0 {
		r.sourceStack = r.sourceStack[:len(r.sourceStack)-1]
	}
	if recursion&recursionTarget != 0 {
		r.targetStack = r.targetStack[:len(r.targetStack)-1]
	}
	r.expanding = saveExpanding
	if result != checker.TernaryFalse {
		if result == checker.TernaryTrue || (len(r.sourceStack) == 0 && len(r.targetStack) == 0) {
			if result == checker.TernaryTrue || result == checker.TernaryMaybe {
				r.resetMaybeStack(maybeStart, true)
			} else {
				r.resetMaybeStack(maybeStart, false)
			}
		}
	} else {
		if !r.unsupported {
			ec.relCaches[r.kind][id] = relResultFailed
			r.count--
		}
		r.resetMaybeStack(maybeStart, false)
	}
	return result
}

func (r *Relater) resetMaybeStack(maybeStart int, markAllAsSucceeded bool) {
	for i := maybeStart; i < len(r.maybeKeys); i++ {
		delete(r.maybeSet, r.maybeKeys[i])
		if markAllAsSucceeded && !r.unsupported {
			r.ec.relCaches[r.kind][r.maybeKeys[i]] = relResultSucceeded
			r.count--
		}
	}
	r.maybeKeys = r.maybeKeys[:maybeStart]
}

// isDeeplyNestedType mirrors checker.isDeeplyNestedType with the arena
// recursion identity: a reference's target, otherwise the type itself.
func (r *Relater) isDeeplyNestedType(t TypeIndex, stack []TypeIndex, maxDepth int) bool {
	if len(stack) < maxDepth {
		return false
	}
	identity := r.recursionIdentity(t)
	count := 0
	var lastType TypeIndex
	for _, s := range stack {
		if r.recursionIdentity(s) == identity {
			if s >= lastType {
				count++
				if count >= maxDepth {
					return true
				}
			}
			lastType = s
		}
	}
	return false
}

func (r *Relater) recursionIdentity(t TypeIndex) TypeIndex {
	ta := r.ec.arena()
	if ta.IsObject(t) {
		if o := ta.Object(t); o.Target != 0 {
			return o.Target
		}
	}
	return t
}

// ── structured relation ─────────────────────────────────────────────────────

func (r *Relater) structuredTypeRelatedTo(source, target TypeIndex, intersectionState checker.IntersectionState) checker.Ternary {
	ec := r.ec
	ta := ec.arena()
	if ta.Flags(source)&checker.TypeFlagsUnionOrIntersection != 0 || ta.Flags(target)&checker.TypeFlagsUnionOrIntersection != 0 {
		result := r.unionOrIntersectionRelatedTo(source, target, intersectionState)
		if result != checker.TernaryFalse {
			return result
		}
		if !(ta.Flags(source)&checker.TypeFlagsInstantiable != 0 ||
			ta.Flags(source)&checker.TypeFlagsObject != 0 && ta.Flags(target)&checker.TypeFlagsUnion != 0 ||
			ta.Flags(source)&checker.TypeFlagsIntersection != 0 && ta.Flags(target)&(checker.TypeFlagsObject|checker.TypeFlagsUnion|checker.TypeFlagsInstantiable) != 0) {
			return checker.TernaryFalse
		}
	}
	switch {
	case ta.Flags(target)&checker.TypeFlagsTypeParameter != 0:
		// (Mapped-type source arm unreachable: the arena builds none.)
		if r.kind == RelationComparable && ta.Flags(source)&checker.TypeFlagsTypeParameter != 0 {
			constraint := ec.tr.ConstraintOfTypeParameter(source)
			if constraint != 0 {
				if _, bad := ta.IsUnsupported(constraint); bad {
					return r.fail()
				}
				hasTP := false
				r.ec.tr.forEachType(constraint, func(m TypeIndex) {
					if ta.Flags(m)&checker.TypeFlagsTypeParameter != 0 {
						hasTP = true
					}
				})
				if hasTP {
					return r.isRelatedToEx(constraint, target, recursionSource, checker.IntersectionStateNone)
				}
			}
			return checker.TernaryFalse
		}
	}
	switch {
	case ta.Flags(source)&checker.TypeFlagsTypeVariable != 0:
		constraint := ec.tr.ConstraintOfTypeParameter(source)
		if constraint == 0 {
			constraint = ta.UnknownType
		}
		if _, bad := ta.IsUnsupported(constraint); bad {
			return r.fail()
		}
		result := r.isRelatedToEx(constraint, target, recursionSource, intersectionState)
		if result != checker.TernaryFalse {
			return result
		}
		// getTypeWithThisArgument(constraint, source): differs from the plain
		// constraint only when the constraint carries a this-type.
		if ta.IsObject(constraint) && ta.Object(constraint).ThisType != 0 {
			return r.fail()
		}
		return checker.TernaryFalse
	default:
		sourceIsPrimitive := ta.Flags(source)&checker.TypeFlagsPrimitive != 0
		source = r.ec.apparentTypeOf(source)
		if _, bad := ta.IsUnsupported(source); bad {
			return r.fail()
		}
		var result checker.Ternary
		// The same-target reference variance fast path is skipped: variance
		// is defined to agree with the structural comparison below.
		if r.ec.isArrayType(target) && r.ec.isReadonlyArrayType(target) && r.ec.everyArrayOrTuple(source) {
			// isArrayType(target) && (isReadonlyArrayType(target) &&
			// every(source, isArrayOrTupleType) || every(source,
			// isMutableTupleType)): the arena builds no tuples, so only the
			// readonly-array-target disjunct can hold. Relate element types.
			se := r.ec.numberIndexTypeOfArray(source)
			te := r.ec.numberIndexTypeOfArray(target)
			return r.isRelatedToEx(se, te, recursionBoth, intersectionState)
		}
		if ta.Flags(source)&(checker.TypeFlagsObject|checker.TypeFlagsIntersection) != 0 && ta.Flags(target)&checker.TypeFlagsObject != 0 {
			result = r.propertiesRelatedTo(source, target, nil, intersectionState)
			if result != checker.TernaryFalse {
				result &= r.signaturesRelatedTo(source, target, checker.SignatureKindCall, intersectionState)
				if result != checker.TernaryFalse {
					result &= r.signaturesRelatedTo(source, target, checker.SignatureKindConstruct, intersectionState)
					if result != checker.TernaryFalse {
						result &= r.indexSignaturesRelatedTo(source, target, sourceIsPrimitive, intersectionState)
					}
				}
			}
			if result != checker.TernaryFalse {
				return result
			}
		}
		if ta.Flags(source)&(checker.TypeFlagsObject|checker.TypeFlagsIntersection) != 0 && ta.Flags(target)&checker.TypeFlagsUnion != 0 {
			hasObjectMember := false
			for _, m := range ta.UnionMembers(target) {
				if ta.Flags(m)&(checker.TypeFlagsObject|checker.TypeFlagsIntersection) != 0 {
					hasObjectMember = true
					break
				}
			}
			if hasObjectMember {
				result := r.typeRelatedToDiscriminatedType(source, target)
				if result != checker.TernaryFalse {
					return result
				}
			}
		}
	}
	return checker.TernaryFalse
}

// apparentType mirrors checker.getApparentType for the arena's kinds:
// primitives resolve to their global wrapper interfaces.
func (ec *ExprChecker) apparentTypeOf(t TypeIndex) TypeIndex {
	ta := ec.arena()
	flags := ta.Flags(t)
	switch {
	case flags&checker.TypeFlagsStringLike != 0:
		return ec.tr.globalType("String")
	case flags&checker.TypeFlagsNumberLike != 0:
		return ec.tr.globalType("Number")
	case flags&checker.TypeFlagsBigIntLike != 0:
		return ec.tr.globalType("BigInt")
	case flags&checker.TypeFlagsBooleanLike != 0:
		return ec.tr.globalType("Boolean")
	case flags&checker.TypeFlagsESSymbolLike != 0:
		return ec.tr.globalType("Symbol")
	case flags&checker.TypeFlagsNonPrimitive != 0:
		return ec.tr.globalType("Object")
	case flags&checker.TypeFlagsInstantiable != 0:
		// Type variables reach here only through nested positions; their
		// apparent type is the constraint's.
		constraint := ec.tr.ConstraintOfTypeParameter(t)
		if constraint == 0 {
			return ec.tr.emptyTypeLiteral()
		}
		return ec.apparentTypeOf(constraint)
	}
	return t
}

func (ec *ExprChecker) isArrayType(t TypeIndex) bool {
	ta := ec.arena()
	if !ta.IsObject(t) || ta.Types[t].ObjectFlags&checker.ObjectFlagsReference == 0 {
		return false
	}
	target := ta.Object(t).Target
	return target != 0 && (target == ec.globalArrayTarget(false) || target == ec.globalArrayTarget(true))
}

func (ec *ExprChecker) isReadonlyArrayType(t TypeIndex) bool {
	ta := ec.arena()
	if !ta.IsObject(t) || ta.Types[t].ObjectFlags&checker.ObjectFlagsReference == 0 {
		return false
	}
	return ta.Object(t).Target == ec.globalArrayTarget(true)
}

func (ec *ExprChecker) globalArrayTarget(readonly bool) TypeIndex {
	name := "Array"
	if readonly {
		name = "ReadonlyArray"
	}
	g := ec.tr.globalType(name)
	if _, bad := ec.arena().IsUnsupported(g); bad {
		return 0
	}
	return g
}

func (ec *ExprChecker) everyArrayOrTuple(t TypeIndex) bool {
	ta := ec.arena()
	if ta.Flags(t)&checker.TypeFlagsUnion != 0 {
		for _, m := range ta.UnionMembers(t) {
			if !ec.isArrayType(m) {
				return false
			}
		}
		return true
	}
	return ec.isArrayType(t)
}

// numberIndexTypeOfArray returns an array reference's element type
// (getIndexTypeOfType(t, numberType) for the array case).
func (ec *ExprChecker) numberIndexTypeOfArray(t TypeIndex) TypeIndex {
	ta := ec.arena()
	if ta.Flags(t)&checker.TypeFlagsUnion != 0 {
		members := ta.UnionMembers(t)
		elems := make([]TypeIndex, len(members))
		for i, m := range members {
			elems[i] = ec.numberIndexTypeOfArray(m)
		}
		return ta.GetUnionType(elems)
	}
	o := ta.Object(t)
	return ta.listSpan(o.ArgsStart, o.ArgsCount)[0]
}

// ── properties ──────────────────────────────────────────────────────────────

func (r *Relater) propertyOfObjectType(t TypeIndex, name GStrIndex) SymbolRef {
	ec := r.ec
	ec.tr.ResolveMembers(t)
	for _, p := range ec.arena().Props(t) {
		if ec.ps.nameOf(p) == name {
			return p
		}
	}
	return SymbolRef{}
}

// propsOf resolves and returns an object type's properties; union/intersection
// property synthesis is unported and marks unsupported.
func (r *Relater) propsOf(t TypeIndex) ([]SymbolRef, bool) {
	ta := r.ec.arena()
	if !ta.IsObject(t) {
		if ta.Flags(t)&checker.TypeFlagsPrimitive != 0 {
			return nil, true // apparent types handled by caller; primitives have no own props here
		}
		return nil, false
	}
	r.ec.tr.ResolveMembers(t)
	if ta.HasUnresolvedBase(t) {
		return nil, false
	}
	return ta.Props(t), true
}

// propertiesRelatedTo mirrors Relater.propertiesRelatedTo (tuple arms and
// excess-property reporting elided; the arena builds no tuples or fresh
// object literals).
func (r *Relater) propertiesRelatedTo(source, target TypeIndex, excludedProperties map[GStrIndex]bool, intersectionState checker.IntersectionState) checker.Ternary {
	ec := r.ec
	ta := ec.arena()
	result := checker.TernaryTrue
	requireOptionalProperties := (r.kind == RelationSubtype || r.kind == RelationStrictSubtype) &&
		ta.Types[source].ObjectFlags&checker.ObjectFlagsObjectLiteral == 0
	// getUnmatchedProperty: every target prop (that is not optional when not
	// required) must exist on the source.
	targetProps, ok := r.propsOf(target)
	if !ok {
		return r.fail()
	}
	sourceProps, ok := r.propsOf(source)
	if !ok {
		return r.fail()
	}
	_ = sourceProps
	// Phase 1 — getUnmatchedProperty: the checker rejects on any unmatched
	// required property BEFORE comparing property types, so an unmatched
	// property short-circuits ahead of deep (possibly unported) comparisons
	// regardless of property iteration order.
	for _, targetProp := range targetProps {
		name := ec.ps.nameOf(targetProp)
		if excludedProperties[name] {
			continue
		}
		if ec.ps.FlagsOf(targetProp)&ast.SymbolFlagsPrototype != 0 {
			continue
		}
		if r.propertyOfType(source, name).Sym == 0 &&
			(requireOptionalProperties || ec.ps.FlagsOf(targetProp)&ast.SymbolFlagsOptional == 0) {
			return checker.TernaryFalse
		}
	}
	// Phase 2 — compare each matched property.
	for _, targetProp := range targetProps {
		name := ec.ps.nameOf(targetProp)
		if excludedProperties[name] {
			continue
		}
		if ec.ps.FlagsOf(targetProp)&ast.SymbolFlagsPrototype != 0 {
			continue
		}
		sourceProp := r.propertyOfType(source, name)
		if sourceProp.Sym == 0 {
			continue
		}
		if sourceProp != targetProp {
			related := r.propertyRelatedTo(source, target, sourceProp, targetProp, nil, intersectionState, r.kind == RelationComparable)
			if related == checker.TernaryFalse {
				return checker.TernaryFalse
			}
			result &= related
		}
	}
	return result
}

// propertyOfType mirrors getPropertyOfType for objects (apparent-type and
// union property synthesis mark unsupported through propsOf).
func (r *Relater) propertyOfType(t TypeIndex, name GStrIndex) SymbolRef {
	ta := r.ec.arena()
	if !ta.IsObject(t) {
		return SymbolRef{}
	}
	return r.propertyOfObjectType(t, name)
}

// propertyRelatedTo mirrors Relater.propertyRelatedTo. overrideSourceType,
// when nonzero, substitutes the source property's type (the discriminated
// combination walk).
func (r *Relater) propertyRelatedTo(source, target TypeIndex, sourceProp, targetProp SymbolRef, overrideSourceType func() TypeIndex, intersectionState checker.IntersectionState, skipOptional bool) checker.Ternary {
	ec := r.ec
	ps := ec.ps
	sourceFlags := r.declarationModifierFlags(sourceProp)
	targetFlags := r.declarationModifierFlags(targetProp)
	switch {
	case sourceFlags&ast.ModifierFlagsPrivate != 0 || targetFlags&ast.ModifierFlagsPrivate != 0:
		if ps.ValueDeclOf(sourceProp) != ps.ValueDeclOf(targetProp) {
			return checker.TernaryFalse
		}
	case targetFlags&ast.ModifierFlagsProtected != 0:
		// isValidOverrideOf needs class hierarchies (unported).
		return r.fail()
	case sourceFlags&ast.ModifierFlagsProtected != 0:
		return checker.TernaryFalse
	}
	if r.kind == RelationStrictSubtype && r.isReadonlySymbol(sourceProp) && !r.isReadonlySymbol(targetProp) {
		return checker.TernaryFalse
	}
	related := r.isPropertySymbolTypeRelated(sourceProp, targetProp, overrideSourceType, intersectionState)
	if related == checker.TernaryFalse {
		return checker.TernaryFalse
	}
	if !skipOptional && ps.FlagsOf(sourceProp)&ast.SymbolFlagsOptional != 0 &&
		ps.FlagsOf(targetProp)&ast.SymbolFlagsClassMember != 0 && ps.FlagsOf(targetProp)&ast.SymbolFlagsOptional == 0 {
		return checker.TernaryFalse
	}
	return related
}

func (r *Relater) isPropertySymbolTypeRelated(sourceProp, targetProp SymbolRef, overrideSourceType func() TypeIndex, intersectionState checker.IntersectionState) checker.Ternary {
	ec := r.ec
	ta := ec.arena()
	// exactOptionalPropertyTypes is unset in the ported scope: the
	// non-missing type is the property type itself.
	effectiveTarget := ec.tr.TypeOfMember(targetProp)
	if _, bad := ta.IsUnsupported(effectiveTarget); bad {
		return r.fail()
	}
	anyMask := checker.TypeFlagsAnyOrUnknown
	if r.kind == RelationStrictSubtype {
		anyMask = checker.TypeFlagsAny
	}
	if ta.Flags(effectiveTarget)&anyMask != 0 {
		return checker.TernaryTrue
	}
	var effectiveSource TypeIndex
	if overrideSourceType != nil {
		effectiveSource = overrideSourceType()
	} else {
		effectiveSource = ec.tr.TypeOfMember(sourceProp)
	}
	return r.isRelatedToEx(effectiveSource, effectiveTarget, recursionBoth, intersectionState)
}

// declarationModifierFlags mirrors getDeclarationModifierFlagsFromSymbol for
// the accessibility bits.
func (r *Relater) declarationModifierFlags(sym SymbolRef) ast.ModifierFlags {
	decl := r.ec.ps.ValueDeclOf(sym)
	if decl.Node == 0 {
		return 0
	}
	a := r.ec.tr.fileArena(decl.Arena)
	return declModifierFlagsOf(a, decl.Node)
}

func declModifierFlagsOf(a *Arena, node NodeIndex) ast.ModifierFlags {
	switch a.Kind(node) {
	case ast.KindPropertySignature:
		return a.ListModifierFlags(a.AsPropertySignatureDeclaration(node).Modifiers)
	case ast.KindPropertyDeclaration:
		return a.ListModifierFlags(a.AsPropertyDeclaration(node).Modifiers)
	case ast.KindMethodDeclaration:
		return a.ListModifierFlags(a.AsMethodDeclaration(node).Modifiers)
	case ast.KindMethodSignature:
		return a.ListModifierFlags(a.AsMethodSignatureDeclaration(node).Modifiers)
	case ast.KindParameter:
		return a.ListModifierFlags(a.AsParameterDeclaration(node).Modifiers)
	}
	return 0
}

// isReadonlySymbol mirrors checker.isReadonlySymbol's property arm.
func (r *Relater) isReadonlySymbol(sym SymbolRef) bool {
	return r.declarationModifierFlags(sym)&ast.ModifierFlagsReadonly != 0
}

// ── discriminated unions ────────────────────────────────────────────────────

// typeRelatedToDiscriminatedType mirrors Relater.typeRelatedToDiscriminatedType.
func (r *Relater) typeRelatedToDiscriminatedType(source, target TypeIndex) checker.Ternary {
	ec := r.ec
	ta := ec.arena()
	sourceProps, ok := r.propsOf(source)
	if !ok {
		return r.fail()
	}
	// findDiscriminantProperties.
	var filtered []SymbolRef
	for _, p := range sourceProps {
		disc, okd := ec.isDiscriminantPropertyApprox(target, ec.ps.NameOf(p))
		if !okd {
			return r.fail()
		}
		if disc {
			filtered = append(filtered, p)
		}
	}
	if len(filtered) == 0 {
		return checker.TernaryFalse
	}
	numCombinations := 1
	discTypes := make([][]TypeIndex, len(filtered))
	excluded := map[GStrIndex]bool{}
	for i, p := range filtered {
		pt := ec.tr.TypeOfMember(p)
		if _, bad := ta.IsUnsupported(pt); bad {
			return r.fail()
		}
		if ta.Flags(pt)&checker.TypeFlagsUnion != 0 {
			discTypes[i] = ta.UnionMembers(pt)
		} else {
			discTypes[i] = []TypeIndex{pt}
		}
		numCombinations *= len(discTypes[i])
		if numCombinations > 25 || numCombinations == 0 {
			return checker.TernaryFalse
		}
		excluded[ec.ps.nameOf(p)] = true
	}
	targetTypes := ta.UnionMembers(target)
	var matching []TypeIndex
	for n := range numCombinations {
		combination := make([]TypeIndex, len(discTypes))
		k := n
		for j := len(discTypes) - 1; j >= 0; j-- {
			combination[j] = discTypes[j][k%len(discTypes[j])]
			k /= len(discTypes[j])
		}
		hasMatch := false
	outer:
		for _, t := range targetTypes {
			for i, sourceProp := range filtered {
				targetProp := r.propertyOfType(t, ec.ps.nameOf(sourceProp))
				if targetProp.Sym == 0 {
					continue outer
				}
				if sourceProp == targetProp {
					continue
				}
				ct := combination[i]
				related := r.propertyRelatedTo(source, target, sourceProp, targetProp, func() TypeIndex { return ct },
					checker.IntersectionStateNone, r.ec.tr.strictNullChecks || r.kind == RelationComparable)
				if related == checker.TernaryFalse {
					continue outer
				}
			}
			if !containsTypeIndex(matching, t) {
				matching = append(matching, t)
			}
			hasMatch = true
		}
		if !hasMatch {
			return checker.TernaryFalse
		}
	}
	result := checker.TernaryTrue
	for _, t := range matching {
		result &= r.propertiesRelatedTo(source, t, excluded, checker.IntersectionStateNone)
		if result != checker.TernaryFalse {
			result &= r.signaturesRelatedTo(source, t, checker.SignatureKindCall, checker.IntersectionStateNone)
			if result != checker.TernaryFalse {
				result &= r.signaturesRelatedTo(source, t, checker.SignatureKindConstruct, checker.IntersectionStateNone)
				if result != checker.TernaryFalse {
					result &= r.indexSignaturesRelatedTo(source, t, false, checker.IntersectionStateNone)
				}
			}
		}
		if result == checker.TernaryFalse {
			return result
		}
	}
	return result
}

// ── signatures ──────────────────────────────────────────────────────────────

func (r *Relater) signaturesOf(t TypeIndex, kind checker.SignatureKind) []SigIndex {
	ta := r.ec.arena()
	if !ta.IsObject(t) {
		return nil
	}
	r.ec.tr.ResolveMembers(t)
	if kind == checker.SignatureKindConstruct {
		return ta.ConstructSignatures(t)
	}
	return ta.CallSignatures(t)
}

// signaturesRelatedTo mirrors Relater.signaturesRelatedTo.
func (r *Relater) signaturesRelatedTo(source, target TypeIndex, kind checker.SignatureKind, intersectionState checker.IntersectionState) checker.Ternary {
	ta := r.ec.arena()
	sourceSignatures := r.signaturesOf(source, kind)
	targetSignatures := r.signaturesOf(target, kind)
	if kind == checker.SignatureKindConstruct && len(sourceSignatures) != 0 && len(targetSignatures) != 0 {
		sourceIsAbstract := ta.Sigs[sourceSignatures[0]].Flags&checker.SignatureFlagsAbstract != 0
		targetIsAbstract := ta.Sigs[targetSignatures[0]].Flags&checker.SignatureFlagsAbstract != 0
		if sourceIsAbstract && !targetIsAbstract {
			return checker.TernaryFalse
		}
		if !r.constructorVisibilitiesAreCompatible(sourceSignatures[0], targetSignatures[0]) {
			return checker.TernaryFalse
		}
	}
	result := checker.TernaryTrue
	switch {
	case ta.Types[source].ObjectFlags&checker.ObjectFlagsInstantiated != 0 && ta.Types[target].ObjectFlags&checker.ObjectFlagsInstantiated != 0 && ta.Types[source].Symbol == ta.Types[target].Symbol ||
		ta.Types[source].ObjectFlags&checker.ObjectFlagsReference != 0 && ta.Types[target].ObjectFlags&checker.ObjectFlagsReference != 0 && ta.Object(source).Target == ta.Object(target).Target && ta.Object(source).Target != 0:
		if len(sourceSignatures) != len(targetSignatures) {
			// The oracle's pairwise walk assumes matching lists; a length
			// mismatch here means member materialization diverged.
			return r.fail()
		}
		for i := range targetSignatures {
			related := r.signatureRelatedTo(sourceSignatures[i], targetSignatures[i], true, intersectionState)
			if related == checker.TernaryFalse {
				return checker.TernaryFalse
			}
			result &= related
		}
	case len(sourceSignatures) == 1 && len(targetSignatures) == 1:
		eraseGenerics := r.kind == RelationComparable
		result = r.signatureRelatedTo(sourceSignatures[0], targetSignatures[0], eraseGenerics, intersectionState)
	default:
	outer:
		for _, t := range targetSignatures {
			for _, s := range sourceSignatures {
				related := r.signatureRelatedTo(s, t, true, intersectionState)
				if related != checker.TernaryFalse {
					result &= related
					continue outer
				}
			}
			return checker.TernaryFalse
		}
	}
	return result
}

func (r *Relater) constructorVisibilitiesAreCompatible(sourceSig, targetSig SigIndex) bool {
	ta := r.ec.arena()
	sd := ta.Sigs[sourceSig].Decl
	td := ta.Sigs[targetSig].Decl
	if sd.Node == 0 || td.Node == 0 {
		return true
	}
	sourceAccess := declModifierFlagsOf(r.ec.tr.fileArena(sd.Arena), sd.Node) & ast.ModifierFlagsNonPublicAccessibilityModifier
	targetAccess := declModifierFlagsOf(r.ec.tr.fileArena(td.Arena), td.Node) & ast.ModifierFlagsNonPublicAccessibilityModifier
	if targetAccess == ast.ModifierFlagsPrivate {
		return true
	}
	if targetAccess == ast.ModifierFlagsProtected && sourceAccess != ast.ModifierFlagsPrivate {
		return true
	}
	if targetAccess != ast.ModifierFlagsProtected && sourceAccess == 0 {
		return true
	}
	return false
}

// signatureRelatedTo mirrors Relater.signatureRelatedTo.
func (r *Relater) signatureRelatedTo(source, target SigIndex, erase bool, intersectionState checker.IntersectionState) checker.Ternary {
	checkMode := checker.SignatureCheckModeNone
	switch r.kind {
	case RelationSubtype:
		checkMode = checker.SignatureCheckModeStrictTopSignature
	case RelationStrictSubtype:
		checkMode = checker.SignatureCheckModeStrictTopSignature | checker.SignatureCheckModeStrictArity
	}
	if erase {
		source = r.erasedSignature(source)
		target = r.erasedSignature(target)
	}
	return r.compareSignaturesRelated(source, target, checkMode, intersectionState)
}

// erasedSignature mirrors checker.getErasedSignature: all type parameters
// instantiated to any.
func (r *Relater) erasedSignature(s SigIndex) SigIndex {
	ec := r.ec
	ta := ec.arena()
	tps := ec.tr.signatureTypeParams(s)
	if len(tps) == 0 {
		return s
	}
	if cached, okc := ec.erasedSigs[s]; okc {
		return cached
	}
	anys := make([]TypeIndex, len(tps))
	for i := range anys {
		anys[i] = ta.AnyType
	}
	erased := ec.tr.instantiateSignature(s, ta.NewArrayMapper(tps, anys))
	ec.erasedSigs[s] = erased
	return erased
}

// compareSignaturesRelated mirrors checker.compareSignaturesRelated.
func (r *Relater) compareSignaturesRelated(source, target SigIndex, checkMode checker.SignatureCheckMode, intersectionState checker.IntersectionState) checker.Ternary {
	ec := r.ec
	ta := ec.arena()
	if source == target {
		return checker.TernaryTrue
	}
	if !(checkMode&checker.SignatureCheckModeStrictTopSignature != 0 && r.isTopSignature(source)) && r.isTopSignature(target) {
		return checker.TernaryTrue
	}
	if checkMode&checker.SignatureCheckModeStrictTopSignature != 0 && r.isTopSignature(source) && !r.isTopSignature(target) {
		return checker.TernaryFalse
	}
	targetCount := int(ta.Sigs[target].ParamCount)
	sourceHasMoreParameters := false
	if !r.ec.hasRest(target) {
		if checkMode&checker.SignatureCheckModeStrictArity != 0 {
			sourceHasMoreParameters = r.ec.hasRest(source) || int(ta.Sigs[source].ParamCount) > targetCount
		} else {
			sourceHasMoreParameters = int(ta.Sigs[source].MinArgs) > targetCount
		}
	}
	if sourceHasMoreParameters {
		return checker.TernaryFalse
	}
	if stps := ec.tr.signatureTypeParams(source); len(stps) != 0 && !slices.Equal(stps, ec.tr.signatureTypeParams(target)) {
		target = ec.canonicalSignature(target)
		var oki bool
		source, oki = ec.instantiateSignatureInContextOf(source, target)
		if !oki {
			return r.fail()
		}
	}
	sourceCount := int(ta.Sigs[source].ParamCount)
	strictVariance := checkMode&checker.SignatureCheckModeCallback == 0 && ec.tr.options.GetStrictOptionValue(ec.tr.options.StrictFunctionTypes) && !r.isMethodLikeDecl(target)
	result := checker.TernaryTrue
	sourceThis := r.thisTypeOf(source)
	if sourceThis != 0 && sourceThis != ta.VoidType {
		if _, bad := ta.IsUnsupported(sourceThis); bad {
			return r.fail()
		}
		targetThis := r.thisTypeOf(target)
		if targetThis != 0 {
			if _, bad := ta.IsUnsupported(targetThis); bad {
				return r.fail()
			}
			var related checker.Ternary
			if !strictVariance {
				related = r.isRelatedToEx(sourceThis, targetThis, recursionBoth, intersectionState)
			}
			if related == checker.TernaryFalse {
				related = r.isRelatedToEx(targetThis, sourceThis, recursionBoth, intersectionState)
			}
			if related == checker.TernaryFalse {
				return checker.TernaryFalse
			}
			result &= related
		}
	}
	sourceRest := r.ec.hasRest(source)
	targetRest := r.ec.hasRest(target)
	paramCount := max(sourceCount, targetCount)
	if sourceRest || targetRest {
		paramCount = min(sourceCount, targetCount)
	}
	restIndex := -1
	if sourceRest || targetRest {
		restIndex = paramCount - 1
	}
	for i := range paramCount {
		sourceType, sok := r.ec.typeAtPosition(source, i, i == restIndex)
		targetType, tok := r.ec.typeAtPosition(target, i, i == restIndex)
		if !sok || !tok {
			return r.fail()
		}
		if sourceType != 0 && targetType != 0 && (sourceType != targetType || checkMode&checker.SignatureCheckModeStrictArity != 0) {
			if _, bad := ta.IsUnsupported(sourceType); bad {
				return r.fail()
			}
			if _, bad := ta.IsUnsupported(targetType); bad {
				return r.fail()
			}
			var sourceSig, targetSig SigIndex
			if checkMode&checker.SignatureCheckModeCallback == 0 {
				sourceSig = r.singleCallSignature(ec.getNonNullableType(sourceType))
				targetSig = r.singleCallSignature(ec.getNonNullableType(targetType))
			}
			callbacks := sourceSig != 0 && targetSig != 0 &&
				!r.sigHasPredicate(sourceSig) && !r.sigHasPredicate(targetSig) &&
				r.undefinedNullFacts(sourceType) == r.undefinedNullFacts(targetType)
			var related checker.Ternary
			if callbacks {
				mode := checkMode & checker.SignatureCheckModeStrictArity
				if strictVariance {
					mode |= checker.SignatureCheckModeStrictCallback
				} else {
					mode |= checker.SignatureCheckModeBivariantCallback
				}
				related = r.compareSignaturesRelated(targetSig, sourceSig, mode, intersectionState)
			} else {
				if checkMode&checker.SignatureCheckModeCallback == 0 && !strictVariance {
					related = r.isRelatedToEx(sourceType, targetType, recursionBoth, intersectionState)
				}
				if related == checker.TernaryFalse {
					related = r.isRelatedToEx(targetType, sourceType, recursionBoth, intersectionState)
				}
			}
			if related != checker.TernaryFalse && checkMode&checker.SignatureCheckModeStrictArity != 0 &&
				i >= int(ta.Sigs[source].MinArgs) && i < int(ta.Sigs[target].MinArgs) &&
				r.isRelatedToEx(sourceType, targetType, recursionBoth, intersectionState) != checker.TernaryFalse {
				related = checker.TernaryFalse
			}
			if related == checker.TernaryFalse {
				return checker.TernaryFalse
			}
			result &= related
		}
	}
	if checkMode&checker.SignatureCheckModeIgnoreReturnTypes == 0 {
		targetReturn := ec.tr.ReturnTypeOfSignature(target)
		if _, bad := ta.IsUnsupported(targetReturn); bad {
			return r.fail()
		}
		if targetReturn == ta.VoidType || targetReturn == ta.AnyType {
			return result
		}
		sourceReturn := ec.tr.ReturnTypeOfSignature(source)
		if _, bad := ta.IsUnsupported(sourceReturn); bad {
			return r.fail()
		}
		if r.sigHasPredicate(target) || r.sigHasPredicate(source) {
			return r.fail()
		}
		var related checker.Ternary
		if checkMode&checker.SignatureCheckModeBivariantCallback != 0 {
			related = r.isRelatedToEx(targetReturn, sourceReturn, recursionBoth, intersectionState)
		}
		if related == checker.TernaryFalse {
			related = r.isRelatedToEx(sourceReturn, targetReturn, recursionBoth, intersectionState)
		}
		result &= related
	}
	return result
}

func (ec *ExprChecker) hasRest(s SigIndex) bool {
	return ec.arena().Sigs[s].Flags&checker.SignatureFlagsHasRestParameter != 0
}

func (r *Relater) isMethodLikeDecl(s SigIndex) bool {
	d := r.ec.arena().Sigs[s].Decl
	if d.Node == 0 {
		return false
	}
	switch r.ec.tr.fileArena(d.Arena).Kind(d.Node) {
	case ast.KindMethodDeclaration, ast.KindMethodSignature, ast.KindConstructor:
		return true
	}
	return false
}

func (r *Relater) thisTypeOf(s SigIndex) TypeIndex {
	sig := &r.ec.arena().Sigs[s]
	if sig.ThisParam.Sym == 0 {
		return 0
	}
	return r.ec.tr.TypeOfParameter(sig.ThisParam)
}

// sigHasPredicate reports whether a signature's declared return is a type
// predicate (predicates themselves are unported; callers mark unsupported).
func (r *Relater) sigHasPredicate(s SigIndex) bool {
	d := r.ec.arena().Sigs[s].Decl
	if d.Node == 0 {
		return false
	}
	rt := r.ec.tr.declReturnTypeNode(d)
	return rt != 0 && r.ec.tr.fileArena(d.Arena).Kind(rt) == ast.KindTypePredicate
}

// typeAtPosition mirrors tryGetTypeAtPosition / getRestOrAnyTypeAtPosition.
// ok=false marks unsupported positions (tuple rests).
func (ec *ExprChecker) typeAtPosition(s SigIndex, i int, atRestIndex bool) (TypeIndex, bool) {
	ta := ec.arena()
	sig := ta.Sigs[s]
	params := ta.SigParams(s)
	hasRest := ec.hasRest(s)
	fixedCount := int(sig.ParamCount)
	if hasRest {
		fixedCount--
	}
	if atRestIndex {
		// getRestOrAnyTypeAtPosition: the rest array type at the position.
		if hasRest && i == fixedCount {
			return ec.tr.TypeOfParameter(params[fixedCount]), true
		}
		if !hasRest {
			// The other side has a rest parameter: the checker builds a tuple
			// of the remaining parameter types (unported).
			if i < fixedCount {
				return 0, false
			}
			return 0, true
		}
	}
	if i < fixedCount {
		return ec.tr.TypeOfParameter(params[i]), true
	}
	if hasRest {
		restType := ec.tr.TypeOfParameter(params[fixedCount])
		if _, bad := ta.IsUnsupported(restType); bad {
			return restType, true
		}
		if ta.Flags(restType)&checker.TypeFlagsAny != 0 {
			return ta.AnyType, true
		}
		if ec.isArrayType(restType) {
			return ec.numberIndexTypeOfArray(restType), true
		}
		return 0, false
	}
	return 0, true // beyond the parameter list: no type at position
}

// isTopSignature mirrors checker.isTopSignature.
func (r *Relater) isTopSignature(s SigIndex) bool {
	ec := r.ec
	ta := ec.arena()
	sig := ta.Sigs[s]
	if len(ec.tr.sigTypeParams(sig.Decl)) != 0 || sig.ParamCount != 1 || !r.ec.hasRest(s) {
		return false
	}
	if sig.ThisParam.Sym != 0 {
		tt := ec.tr.TypeOfParameter(sig.ThisParam)
		if ta.Flags(tt)&checker.TypeFlagsAny == 0 {
			return false
		}
	}
	paramType := ec.tr.TypeOfParameter(ta.SigParams(s)[0])
	restType := paramType
	if r.ec.isArrayType(paramType) {
		restType = r.ec.numberIndexTypeOfArray(paramType)
	}
	if ta.Flags(restType)&(checker.TypeFlagsAny|checker.TypeFlagsNever) == 0 {
		return false
	}
	ret := ec.tr.ReturnTypeOfSignature(s)
	return ta.Flags(ret)&checker.TypeFlagsAnyOrUnknown != 0
}

// singleCallSignature mirrors checker.getSingleCallSignature: exactly one
// call signature, nothing else.
func (r *Relater) singleCallSignature(t TypeIndex) SigIndex {
	ta := r.ec.arena()
	if !ta.IsObject(t) {
		return 0
	}
	r.ec.tr.ResolveMembers(t)
	o := ta.Object(t)
	if o.CallCount == 1 && o.CtorCount == 0 && o.PropsCount == 0 && o.IndexCount == 0 {
		return ta.SigLists[o.CallStart]
	}
	return 0
}

// undefinedNullFacts is getTypeFacts(t, TypeFactsIsUndefinedOrNull) through
// the ported facts machinery.
func (r *Relater) undefinedNullFacts(t TypeIndex) checker.TypeFacts {
	facts, ok := r.ec.typeFacts(t, checker.TypeFactsIsUndefinedOrNull)
	if !ok {
		r.unsupported = true
		return 0
	}
	return facts
}

// ── index signatures ────────────────────────────────────────────────────────

func (r *Relater) indexInfosOf(t TypeIndex) []IndexInfoSoa {
	ta := r.ec.arena()
	if !ta.IsObject(t) {
		return nil
	}
	r.ec.tr.ResolveMembers(t)
	return ta.IndexInfos(t)
}

// indexSignaturesRelatedTo mirrors Relater.indexSignaturesRelatedTo.
func (r *Relater) indexSignaturesRelatedTo(source, target TypeIndex, sourceIsPrimitive bool, intersectionState checker.IntersectionState) checker.Ternary {
	ta := r.ec.arena()
	infos := r.indexInfosOf(target)
	targetHasStringIndex := false
	for _, info := range infos {
		if info.Key == ta.StringType {
			targetHasStringIndex = true
		}
	}
	result := checker.TernaryTrue
	for _, targetInfo := range infos {
		var related checker.Ternary
		if r.kind != RelationStrictSubtype && !sourceIsPrimitive && targetHasStringIndex && ta.Flags(targetInfo.Value)&checker.TypeFlagsAny != 0 {
			related = checker.TernaryTrue
		} else {
			related = r.typeRelatedToIndexInfo(source, targetInfo, intersectionState)
		}
		if related == checker.TernaryFalse {
			return checker.TernaryFalse
		}
		result &= related
	}
	return result
}

func (r *Relater) typeRelatedToIndexInfo(source TypeIndex, targetInfo IndexInfoSoa, intersectionState checker.IntersectionState) checker.Ternary {
	sourceInfo, okinfo := r.applicableIndexInfo(source, targetInfo.Key)
	if !okinfo {
		return r.fail()
	}
	if sourceInfo != nil {
		return r.indexInfoRelatedTo(*sourceInfo, targetInfo, intersectionState)
	}
	if intersectionState&checker.IntersectionStateSource == 0 &&
		(r.kind != RelationStrictSubtype || r.ec.arena().Types[source].ObjectFlags&checker.ObjectFlagsFreshLiteral != 0) &&
		r.isObjectTypeWithInferableIndex(source) {
		return r.membersRelatedToIndexInfo(source, targetInfo, intersectionState)
	}
	return checker.TernaryFalse
}

// applicableIndexInfo mirrors getApplicableIndexInfo: the first index info
// whose key type admits keyType.
func (r *Relater) applicableIndexInfo(t TypeIndex, keyType TypeIndex) (*IndexInfoSoa, bool) {
	for _, info := range r.indexInfosOf(t) {
		applicable, ok := r.isApplicableIndexType(keyType, info.Key)
		if !ok {
			return nil, false
		}
		if applicable {
			infoCopy := info
			return &infoCopy, true
		}
	}
	return nil, true
}

// isApplicableIndexType mirrors checker.isApplicableIndexType.
func (r *Relater) isApplicableIndexType(source, target TypeIndex) (bool, bool) {
	ta := r.ec.arena()
	sub := &Relater{ec: r.ec, kind: RelationAssignable, maybeSet: map[relKey]struct{}{}, count: 1_000_000}
	related := sub.isRelatedToEx(source, target, recursionBoth, checker.IntersectionStateNone) != checker.TernaryFalse
	if sub.unsupported {
		return false, false
	}
	if related {
		return true, true
	}
	if target == ta.StringType && ta.Flags(source)&checker.TypeFlagsNumberLike != 0 {
		return true, true
	}
	// `${number}` string literal keys are unported (template literal types).
	return false, true
}

// isObjectTypeWithInferableIndex mirrors checker.isObjectTypeWithInferableIndex.
func (r *Relater) isObjectTypeWithInferableIndex(t TypeIndex) bool {
	ta := r.ec.arena()
	sym := ta.Types[t].Symbol
	if sym.Sym == 0 {
		return false
	}
	flags := r.ec.ps.FlagsOf(sym)
	if flags&(ast.SymbolFlagsObjectLiteral|ast.SymbolFlagsTypeLiteral|ast.SymbolFlagsEnum|ast.SymbolFlagsValueModule) != 0 &&
		flags&ast.SymbolFlagsClass == 0 {
		o := ta.Object(t)
		return o.CallCount == 0 && o.CtorCount == 0
	}
	return false
}

// membersRelatedToIndexInfo mirrors Relater.membersRelatedToIndexInfo.
func (r *Relater) membersRelatedToIndexInfo(source TypeIndex, targetInfo IndexInfoSoa, intersectionState checker.IntersectionState) checker.Ternary {
	ec := r.ec
	ta := ec.arena()
	result := checker.TernaryTrue
	props, ok := r.propsOf(source)
	if !ok {
		return r.fail()
	}
	for _, prop := range props {
		keyOfProp, okk := r.literalTypeFromProperty(prop)
		if !okk {
			return r.fail()
		}
		applicable, oka := r.isApplicableIndexType(keyOfProp, targetInfo.Key)
		if !oka {
			return r.fail()
		}
		if !applicable {
			continue
		}
		propType := ec.tr.TypeOfMember(prop)
		if _, bad := ta.IsUnsupported(propType); bad {
			return r.fail()
		}
		t := propType
		if !(ta.Flags(propType)&checker.TypeFlagsUndefined != 0 || targetInfo.Key == ta.NumberType || ec.ps.FlagsOf(prop)&ast.SymbolFlagsOptional == 0) {
			var okf bool
			t, okf = ec.getTypeWithFacts(propType, checker.TypeFactsNEUndefined)
			if !okf {
				return r.fail()
			}
		}
		related := r.isRelatedToEx(t, targetInfo.Value, recursionBoth, intersectionState)
		if related == checker.TernaryFalse {
			return checker.TernaryFalse
		}
		result &= related
	}
	for _, info := range r.indexInfosOf(source) {
		applicable, oka := r.isApplicableIndexType(info.Key, targetInfo.Key)
		if !oka {
			return r.fail()
		}
		if applicable {
			related := r.indexInfoRelatedTo(info, targetInfo, intersectionState)
			if related == checker.TernaryFalse {
				return checker.TernaryFalse
			}
			result &= related
		}
	}
	return result
}

// literalTypeFromProperty mirrors getLiteralTypeFromProperty for
// string/number/unique-symbol names.
func (r *Relater) literalTypeFromProperty(prop SymbolRef) (TypeIndex, bool) {
	ec := r.ec
	ta := ec.arena()
	name := ec.ps.NameOf(prop)
	if len(name) > 0 && name[0] == '\xFE' {
		// Late-bound unique-symbol members carry their key type.
		return 0, false
	}
	if isNumericLiteralName(name) {
		return ta.GetNumberLiteralType(jsnum.FromString(name)), true
	}
	return ta.GetStringLiteralType(name), true
}

func (r *Relater) indexInfoRelatedTo(sourceInfo, targetInfo IndexInfoSoa, intersectionState checker.IntersectionState) checker.Ternary {
	return r.isRelatedToEx(sourceInfo.Value, targetInfo.Value, recursionBoth, intersectionState)
}

// isWeakType mirrors checker.isWeakType (object with only optional
// properties, no signatures or index infos).
func (r *Relater) isWeakType(t TypeIndex) (bool, bool) {
	ta := r.ec.arena()
	if ta.Flags(t)&checker.TypeFlagsObject != 0 {
		if !ta.IsObject(t) {
			return false, true
		}
		props, ok := r.propsOf(t)
		if !ok {
			return false, false
		}
		o := ta.Object(t)
		if o.CallCount != 0 || o.CtorCount != 0 || o.IndexCount != 0 || len(props) == 0 {
			return false, true
		}
		for _, p := range props {
			if r.ec.ps.FlagsOf(p)&ast.SymbolFlagsOptional == 0 {
				return false, true
			}
		}
		return true, true
	}
	if ta.Flags(t)&checker.TypeFlagsIntersection != 0 {
		return false, false
	}
	return false, true
}

// sourceHasRelatableShape is the props/signatures half of the checker's
// isPerformingCommonPropertyChecks condition.
func (r *Relater) sourceHasRelatableShape(source TypeIndex) (bool, bool) {
	ta := r.ec.arena()
	if !ta.IsObject(source) {
		// Primitive sources: their apparent-type properties always exist.
		return ta.Flags(source)&checker.TypeFlagsPrimitive != 0, true
	}
	props, ok := r.propsOf(source)
	if !ok {
		return false, false
	}
	o := ta.Object(source)
	return len(props) > 0 || o.CallCount != 0 || o.CtorCount != 0, true
}

// hasCommonProperties mirrors checker.hasCommonProperties/isKnownProperty.
func (r *Relater) hasCommonProperties(source, target TypeIndex) (bool, bool) {
	ta := r.ec.arena()
	src := r.ec.apparentTypeOf(source)
	if _, bad := ta.IsUnsupported(src); bad {
		return false, false
	}
	props, ok := r.propsOf(src)
	if !ok {
		return false, false
	}
	for _, prop := range props {
		known, okk := r.isKnownProperty(target, r.ec.ps.nameOf(prop))
		if !okk {
			return false, false
		}
		if known {
			return true, true
		}
	}
	return false, true
}

// isKnownProperty mirrors checker.isKnownProperty (JSX arms elided).
func (r *Relater) isKnownProperty(target TypeIndex, name GStrIndex) (bool, bool) {
	ta := r.ec.arena()
	if ta.Flags(target)&checker.TypeFlagsObject != 0 {
		if !ta.IsObject(target) {
			return false, true
		}
		if r.propertyOfObjectType(target, name).Sym != 0 {
			return true, true
		}
		key, okk := r.literalTypeFromPropertyName(name)
		if !okk {
			return false, false
		}
		info, oki := r.applicableIndexInfo(target, key)
		if !oki {
			return false, false
		}
		return info != nil, true
	}
	if ta.Flags(target)&checker.TypeFlagsUnionOrIntersection != 0 && ta.Flags(target)&checker.TypeFlagsUnion != 0 {
		for _, m := range ta.UnionMembers(target) {
			known, okk := r.isKnownProperty(m, name)
			if !okk {
				return false, false
			}
			if known {
				return true, true
			}
		}
		return false, true
	}
	if ta.Flags(target)&checker.TypeFlagsIntersection != 0 {
		return false, false
	}
	return false, true
}

func (r *Relater) literalTypeFromPropertyName(name GStrIndex) (TypeIndex, bool) {
	s := r.ec.ps.GString(name)
	if len(s) > 0 && s[0] == '\xFE' {
		return 0, false
	}
	if isNumericLiteralName(s) {
		return r.ec.arena().GetNumberLiteralType(jsnum.FromString(s)), true
	}
	return r.ec.arena().GetStringLiteralType(s), true
}
