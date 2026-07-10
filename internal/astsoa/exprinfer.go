package astsoa

// Type argument inference for generic calls without explicit type arguments:
// ports of inferTypeArguments, inferTypes/inferFromTypes, getInferredType,
// getCommonSupertype/getCommonSubtype, and getVariances (marker types).
//
// Unported inference arms (tuples, mapped/conditional/template targets,
// generic signatures in argument positions, contextual return-type
// inference) bail the whole call to an Unsupported marker — the port never
// silently produces a type the checker would not.

import (
	"slices"

	"github.com/microsoft/typescript-go/internal/ast"
	"github.com/microsoft/typescript-go/internal/checker"
)

// Inference priorities (checker.InferencePriority); only the ported subset
// can actually be set, but the values mirror the oracle bit-for-bit.
const (
	inferPriorityNone              int32 = 0
	inferPriorityNakedTypeVariable int32 = 1 << 0
	inferPriorityReturnType        int32 = 1 << 7
	inferPriorityMaxValue          int32 = 1 << 11
	inferPriorityCircularity       int32 = -1

	// ReturnType | MappedTypeConstraint | LiteralKeyof; only ReturnType is
	// settable by the ported arms.
	inferPriorityImpliesCombination int32 = 1<<7 | 1<<5 | 1<<8
)

type inferInfo struct {
	tp              TypeIndex
	candidates      []TypeIndex
	candidateDepths []int32
	contras         []TypeIndex
	priority        int32
	topLevel        bool
	inferred        TypeIndex // 0 = not yet computed
}

type inferState struct {
	ec             *ExprChecker
	infos          []*inferInfo
	originalTarget TypeIndex
	priority       int32
	inferencePriority int32
	contravariant  bool
	bivariant      bool
	depth          int32
	visited        map[[2]TypeIndex]int32
	objStack       []TypeIndex // recursion guard for object inference
	bailReason     string      // first honest bail; "" = ok
}

func (st *inferState) bail(reason string) {
	if st.bailReason == "" {
		st.bailReason = reason
	}
}

func (st *inferState) infoFor(t TypeIndex) *inferInfo {
	if !st.ec.arena().IsTypeParameter(t) {
		return nil
	}
	for _, info := range st.infos {
		if info.tp == t {
			return info
		}
	}
	return nil
}

func clearInferred(infos []*inferInfo) {
	for _, info := range infos {
		info.inferred = 0
	}
}

// inferTypeArgumentsForCall mirrors the argument part of inferTypeArguments.
// Returns (typeArguments, reason); a non-empty reason names the unported
// shape that was reached and the call must resolve to Unsupported.
func (ec *ExprChecker) inferTypeArgumentsForCall(nr NodeRef, s SigIndex, args []NodeIndex) ([]TypeIndex, string) {
	ta := ec.arena()
	tr := ec.tr
	tps := tr.signatureTypeParams(s)
	st := &inferState{ec: ec, inferencePriority: inferPriorityMaxValue}
	st.infos = make([]*inferInfo, len(tps))
	for i, tp := range tps {
		st.infos[i] = &inferInfo{tp: tp, priority: inferPriorityMaxValue, topLevel: true}
	}
	// this-type inference (getThisTypeOfSignature containing type variables)
	// is out of ported scope.
	if thisParam := ta.Sigs[s].ThisParam; thisParam.Sym != 0 {
		thisType := tr.TypeOfParameter(thisParam)
		if _, bad := ta.IsUnsupported(thisType); bad || st.typeContainsInScopeTP(thisType, 0) {
			return nil, "infer:this-type"
		}
	}
	for i, arg := range args {
		a := tr.fileArena(nr.Arena)
		if a.Kind(arg) == ast.KindOmittedExpression {
			continue
		}
		paramType, okp := ec.typeAtPosition(s, i, false)
		if !okp || paramType == 0 {
			return nil, "infer:param-position"
		}
		if _, bad := ta.IsUnsupported(paramType); bad {
			return nil, "infer:param-unsupported"
		}
		argType := ec.CheckExpression(NodeRef{Arena: nr.Arena, Node: arg})
		if _, bad := ta.IsUnsupported(argType); bad {
			return nil, "infer:arg-unsupported"
		}
		st.originalTarget = paramType
		st.inferFromTypes(argType, paramType)
		if st.bailReason != "" {
			return nil, st.bailReason
		}
	}
	// Contextual return-type inference is unported: it only matters for type
	// parameters that received no argument-derived candidates (return-type
	// priority loses to any argument inference). For those, proceed only when
	// the call node provably has no contextual type.
	needsContextFree := false
	for _, info := range st.infos {
		if len(info.candidates) == 0 && len(info.contras) == 0 {
			needsContextFree = true
		}
	}
	if needsContextFree && !ec.callProvablyContextFree(nr) {
		return nil, "infer:contextual"
	}
	result := make([]TypeIndex, len(tps))
	for i := range st.infos {
		t, ok := st.getInferredType(s, i)
		if !ok {
			if st.bailReason != "" {
				return nil, st.bailReason
			}
			return nil, "infer:inferred-type"
		}
		result[i] = t
	}
	return result, ""
}

// callProvablyContextFree whitelists parent shapes where getContextualType
// is provably nil: expression statements and variable declarations without a
// type annotation (identifier name).
func (ec *ExprChecker) callProvablyContextFree(nr NodeRef) bool {
	a := ec.tr.fileArena(nr.Arena)
	parent := a.Parent(nr.Node)
	for a.Kind(parent) == ast.KindParenthesizedExpression {
		parent = a.Parent(parent)
	}
	switch a.Kind(parent) {
	case ast.KindExpressionStatement:
		return true
	case ast.KindVariableDeclaration:
		d := a.AsVariableDeclaration(parent)
		return d.Type == 0 && a.Kind(d.Name) == ast.KindIdentifier
	}
	return false
}

// ── inferFromTypes (checker.inferFromTypes) ─────────────────────────────────

func (st *inferState) inferFromTypes(source, target TypeIndex) {
	if st.bailReason != "" {
		return
	}
	ec := st.ec
	ta := ec.arena()
	if _, bad := ta.IsUnsupported(source); bad {
		st.bail("infer:unsupported-source")
		return
	}
	if _, bad := ta.IsUnsupported(target); bad {
		st.bail("infer:unsupported-target")
		return
	}
	if source == target && ta.Flags(source)&checker.TypeFlagsUnion != 0 {
		for _, t := range ta.UnionMembers(source) {
			st.inferFromTypes(t, t)
		}
		return
	}
	if ta.Flags(target)&checker.TypeFlagsUnion != 0 {
		sourceTypes := []TypeIndex{source}
		if ta.Flags(source)&checker.TypeFlagsUnion != 0 {
			sourceTypes = slices.Clone(ta.UnionMembers(source))
		}
		tempSources, tempTargets := st.inferFromMatchingTypes(sourceTypes, slices.Clone(ta.UnionMembers(target)), st.isTypeOrBaseIdenticalTo)
		sources, targets := st.inferFromMatchingTypes(tempSources, tempTargets, st.isTypeCloselyMatchedBy)
		if len(targets) == 0 {
			return
		}
		target = ta.GetUnionType(targets)
		if len(sources) == 0 {
			st.inferWithPriority(source, target, inferPriorityNakedTypeVariable)
			return
		}
		source = ta.GetUnionType(sources)
	} else if ta.Flags(target)&checker.TypeFlagsIntersection != 0 {
		st.bail("infer:intersection-target")
		return
	}
	if ta.Flags(target)&(checker.TypeFlagsIndexedAccess|checker.TypeFlagsSubstitution|checker.TypeFlagsConditional|checker.TypeFlagsTemplateLiteral|checker.TypeFlagsIndex|checker.TypeFlagsStringMapping) != 0 {
		st.bail("infer:instantiable-target")
		return
	}
	if ta.Flags(target)&checker.TypeFlagsTypeVariable != 0 {
		inference := st.infoFor(target)
		if inference != nil {
			candidate := source
			if st.priority < inference.priority {
				inference.candidates = nil
				inference.candidateDepths = nil
				inference.contras = nil
				inference.topLevel = true
				inference.priority = st.priority
			}
			if st.priority == inference.priority {
				if st.contravariant && !st.bivariant {
					if !slices.Contains(inference.contras, candidate) {
						inference.contras = append(inference.contras, candidate)
						clearInferred(st.infos)
					}
				} else {
					index := slices.Index(inference.candidates, candidate)
					if index < 0 || inference.candidateDepths[index] < st.depth {
						if index >= 0 {
							inference.candidates = slices.Delete(inference.candidates, index, index+1)
							inference.candidateDepths = slices.Delete(inference.candidateDepths, index, index+1)
						}
						index = 0
						for index < len(inference.candidateDepths) && inference.candidateDepths[index] >= st.depth {
							index++
						}
						inference.candidates = slices.Insert(inference.candidates, index, candidate)
						inference.candidateDepths = slices.Insert(inference.candidateDepths, index, st.depth)
						clearInferred(st.infos)
					}
				}
			}
			if inference.topLevel && !st.isTypeParameterAtTopLevel(st.originalTarget, target) {
				inference.topLevel = false
				clearInferred(st.infos)
			}
			st.inferencePriority = min(st.inferencePriority, st.priority)
			return
		}
		// A type variable outside the inference set: the checker's structural
		// fallthrough makes no inferences against it.
		return
	}
	switch {
	case ta.Types[source].ObjectFlags&checker.ObjectFlagsReference != 0 && ta.Types[target].ObjectFlags&checker.ObjectFlagsReference != 0 &&
		(ta.Object(source).Target == ta.Object(target).Target || ec.isArrayType(source) && ec.isArrayType(target)):
		st.inferFromTypeArguments(ta.typeArgsOf(source), ta.typeArgsOf(target), st.variancesOf(ta.Object(source).Target))
	case ta.Flags(target)&checker.TypeFlagsUnionOrIntersection != 0:
		st.inferToMultipleTypes(source, ta.UnionMembers(target), ta.Flags(target))
	case ta.Flags(source)&checker.TypeFlagsUnion != 0:
		for _, t := range ta.UnionMembers(source) {
			st.inferFromTypes(t, target)
		}
	default:
		apparent := ec.apparentTypeOf(source)
		if _, bad := ta.IsUnsupported(apparent); bad {
			st.bail("infer:apparent")
			return
		}
		if apparent != source && ta.Flags(apparent)&(checker.TypeFlagsObject|checker.TypeFlagsIntersection) == 0 {
			st.inferFromTypes(apparent, target)
			return
		}
		source = apparent
		if ta.Flags(source)&checker.TypeFlagsObject != 0 {
			st.invokeOnce(source, target)
		}
	}
}

func (st *inferState) inferWithPriority(source, target TypeIndex, newPriority int32) {
	savePriority := st.priority
	st.priority |= newPriority
	st.inferFromTypes(source, target)
	st.priority = savePriority
}

func (st *inferState) inferFromContravariantTypes(source, target TypeIndex) {
	st.contravariant = !st.contravariant
	st.inferFromTypes(source, target)
	st.contravariant = !st.contravariant
}

func (st *inferState) inferFromContravariantTypesIfStrictFunctionTypes(source, target TypeIndex) {
	if st.ec.tr.options.GetStrictOptionValue(st.ec.tr.options.StrictFunctionTypes) {
		st.inferFromContravariantTypes(source, target)
	} else {
		st.inferFromTypes(source, target)
	}
}

func (st *inferState) inferFromTypeArguments(sourceTypes, targetTypes []TypeIndex, variances []checker.VarianceFlags) {
	if st.bailReason != "" {
		return
	}
	st.depth++
	for i := range min(len(sourceTypes), len(targetTypes)) {
		if i < len(variances) && variances[i]&checker.VarianceFlagsVarianceMask == checker.VarianceFlagsContravariant {
			st.inferFromContravariantTypes(sourceTypes[i], targetTypes[i])
		} else {
			st.inferFromTypes(sourceTypes[i], targetTypes[i])
		}
	}
	st.depth--
}

// invokeOnce mirrors checker.invokeOnce for inferFromObjectTypes, with the
// visited memo and a recursion-depth cap standing in for isDeeplyNestedType.
func (st *inferState) invokeOnce(source, target TypeIndex) {
	key := [2]TypeIndex{source, target}
	if status, ok := st.visited[key]; ok {
		st.inferencePriority = min(st.inferencePriority, status)
		return
	}
	if st.visited == nil {
		st.visited = map[[2]TypeIndex]int32{}
	}
	st.visited[key] = inferPriorityCircularity
	saved := st.inferencePriority
	st.inferencePriority = inferPriorityMaxValue
	if len(st.objStack) >= 24 {
		st.bail("infer:depth")
		return
	}
	st.objStack = append(st.objStack, source)
	st.inferFromObjectTypes(source, target)
	st.objStack = st.objStack[:len(st.objStack)-1]
	st.visited[key] = st.inferencePriority
	st.inferencePriority = min(st.inferencePriority, saved)
}

func (st *inferState) inferFromMatchingTypes(sources, targets []TypeIndex, matches func(s, t TypeIndex) bool) ([]TypeIndex, []TypeIndex) {
	var matchedSources, matchedTargets []TypeIndex
	for _, t := range targets {
		for _, s := range sources {
			if matches(s, t) {
				st.inferFromTypes(s, t)
				if !slices.Contains(matchedSources, s) {
					matchedSources = append(matchedSources, s)
				}
				if !slices.Contains(matchedTargets, t) {
					matchedTargets = append(matchedTargets, t)
				}
			}
		}
	}
	filterOut := func(list, drop []TypeIndex) []TypeIndex {
		if len(drop) == 0 {
			return list
		}
		var out []TypeIndex
		for _, t := range list {
			if !slices.Contains(drop, t) {
				out = append(out, t)
			}
		}
		return out
	}
	return filterOut(sources, matchedSources), filterOut(targets, matchedTargets)
}

// isTypeOrBaseIdenticalTo approximates isTypeIdenticalTo with interned index
// equality (literals, unions, and references are interned in the arena),
// plus the literal-to-base arms the checker adds.
func (st *inferState) isTypeOrBaseIdenticalTo(s, t TypeIndex) bool {
	ta := st.ec.arena()
	s = ta.GetRegularTypeOfLiteralType(s)
	t = ta.GetRegularTypeOfLiteralType(t)
	return s == t ||
		ta.Flags(t)&checker.TypeFlagsString != 0 && ta.Flags(s)&checker.TypeFlagsStringLiteral != 0 ||
		ta.Flags(t)&checker.TypeFlagsNumber != 0 && ta.Flags(s)&checker.TypeFlagsNumberLiteral != 0
}

func (st *inferState) isTypeCloselyMatchedBy(s, t TypeIndex) bool {
	ta := st.ec.arena()
	return ta.Flags(s)&checker.TypeFlagsObject != 0 && ta.Flags(t)&checker.TypeFlagsObject != 0 &&
		ta.Types[s].Symbol.Sym != 0 && ta.Types[s].Symbol == ta.Types[t].Symbol
}

func (st *inferState) isTypeParameterAtTopLevel(t, tp TypeIndex) bool {
	ta := st.ec.arena()
	if t == tp {
		return true
	}
	if ta.Flags(t)&checker.TypeFlagsUnionOrIntersection != 0 {
		for _, m := range ta.UnionMembers(t) {
			if st.isTypeParameterAtTopLevel(m, tp) {
				return true
			}
		}
	}
	return false
}

// inferToMultipleTypes mirrors the union arm; intersection targets are out
// of ported scope (the arena builds no intersection types yet).
func (st *inferState) inferToMultipleTypes(source TypeIndex, targets []TypeIndex, targetFlags checker.TypeFlags) {
	if targetFlags&checker.TypeFlagsIntersection != 0 {
		st.bail("infer:intersection-target")
		return
	}
	ec := st.ec
	ta := ec.arena()
	typeVariableCount := 0
	var nakedTypeVariable TypeIndex
	sources := []TypeIndex{source}
	if ta.Flags(source)&checker.TypeFlagsUnion != 0 {
		sources = slices.Clone(ta.UnionMembers(source))
	}
	matched := make([]bool, len(sources))
	inferenceCircularity := false
	for _, t := range targets {
		if st.infoFor(t) != nil {
			nakedTypeVariable = t
			typeVariableCount++
		} else {
			for i := range sources {
				saved := st.inferencePriority
				st.inferencePriority = inferPriorityMaxValue
				st.inferFromTypes(sources[i], t)
				if st.inferencePriority == st.priority {
					matched[i] = true
				}
				inferenceCircularity = inferenceCircularity || st.inferencePriority == inferPriorityCircularity
				st.inferencePriority = min(st.inferencePriority, saved)
			}
		}
	}
	if typeVariableCount == 0 {
		return
	}
	if typeVariableCount == 1 && !inferenceCircularity {
		var unmatched []TypeIndex
		for i, s := range sources {
			if !matched[i] {
				unmatched = append(unmatched, s)
			}
		}
		if len(unmatched) != 0 {
			st.inferFromTypes(ta.GetUnionType(unmatched), nakedTypeVariable)
			return
		}
	}
	for _, t := range targets {
		if st.infoFor(t) != nil {
			st.inferWithPriority(source, t, inferPriorityNakedTypeVariable)
		}
	}
}

// ── object inference (checker.inferFromObjectTypes) ─────────────────────────

func (st *inferState) inferFromObjectTypes(source, target TypeIndex) {
	ec := st.ec
	ta := ec.arena()
	if ta.Types[source].ObjectFlags&checker.ObjectFlagsReference != 0 && ta.Types[target].ObjectFlags&checker.ObjectFlagsReference != 0 &&
		(ta.Object(source).Target == ta.Object(target).Target || ec.isArrayType(source) && ec.isArrayType(target)) {
		st.inferFromTypeArguments(ta.typeArgsOf(source), ta.typeArgsOf(target), st.variancesOf(ta.Object(source).Target))
		return
	}
	unrelated, ok := st.typesDefinitelyUnrelated(source, target)
	if !ok {
		return
	}
	if unrelated {
		return
	}
	if ec.isArrayType(source) && ec.isArrayType(target) {
		st.inferFromIndexTypes(source, target)
		return
	}
	st.inferFromProperties(source, target)
	st.inferFromSignatures(source, target, checker.SignatureKindCall)
	st.inferFromSignatures(source, target, checker.SignatureKindConstruct)
	st.inferFromIndexTypes(source, target)
}

// typesDefinitelyUnrelated mirrors the checker (tuple arm elided: the arena
// builds no tuple types). Returns (unrelated, ok).
func (st *inferState) typesDefinitelyUnrelated(source, target TypeIndex) (bool, bool) {
	return st.hasUnmatchedProperty(source, target) && st.hasUnmatchedProperty(target, source), st.bailReason == ""
}

func (st *inferState) hasUnmatchedProperty(source, target TypeIndex) bool {
	ec := st.ec
	ta := ec.arena()
	if !ta.IsObject(source) || !ta.IsObject(target) {
		return false
	}
	ec.tr.ResolveMembers(target)
	ec.tr.ResolveMembers(source)
	if ta.HasUnresolvedBase(target) || ta.HasUnresolvedBase(source) {
		st.bail("infer:base-unresolved")
		return false
	}
	for _, targetProp := range ta.Props(target) {
		if ec.ps.FlagsOf(targetProp)&(ast.SymbolFlagsPrototype|ast.SymbolFlagsOptional) != 0 {
			continue
		}
		if ec.propertyOfObjectType(source, ec.ps.nameOf(targetProp)).Sym == 0 {
			return true
		}
	}
	return false
}

func (ec *ExprChecker) propertyOfObjectType(t TypeIndex, name GStrIndex) SymbolRef {
	ta := ec.arena()
	for _, p := range ta.Props(t) {
		if ec.ps.nameOf(p) == name {
			return p
		}
	}
	return SymbolRef{}
}

func (st *inferState) inferFromProperties(source, target TypeIndex) {
	ec := st.ec
	ta := ec.arena()
	// getPropertiesOfObjectType: non-object types have no properties. The
	// oracle reaches here with such targets too (couldContainTypeVariables is
	// a conservative pre-filter) and no-ops the same way.
	if !ta.IsObject(target) {
		return
	}
	ec.tr.ResolveMembers(target)
	for _, targetProp := range ta.Props(target) {
		if ec.ps.FlagsOf(targetProp)&ast.SymbolFlagsPrototype != 0 {
			continue
		}
		sourceProp := ec.propertyOfObjectType(source, ec.ps.nameOf(targetProp))
		if sourceProp.Sym == 0 {
			continue
		}
		sourceType := ec.tr.TypeOfMember(sourceProp)
		targetType := ec.tr.TypeOfMember(targetProp)
		ta = ec.arena()
		if _, bad := ta.IsUnsupported(sourceType); bad {
			st.bail("infer:prop-source")
			return
		}
		if _, bad := ta.IsUnsupported(targetType); bad {
			st.bail("infer:prop-target")
			return
		}
		st.inferFromTypes(sourceType, targetType)
	}
}

func (st *inferState) inferFromSignatures(source, target TypeIndex, kind checker.SignatureKind) {
	ec := st.ec
	sourceSignatures := ec.signaturesOfTypeKind(source, kind)
	if len(sourceSignatures) == 0 {
		return
	}
	targetSignatures := ec.signaturesOfTypeKind(target, kind)
	sourceLen := len(sourceSignatures)
	targetLen := len(targetSignatures)
	for i := range targetLen {
		sourceIndex := max(sourceLen-targetLen+i, 0)
		st.inferFromSignature(sourceSignatures[sourceIndex], targetSignatures[i])
	}
}

func (st *inferState) inferFromSignature(source, target SigIndex) {
	ec := st.ec
	ta := ec.arena()
	// getBaseSignature / getErasedSignature of generic signatures need
	// constraint erasure; generic signatures in argument positions are out
	// of ported scope.
	if len(ec.tr.signatureTypeParams(source)) != 0 || len(ec.tr.signatureTypeParams(target)) != 0 {
		st.bail("infer:generic-sig")
		return
	}
	if ec.hasRest(source) || ec.hasRest(target) {
		st.bail("infer:sig-rest")
		return
	}
	saveBivariant := st.bivariant
	kind := ast.KindUnknown
	if d := ta.Sigs[target].Decl; d.Node != 0 {
		kind = ec.tr.fileArena(d.Arena).Kind(d.Node)
	}
	st.bivariant = st.bivariant || kind == ast.KindMethodDeclaration || kind == ast.KindMethodSignature || kind == ast.KindConstructor
	// applyToParameterTypes (no rest on either side).
	sourceThis := ta.Sigs[source].ThisParam
	targetThis := ta.Sigs[target].ThisParam
	if sourceThis.Sym != 0 && targetThis.Sym != 0 {
		st.inferFromContravariantTypesIfStrictFunctionTypes(ec.tr.TypeOfParameter(sourceThis), ec.tr.TypeOfParameter(targetThis))
	}
	paramCount := min(int(ta.Sigs[source].ParamCount), int(ta.Sigs[target].ParamCount))
	for i := range paramCount {
		s, oks := ec.typeAtPosition(source, i, false)
		t, okt := ec.typeAtPosition(target, i, false)
		if !oks || !okt || s == 0 || t == 0 {
			st.bail("infer:sig-param")
			return
		}
		st.inferFromContravariantTypesIfStrictFunctionTypes(s, t)
	}
	st.bivariant = saveBivariant
	// applyToReturnTypes (type predicates surface as Unsupported returns).
	targetReturn := ec.tr.ReturnTypeOfSignature(target)
	sourceReturn := ec.tr.ReturnTypeOfSignature(source)
	ta = ec.arena()
	if _, bad := ta.IsUnsupported(targetReturn); bad {
		st.bail("infer:sig-return")
		return
	}
	if _, bad := ta.IsUnsupported(sourceReturn); bad {
		st.bail("infer:sig-return")
		return
	}
	st.inferFromTypes(sourceReturn, targetReturn)
}

func (st *inferState) inferFromIndexTypes(source, target TypeIndex) {
	ec := st.ec
	ta := ec.arena()
	if !ta.IsObject(target) {
		return
	}
	ec.tr.ResolveMembers(target)
	targetInfos := ta.IndexInfos(target)
	if len(targetInfos) == 0 {
		return
	}
	// isObjectTypeWithInferableIndex sources and cross-key applicability are
	// out of ported scope; matching key types cover the array/element case.
	if !ta.IsObject(source) {
		return
	}
	ec.tr.ResolveMembers(source)
	if len(ta.Props(source)) != 0 && st.isObjectTypeWithInferableIndex(source) {
		st.bail("infer:inferable-index")
		return
	}
	for _, targetInfo := range targetInfos {
		for _, sourceInfo := range ta.IndexInfos(source) {
			if sourceInfo.Key == targetInfo.Key {
				st.inferFromTypes(sourceInfo.Value, targetInfo.Value)
			}
		}
	}
}

func (st *inferState) isObjectTypeWithInferableIndex(t TypeIndex) bool {
	ta := st.ec.arena()
	sym := ta.Types[t].Symbol
	if sym.Sym == 0 {
		return false
	}
	flags := st.ec.ps.FlagsOf(sym)
	return flags&(ast.SymbolFlagsObjectLiteral|ast.SymbolFlagsTypeLiteral|ast.SymbolFlagsEnum|ast.SymbolFlagsValueModule) != 0
}

// typeContainsInScopeTP reports whether t contains any of the inference set's
// type parameters (bounded walk; used for honest bails only).
func (st *inferState) typeContainsInScopeTP(t TypeIndex, depth int) bool {
	if depth > 8 {
		return true // conservative
	}
	ta := st.ec.arena()
	if st.infoFor(t) != nil {
		return true
	}
	switch {
	case ta.Flags(t)&checker.TypeFlagsUnionOrIntersection != 0:
		for _, m := range ta.UnionMembers(t) {
			if st.typeContainsInScopeTP(m, depth+1) {
				return true
			}
		}
	case ta.Types[t].ObjectFlags&checker.ObjectFlagsReference != 0:
		for _, a := range ta.typeArgsOf(t) {
			if st.typeContainsInScopeTP(a, depth+1) {
				return true
			}
		}
	}
	return false
}

// ── getInferredType (checker.getInferredType) ───────────────────────────────

func (st *inferState) getInferredType(s SigIndex, index int) (TypeIndex, bool) {
	ec := st.ec
	ta := ec.arena()
	tr := ec.tr
	info := st.infos[index]
	if info.inferred != 0 {
		return info.inferred, true
	}
	var inferred, fallback TypeIndex
	if len(info.candidates) != 0 {
		cov, ok := st.getCovariantInference(s, info)
		if !ok {
			return 0, false
		}
		inferred = cov
	}
	if len(info.contras) != 0 {
		contra, ok := st.getContravariantInference(info)
		if !ok {
			return 0, false
		}
		if inferred != 0 {
			// preferCovariantType: covariant wins if not never/any, it is
			// assignable to some contra candidate, and no other inference is
			// constrained to this parameter with conflicting candidates.
			prefer := ta.Flags(inferred)&(checker.TypeFlagsNever|checker.TypeFlagsAny) == 0
			if prefer {
				someContra := false
				for _, ct := range info.contras {
					v, ok := ec.IsTypeRelatedTo(inferred, ct, RelationAssignable)
					if !ok {
						return 0, false
					}
					someContra = someContra || v
				}
				prefer = someContra
			}
			if prefer {
				for _, other := range st.infos {
					if other == info {
						continue
					}
					if tr.ConstraintOfTypeParameter(other.tp) != info.tp {
						continue
					}
					for _, oc := range other.candidates {
						v, ok := ec.IsTypeRelatedTo(oc, inferred, RelationAssignable)
						if !ok {
							return 0, false
						}
						if !v {
							prefer = false
						}
					}
				}
			}
			if prefer {
				fallback = contra
			} else {
				fallback = inferred
				inferred = contra
			}
		} else {
			inferred = contra
		}
	}
	if inferred == 0 && len(info.candidates) == 0 && len(info.contras) == 0 {
		def := tr.defaultOfTypeParameter(info.tp)
		if _, bad := ta.IsUnsupported(def); bad {
			return 0, false
		}
		if def != 0 {
			// Instantiate the default with the inferences made so far;
			// forward references are out of ported scope.
			mapped, ok := st.instantiateWithPriorInferences(s, def, index)
			if !ok {
				return 0, false
			}
			inferred = mapped
		}
	}
	if inferred == 0 {
		inferred = ta.UnknownType
	}
	// Constraint fixing.
	constraint := tr.ConstraintOfTypeParameter(info.tp)
	ta = ec.arena()
	if constraint != 0 {
		if _, bad := ta.IsUnsupported(constraint); bad {
			return 0, false
		}
		instantiated, ok := st.instantiateWithPriorInferences(s, constraint, index)
		if !ok {
			return 0, false
		}
		constraintWithThis := tr.getTypeWithThisArgument(instantiated, inferred)
		v, okr := ec.IsTypeRelatedTo(inferred, constraintWithThis, RelationAssignable)
		if !okr {
			return 0, false
		}
		if !v {
			if fallback != 0 {
				fv, okf := ec.IsTypeRelatedTo(fallback, tr.getTypeWithThisArgument(instantiated, fallback), RelationAssignable)
				if !okf {
					return 0, false
				}
				if fv {
					inferred = fallback
				} else {
					inferred = instantiated
				}
			} else {
				inferred = instantiated
			}
		}
	}
	info.inferred = inferred
	return inferred, true
}

// instantiateWithPriorInferences instantiates t with the inferences computed
// for parameters before index; references to the parameter itself or later
// ones are out of ported scope (backreference mapper).
func (st *inferState) instantiateWithPriorInferences(s SigIndex, t TypeIndex, index int) (TypeIndex, bool) {
	for j := index; j < len(st.infos); j++ {
		if st.typeContainsInScopeTP(t, 0) && st.tpReferenced(t, st.infos[j].tp, 0) {
			return 0, false
		}
	}
	if !st.typeContainsInScopeTP(t, 0) {
		return t, true
	}
	tps := make([]TypeIndex, 0, index)
	args := make([]TypeIndex, 0, index)
	for j := range index {
		inferredJ, ok := st.getInferredType(s, j)
		if !ok {
			return 0, false
		}
		tps = append(tps, st.infos[j].tp)
		args = append(args, inferredJ)
	}
	ta := st.ec.arena()
	return st.ec.tr.InstantiateType(t, ta.NewArrayMapper(tps, args)), true
}

func (st *inferState) tpReferenced(t, tp TypeIndex, depth int) bool {
	if depth > 8 {
		return true
	}
	ta := st.ec.arena()
	if t == tp {
		return true
	}
	switch {
	case ta.Flags(t)&checker.TypeFlagsUnionOrIntersection != 0:
		for _, m := range ta.UnionMembers(t) {
			if st.tpReferenced(m, tp, depth+1) {
				return true
			}
		}
	case ta.Types[t].ObjectFlags&checker.ObjectFlagsReference != 0:
		for _, a := range ta.typeArgsOf(t) {
			if st.tpReferenced(a, tp, depth+1) {
				return true
			}
		}
	}
	return false
}

func (st *inferState) getCovariantInference(s SigIndex, info *inferInfo) (TypeIndex, bool) {
	ec := st.ec
	ta := ec.arena()
	tr := ec.tr
	candidates := info.candidates
	// unionObjectAndArrayLiteralCandidates: the arena builds no object or
	// array literal types yet.
	primitiveConstraint := false
	if constraint := tr.ConstraintOfTypeParameter(info.tp); constraint != 0 {
		ta = ec.arena()
		if _, bad := ta.IsUnsupported(constraint); bad {
			return 0, false
		}
		tr.forEachType(constraint, func(m TypeIndex) {
			if ta.Flags(m)&(checker.TypeFlagsPrimitive|checker.TypeFlagsIndex|checker.TypeFlagsTemplateLiteral|checker.TypeFlagsStringMapping) != 0 {
				primitiveConstraint = true
			}
		})
	}
	widenLiteralTypes := !primitiveConstraint && info.topLevel && !st.isTypeParameterAtTopLevelInReturnType(s, info.tp)
	baseCandidates := candidates
	switch {
	case primitiveConstraint:
		baseCandidates = make([]TypeIndex, len(candidates))
		for i, c := range candidates {
			baseCandidates[i] = ta.GetRegularTypeOfLiteralType(c)
		}
	case widenLiteralTypes:
		baseCandidates = make([]TypeIndex, len(candidates))
		for i, c := range candidates {
			baseCandidates[i] = ta.GetWidenedLiteralType(c)
		}
	}
	if info.priority&inferPriorityImpliesCombination != 0 {
		// Combined-result priorities infer a subtype-reduced union.
		return ec.getUnionTypeSubtype(baseCandidates), true
	}
	return st.getCommonSupertype(baseCandidates)
}

func (st *inferState) isTypeParameterAtTopLevelInReturnType(s SigIndex, tp TypeIndex) bool {
	ret := st.ec.tr.ReturnTypeOfSignature(s)
	if _, bad := st.ec.arena().IsUnsupported(ret); bad {
		return true // conservative: keeps literals unwidened only when provable
	}
	return st.isTypeParameterAtTopLevel(ret, tp)
}

func (st *inferState) getContravariantInference(info *inferInfo) (TypeIndex, bool) {
	// Combination priorities never arise in the ported arms; the result is
	// the common subtype (leftmost type no other is a subtype of).
	ec := st.ec
	var subtype TypeIndex
	for _, t := range info.contras {
		if subtype == 0 {
			subtype = t
			continue
		}
		v, ok := ec.IsTypeRelatedTo(t, subtype, RelationSubtype)
		if !ok {
			return 0, false
		}
		if v {
			subtype = t
		}
	}
	return subtype, true
}

func (st *inferState) getCommonSupertype(types []TypeIndex) (TypeIndex, bool) {
	ec := st.ec
	ta := ec.arena()
	if len(types) == 1 {
		return types[0], true
	}
	// Remove nullable types from each of the candidates (strictNullChecks).
	primaryTypes := types
	strict := ec.tr.options.GetStrictOptionValue(ec.tr.options.StrictNullChecks)
	changed := false
	if strict {
		primaryTypes = make([]TypeIndex, len(types))
		for i, t := range types {
			filtered := ec.filterType(t, func(u TypeIndex) (bool, bool) {
				return ta.Flags(u)&checker.TypeFlagsNullable == 0, true
			})
			if _, bad := ta.IsUnsupported(filtered); bad {
				return 0, false
			}
			primaryTypes[i] = filtered
			changed = changed || filtered != t
		}
	}
	var supertype TypeIndex
	if st.literalTypesWithSameBaseType(primaryTypes) {
		supertype = ta.GetUnionType(primaryTypes)
	} else {
		var ok bool
		supertype, ok = st.getSingleCommonSupertype(primaryTypes)
		if !ok {
			return 0, false
		}
	}
	if !changed {
		return supertype, true
	}
	// getNullableType: add back nullable flags seen in the original set.
	combined := st.combinedTypeFlags(types)
	extra := []TypeIndex{supertype}
	if combined&checker.TypeFlagsUndefined != 0 {
		extra = append(extra, ta.UndefinedType)
	}
	if combined&checker.TypeFlagsNull != 0 {
		extra = append(extra, ta.NullType)
	}
	return ta.GetUnionType(extra), true
}

func (st *inferState) combinedTypeFlags(types []TypeIndex) checker.TypeFlags {
	ta := st.ec.arena()
	flags := checker.TypeFlagsNone
	for _, t := range types {
		if ta.Flags(t)&checker.TypeFlagsUnion != 0 {
			flags |= st.combinedTypeFlags(ta.UnionMembers(t))
		} else {
			flags |= ta.Flags(t)
		}
	}
	return flags
}

func (st *inferState) literalTypesWithSameBaseType(types []TypeIndex) bool {
	ec := st.ec
	ta := ec.arena()
	var commonBaseType TypeIndex
	for _, t := range types {
		if ta.Flags(t)&checker.TypeFlagsNever != 0 {
			continue
		}
		baseType := ec.getBaseTypeOfLiteralType(t)
		if commonBaseType == 0 {
			commonBaseType = baseType
		}
		if baseType == t || baseType != commonBaseType {
			return false
		}
	}
	return true
}

func (st *inferState) getSingleCommonSupertype(types []TypeIndex) (TypeIndex, bool) {
	ec := st.ec
	strictCandidate, ok := st.findLeftmostType(types, RelationStrictSubtype)
	if !ok {
		return 0, false
	}
	every := true
	for _, t := range types {
		if t == strictCandidate {
			continue
		}
		v, okr := ec.IsTypeRelatedTo(t, strictCandidate, RelationStrictSubtype)
		if !okr {
			return 0, false
		}
		every = every && v
	}
	if every {
		return strictCandidate, true
	}
	return st.findLeftmostType(types, RelationSubtype)
}

func (st *inferState) findLeftmostType(types []TypeIndex, kind RelationKind) (TypeIndex, bool) {
	ec := st.ec
	var candidate TypeIndex
	for _, t := range types {
		if candidate == 0 {
			candidate = t
			continue
		}
		v, ok := ec.IsTypeRelatedTo(candidate, t, kind)
		if !ok {
			return 0, false
		}
		if v {
			candidate = t
		}
	}
	return candidate, true
}

// checkConditionalExpression mirrors the checker: the branches (narrowed by
// the condition through the flow graph) union with subtype reduction.
func (ec *ExprChecker) checkConditionalExpression(nr NodeRef) TypeIndex {
	a := ec.tr.fileArena(nr.Arena)
	ta := ec.arena()
	e := a.AsConditionalExpression(nr.Node)
	type1 := ec.CheckExpression(NodeRef{Arena: nr.Arena, Node: e.WhenTrue})
	if _, bad := ta.IsUnsupported(type1); bad {
		return type1
	}
	type2 := ec.CheckExpression(NodeRef{Arena: nr.Arena, Node: e.WhenFalse})
	if _, bad := ta.IsUnsupported(type2); bad {
		return type2
	}
	return ec.getUnionTypeSubtype([]TypeIndex{type1, type2})
}

// ── in-context signature instantiation (relation support) ───────────────────

// canonicalSignature mirrors checker.getCanonicalSignature: unconstrained
// fresh type parameters revert to their originals, then the signature is
// instantiated (erasing its own type parameters).
func (ec *ExprChecker) canonicalSignature(s SigIndex) SigIndex {
	tr := ec.tr
	tps := tr.signatureTypeParams(s)
	if len(tps) == 0 {
		return s
	}
	if cached, ok := ec.canonicalSigs[s]; ok {
		return cached
	}
	ta := ec.arena()
	args := make([]TypeIndex, len(tps))
	for i, tp := range tps {
		args[i] = tp
		if target := ta.TypeParam(tp).Target; target != 0 && tr.ConstraintOfTypeParameter(target) == 0 {
			args[i] = target
		}
	}
	result := tr.instantiateSignatureWithTypeArgs(s, args)
	if ec.canonicalSigs == nil {
		ec.canonicalSigs = map[SigIndex]SigIndex{}
	}
	ec.canonicalSigs[s] = result
	return result
}

// instantiateSignatureInContextOf mirrors the checker for the relation path
// (inferenceContext == nil): infer the signature's type parameters from the
// contextual signature's parameters (covariantly, priority None) and return
// types (ReturnType priority), then instantiate.
func (ec *ExprChecker) instantiateSignatureInContextOf(s, contextual SigIndex) (SigIndex, bool) {
	ta := ec.arena()
	tr := ec.tr
	tps := tr.signatureTypeParams(s)
	st := &inferState{ec: ec, inferencePriority: inferPriorityMaxValue}
	st.infos = make([]*inferInfo, len(tps))
	for i, tp := range tps {
		st.infos[i] = &inferInfo{tp: tp, priority: inferPriorityMaxValue, topLevel: true}
	}
	// applyToParameterTypes; rest parameters on either side are unported in
	// this arm (getRestTypeAtPosition builds tuples).
	if ec.hasRest(s) || ec.hasRest(contextual) {
		return 0, false
	}
	srcThis := ta.Sigs[contextual].ThisParam
	tgtThis := ta.Sigs[s].ThisParam
	if srcThis.Sym != 0 && tgtThis.Sym != 0 {
		st.originalTarget = tr.TypeOfParameter(tgtThis)
		st.inferFromTypes(tr.TypeOfParameter(srcThis), st.originalTarget)
	}
	paramCount := min(int(ta.Sigs[contextual].ParamCount), int(ta.Sigs[s].ParamCount))
	for i := range paramCount {
		src, oks := ec.typeAtPosition(contextual, i, false)
		tgt, okt := ec.typeAtPosition(s, i, false)
		if !oks || !okt || src == 0 || tgt == 0 {
			return 0, false
		}
		st.originalTarget = tgt
		st.inferFromTypes(src, tgt)
	}
	// applyToReturnTypes at ReturnType priority (type predicates surface as
	// Unsupported return types and bail below).
	srcReturn := tr.ReturnTypeOfSignature(contextual)
	tgtReturn := tr.ReturnTypeOfSignature(s)
	ta = ec.arena()
	if _, bad := ta.IsUnsupported(srcReturn); bad {
		return 0, false
	}
	if _, bad := ta.IsUnsupported(tgtReturn); bad {
		return 0, false
	}
	st.originalTarget = tgtReturn
	savePriority := st.priority
	st.priority |= inferPriorityReturnType
	st.inferFromTypes(srcReturn, tgtReturn)
	st.priority = savePriority
	if st.bailReason != "" {
		return 0, false
	}
	inferred := make([]TypeIndex, len(tps))
	for i := range st.infos {
		t, ok := st.getInferredType(s, i)
		if !ok {
			return 0, false
		}
		inferred[i] = t
	}
	return tr.instantiateSignatureWithTypeArgs(s, inferred), true
}

// ── getVariances (checker.getVariances, marker types) ───────────────────────

func (ec *ExprChecker) ensureMarkerTypes() {
	if ec.markerSuper != 0 {
		return
	}
	ta := ec.arena()
	ec.markerSuper = ta.NewTypeParameter(SymbolRef{})
	ec.markerSub = ta.NewTypeParameter(SymbolRef{})
	ec.markerOther = ta.NewTypeParameter(SymbolRef{})
	sup := ta.TypeParam(ec.markerSuper)
	sup.ConstraintResolved = true
	sub := ta.TypeParam(ec.markerSub)
	sub.Constraint = ec.markerSuper
	sub.ConstraintResolved = true
	other := ta.TypeParam(ec.markerOther)
	other.ConstraintResolved = true
}

// variancesOf mirrors checker.getVariances: arrays are covariant, other
// generic targets are measured with marker-type instantiations related
// through the ported relation. Unmeasurable shapes bail the inference.
func (st *inferState) variancesOf(target TypeIndex) []checker.VarianceFlags {
	ec := st.ec
	ta := ec.arena()
	if target == ec.globalArrayTarget(false) || target == ec.globalArrayTarget(true) {
		return []checker.VarianceFlags{checker.VarianceFlagsCovariant}
	}
	if cached, ok := ec.varianceCache[target]; ok {
		if cached == nil {
			// In-progress recursion: mirror the checker's empty result.
			return nil
		}
		return cached
	}
	if !ta.IsObject(target) || ta.Object(target).AllTPCount == 0 {
		return nil
	}
	if ec.varianceCache == nil {
		ec.varianceCache = map[TypeIndex][]checker.VarianceFlags{}
	}
	ec.varianceCache[target] = nil
	ec.ensureMarkerTypes()
	tps := ta.listSpan(ta.Object(target).AllTPStart, ta.Object(target).AllTPCount-1)
	variances := make([]checker.VarianceFlags, len(tps))
	for i := range tps {
		withSuper := st.markerReference(target, tps, i, ec.markerSuper)
		withSub := st.markerReference(target, tps, i, ec.markerSub)
		subToSuper, ok1 := ec.IsTypeRelatedTo(withSub, withSuper, RelationAssignable)
		superToSub, ok2 := ec.IsTypeRelatedTo(withSuper, withSub, RelationAssignable)
		if !ok1 || !ok2 {
			st.bail("infer:variance")
			delete(ec.varianceCache, target)
			return nil
		}
		var variance checker.VarianceFlags
		if subToSuper {
			variance |= checker.VarianceFlagsCovariant
		}
		if superToSub {
			variance |= checker.VarianceFlagsContravariant
		}
		if variance == checker.VarianceFlagsBivariant {
			withOther := st.markerReference(target, tps, i, ec.markerOther)
			otherToSuper, ok3 := ec.IsTypeRelatedTo(withOther, withSuper, RelationAssignable)
			if !ok3 {
				st.bail("infer:variance")
				delete(ec.varianceCache, target)
				return nil
			}
			if otherToSuper {
				variance = checker.VarianceFlagsIndependent
			}
		}
		variances[i] = variance
	}
	ec.varianceCache[target] = variances
	return variances
}

func (st *inferState) markerReference(target TypeIndex, tps []TypeIndex, i int, marker TypeIndex) TypeIndex {
	args := slices.Clone(tps)
	args[i] = marker
	return st.ec.tr.CreateTypeReference(target, args, checker.ObjectFlagsNone)
}
