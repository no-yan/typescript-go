package astsoa

// Call and new expressions (non-generic overload resolution): ports of
// checkCallExpression, resolveCallExpression/resolveNewExpression,
// reorderCandidates, chooseOverload, hasCorrectArity, and
// isSignatureApplicable. Generic candidates (type parameters needing
// inference), explicit type arguments, spread arguments, and call chains are
// declared out of scope and resolve to Unsupported markers.

import (
	"github.com/microsoft/typescript-go/internal/ast"
	"github.com/microsoft/typescript-go/internal/checker"
)

// checkCallExpression mirrors checker.checkCallExpression for call and new
// expressions.
func (ec *ExprChecker) checkCallExpression(nr NodeRef) TypeIndex {
	ta := ec.arena()
	sig, ok := ec.resolvedSignature(nr)
	if !ok {
		return sig.unsupportedType(ta)
	}
	if sig.sig == anySigMarker {
		// resolveUntypedCall: any callee, any result.
		return ta.AnyType
	}
	a := ec.tr.fileArena(nr.Arena)
	if a.Kind(nr.Node) == ast.KindNewExpression {
		// A resolved call signature on a new expression yields any; the
		// ported scope resolves construct signatures only, whose
		// declarations are construct-like by construction.
		d := ta.Sigs[sig.sig].Decl
		if d.Node != 0 {
			switch ec.tr.fileArena(d.Arena).Kind(d.Node) {
			case ast.KindConstructSignature, ast.KindConstructorType, ast.KindConstructor:
			default:
				return ta.AnyType
			}
		}
	}
	returnType := ec.tr.ReturnTypeOfSignature(sig.sig)
	if _, bad := ta.IsUnsupported(returnType); bad {
		return returnType
	}
	if ta.Flags(returnType)&checker.TypeFlagsESSymbolLike != 0 {
		// isSymbolOrSymbolForCall's fresh unique symbol treatment.
		return ta.Unsupported("call:symbol-ctor")
	}
	return returnType
}

// callResolution carries either a resolved signature or an unsupported tag.
type callResolution struct {
	sig    SigIndex
	reason string
}

func (cr callResolution) unsupportedType(ta *TypeArena) TypeIndex {
	if cr.reason == "" {
		return ta.Unsupported("expr:call")
	}
	return ta.Unsupported(cr.reason)
}

func unsupportedCall(reason string) (callResolution, bool) {
	return callResolution{reason: reason}, false
}

// resolvedSignature mirrors getResolvedSignature (per-node cache) for call
// and new expressions.
func (ec *ExprChecker) resolvedSignature(nr NodeRef) (callResolution, bool) {
	if cached, okc := ec.resolvedSigs[nr]; okc {
		return cached, cached.reason == ""
	}
	res, ok := ec.resolveSignatureWorker(nr)
	if len(ec.flowLoopStack) == 0 {
		ec.resolvedSigs[nr] = res
	}
	return res, ok
}

func (ec *ExprChecker) resolveSignatureWorker(nr NodeRef) (callResolution, bool) {
	a := ec.tr.fileArena(nr.Arena)
	ta := ec.arena()
	isNew := a.Kind(nr.Node) == ast.KindNewExpression

	var calleeNode NodeIndex
	var argList, typeArgs ListIndex
	if isNew {
		e := a.AsNewExpression(nr.Node)
		calleeNode, argList, typeArgs = e.Expression, e.Arguments, e.TypeArguments
	} else {
		e := a.AsCallExpression(nr.Node)
		calleeNode, argList, typeArgs = e.Expression, e.Arguments, e.TypeArguments
		if e.QuestionDotToken != 0 {
			return unsupportedCall("call:chain")
		}
	}
	var typeArgNodes []NodeIndex
	if typeArgs != 0 {
		typeArgNodes = a.ListNodes(typeArgs)
	}
	switch a.Kind(calleeNode) {
	case ast.KindSuperKeyword:
		return unsupportedCall("call:super")
	case ast.KindImportKeyword:
		return unsupportedCall("call:import")
	}
	// Optional chains anywhere in the callee bring optional call signatures.
	if isOptionalChainArena(a, calleeNode) {
		return unsupportedCall("call:chain")
	}

	funcType := ec.CheckExpression(NodeRef{Arena: nr.Arena, Node: calleeNode})
	if _, bad := ta.IsUnsupported(funcType); bad {
		return unsupportedCall("")
	}
	funcType = ec.checkNonNullType(funcType)
	if funcType == ec.silentNeverType {
		return unsupportedCall("call:silent-never")
	}
	apparent := ec.apparentTypeOf(funcType)
	if _, bad := ta.IsUnsupported(apparent); bad {
		return unsupportedCall("")
	}
	kind := checker.SignatureKindCall
	if isNew {
		kind = checker.SignatureKindConstruct
	}
	if ta.IsObject(apparent) {
		ec.tr.ResolveMembers(apparent)
		if ta.HasUnresolvedBase(apparent) {
			return unsupportedCall("")
		}
	}
	signatures := ec.signaturesOfTypeKind(apparent, kind)
	numCall := len(ec.signaturesOfTypeKind(apparent, checker.SignatureKindCall))
	numCtor := len(ec.signaturesOfTypeKind(apparent, checker.SignatureKindConstruct))

	// isUntypedFunctionCall: any callee (or any apparent type of a type
	// parameter) makes the call untyped with an any result.
	if ta.Flags(funcType)&checker.TypeFlagsAny != 0 ||
		ta.Flags(apparent)&checker.TypeFlagsAny != 0 && ta.Flags(funcType)&checker.TypeFlagsTypeParameter != 0 {
		return callResolution{sig: anySigMarker}, true
	}
	if numCall == 0 && numCtor == 0 && ta.Flags(funcType)&checker.TypeFlagsUnion == 0 {
		// The remaining untyped-call arm tests assignability to the global
		// Function type; a valid corpus only reaches it for error calls.
		return unsupportedCall("call:untyped")
	}
	if len(signatures) == 0 {
		return unsupportedCall("call:no-signatures")
	}
	if isNew {
		for _, s := range signatures {
			if ta.Sigs[s].Flags&checker.SignatureFlagsAbstract != 0 {
				return unsupportedCall("call:abstract")
			}
		}
	}
	candidates := ec.reorderCandidates(signatures)
	args := a.ListNodes(argList)
	for _, arg := range args {
		if a.Kind(arg) == ast.KindSpreadElement {
			return unsupportedCall("call:spread-arg")
		}
	}

	// chooseOverload: subtype pass first when multiple candidates, then the
	// assignable pass (checker.resolveCall).
	ec.lastInferBail = ""
	if len(candidates) > 1 {
		if sig, okc, sup := ec.chooseOverload(nr, candidates, args, typeArgNodes, RelationSubtype); sup {
			return unsupportedCall(ec.lastInferBail)
		} else if okc {
			return callResolution{sig: sig}, true
		}
	}
	if sig, okc, sup := ec.chooseOverload(nr, candidates, args, typeArgNodes, RelationAssignable); sup {
		return unsupportedCall(ec.lastInferBail)
	} else if okc {
		return callResolution{sig: sig}, true
	}
	// No applicable candidate on valid corpus input means the port lost
	// information (getCandidateForOverloadFailure is diagnostics-oriented).
	return unsupportedCall("call:no-applicable")
}

// anySigMarker distinguishes untyped calls (anySignature: return any).
const anySigMarker = SigIndex(^uint32(0))

func (ec *ExprChecker) signaturesOfTypeKind(t TypeIndex, kind checker.SignatureKind) []SigIndex {
	ta := ec.arena()
	if !ta.IsObject(t) {
		return nil
	}
	ec.tr.ResolveMembers(t)
	if kind == checker.SignatureKindConstruct {
		return ta.ConstructSignatures(t)
	}
	return ta.CallSignatures(t)
}

// reorderCandidates mirrors checker.reorderCandidates (call-chain cloning
// elided: chains are out of scope).
func (ec *ExprChecker) reorderCandidates(signatures []SigIndex) []SigIndex {
	ta := ec.arena()
	var lastParent NodeRef
	var lastSymbol SymbolRef
	var index, cutoffIndex, spliceIndex int
	specializedIndex := -1
	result := make([]SigIndex, 0, len(signatures))
	for _, s := range signatures {
		var symbol SymbolRef
		var parent NodeRef
		if d := ta.Sigs[s].Decl; d.Node != 0 {
			symbol = ec.tr.nodeSymbol(d)
			parent = NodeRef{Arena: d.Arena, Node: ec.tr.fileArena(d.Arena).Parent(d.Node)}
		}
		if lastSymbol.Sym == 0 || symbol == lastSymbol {
			if lastParent.Node != 0 && parent == lastParent {
				index++
			} else {
				lastParent = parent
				index = cutoffIndex
			}
		} else {
			index = len(result)
			cutoffIndex = len(result)
			lastParent = parent
		}
		lastSymbol = symbol
		if ta.Sigs[s].Flags&checker.SignatureFlagsHasLiteralTypes != 0 {
			specializedIndex++
			spliceIndex = specializedIndex
			cutoffIndex++
		} else {
			spliceIndex = index
		}
		result = append(result, 0)
		copy(result[spliceIndex+1:], result[spliceIndex:])
		result[spliceIndex] = s
	}
	return result
}

// chooseOverload mirrors checker.chooseOverload. Generic candidates resolve
// through explicit type arguments (checkTypeArguments) when present; type
// argument inference is out of scope. Returns (sig, matched, unsupported).
func (ec *ExprChecker) chooseOverload(nr NodeRef, candidates []SigIndex, args []NodeIndex, typeArgNodes []NodeIndex, kind RelationKind) (SigIndex, bool, bool) {
	for _, candidate := range candidates {
		if !ec.hasCorrectTypeArgumentArity(candidate, typeArgNodes) || !ec.hasCorrectArity(nr, args, candidate) {
			continue
		}
		checkCandidate := candidate
		if len(ec.tr.signatureTypeParams(candidate)) != 0 {
			var typeArgTypes []TypeIndex
			if len(typeArgNodes) != 0 {
				var okArgs, sup bool
				typeArgTypes, okArgs, sup = ec.checkTypeArguments(candidate, nr.Arena, typeArgNodes)
				if sup {
					return 0, false, true
				}
				if !okArgs {
					// candidateForTypeArgumentError: constraint violation.
					continue
				}
			} else {
				var reason string
				typeArgTypes, reason = ec.inferTypeArgumentsForCall(nr, candidate, args)
				if reason != "" {
					// An unported inference arm was reached.
					ec.lastInferBail = reason
					return 0, false, true
				}
			}
			checkCandidate = ec.tr.instantiateSignatureWithTypeArgs(candidate, typeArgTypes)
			// A generic non-array rest type may change arity under
			// instantiation; such rest types are unported shapes.
			if sup := ec.hasNonArrayRestType(candidate); sup {
				println("DBG sup from nonArrayRest") // DBG
				return 0, false, true
			}
		}
		applicable, sup := ec.isSignatureApplicable(nr, args, checkCandidate, kind)
		if sup {
			println("DBG sup from isSignatureApplicable") // DBG
			return 0, false, true
		}
		if applicable {
			return checkCandidate, true, false
		}
	}
	return 0, false, false
}

// hasCorrectTypeArgumentArity mirrors checker.hasCorrectTypeArgumentArity.
func (ec *ExprChecker) hasCorrectTypeArgumentArity(s SigIndex, typeArgNodes []NodeIndex) bool {
	if len(typeArgNodes) == 0 {
		return true
	}
	tps := ec.tr.signatureTypeParams(s)
	return len(typeArgNodes) >= ec.tr.minTypeArgumentCount(tps) && len(typeArgNodes) <= len(tps)
}

// checkTypeArguments mirrors checker.checkTypeArguments: resolve the type
// argument nodes, fill defaults, and check each explicit argument against
// its instantiated constraint. Returns (types, ok, unsupported); ok=false
// means a constraint violation (candidateForTypeArgumentError).
func (ec *ExprChecker) checkTypeArguments(s SigIndex, aid ArenaId, typeArgNodes []NodeIndex) ([]TypeIndex, bool, bool) {
	tr := ec.tr
	ta := ec.arena()
	tps := tr.signatureTypeParams(s)
	argTypes := make([]TypeIndex, len(typeArgNodes))
	for i, n := range typeArgNodes {
		t := tr.TypeFromTypeNode(NodeRef{Arena: aid, Node: n})
		if _, bad := ta.IsUnsupported(t); bad {
			return nil, false, true
		}
		argTypes[i] = t
	}
	filled := tr.fillMissingTypeArguments(argTypes, tps)
	for _, t := range filled {
		if _, bad := ta.IsUnsupported(t); bad {
			return nil, false, true
		}
	}
	var mapper MapperIndex
	for i := range typeArgNodes {
		constraint := tr.ConstraintOfTypeParameter(tps[i])
		if constraint == 0 {
			continue
		}
		if _, bad := ta.IsUnsupported(constraint); bad {
			return nil, false, true
		}
		if mapper == 0 {
			mapper = ta.NewArrayMapper(tps, filled)
		}
		target := tr.getTypeWithThisArgument(tr.InstantiateType(constraint, mapper), filled[i])
		verdict, ok := ec.IsTypeRelatedTo(filled[i], target, RelationAssignable)
		if !ok {
			return nil, false, true
		}
		if !verdict {
			return nil, false, false
		}
	}
	return filled, true, false
}

// hasNonArrayRestType mirrors checker.getNonArrayRestType != nil as an
// unsupported marker: tuple- or type-parameter-typed rest parameters change
// arity under instantiation and are unported shapes.
func (ec *ExprChecker) hasNonArrayRestType(s SigIndex) bool {
	if !ec.hasRest(s) {
		return false
	}
	ta := ec.arena()
	sig := ta.Sigs[s]
	restParam := ta.ParamLists[sig.ParamStart+sig.ParamCount-1]
	t := ec.tr.TypeOfParameter(restParam)
	if _, bad := ta.IsUnsupported(t); bad {
		return true
	}
	return !ec.isArrayType(t) && ta.Flags(t)&checker.TypeFlagsAny == 0
}

// hasCorrectArity mirrors checker.hasCorrectArity's default arm (calls and
// complete argument lists; spreads are filtered by the caller).
func (ec *ExprChecker) hasCorrectArity(nr NodeRef, args []NodeIndex, s SigIndex) bool {
	ta := ec.arena()
	a := ec.tr.fileArena(nr.Arena)
	if a.Kind(nr.Node) == ast.KindNewExpression && a.AsNewExpression(nr.Node).Arguments == 0 {
		// `new C` without an argument list.
		return ta.Sigs[s].MinArgs == 0
	}
	argCount := len(args)
	paramCount := int(ta.Sigs[s].ParamCount)
	if !ec.hasRest(s) && argCount > paramCount {
		return false
	}
	if argCount >= int(ta.Sigs[s].MinArgs) {
		return true
	}
	for i := argCount; i < int(ta.Sigs[s].MinArgs); i++ {
		t, ok := ec.typeAtPosition(s, i, false)
		if !ok || t == 0 {
			return false
		}
		if _, bad := ta.IsUnsupported(t); bad {
			return false
		}
		// filterType(t, acceptsVoid).flags&Never != 0 → arity error.
		hasVoid := false
		ec.tr.forEachType(t, func(m TypeIndex) {
			if ta.Flags(m)&checker.TypeFlagsVoid != 0 {
				hasVoid = true
			}
		})
		if !hasVoid {
			return false
		}
	}
	return true
}

// isSignatureApplicable mirrors checker.isSignatureApplicable. Returns
// (applicable, unsupported).
func (ec *ExprChecker) isSignatureApplicable(nr NodeRef, args []NodeIndex, s SigIndex, kind RelationKind) (bool, bool) {
	ta := ec.arena()
	a := ec.tr.fileArena(nr.Arena)
	isNew := a.Kind(nr.Node) == ast.KindNewExpression

	if thisParam := ta.Sigs[s].ThisParam; thisParam.Sym != 0 && !isNew {
		thisType := ec.tr.TypeOfParameter(thisParam)
		if _, bad := ta.IsUnsupported(thisType); bad {
			return false, true
		}
		if thisType != ta.VoidType {
			thisArgType := ta.VoidType
			if thisArg := ec.thisArgumentOfCall(nr); thisArg != 0 {
				thisArgType = ec.CheckExpression(NodeRef{Arena: nr.Arena, Node: thisArg})
				if _, bad := ta.IsUnsupported(thisArgType); bad {
					return false, true
				}
			}
			verdict, ok := ec.IsTypeRelatedTo(thisArgType, thisType, kind)
			if !ok {
				return false, true
			}
			if !verdict {
				return false, false
			}
		}
	}
	for i, arg := range args {
		paramType, okp := ec.typeAtPosition(s, i, false)
		if !okp || paramType == 0 {
			return false, true
		}
		if _, bad := ta.IsUnsupported(paramType); bad {
			return false, true
		}
		// checkExpressionWithContextualType: context only affects constructs
		// (object/array literals, functions) that are unported and would
		// surface as Unsupported below anyway.
		argType := ec.CheckExpression(NodeRef{Arena: nr.Arena, Node: arg})
		if _, bad := ta.IsUnsupported(argType); bad {
			return false, true
		}
		verdict, ok := ec.IsTypeRelatedTo(argType, paramType, kind)
		if !ok {
			return false, true
		}
		if !verdict {
			return false, false
		}
	}
	return true, false
}

// thisArgumentOfCall mirrors checker.getThisArgumentOfCall for plain calls.
func (ec *ExprChecker) thisArgumentOfCall(nr NodeRef) NodeIndex {
	a := ec.tr.fileArena(nr.Arena)
	if a.Kind(nr.Node) != ast.KindCallExpression {
		return 0
	}
	callee := a.AsCallExpression(nr.Node).Expression
	for a.Kind(callee) == ast.KindParenthesizedExpression {
		callee = a.AsParenthesizedExpression(callee).Expression
	}
	switch a.Kind(callee) {
	case ast.KindPropertyAccessExpression:
		return a.AsPropertyAccessExpression(callee).Expression
	case ast.KindElementAccessExpression:
		return a.AsElementAccessExpression(callee).Expression
	}
	return 0
}

// isOptionalChainArena reports whether the callee is part of an optional
// chain (NodeFlagsOptionalChain).
func isOptionalChainArena(a *Arena, node NodeIndex) bool {
	switch a.Kind(node) {
	case ast.KindPropertyAccessExpression, ast.KindElementAccessExpression, ast.KindCallExpression, ast.KindNonNullExpression:
		return a.Flags(node)&ast.NodeFlagsOptionalChain != 0
	}
	return false
}
