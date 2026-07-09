package astsoa

import (
	"github.com/microsoft/typescript-go/internal/ast"
	"github.com/microsoft/typescript-go/internal/checker"
	"github.com/microsoft/typescript-go/internal/jsnum"
)

// ExprChecker ports checkExpression (checker.checkExpressionWorker) over the
// arena — the expression-typing slice. Out-of-scope expression kinds resolve
// to interned Unsupported markers, which the lockstep tests count as skips.
//
// CheckMode subtleties are out of this slice's scope: there are no inference
// contexts, so checkExpressionEx's single-generic-call-signature
// instantiation is a no-op and CheckModeNormal is the only mode.
type ExprChecker struct {
	tr *TypeResolver
	ps *ProgramSymbols

	exprTypes map[NodeRef]TypeIndex

	typeofType     TypeIndex
	numberOrBigInt TypeIndex
	zeroType       TypeIndex
	zeroBigInt     TypeIndex
	emptyString    TypeIndex

	// Flow narrowing state (ports of the checker fields of the same names).
	sharedFlows       []sharedFlowEntry
	flowLoopCache     map[flowLoopKey]TypeIndex
	flowLoopStack     []flowLoopInfo
	flowReachable     map[flowRef]bool
	lastFlowNode      flowRef
	lastFlowNodeOK    bool
	lastFlowReachable bool
	inlineLevel       int
	freeFlowStates    []*flowState

	// getResolvedSymbol memo: reference identity for isMatchingReference.
	resolvedRefs map[NodeRef]SymbolRef

	// markedAssignmentSymbolLinks / NodeCheckFlagsAssignmentsMarked.
	lastAssignmentPos  map[SymbolRef]int32
	definiteAssignment map[SymbolRef]bool
	assignmentsMarked  map[NodeRef]struct{}

	// Switch narrowing caches (switchStatementLinks).
	switchTypes      map[NodeRef][]TypeIndex
	switchWitnesses  map[NodeRef][]string
	exhaustiveStates map[NodeRef]exhaustiveState

	// Distinct never twins (identity matters to the flow algorithm).
	silentNeverType      TypeIndex
	unreachableNeverType TypeIndex

	// Relation state (relation.go): per-kind result caches, the enum
	// compatibility cache, and erased-signature memo.
	relCaches    [relationKindCount]map[relKey]uint8
	enumRelCache map[[2]SymbolRef]bool
	erasedSigs   map[SigIndex]SigIndex

	// Call resolution cache (signatureLinks.resolvedSignature).
	resolvedSigs map[NodeRef]callResolution

	// Variance measurement state (getVariances marker types).
	markerSuper, markerSub, markerOther TypeIndex
	varianceCache                       map[TypeIndex][]checker.VarianceFlags
	lastInferBail                       string // unported-arm tag for skip reporting
	canonicalSigs                       map[SigIndex]SigIndex
}

func NewExprChecker(tr *TypeResolver) *ExprChecker {
	ta := tr.ta
	ec := &ExprChecker{
		tr: tr, ps: tr.ps, exprTypes: map[NodeRef]TypeIndex{},
		flowLoopCache:        map[flowLoopKey]TypeIndex{},
		flowReachable:        map[flowRef]bool{},
		resolvedRefs:         map[NodeRef]SymbolRef{},
		lastAssignmentPos:    map[SymbolRef]int32{},
		definiteAssignment:   map[SymbolRef]bool{},
		assignmentsMarked:    map[NodeRef]struct{}{},
		switchTypes:          map[NodeRef][]TypeIndex{},
		switchWitnesses:      map[NodeRef][]string{},
		exhaustiveStates:     map[NodeRef]exhaustiveState{},
		enumRelCache:         map[[2]SymbolRef]bool{},
		erasedSigs:           map[SigIndex]SigIndex{},
		resolvedSigs:         map[NodeRef]callResolution{},
		silentNeverType:      ta.newIntrinsic(checker.TypeFlagsNever, "never"),
		unreachableNeverType: ta.newIntrinsic(checker.TypeFlagsNever, "never"),
	}
	// Initializer types now flow through the expression checker
	// (getTypeOfExpression), including narrowing.
	tr.exprChecker = ec.CheckExpression
	return ec
}

func (ec *ExprChecker) arena() *TypeArena { return ec.tr.ta }

// CheckExpression mirrors checker.checkExpression. Results are cached per
// node (safe without narrowing: the declared-path result is deterministic).
func (ec *ExprChecker) CheckExpression(nr NodeRef) TypeIndex {
	if t, ok := ec.exprTypes[nr]; ok {
		return t
	}
	t := ec.checkExpressionWorker(nr)
	// Types computed while a flow loop is being analyzed may be based on
	// incomplete loop types; the oracle discards its flowTypeCache for the
	// duration (getTypeAtFlowLoopLabel), so they must not stick here either.
	if len(ec.flowLoopStack) == 0 {
		ec.exprTypes[nr] = t
	}
	return t
}

// checkExpressionWorker mirrors checker.checkExpressionWorker's dispatch
// order. Kinds outside the ported slices return Unsupported markers.
func (ec *ExprChecker) checkExpressionWorker(nr NodeRef) TypeIndex {
	a := ec.tr.fileArena(nr.Arena)
	ta := ec.arena()
	switch a.Kind(nr.Node) {
	case ast.KindIdentifier:
		return ec.checkIdentifier(nr)
	case ast.KindPrivateIdentifier:
		// checkPrivateIdentifierExpression (grammar + reference marking aside).
		return ta.AnyType
	case ast.KindThisKeyword:
		return ta.Unsupported("expr:this")
	case ast.KindSuperKeyword:
		return ta.Unsupported("expr:super")
	case ast.KindNullKeyword:
		// nullWideningType: identical to nullType under strictNullChecks; the
		// non-strict variant differs only in widening identity, which this
		// slice never observes (nullish initializers are out of scope).
		return ta.NullType
	case ast.KindStringLiteral:
		return ta.GetFreshTypeOfLiteralType(ta.GetStringLiteralType(a.String(a.AsStringLiteral(nr.Node).Text)))
	case ast.KindNoSubstitutionTemplateLiteral:
		return ta.GetFreshTypeOfLiteralType(ta.GetStringLiteralType(a.String(a.AsNoSubstitutionTemplateLiteral(nr.Node).Text)))
	case ast.KindNumericLiteral:
		text := a.String(a.AsNumericLiteral(nr.Node).Text)
		return ta.GetFreshTypeOfLiteralType(ta.GetNumberLiteralType(jsnum.FromString(text)))
	case ast.KindBigIntLiteral:
		text := a.String(a.AsBigIntLiteral(nr.Node).Text)
		v := jsnum.NewPseudoBigInt(jsnum.ParsePseudoBigInt(text), false /*negative*/)
		return ta.GetFreshTypeOfLiteralType(ta.GetBigIntLiteralType(v))
	case ast.KindTrueKeyword:
		return ta.TrueType
	case ast.KindFalseKeyword:
		return ta.FalseType
	case ast.KindTemplateExpression:
		return ta.Unsupported("expr:template")
	case ast.KindRegularExpressionLiteral:
		return ta.Unsupported("expr:regexp")
	case ast.KindArrayLiteralExpression:
		return ta.Unsupported("expr:array-literal")
	case ast.KindObjectLiteralExpression:
		return ta.Unsupported("expr:object-literal")
	case ast.KindPropertyAccessExpression:
		_, t := ec.ResolvePropertyAccess(nr)
		return t
	case ast.KindQualifiedName:
		return ta.Unsupported("expr:qualified-name")
	case ast.KindElementAccessExpression:
		return ta.Unsupported("expr:element-access")
	case ast.KindCallExpression, ast.KindNewExpression:
		return ec.checkCallExpression(nr)
	case ast.KindTaggedTemplateExpression:
		return ta.Unsupported("expr:tagged-template")
	case ast.KindParenthesizedExpression:
		return ec.CheckExpression(NodeRef{Arena: nr.Arena, Node: a.AsParenthesizedExpression(nr.Node).Expression})
	case ast.KindClassExpression:
		return ta.Unsupported("expr:class")
	case ast.KindFunctionExpression, ast.KindArrowFunction:
		return ta.Unsupported("expr:function")
	case ast.KindTypeAssertionExpression, ast.KindAsExpression:
		return ec.checkAssertion(nr)
	case ast.KindTypeOfExpression:
		ec.CheckExpression(NodeRef{Arena: nr.Arena, Node: a.AsTypeOfExpression(nr.Node).Expression})
		return ec.getTypeofType()
	case ast.KindNonNullExpression:
		return ec.checkNonNullAssertion(nr)
	case ast.KindExpressionWithTypeArguments:
		return ta.Unsupported("expr:instantiation-expression")
	case ast.KindSatisfiesExpression:
		return ec.checkSatisfiesExpression(nr)
	case ast.KindMetaProperty:
		return ta.Unsupported("expr:meta-property")
	case ast.KindDeleteExpression:
		ec.CheckExpression(NodeRef{Arena: nr.Arena, Node: a.AsDeleteExpression(nr.Node).Expression})
		return ta.BooleanType
	case ast.KindVoidExpression:
		// checkVoidExpression defers the operand check; the result is always
		// undefined (the widening variant is unobservable in this slice).
		return ta.UndefinedType
	case ast.KindAwaitExpression:
		return ta.Unsupported("expr:await")
	case ast.KindPrefixUnaryExpression:
		return ec.checkPrefixUnaryExpression(nr)
	case ast.KindPostfixUnaryExpression:
		return ec.checkPostfixUnaryExpression(nr)
	case ast.KindBinaryExpression:
		return ec.checkBinaryExpression(nr)
	case ast.KindConditionalExpression:
		return ta.Unsupported("expr:conditional")
	case ast.KindSpreadElement:
		return ta.Unsupported("expr:spread")
	case ast.KindOmittedExpression:
		return ta.UndefinedType
	case ast.KindYieldExpression:
		return ta.Unsupported("expr:yield")
	case ast.KindJsxExpression, ast.KindJsxElement, ast.KindJsxSelfClosingElement,
		ast.KindJsxFragment, ast.KindJsxAttributes, ast.KindJsxOpeningElement:
		return ta.Unsupported("expr:jsx")
	}
	// checker returns errorType for unhandled kinds; keep those visible.
	return ta.Unsupported("expr:" + a.Kind(nr.Node).String())
}

// checkIdentifier ports checker.checkIdentifier: getResolvedSymbol →
// export-symbol jump → declared type → getFlowTypeOfReference (exprflow.go).
// Sites whose narrowing needs unported machinery resolve to Unsupported
// markers, which the lockstep tests count as declared skips.
func (ec *ExprChecker) checkIdentifier(nr NodeRef) TypeIndex {
	ta := ec.arena()
	sym := ec.resolvedRef(nr.Arena, nr.Node)
	if sym.Sym == 0 {
		// checker: unknownSymbol → errorType.
		return ta.Unsupported("expr:unresolved-name")
	}
	if sym == ArgumentsRef {
		return ta.Unsupported("expr:arguments")
	}
	localOrExport := ec.getExportSymbolOfValueSymbolIfExported(sym)
	if localOrExport == ec.ps.Undefined {
		// checker preassigns undefinedSymbol's type at initialization.
		return ta.UndefinedType
	}
	t := ec.tr.TypeOfSymbol(localOrExport)
	if _, bad := ta.IsUnsupported(t); bad {
		return t
	}
	return ec.narrowTypeOfIdentifier(nr, sym, ec.exportTwin(sym), t)
}

// declaredTypeOfIdentifier is checkIdentifier's pre-narrowing result; the
// symbol-level lockstep compares it against the oracle's GetTypeOfSymbol.
func (ec *ExprChecker) declaredTypeOfIdentifier(nr NodeRef) TypeIndex {
	ta := ec.arena()
	sym := ec.resolvedRef(nr.Arena, nr.Node)
	if sym.Sym == 0 {
		return ta.Unsupported("expr:unresolved-name")
	}
	if sym == ArgumentsRef {
		return ta.Unsupported("expr:arguments")
	}
	localOrExport := ec.getExportSymbolOfValueSymbolIfExported(sym)
	if localOrExport == ec.ps.Undefined {
		return ta.UndefinedType
	}
	return ec.tr.TypeOfSymbol(localOrExport)
}

// ResolvePropertyAccess ports checkPropertyAccessExpressionOrQualifiedName's
// declared read path: non-null left type, apparent type, member lookup,
// member type (getFlowTypeOfAccessExpression narrowing is the next slice).
// The resolved property is returned for the symbol-level lockstep; it is
// zero when the access resolves through an index signature or any.
func (ec *ExprChecker) ResolvePropertyAccess(nr NodeRef) (SymbolRef, TypeIndex) {
	a := ec.tr.fileArena(nr.Arena)
	ta := ec.arena()
	if a.Flags(nr.Node)&ast.NodeFlagsOptionalChain != 0 {
		return SymbolRef{}, ta.Unsupported("expr:optional-chain")
	}
	pa := a.AsPropertyAccessExpression(nr.Node)
	if a.Kind(pa.Name) == ast.KindPrivateIdentifier {
		return SymbolRef{}, ta.Unsupported("expr:private-prop")
	}
	left := ec.CheckExpression(NodeRef{Arena: nr.Arena, Node: pa.Expression})
	if _, bad := ta.IsUnsupported(left); bad {
		return SymbolRef{}, left
	}
	leftType := ec.checkNonNullType(left)
	if _, bad := ta.IsUnsupported(leftType); bad {
		return SymbolRef{}, leftType
	}
	// getWidenedType only fires for assignment targets and method-call
	// receivers of fresh literal types; the read path uses leftType as-is.
	apparent := leftType
	flags := ta.Flags(apparent)
	switch {
	case flags&checker.TypeFlagsAny != 0:
		// isAnyLike: property access on any is any (error type aside).
		return SymbolRef{}, ta.AnyType
	case ta.IsTypeParameter(apparent):
		return SymbolRef{}, ta.Unsupported("prop:on-type-parameter")
	case flags&checker.TypeFlagsUnion != 0:
		return SymbolRef{}, ta.Unsupported("prop:on-union")
	case !ta.IsObject(apparent):
		// getApparentType: primitives resolve members through their global
		// wrapper interfaces (String/Number/Boolean/BigInt/Symbol/Object).
		apparent = ec.apparentTypeOf(apparent)
		if _, bad := ta.IsUnsupported(apparent); bad {
			return SymbolRef{}, apparent
		}
		if !ta.IsObject(apparent) {
			return SymbolRef{}, ta.Unsupported("prop:on-nonobject")
		}
	}
	ec.tr.ResolveMembers(apparent)
	name := ec.ps.GStr(nr.Arena, a.AsIdentifier(pa.Name).Text)
	for _, p := range ta.Props(apparent) {
		if ec.ps.nameOf(p) == name {
			return p, ec.tr.TypeOfSymbol(p)
		}
	}
	// getApplicableIndexInfoForName: a string index applies to any name, a
	// number index only to numeric names.
	nameText := ec.ps.GString(name)
	numeric := isNumericLiteralName(nameText)
	var stringIndex TypeIndex
	for _, info := range ta.IndexInfos(apparent) {
		if numeric && info.Key == ta.NumberType {
			return SymbolRef{}, info.Value
		}
		if info.Key == ta.StringType && stringIndex == 0 {
			stringIndex = info.Value
		}
	}
	if stringIndex != 0 {
		return SymbolRef{}, stringIndex
	}
	// checker: reportNonexistentProperty → errorType.
	return SymbolRef{}, ta.Unsupported("prop:missing")
}

// isNumericLiteralName mirrors the checker: the name round-trips through
// number formatting.
func isNumericLiteralName(name string) bool {
	return jsnum.FromString(name).String() == name
}

// checkNonNullType mirrors checker.checkNonNullType's result (its error
// reporting aside): strict mode strips undefined/null, erroring (here:
// Unsupported) when nothing remains or the operand is unknown.
func (ec *ExprChecker) checkNonNullType(t TypeIndex) TypeIndex {
	ta := ec.arena()
	if ec.tr.strictNullChecks && ta.Flags(t)&checker.TypeFlagsUnknown != 0 {
		return ta.Unsupported("expr:unknown-access")
	}
	facts, ok := ec.typeFacts(t, checker.TypeFactsIsUndefinedOrNull)
	if !ok {
		return ta.Unsupported("facts:filter")
	}
	if facts != 0 {
		nonNullable := ec.getNonNullableType(t)
		if _, bad := ta.IsUnsupported(nonNullable); bad {
			return nonNullable
		}
		if ta.Flags(nonNullable)&(checker.TypeFlagsNullable|checker.TypeFlagsNever) != 0 {
			return ta.Unsupported("expr:nullish-access")
		}
		return nonNullable
	}
	return t
}

// exportTwin is the unmerged half of getExportSymbolOfValueSymbolIfExported:
// the export-side twin of an exported value symbol. Flow analysis compares
// these local identities (the oracle compares unmerged symbol pointers).
func (ec *ExprChecker) exportTwin(sym SymbolRef) SymbolRef {
	if sym.Arena != 0 && sym != ArgumentsRef && ec.ps.FlagsOf(sym)&ast.SymbolFlagsExportValue != 0 {
		if es := ec.ps.Files[sym.Arena].Syms.Symbols[sym.Sym].ExportSymbol; es != 0 {
			sym = SymbolRef{Arena: sym.Arena, Sym: es}
		}
	}
	return sym
}

// getExportSymbolOfValueSymbolIfExported mirrors the checker: jump to the
// export-side twin of an exported value symbol, then merge.
func (ec *ExprChecker) getExportSymbolOfValueSymbolIfExported(sym SymbolRef) SymbolRef {
	return ec.ps.getMerged(ec.exportTwin(sym))
}

// checkPrefixUnaryExpression mirrors the literal-folding prefix of
// checker.checkPrefixUnaryExpression; the operator arms that need operand
// type facts arrive with the binary slice.
func (ec *ExprChecker) checkPrefixUnaryExpression(nr NodeRef) TypeIndex {
	a := ec.tr.fileArena(nr.Arena)
	ta := ec.arena()
	p := a.AsPrefixUnaryExpression(nr.Node)
	operandType := ec.CheckExpression(NodeRef{Arena: nr.Arena, Node: p.Operand})
	switch a.Kind(p.Operand) {
	case ast.KindNumericLiteral:
		text := a.String(a.AsNumericLiteral(p.Operand).Text)
		switch p.Operator {
		case ast.KindMinusToken:
			return ta.GetFreshTypeOfLiteralType(ta.GetNumberLiteralType(-jsnum.FromString(text)))
		case ast.KindPlusToken:
			return ta.GetFreshTypeOfLiteralType(ta.GetNumberLiteralType(jsnum.FromString(text)))
		}
	case ast.KindBigIntLiteral:
		if p.Operator == ast.KindMinusToken {
			text := a.String(a.AsBigIntLiteral(p.Operand).Text)
			v := jsnum.NewPseudoBigInt(jsnum.ParsePseudoBigInt(text), true /*negative*/)
			return ta.GetFreshTypeOfLiteralType(ta.GetBigIntLiteralType(v))
		}
	}
	if _, bad := ta.IsUnsupported(operandType); bad {
		return operandType
	}
	switch p.Operator {
	case ast.KindPlusToken, ast.KindMinusToken, ast.KindTildeToken:
		// checkNonNullType and the symbol-operand errors are diagnostics.
		if p.Operator == ast.KindPlusToken {
			return ta.NumberType
		}
		return ec.getUnaryResultType(operandType)
	case ast.KindExclamationToken:
		facts, ok := ec.typeFacts(operandType, checker.TypeFactsTruthy|checker.TypeFactsFalsy)
		if !ok {
			return ta.Unsupported("facts:filter")
		}
		switch facts {
		case checker.TypeFactsTruthy:
			return ta.FalseType
		case checker.TypeFactsFalsy:
			return ta.TrueType
		}
		return ta.BooleanType
	case ast.KindPlusPlusToken, ast.KindMinusMinusToken:
		return ec.getUnaryResultType(operandType)
	}
	return ta.Unsupported("expr:prefix-" + p.Operator.String())
}

func (ec *ExprChecker) checkPostfixUnaryExpression(nr NodeRef) TypeIndex {
	a := ec.tr.fileArena(nr.Arena)
	operandType := ec.CheckExpression(NodeRef{Arena: nr.Arena, Node: a.AsPostfixUnaryExpression(nr.Node).Operand})
	if _, bad := ec.arena().IsUnsupported(operandType); bad {
		return operandType
	}
	return ec.getUnaryResultType(operandType)
}

// getUnaryResultType mirrors the checker: bigint-like operands stay bigint
// (or number|bigint when the operand may also be number/any).
func (ec *ExprChecker) getUnaryResultType(operandType TypeIndex) TypeIndex {
	ta := ec.arena()
	if ec.maybeTypeOfKind(operandType, checker.TypeFlagsBigIntLike) {
		if ta.Flags(operandType)&checker.TypeFlagsAnyOrUnknown != 0 ||
			ec.maybeTypeOfKind(operandType, checker.TypeFlagsNumberLike) {
			return ec.getNumberOrBigIntType()
		}
		return ta.BigintType
	}
	return ta.NumberType
}

// maybeTypeOfKind mirrors the checker: the flags match directly or on some
// union member.
func (ec *ExprChecker) maybeTypeOfKind(t TypeIndex, kind checker.TypeFlags) bool {
	ta := ec.arena()
	if ta.Flags(t)&kind != 0 {
		return true
	}
	if ta.Flags(t)&checker.TypeFlagsUnionOrIntersection != 0 && ta.Types[t].Kind == typeKindUnion {
		for _, m := range ta.UnionMembers(t) {
			if ec.maybeTypeOfKind(m, kind) {
				return true
			}
		}
	}
	return false
}

func (ec *ExprChecker) getNumberOrBigIntType() TypeIndex {
	if ec.numberOrBigInt == 0 {
		ta := ec.arena()
		ec.numberOrBigInt = ta.GetUnionType([]TypeIndex{ta.NumberType, ta.BigintType})
	}
	return ec.numberOrBigInt
}

// checkAssertion mirrors checker.checkAssertion: a const assertion returns
// the regular type of the expression; otherwise the result is the asserted
// type node's type (the comparability check is a deferred diagnostic with no
// effect on the result type).
func (ec *ExprChecker) checkAssertion(nr NodeRef) TypeIndex {
	a := ec.tr.fileArena(nr.Arena)
	ta := ec.arena()
	var exprNode, typeNode NodeIndex
	if a.Kind(nr.Node) == ast.KindTypeAssertionExpression {
		t := a.AsTypeAssertion(nr.Node)
		exprNode, typeNode = t.Expression, t.Type
	} else {
		t := a.AsAsExpression(nr.Node)
		exprNode, typeNode = t.Expression, t.Type
	}
	exprType := ec.CheckExpression(NodeRef{Arena: nr.Arena, Node: exprNode})
	if ec.isConstTypeReference(nr.Arena, typeNode) {
		if _, bad := ta.IsUnsupported(exprType); bad {
			return exprType
		}
		return ta.GetRegularTypeOfLiteralType(exprType)
	}
	return ec.tr.TypeFromTypeNode(NodeRef{Arena: nr.Arena, Node: typeNode})
}

// isConstTypeReference mirrors ast.IsConstTypeReference.
func (ec *ExprChecker) isConstTypeReference(aid ArenaId, typeNode NodeIndex) bool {
	a := ec.tr.fileArena(aid)
	if a.Kind(typeNode) != ast.KindTypeReference {
		return false
	}
	ref := a.AsTypeReferenceNode(typeNode)
	return ref.TypeArguments == 0 && a.Kind(ref.TypeName) == ast.KindIdentifier &&
		a.String(a.AsIdentifier(ref.TypeName).Text) == "const"
}

func (ec *ExprChecker) checkSatisfiesExpression(nr NodeRef) TypeIndex {
	a := ec.tr.fileArena(nr.Arena)
	s := a.AsSatisfiesExpression(nr.Node)
	// The satisfies check itself is diagnostic-only; the result is the
	// expression's type.
	return ec.CheckExpression(NodeRef{Arena: nr.Arena, Node: s.Expression})
}

func (ec *ExprChecker) checkNonNullAssertion(nr NodeRef) TypeIndex {
	a := ec.tr.fileArena(nr.Arena)
	ta := ec.arena()
	if a.Flags(nr.Node)&ast.NodeFlagsOptionalChain != 0 {
		return ta.Unsupported("expr:optional-chain")
	}
	t := ec.CheckExpression(NodeRef{Arena: nr.Arena, Node: a.AsNonNullExpression(nr.Node).Expression})
	if _, bad := ta.IsUnsupported(t); bad {
		return t
	}
	return ec.getNonNullableType(t)
}

// ── non-nullable types (GetNonNullableType / getAdjustedTypeWithFacts) ─────

// getNonNullableType mirrors checker.GetNonNullableType for the slice scope.
// After Unsupported-ing instantiable and intersection inputs, the
// strict-mode adjustment (NonNullable<T> instantiation of constituents that
// can still compare equal to undefined/null) never fires, so the adjusted
// form reduces to a facts filter.
func (ec *ExprChecker) getNonNullableType(t TypeIndex) TypeIndex {
	if !ec.tr.strictNullChecks {
		return t
	}
	ta := ec.arena()
	if ta.Flags(t)&checker.TypeFlagsUnknown != 0 {
		// strict unknown recombines through {} | null | undefined.
		return ta.Unsupported("facts:unknown-nonnull")
	}
	return ec.filterType(t, func(m TypeIndex) (bool, bool) {
		facts, ok := ec.typeFacts(m, checker.TypeFactsNEUndefinedOrNull)
		return facts != 0, ok
	})
}

// filterType mirrors checker.filterType. The predicate's second result
// reports whether the fact computation stayed in the ported scope.
func (ec *ExprChecker) filterType(t TypeIndex, pred func(TypeIndex) (bool, bool)) TypeIndex {
	ta := ec.arena()
	if ta.Flags(t)&checker.TypeFlagsUnion != 0 {
		members := ta.UnionMembers(t)
		var kept []TypeIndex
		changed := false
		for _, m := range members {
			keep, ok := pred(m)
			if !ok {
				return ta.Unsupported("facts:filter")
			}
			if keep {
				kept = append(kept, m)
			} else {
				changed = true
			}
		}
		if !changed {
			return t
		}
		if len(kept) == 0 {
			return ta.NeverType
		}
		return ta.GetUnionType(kept)
	}
	keep, ok := pred(t)
	if !ok {
		return ta.Unsupported("facts:filter")
	}
	if !keep {
		return ta.NeverType
	}
	return t
}

// ── type facts (checker.getTypeFactsWorker subset) ─────────────────────────

// typeFacts mirrors checker.getTypeFacts for the slice scope. ok=false marks
// inputs whose facts depend on unported machinery (instantiables without a
// ported constraint, intersections, unsupported markers).
func (ec *ExprChecker) typeFacts(t TypeIndex, mask checker.TypeFacts) (checker.TypeFacts, bool) {
	facts, ok := ec.typeFactsWorker(t, mask)
	return facts & mask, ok
}

func (ec *ExprChecker) typeFactsWorker(t TypeIndex, callerOnlyNeeds checker.TypeFacts) (checker.TypeFacts, bool) {
	ta := ec.arena()
	if _, bad := ta.IsUnsupported(t); bad {
		return 0, false
	}
	if ta.IsTypeParameter(t) {
		c := ec.tr.ConstraintOfTypeParameter(t)
		if c == 0 {
			return checker.TypeFactsUnknownFacts, true
		}
		return ec.typeFactsWorker(c, callerOnlyNeeds)
	}
	strict := ec.tr.strictNullChecks
	flags := ta.Flags(t)
	switch {
	case flags&checker.TypeFlagsIntersection != 0:
		return 0, false
	case flags&checker.TypeFlagsString != 0:
		if strict {
			return checker.TypeFactsStringStrictFacts, true
		}
		return checker.TypeFactsStringFacts, true
	case flags&checker.TypeFlagsStringLiteral != 0:
		isEmpty := ec.ps.GString(ta.Literal(t).Str) == ""
		switch {
		case strict && isEmpty:
			return checker.TypeFactsEmptyStringStrictFacts, true
		case strict:
			return checker.TypeFactsNonEmptyStringStrictFacts, true
		case isEmpty:
			return checker.TypeFactsEmptyStringFacts, true
		}
		return checker.TypeFactsNonEmptyStringFacts, true
	case flags&checker.TypeFlagsNumber != 0:
		if strict {
			return checker.TypeFactsNumberStrictFacts, true
		}
		return checker.TypeFactsNumberFacts, true
	case flags&checker.TypeFlagsNumberLiteral != 0:
		isZero := ta.numberLiteralValue(t) == 0
		switch {
		case strict && isZero:
			return checker.TypeFactsZeroNumberStrictFacts, true
		case strict:
			return checker.TypeFactsNonZeroNumberStrictFacts, true
		case isZero:
			return checker.TypeFactsZeroNumberFacts, true
		}
		return checker.TypeFactsNonZeroNumberFacts, true
	case flags&checker.TypeFlagsBigInt != 0:
		if strict {
			return checker.TypeFactsBigIntStrictFacts, true
		}
		return checker.TypeFactsBigIntFacts, true
	case flags&checker.TypeFlagsBigIntLiteral != 0:
		lit := ta.Literal(t)
		isZero := !lit.Neg && ec.ps.GString(lit.Str) == "0"
		switch {
		case strict && isZero:
			return checker.TypeFactsZeroBigIntStrictFacts, true
		case strict:
			return checker.TypeFactsNonZeroBigIntStrictFacts, true
		case isZero:
			return checker.TypeFactsZeroBigIntFacts, true
		}
		return checker.TypeFactsNonZeroBigIntFacts, true
	case flags&checker.TypeFlagsBoolean != 0:
		if strict {
			return checker.TypeFactsBooleanStrictFacts, true
		}
		return checker.TypeFactsBooleanFacts, true
	case flags&checker.TypeFlagsBooleanLike != 0:
		isFalse := t == ta.FalseType || t == ta.RegularFalseType
		switch {
		case strict && isFalse:
			return checker.TypeFactsFalseStrictFacts, true
		case strict:
			return checker.TypeFactsTrueStrictFacts, true
		case isFalse:
			return checker.TypeFactsFalseFacts, true
		}
		return checker.TypeFactsTrueFacts, true
	case flags&checker.TypeFlagsObject != 0:
		var possibleFacts checker.TypeFacts
		if strict {
			possibleFacts = checker.TypeFactsEmptyObjectStrictFacts | checker.TypeFactsFunctionStrictFacts | checker.TypeFactsObjectStrictFacts
		} else {
			possibleFacts = checker.TypeFactsEmptyObjectFacts | checker.TypeFactsFunctionFacts | checker.TypeFactsObjectFacts
		}
		if callerOnlyNeeds&possibleFacts == 0 {
			return checker.TypeFactsNone, true
		}
		ec.tr.ResolveMembers(t)
		isEmpty := ta.Types[t].ObjectFlags&checker.ObjectFlagsAnonymous != 0 && len(ta.Props(t)) == 0 &&
			len(ta.CallSignatures(t)) == 0 && len(ta.ConstructSignatures(t)) == 0 && len(ta.IndexInfos(t)) == 0
		isFunction := len(ta.CallSignatures(t)) != 0 || len(ta.ConstructSignatures(t)) != 0
		switch {
		case isEmpty && strict:
			return checker.TypeFactsEmptyObjectStrictFacts, true
		case isEmpty:
			return checker.TypeFactsEmptyObjectFacts, true
		case isFunction && strict:
			return checker.TypeFactsFunctionStrictFacts, true
		case isFunction:
			return checker.TypeFactsFunctionFacts, true
		case strict:
			return checker.TypeFactsObjectStrictFacts, true
		}
		return checker.TypeFactsObjectFacts, true
	case flags&checker.TypeFlagsVoid != 0:
		return checker.TypeFactsVoidFacts, true
	case flags&checker.TypeFlagsUndefined != 0:
		return checker.TypeFactsUndefinedFacts, true
	case flags&checker.TypeFlagsNull != 0:
		return checker.TypeFactsNullFacts, true
	case flags&checker.TypeFlagsESSymbolLike != 0:
		if strict {
			return checker.TypeFactsSymbolStrictFacts, true
		}
		return checker.TypeFactsSymbolFacts, true
	case flags&checker.TypeFlagsNonPrimitive != 0:
		if strict {
			return checker.TypeFactsObjectStrictFacts, true
		}
		return checker.TypeFactsObjectFacts, true
	case flags&checker.TypeFlagsNever != 0:
		return checker.TypeFactsNone, true
	case flags&checker.TypeFlagsUnion != 0:
		var facts checker.TypeFacts
		for _, m := range ta.UnionMembers(t) {
			f, ok := ec.typeFactsWorker(m, callerOnlyNeeds)
			if !ok {
				return 0, false
			}
			facts |= f
		}
		return facts, true
	}
	// any / unknown (and anything else) fall through like the checker.
	return checker.TypeFactsUnknownFacts, true
}

// ── typeof ──────────────────────────────────────────────────────────────────

// getTypeofType lazily builds c.typeofType: the union of the typeofNEFacts
// keys in sorted order.
func (ec *ExprChecker) getTypeofType() TypeIndex {
	if ec.typeofType == 0 {
		ta := ec.arena()
		names := []string{"bigint", "boolean", "function", "number", "object", "string", "symbol", "undefined"}
		types := make([]TypeIndex, len(names))
		for i, n := range names {
			types[i] = ta.GetStringLiteralType(n)
		}
		ec.typeofType = ta.GetUnionType(types)
	}
	return ec.typeofType
}
