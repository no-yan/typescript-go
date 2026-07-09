package astsoa

import (
	"github.com/microsoft/typescript-go/internal/ast"
	"github.com/microsoft/typescript-go/internal/checker"
	"github.com/zeebo/xxh3"
)

// This file is the third type-world slice: type parameters, generic
// interface declared types, type references with their instantiation caches,
// type mappers / instantiateType, and interface heritage. Structure mirrors
// checker.go; simplifications are marked with "simplified:".

// ── cache keys ──────────────────────────────────────────────────────────────

// instKey keys per-target instantiation caches by a hash of the argument
// list (the checker's map[CacheHashKey]*Type on InterfaceType/ObjectType).
type instKey struct {
	target TypeIndex
	hash   uint64
}

// instPair keys the instantiateType memo. Mapper indices are stable values,
// so (type, mapper) is deterministic (the checker scopes this cache to the
// active mapper; interned mappers make a persistent memo equivalent).
type instPair struct {
	t TypeIndex
	m MapperIndex
}

func hashTypeList(types []TypeIndex) uint64 {
	var h xxh3.Hasher
	var buf [4]byte
	for _, t := range types {
		buf[0], buf[1], buf[2], buf[3] = byte(t), byte(t>>8), byte(t>>16), byte(t>>24)
		_, _ = h.Write(buf[:])
	}
	return h.Sum64()
}

// typeList stores a list in the TypeLists slab and returns its span.
func (ta *TypeArena) typeList(types []TypeIndex) (start, count uint32) {
	start = uint32(len(ta.TypeLists))
	ta.TypeLists = append(ta.TypeLists, types...)
	return start, uint32(len(types))
}

func (ta *TypeArena) listSpan(start, count uint32) []TypeIndex {
	return ta.TypeLists[start : start+count]
}

// ── type parameters ─────────────────────────────────────────────────────────

// NewTypeParameter mirrors checker.newTypeParameter.
func (ta *TypeArena) NewTypeParameter(symbol SymbolRef) TypeIndex {
	p := uint32(len(ta.pTypeParameter))
	ta.pTypeParameter = append(ta.pTypeParameter, TypeParameterSoa{})
	t := ta.newType(checker.TypeFlagsTypeParameter, checker.ObjectFlagsNone, typeKindTypeParameter, p)
	ta.Types[t].Symbol = symbol
	return t
}

// TypeParam returns a type parameter's payload. Valid until the next
// pTypeParameter append.
func (ta *TypeArena) TypeParam(t TypeIndex) *TypeParameterSoa {
	return &ta.pTypeParameter[ta.Types[t].Payload]
}

// IsTypeParameter reports whether t is a type parameter.
func (ta *TypeArena) IsTypeParameter(t TypeIndex) bool {
	return ta.Types[t].Kind == typeKindTypeParameter
}

// ── mappers ─────────────────────────────────────────────────────────────────

// NewArrayMapper mirrors checker.newTypeMapper.
func (ta *TypeArena) NewArrayMapper(sources, targets []TypeIndex) MapperIndex {
	ss, _ := ta.typeList(sources)
	ts, _ := ta.typeList(targets)
	ta.Mappers = append(ta.Mappers, MapperSoa{Kind: mapperArray, SrcStart: ss, TgtStart: ts, Count: uint32(len(sources))})
	return MapperIndex(len(ta.Mappers) - 1)
}

// CombineMappers mirrors checker.combineTypeMappers (composite semantics).
func (ta *TypeArena) CombineMappers(m1, m2 MapperIndex) MapperIndex {
	if m1 == 0 {
		return m2
	}
	if m2 == 0 {
		return m1
	}
	ta.Mappers = append(ta.Mappers, MapperSoa{Kind: mapperComposite, M1: m1, M2: m2})
	return MapperIndex(len(ta.Mappers) - 1)
}

// mapsThisOnly mirrors TypeMapper.MapsThisOnly for array mappers.
func (ta *TypeArena) mapsThisOnly(m MapperIndex) bool {
	if m == 0 {
		return false
	}
	ms := ta.Mappers[m]
	if ms.Kind != mapperArray {
		return false
	}
	for _, s := range ta.listSpan(ms.SrcStart, ms.Count) {
		if !ta.IsTypeParameter(s) || !ta.TypeParam(s).IsThisType {
			return false
		}
	}
	return true
}

// mapperMap applies a mapper to a type parameter (checker TypeMapper.Map;
// composite mappers instantiate through the resolver).
func (tr *TypeResolver) mapperMap(m MapperIndex, t TypeIndex) TypeIndex {
	ta := tr.ta
	ms := ta.Mappers[m]
	switch ms.Kind {
	case mapperArray:
		srcs := ta.listSpan(ms.SrcStart, ms.Count)
		for i, s := range srcs {
			if s == t {
				return ta.listSpan(ms.TgtStart, ms.Count)[i]
			}
		}
		return t
	case mapperComposite:
		t1 := tr.mapperMap(ms.M1, t)
		if t1 != t {
			return tr.InstantiateType(t1, ms.M2)
		}
		return tr.mapperMap(ms.M2, t)
	}
	return t
}

// ── declared types (generic interfaces, checker.getDeclaredTypeOfClassOrInterface) ──

// DeclaredTypeOfTypeParameter mirrors checker.getDeclaredTypeOfTypeParameter.
func (tr *TypeResolver) DeclaredTypeOfTypeParameter(sym SymbolRef) TypeIndex {
	if t, ok := tr.declaredTP[sym]; ok {
		return t
	}
	t := tr.ta.NewTypeParameter(sym)
	tr.declaredTP[sym] = t
	return t
}

// ConstraintOfTypeParameter resolves a type parameter's constraint from its
// declaration (checker.getConstraintFromTypeParameter, simple cases), or —
// for fresh signature clones — from the instantiated target constraint.
func (tr *TypeResolver) ConstraintOfTypeParameter(t TypeIndex) TypeIndex {
	tp := tr.ta.TypeParam(t)
	if tp.ConstraintResolved {
		return tp.Constraint
	}
	if tp.IsThisType {
		// This-type constraints are set at interface creation.
		return tp.Constraint
	}
	if tp.Target != 0 {
		constraint := TypeIndex(0)
		if tc := tr.ConstraintOfTypeParameter(tp.Target); tc != 0 {
			constraint = tr.InstantiateType(tc, tp.Mapper)
		}
		tp = tr.ta.TypeParam(t) // re-fetch across appends
		tp.Constraint = constraint
		tp.ConstraintResolved = true
		return constraint
	}
	var constraint TypeIndex
	sym := tr.ta.Types[t].Symbol
	for _, d := range tr.ps.DeclsOf(sym) {
		a := tr.fileArena(d.Arena)
		if a.Kind(d.Node) != ast.KindTypeParameter {
			continue
		}
		if cn := a.AsTypeParameterDeclaration(d.Node).Constraint; cn != 0 {
			constraint = tr.TypeFromTypeNode(NodeRef{Arena: d.Arena, Node: cn})
		}
		break
	}
	// Re-fetch: TypeFromTypeNode may have grown pTypeParameter.
	tp = tr.ta.TypeParam(t)
	tp.Constraint = constraint
	tp.ConstraintResolved = true
	return constraint
}

// localTypeParametersOfInterface mirrors
// appendLocalTypeParametersOfClassOrInterfaceOrTypeAlias across all merged
// declarations, deduplicated in declaration order.
func (tr *TypeResolver) localTypeParametersOfInterface(sym SymbolRef) []TypeIndex {
	var out []TypeIndex
	for _, d := range tr.ps.DeclsOf(sym) {
		a := tr.fileArena(d.Arena)
		if a.Kind(d.Node) != ast.KindInterfaceDeclaration {
			continue
		}
		for _, tpNode := range a.ListNodes(a.AsInterfaceDeclaration(d.Node).TypeParameters) {
			tpSym := tr.nodeSymbol(NodeRef{Arena: d.Arena, Node: tpNode})
			if tpSym.Sym == 0 {
				continue
			}
			tp := tr.DeclaredTypeOfTypeParameter(tpSym)
			if !contains(out, tp) {
				out = append(out, tp)
			}
		}
	}
	return out
}

func contains(list []TypeIndex, t TypeIndex) bool {
	for _, x := range list {
		if x == t {
			return true
		}
	}
	return false
}

// hasOuterTypeParameters detects enclosing generic declarations
// (checker.getOuterTypeParametersOfClassOrInterface). Outer type parameters
// are out of slice scope; interfaces nested in generic containers resolve to
// an Unsupported marker.
func (tr *TypeResolver) hasOuterTypeParameters(d NodeRef) bool {
	a := tr.fileArena(d.Arena)
	for n := a.Parent(d.Node); n != 0; n = a.Parent(n) {
		switch a.Kind(n) {
		case ast.KindInterfaceDeclaration:
			if a.AsInterfaceDeclaration(n).TypeParameters != 0 {
				return true
			}
		case ast.KindClassDeclaration, ast.KindClassExpression, ast.KindFunctionDeclaration,
			ast.KindFunctionExpression, ast.KindArrowFunction, ast.KindMethodDeclaration,
			ast.KindTypeAliasDeclaration, ast.KindJSTypeAliasDeclaration:
			return true // simplified: any function-like/class/alias ancestor may contribute
		}
	}
	return false
}

// isThislessInterface mirrors checker.isThislessInterface.
func (tr *TypeResolver) isThislessInterface(sym SymbolRef) bool {
	for _, d := range tr.ps.DeclsOf(sym) {
		a := tr.fileArena(d.Arena)
		if a.Kind(d.Node) != ast.KindInterfaceDeclaration {
			continue
		}
		if a.Flags(d.Node)&ast.NodeFlagsContainsThis != 0 {
			return false
		}
		for _, base := range tr.extendsElements(d) {
			ba := tr.fileArena(base.Arena)
			expr := ba.AsExpressionWithTypeArguments(base.Node).Expression
			if ba.Kind(expr) != ast.KindIdentifier {
				continue
			}
			baseSym := tr.resolveBaseSymbol(base.Arena, expr)
			if baseSym.Sym == 0 || tr.ps.FlagsOf(baseSym)&ast.SymbolFlagsInterface == 0 {
				return false
			}
			bt := tr.DeclaredTypeOfInterface(baseSym)
			if _, bad := tr.ta.IsUnsupported(bt); bad {
				return false
			}
			if tr.ta.IsObject(bt) && tr.ta.Object(bt).ThisType != 0 {
				return false
			}
		}
	}
	return true
}

func (tr *TypeResolver) resolveBaseSymbol(aid ArenaId, nameNode NodeIndex) SymbolRef {
	a := tr.fileArena(aid)
	name := a.AsIdentifier(nameNode).Text
	sym := tr.resolver(aid).ResolveRef(nameNode, name, ast.SymbolFlagsType)
	if sym.Sym == 0 {
		return SymbolRef{}
	}
	return tr.ps.getMerged(sym)
}

// extendsElements returns the ExpressionWithTypeArguments nodes of an
// interface declaration's extends clauses (ast.GetExtendsHeritageClauseElements).
func (tr *TypeResolver) extendsElements(d NodeRef) []NodeRef {
	a := tr.fileArena(d.Arena)
	var out []NodeRef
	for _, hc := range a.ListNodes(a.AsInterfaceDeclaration(d.Node).HeritageClauses) {
		clause := a.AsHeritageClause(hc)
		if clause.Token != ast.KindExtendsKeyword {
			continue
		}
		for _, el := range a.ListNodes(clause.Types) {
			out = append(out, NodeRef{Arena: d.Arena, Node: el})
		}
	}
	return out
}

// buildDeclaredInterface gives sym's declared type the checker's shape:
// plain interface when thisless and non-generic, otherwise the reference
// shape with allTypeParameters (this-type last), self target, and a seeded
// instantiation cache.
func (tr *TypeResolver) buildDeclaredInterface(sym SymbolRef) TypeIndex {
	for _, d := range tr.ps.DeclsOf(sym) {
		if tr.ps.kindOf(d) == ast.KindInterfaceDeclaration && tr.hasOuterTypeParameters(d) {
			return tr.ta.Unsupported("outer-type-params")
		}
	}

	ta := tr.ta
	t := ta.NewObjectType(checker.ObjectFlagsInterface, sym)
	tr.declared[sym] = t // cache before type parameters / thisless walks (cycles)

	localTPs := tr.localTypeParametersOfInterface(sym)
	if len(localTPs) != 0 || !tr.isThislessInterface(sym) {
		ta.Types[t].ObjectFlags |= checker.ObjectFlagsReference
		thisType := ta.NewTypeParameter(sym)
		ta.TypeParam(thisType).IsThisType = true
		ta.TypeParam(thisType).Constraint = thisType // placeholder; set below
		ta.TypeParam(thisType).ConstraintResolved = true
		ta.TypeParam(thisType).Constraint = t

		allTPs := append(append([]TypeIndex{}, localTPs...), thisType)
		allStart, allCount := ta.typeList(allTPs)
		argsStart, argsCount := ta.typeList(localTPs) // resolvedTypeArguments = TypeParameters()

		o := ta.Object(t)
		o.ThisType = thisType
		o.AllTPStart, o.AllTPCount = allStart, allCount
		o.OuterCount = 0
		o.ArgsStart, o.ArgsCount = argsStart, argsCount
		o.Target = t
		ta.refInsts[instKey{t, hashTypeList(localTPs)}] = []TypeIndex{t}
	}
	return t
}

// ── type references (checker.createTypeReference / getTypeFromClassOrInterfaceReference) ──

// CreateTypeReference interns a reference to a generic interface with the
// given arguments (checker.createTypeReferenceEx; propagating object flags
// simplified: not carried).
func (tr *TypeResolver) CreateTypeReference(target TypeIndex, args []TypeIndex, extraFlags checker.ObjectFlags) TypeIndex {
	ta := tr.ta
	key := instKey{target, hashTypeList(args)}
	for _, cand := range ta.refInsts[key] {
		if typeListEqual(ta.typeArgsOf(cand), args) {
			return cand
		}
	}
	t := ta.NewObjectType(checker.ObjectFlagsReference|extraFlags, ta.Types[target].Symbol)
	argsStart, argsCount := ta.typeList(args)
	o := ta.Object(t)
	o.Target = target
	o.ArgsStart, o.ArgsCount = argsStart, argsCount
	ta.refInsts[key] = append(ta.refInsts[key], t)
	return t
}

// typeArgsOf returns resolvedTypeArguments for references and declared
// interface types.
func (ta *TypeArena) typeArgsOf(t TypeIndex) []TypeIndex {
	o := ta.Object(t)
	return ta.listSpan(o.ArgsStart, o.ArgsCount)
}

func typeListEqual(a []TypeIndex, b []TypeIndex) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i] != b[i] {
			return false
		}
	}
	return true
}

// interfaceReference mirrors getTypeFromClassOrInterfaceReference for
// interfaces (declared type plus argument handling). argNodes are the
// reference's type argument nodes, if any.
func (tr *TypeResolver) interfaceReference(sym SymbolRef, nr NodeRef, argNodes []NodeRef) TypeIndex {
	t := tr.DeclaredTypeOfInterface(sym)
	if _, bad := tr.ta.IsUnsupported(t); bad {
		return t
	}
	o := tr.ta.Object(t)
	localCount := int(o.AllTPCount) - 1 - int(o.OuterCount) // minus this-type
	if o.ThisType == 0 {
		localCount = 0
	}
	if localCount > 0 {
		local := tr.ta.listSpan(o.AllTPStart, uint32(localCount))
		if len(argNodes) > localCount || len(argNodes) < tr.minTypeArgumentCount(local) {
			return tr.ta.Unsupported("type-arg-count")
		}
		args := make([]TypeIndex, len(argNodes))
		for i, an := range argNodes {
			args[i] = tr.TypeFromTypeNode(an)
			if _, bad := tr.ta.IsUnsupported(args[i]); bad {
				return args[i]
			}
		}
		args = tr.fillMissingTypeArguments(args, local)
		for _, at := range args {
			if _, bad := tr.ta.IsUnsupported(at); bad {
				return at
			}
		}
		return tr.CreateTypeReference(t, args, checker.ObjectFlagsNone)
	}
	if len(argNodes) != 0 {
		return tr.ta.Unsupported("type-arg-count")
	}
	return t
}

// minTypeArgumentCount mirrors checker.getMinTypeArgumentCount: parameters
// before the first defaulted one are required.
func (tr *TypeResolver) minTypeArgumentCount(params []TypeIndex) int {
	min := 0
	for i, tp := range params {
		if !tr.tpHasDefault(tp) {
			min = i + 1
		}
	}
	return min
}

// fillMissingTypeArguments ports checker.fillMissingTypeArguments (TS arm):
// missing trailing arguments come from parameter defaults, instantiated with
// the arguments filled so far (forward references see errorType, mirroring
// the oracle's invalid-forward-reference mapping).
func (tr *TypeResolver) fillMissingTypeArguments(args []TypeIndex, params []TypeIndex) []TypeIndex {
	if len(params) == 0 || len(args) >= len(params) {
		return args
	}
	result := make([]TypeIndex, len(params))
	copy(result, args)
	for i := len(args); i < len(params); i++ {
		result[i] = tr.ta.ErrorType
	}
	for i := len(args); i < len(params); i++ {
		def := tr.defaultOfTypeParameter(params[i])
		switch {
		case def == 0:
			result[i] = tr.ta.UnknownType // getDefaultTypeArgumentType (TS files)
		default:
			if _, bad := tr.ta.IsUnsupported(def); bad {
				result[i] = def
			} else {
				result[i] = tr.InstantiateType(def, tr.ta.NewArrayMapper(params, result))
			}
		}
	}
	return result
}

// defaultOfTypeParameter mirrors getResolvedTypeParameterDefault for declared
// type parameters, with a circularity guard.
func (tr *TypeResolver) defaultOfTypeParameter(tp TypeIndex) TypeIndex {
	if t, ok := tr.tpDefaults[tp]; ok {
		return t
	}
	tr.tpDefaults[tp] = tr.ta.Unsupported("tp-default-cycle")
	def := TypeIndex(0)
	sym := tr.ta.Types[tp].Symbol
	for _, d := range tr.ps.DeclsOf(sym) {
		a := tr.fileArena(d.Arena)
		if a.Kind(d.Node) == ast.KindTypeParameter {
			if dn := a.AsTypeParameterDeclaration(d.Node).DefaultType; dn != 0 {
				def = tr.TypeFromTypeNode(NodeRef{Arena: d.Arena, Node: dn})
				break
			}
		}
	}
	tr.tpDefaults[tp] = def
	return def
}

func (tr *TypeResolver) tpHasDefault(tp TypeIndex) bool {
	sym := tr.ta.Types[tp].Symbol
	for _, d := range tr.ps.DeclsOf(sym) {
		a := tr.fileArena(d.Arena)
		if a.Kind(d.Node) == ast.KindTypeParameter && a.AsTypeParameterDeclaration(d.Node).DefaultType != 0 {
			return true
		}
	}
	return false
}

// ── instantiation (checker.instantiateType) ─────────────────────────────────

const maxInstantiationDepth = 100

// InstantiateType mirrors checker.instantiateType/instantiateTypeWorker for
// the slice scope, memoized on (type, mapper).
func (tr *TypeResolver) InstantiateType(t TypeIndex, m MapperIndex) TypeIndex {
	if t == 0 || m == 0 {
		return t
	}
	ta := tr.ta
	switch ta.Types[t].Kind {
	case typeKindIntrinsic, typeKindLiteral, typeKindUnsupported:
		return t
	}
	key := instPair{t, m}
	if r, ok := ta.instCache[key]; ok {
		return r
	}
	if tr.instDepth >= maxInstantiationDepth {
		return ta.ErrorType
	}
	tr.instDepth++
	r := tr.instantiateTypeWorker(t, m)
	tr.instDepth--
	ta.instCache[key] = r
	return r
}

func (tr *TypeResolver) instantiateTypeWorker(t TypeIndex, m MapperIndex) TypeIndex {
	ta := tr.ta
	td := ta.Types[t]
	switch {
	case td.Kind == typeKindTypeParameter:
		return tr.mapperMap(m, t)
	case td.Flags&checker.TypeFlagsObject != 0:
		switch {
		case td.ObjectFlags&checker.ObjectFlagsReference != 0 && ta.Object(t).Target != t:
			// Non-declared reference: instantiate the arguments.
			args := ta.typeArgsOf(t)
			newArgs := make([]TypeIndex, len(args))
			same := true
			for i, a := range args {
				newArgs[i] = tr.InstantiateType(a, m)
				if newArgs[i] != a {
					same = false
				}
			}
			if same {
				return t
			}
			return tr.CreateTypeReference(ta.Object(t).Target, newArgs, checker.ObjectFlagsNone)
		case td.ObjectFlags&checker.ObjectFlagsReference != 0:
			// The declared generic type itself only appears behind explicit
			// references in this slice; instantiating it maps its arguments
			// like the checker (which reaches it as a reference).
			args := ta.typeArgsOf(t)
			newArgs := make([]TypeIndex, len(args))
			same := true
			for i, a := range args {
				newArgs[i] = tr.InstantiateType(a, m)
				if newArgs[i] != a {
					same = false
				}
			}
			if same {
				return t
			}
			return tr.CreateTypeReference(t, newArgs, checker.ObjectFlagsNone)
		case td.ObjectFlags&checker.ObjectFlagsAnonymous != 0:
			return tr.objectTypeInstantiation(t, m)
		}
		return t
	case td.Flags&checker.TypeFlagsUnion != 0:
		members := ta.UnionMembers(t)
		newMembers := make([]TypeIndex, len(members))
		same := true
		for i, u := range members {
			newMembers[i] = tr.InstantiateType(u, m)
			if newMembers[i] != u {
				same = false
			}
		}
		if same {
			return t
		}
		return ta.GetUnionType(newMembers)
	}
	return t
}

// objectTypeInstantiation mirrors checker.getObjectTypeInstantiation for
// anonymous object types. simplified: the isTypeParameterPossiblyReferenced
// filter is not applied (all in-scope parameters are kept), which can create
// instances the checker shares — structurally identical, so oracle-identity
// implications still hold in the arena direction.
func (tr *TypeResolver) objectTypeInstantiation(t TypeIndex, m MapperIndex) TypeIndex {
	ta := tr.ta
	target := t
	if o := ta.Object(t); o.Target != 0 {
		target = o.Target
	}
	sym := ta.Types[target].Symbol
	decl := tr.ps.ValueDeclOf(sym)
	if decl.Node == 0 {
		decls := tr.ps.DeclsOf(sym)
		if len(decls) == 0 {
			return t
		}
		decl = decls[0]
	}
	typeParameters := tr.outerTypeParametersOfNode(decl)
	if len(typeParameters) == 0 {
		return t
	}
	combined := ta.CombineMappers(ta.Object(t).Mapper, m)
	args := make([]TypeIndex, len(typeParameters))
	for i, tp := range typeParameters {
		args[i] = tr.mapperMap(combined, tp)
	}
	key := instKey{target, hashTypeList(args)}
	for _, cand := range ta.anonInsts[key] {
		if typeListEqual(ta.typeArgsOf(cand), args) {
			return cand
		}
	}
	result := ta.NewObjectType(ta.Types[target].ObjectFlags|checker.ObjectFlagsInstantiated, sym)
	newMapper := ta.NewArrayMapper(typeParameters, args)
	argsStart, argsCount := ta.typeList(args)
	o := ta.Object(result)
	o.Target = target
	o.Mapper = newMapper
	o.ArgsStart, o.ArgsCount = argsStart, argsCount
	ta.anonInsts[key] = append(ta.anonInsts[key], result)
	return result
}

// outerTypeParametersOfNode collects the type parameters in scope at a
// declaration (checker.getOuterTypeParameters with includeThisTypes), for
// the slice scope: enclosing interface declarations only. Cached per node.
func (tr *TypeResolver) outerTypeParametersOfNode(d NodeRef) []TypeIndex {
	if tps, ok := tr.outerTPs[d]; ok {
		return tps
	}
	a := tr.fileArena(d.Arena)
	var out []TypeIndex
	for n := a.Parent(d.Node); n != 0; n = a.Parent(n) {
		if a.Kind(n) != ast.KindInterfaceDeclaration {
			// Signature-bearing declarations contribute their own type
			// parameters (checker.getOuterTypeParameters walks these too).
			outer := NodeRef{Arena: d.Arena, Node: n}
			if tr.declTypeParams(outer) != 0 {
				out = append(out, tr.sigTypeParams(outer)...)
			}
			continue
		}
		ifaceSym := tr.nodeSymbol(NodeRef{Arena: d.Arena, Node: n})
		if ifaceSym.Sym == 0 {
			continue
		}
		it := tr.DeclaredTypeOfInterface(ifaceSym)
		if _, bad := tr.ta.IsUnsupported(it); bad {
			continue
		}
		io := tr.ta.Object(it)
		if io.ThisType == 0 {
			continue
		}
		local := tr.ta.listSpan(io.AllTPStart, io.AllTPCount-1)
		out = append(out, local...)
		out = append(out, io.ThisType) // includeThisTypes
	}
	tr.outerTPs[d] = out
	return out
}

// ── symbol instantiation (checker.instantiateSymbol) ────────────────────────

// instantiateSymbol creates a transient program-arena copy whose type
// resolves lazily through the mapper. simplified: the resolved-type and
// thisless fast paths are not taken (extra wrappers are structurally
// equivalent; properties are matched by name in comparisons).
func (tr *TypeResolver) instantiateSymbol(sym SymbolRef, m MapperIndex) SymbolRef {
	if sym.Sym == 0 {
		return sym
	}
	if info, ok := tr.instSyms[sym]; ok {
		// Instantiation of an instantiation: combine mappers on the original.
		sym = info.target
		m = tr.ta.CombineMappers(info.mapper, m)
	}
	key := symInstKey{sym, m}
	if r, ok := tr.instSymCache[key]; ok {
		return r
	}
	result := tr.ps.cloneForInstantiation(sym)
	tr.instSyms[result] = symInst{target: sym, mapper: m}
	tr.instSymCache[key] = result
	return result
}

type symInst struct {
	target SymbolRef
	mapper MapperIndex
}

type symInstKey struct {
	sym SymbolRef
	m   MapperIndex
}

// ── heritage (checker.resolveBaseTypesOfInterface / getBaseTypes) ───────────

// baseTypesOf resolves an interface target's extends clause types.
func (tr *TypeResolver) baseTypesOf(target TypeIndex) []TypeIndex {
	ta := tr.ta
	if o := ta.Object(target); o.BasesResolved {
		return ta.listSpan(o.BasesStart, o.BasesCount)
	}
	sym := ta.Types[target].Symbol
	var bases []TypeIndex
	if !tr.resolvingBases[target] {
		tr.resolvingBases[target] = true
		for _, d := range tr.ps.DeclsOf(sym) {
			if tr.ps.kindOf(d) != ast.KindInterfaceDeclaration {
				continue
			}
			for _, el := range tr.extendsElements(d) {
				bt := tr.TypeFromTypeNode(el)
				if _, bad := ta.IsUnsupported(bt); bad {
					// Declared-incomplete member set: the lockstep skips
					// property comparison for this type (BaseUnresolved).
					ta.Object(target).BaseUnresolved = true
					continue
				}
				if ta.Types[bt].Flags&(checker.TypeFlagsObject|checker.TypeFlagsNonPrimitive|checker.TypeFlagsAny) == 0 {
					continue // isValidBaseType failed; checker errors and drops
				}
				if bt == target || tr.hasBaseType(bt, target) {
					continue // circular; checker errors and drops
				}
				bases = append(bases, bt)
			}
		}
		delete(tr.resolvingBases, target)
	}
	start, count := ta.typeList(bases)
	o := ta.Object(target)
	o.BasesStart, o.BasesCount = start, count
	o.BasesResolved = true
	return ta.listSpan(start, count)
}

// hasBaseType mirrors checker.hasBaseType for interfaces.
func (tr *TypeResolver) hasBaseType(t TypeIndex, checkBase TypeIndex) bool {
	ta := tr.ta
	if !ta.IsObject(t) {
		return false
	}
	target := t
	if o := ta.Object(t); o.Target != 0 {
		target = o.Target
	}
	if target == checkBase {
		return true
	}
	for _, b := range tr.baseTypesOf(target) {
		if tr.hasBaseType(b, checkBase) {
			return true
		}
	}
	return false
}

// getTypeWithThisArgument mirrors checker.getTypeWithThisArgument for the
// slice scope (references only; intersections out of scope).
func (tr *TypeResolver) getTypeWithThisArgument(t TypeIndex, thisArg TypeIndex) TypeIndex {
	ta := tr.ta
	if ta.IsObject(t) && ta.Types[t].ObjectFlags&checker.ObjectFlagsReference != 0 {
		o := ta.Object(t)
		target := o.Target
		to := ta.Object(target)
		typeParamCount := int(to.AllTPCount)
		if to.ThisType != 0 {
			typeParamCount-- // TypeParameters() excludes the this-type
		}
		args := ta.typeArgsOf(t)
		if typeParamCount == len(args) {
			if thisArg == 0 {
				thisArg = to.ThisType
			}
			return tr.CreateTypeReference(target, append(append([]TypeIndex{}, args...), thisArg), checker.ObjectFlagsNone)
		}
	}
	return t
}
