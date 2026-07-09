package astsoa

import (
	"fmt"
	"math"
	"slices"

	"github.com/microsoft/typescript-go/internal/ast"
	"github.com/microsoft/typescript-go/internal/checker"
	"github.com/microsoft/typescript-go/internal/jsnum"
)

// This file is the second type-world slice: declared types of non-generic
// interfaces and anonymous object types (type literals, function /
// constructor type nodes, interface methods), with lazily materialized
// members mirroring the checker's resolveStructuredTypeMembers.

// ── declared types (checker.getDeclaredTypeOfClassOrInterface subset) ──────

// DeclaredTypeOfInterface returns the declared type of an interface symbol
// (checker.getDeclaredTypeOfClassOrInterface). The type is cached before
// members resolve, so recursive and mutually recursive interfaces terminate.
func (tr *TypeResolver) DeclaredTypeOfInterface(sym SymbolRef) TypeIndex {
	if t, ok := tr.declared[sym]; ok {
		return t
	}
	t := tr.buildDeclaredInterface(sym)
	tr.declared[sym] = t
	return t
}

// typeOfObjectNode mirrors getTypeFromTypeLiteralOrFunctionOrConstructorTypeNode.
// The caller (TypeFromTypeNode) caches the result per node; the pre-cache
// here makes self-references through aliases terminate.
func (tr *TypeResolver) typeOfObjectNode(nr NodeRef) TypeIndex {
	sym := tr.nodeSymbol(nr)
	if sym.Sym == 0 {
		return tr.emptyTypeLiteral()
	}
	// Unlike emptyTypeLiteral (the checker's symbol-less emptyObjectType),
	// even an empty `{}` literal keeps its TypeLiteral symbol — relation's
	// isObjectTypeWithInferableIndex depends on it.
	t := tr.ta.NewObjectType(checker.ObjectFlagsAnonymous, sym)
	tr.typeNodes[nr] = t // pre-cache: members may refer back through an alias
	return t
}

func (tr *TypeResolver) emptyTypeLiteral() TypeIndex {
	if tr.emptyObject == 0 {
		tr.emptyObject = tr.ta.NewObjectType(checker.ObjectFlagsAnonymous, SymbolRef{})
		tr.ta.Object(tr.emptyObject).Resolved = true
	}
	return tr.emptyObject
}

func (tr *TypeResolver) nodeSymbol(nr NodeRef) SymbolRef {
	bf := tr.ps.Files[nr.Arena]
	s := bf.Syms.NodeSymbols[nr.Node]
	if s == 0 {
		return SymbolRef{}
	}
	return tr.ps.getMerged(SymbolRef{Arena: nr.Arena, Sym: s})
}

func (tr *TypeResolver) handleEntries(h tableHandle, f func(GStrIndex, SymbolRef)) {
	if h.isNil() {
		return
	}
	type entry struct {
		name string
		g    GStrIndex
		ref  SymbolRef
	}
	var entries []entry
	if h.arena == 0 {
		for g, ref := range tr.ps.table(h.pt) {
			entries = append(entries, entry{tr.ps.GString(g), g, ref})
		}
	} else {
		bf := tr.ps.Files[h.arena]
		for s, si := range bf.Syms.Table(h.ft) {
			g := tr.ps.GStr(h.arena, s)
			entries = append(entries, entry{tr.ps.GString(g), g, SymbolRef{Arena: h.arena, Sym: si}})
		}
	}
	slices.SortFunc(entries, func(x, y entry) int {
		if x.name < y.name {
			return -1
		}
		if x.name > y.name {
			return 1
		}
		return 0
	})
	for _, e := range entries {
		f(e.g, e.ref)
	}
}

// ── member resolution (resolveDeclaredMembers / resolveAnonymousTypeMembers) ─

// ResolveMembers materializes an object type's properties, signatures, and
// index infos. Idempotent; cycles terminate because the type itself is
// cached before resolution.
func (tr *TypeResolver) ResolveMembers(t TypeIndex) {
	if !tr.ta.IsObject(t) || tr.ta.Object(t).Resolved {
		return
	}
	tr.ta.Object(t).Resolved = true
	td := tr.ta.Types[t]
	switch {
	case td.ObjectFlags&checker.ObjectFlagsReference != 0:
		tr.resolveTypeReferenceMembers(t)
	case td.ObjectFlags&checker.ObjectFlagsInstantiated != 0:
		tr.resolveInstantiatedAnonymousMembers(t)
	case td.ObjectFlags&checker.ObjectFlagsInterface != 0:
		// Plain (this-less, non-generic) interface, possibly with heritage
		// (resolveClassOrInterfaceMembers with empty parameters).
		tr.resolveObjectMembersWith(t, t, nil, nil)
	default:
		props, callSigs, ctorSigs, indexInfos := tr.declaredMembersOf(t)
		tr.setMembers(t, props, callSigs, ctorSigs, indexInfos)
	}
}

// declaredMembersOf materializes members straight from the owning symbol's
// tables (resolveDeclaredMembers / the non-instantiated arms of
// resolveAnonymousTypeMembers).
func (tr *TypeResolver) declaredMembersOf(t TypeIndex) (props []SymbolRef, callSigs, ctorSigs []SigIndex, indexInfos []IndexInfoSoa) {
	sym := tr.ta.Types[t].Symbol
	if sym.Sym == 0 {
		return nil, nil, nil, nil
	}
	flags := tr.ps.FlagsOf(sym)
	if tr.ta.Types[t].ObjectFlags&checker.ObjectFlagsInterface == 0 &&
		flags&(ast.SymbolFlagsFunction|ast.SymbolFlagsMethod|ast.SymbolFlagsValueModule|ast.SymbolFlagsEnum) != 0 {
		// resolveAnonymousTypeMembers "combinations of function, class, enum
		// and module" branch: members come from exports (empty for interface
		// methods), call signatures from the symbol's own declarations. The
		// interface-flag guard keeps merged namespace+interface symbols from
		// leaking exports into the interface's declared members. Module
		// symbols go through getExportsOfSymbol → getExportsOfModule, which
		// expands `export *` chains (alias.go).
		exports := tr.ps.exportsOf(sym)
		if flags&ast.SymbolFlagsModule != 0 {
			exports = tableHandle{pt: tr.ps.ExportsOfModule(sym)}
		}
		tr.handleEntries(exports, func(g GStrIndex, ref SymbolRef) {
			if tr.isNamedMember(g, ref) {
				props = append(props, ref)
			}
		})
		if flags&(ast.SymbolFlagsFunction|ast.SymbolFlagsMethod) != 0 {
			callSigs = tr.signaturesOfSymbol(sym)
		}
		if flags&ast.SymbolFlagsEnum != 0 {
			// resolveAnonymousTypeMembers' enum arm: numeric enums get the
			// readonly [number]: string reverse-mapping index info.
			numeric := tr.ta.Flags(tr.declaredTypeOfEnum(sym))&checker.TypeFlagsEnum != 0
			for _, p := range props {
				if numeric {
					break
				}
				if pt := tr.TypeOfMember(p); tr.ta.Flags(pt)&checker.TypeFlagsNumberLike != 0 {
					numeric = true
				}
			}
			if numeric {
				indexInfos = append(indexInfos, IndexInfoSoa{Key: tr.ta.NumberType, Value: tr.ta.StringType, IsReadonly: true})
			}
		}
		return props, callSigs, nil, indexInfos
	}
	members := tr.ps.membersOf(sym)
	tr.handleEntries(members, func(g GStrIndex, ref SymbolRef) {
		if tr.isNamedMember(g, ref) {
			props = append(props, ref)
		}
	})
	props = append(props, tr.lateBoundMembers(sym)...)
	callSigs = tr.signaturesOfSymbol(tr.ps.lookupHandle(members, tr.ps.Intern(ast.InternalSymbolNameCall)))
	ctorSigs = tr.signaturesOfSymbol(tr.ps.lookupHandle(members, tr.ps.Intern(ast.InternalSymbolNameNew)))
	indexInfos = tr.indexInfosOfSymbol(sym)
	return props, callSigs, ctorSigs, indexInfos
}

// ── late-bound members (getResolvedMembersOrExportsOfSymbol subset) ────────

// lateBoundMembers ports the non-static arm of
// checker.getResolvedMembersOrExportsOfSymbol: walk the owning symbol's
// declarations for members with late-bindable computed names ([Symbol.X]
// members in the libs) and bind them under their unique-symbol or literal
// names. Class statics (the resolved-exports arm) and late-bound index
// signatures stay out of scope with class declared types.
func (tr *TypeResolver) lateBoundMembers(parent SymbolRef) []SymbolRef {
	var out []SymbolRef
	seen := map[SymbolRef]bool{}
	for _, decl := range tr.ps.DeclsOf(parent) {
		a := tr.fileArena(decl.Arena)
		var members ListIndex
		switch a.Kind(decl.Node) {
		case ast.KindInterfaceDeclaration:
			members = a.AsInterfaceDeclaration(decl.Node).Members
		case ast.KindTypeLiteral:
			members = a.AsTypeLiteralNode(decl.Node).Members
		default:
			continue
		}
		for _, m := range a.ListNodes(members) {
			nameNode := memberNameNode(a, m)
			if nameNode == 0 || a.Kind(nameNode) != ast.KindComputedPropertyName {
				continue
			}
			// Same-name declarations merge into one late symbol
			// (addDeclarationToLateBoundSymbol), e.g. overloaded
			// [Symbol.replace] signatures.
			if late := tr.lateBindMember(parent, NodeRef{Arena: decl.Arena, Node: m}, nameNode); late.Sym != 0 && !seen[late] {
				seen[late] = true
				out = append(out, late)
			}
		}
	}
	return out
}

// lateBindMember ports checker.lateBindMember for one declaration: type the
// computed-name expression, derive the member name, and materialize a
// program-level symbol carrying the declaration. Unresolvable names yield
// the nil ref (the member then surfaces as a missing-prop mismatch, never a
// wrong-name pass).
func (tr *TypeResolver) lateBindMember(parent SymbolRef, member NodeRef, nameNode NodeIndex) SymbolRef {
	if late, ok := tr.lateBound[member]; ok {
		return late
	}
	// Recursion guard: the checker falls back to the early-bound name.
	tr.lateBound[member] = SymbolRef{}
	a := tr.fileArena(member.Arena)
	expr := a.AsComputedPropertyName(nameNode).Expression
	if !isEntityNameAST(a, expr) {
		return SymbolRef{}
	}
	name := tr.lateBoundNameFromType(tr.typeOfEntityNameExpression(NodeRef{Arena: member.Arena, Node: expr}))
	if name == 0 {
		return SymbolRef{}
	}
	flags := ast.SymbolFlagsNone
	if declSym := tr.ps.Files[member.Arena].Syms.NodeSymbols[member.Node]; declSym != 0 {
		flags = tr.ps.Files[member.Arena].Syms.Symbols[declSym].Flags
	}
	// Merge into an existing late symbol of the same name under the same
	// parent (addDeclarationToLateBoundSymbol).
	if prior, ok := tr.lateByName[lateKey{parent, name}]; ok {
		tr.ps.PSymbols[prior.Sym].Flags |= flags
		tr.ps.appendPDecl(prior.Sym, member)
		tr.lateBound[member] = prior
		return prior
	}
	late := tr.ps.newPSymbol(flags, name)
	tr.ps.PSymbols[late.Sym].Parent = parent
	tr.ps.PSymbols[late.Sym].ValueDeclaration = member
	tr.ps.appendPDecl(late.Sym, member)
	tr.lateBound[member] = late
	tr.lateByName[lateKey{parent, name}] = late
	return late
}

type lateKey struct {
	Parent SymbolRef
	Name   GStrIndex
}

// lateBoundNameFromType ports getPropertyNameFromType. Unique-symbol names
// carry an arena-local id suffix; the oracle's suffix is its own symbol id,
// so lockstep comparators canonicalize both to the "\xFE@name" stem.
func (tr *TypeResolver) lateBoundNameFromType(t TypeIndex) GStrIndex {
	ta := tr.ta
	switch {
	case ta.Flags(t)&checker.TypeFlagsStringLiteral != 0:
		return ta.Literal(t).Str
	case ta.Flags(t)&checker.TypeFlagsNumberLiteral != 0:
		v := jsnum.Number(math.Float64frombits(ta.Literal(t).NumBits))
		return tr.ps.Intern(v.String())
	case ta.Flags(t)&checker.TypeFlagsUniqueESSymbol != 0:
		sym := ta.Types[t].Symbol
		return tr.ps.Intern(fmt.Sprintf("%s@%s@a%d.%d",
			ast.InternalSymbolNamePrefix, tr.ps.NameOf(sym), sym.Arena, sym.Sym))
	}
	return 0
}

// typeOfEntityNameExpression types the entity-name expressions late binding
// needs (`Symbol.iterator`-shaped names), mirroring what
// checker.checkExpressionCached resolves for them: identifier → symbol type,
// property access → member type. Anything else is a declared Unsupported.
func (tr *TypeResolver) typeOfEntityNameExpression(nr NodeRef) TypeIndex {
	a := tr.fileArena(nr.Arena)
	ta := tr.ta
	switch a.Kind(nr.Node) {
	case ast.KindIdentifier:
		name := a.AsIdentifier(nr.Node).Text
		sym := tr.resolver(nr.Arena).ResolveRef(nr.Node, name, ast.SymbolFlagsValue|ast.SymbolFlagsExportValue)
		if sym.Sym == 0 || sym == ArgumentsRef {
			return ta.Unsupported("late:unresolved-name")
		}
		return tr.TypeOfSymbol(tr.ps.getMerged(tr.ps.exportTwinRef(sym)))
	case ast.KindPropertyAccessExpression:
		pa := a.AsPropertyAccessExpression(nr.Node)
		left := tr.typeOfEntityNameExpression(NodeRef{Arena: nr.Arena, Node: pa.Expression})
		if _, bad := ta.IsUnsupported(left); bad {
			return left
		}
		if !ta.IsObject(left) || a.Kind(pa.Name) != ast.KindIdentifier {
			return ta.Unsupported("late:nonobject")
		}
		name := tr.ps.GStr(nr.Arena, a.AsIdentifier(pa.Name).Text)
		tr.ResolveMembers(left)
		for _, p := range ta.Props(left) {
			if tr.ps.nameOf(p) == name {
				return tr.TypeOfMember(p)
			}
		}
		return ta.Unsupported("late:prop-missing")
	}
	return ta.Unsupported("late:expr")
}

// memberNameNode returns a member declaration's name node, or 0.
func memberNameNode(a *Arena, m NodeIndex) NodeIndex {
	switch a.Kind(m) {
	case ast.KindPropertySignature:
		return a.AsPropertySignatureDeclaration(m).Name
	case ast.KindPropertyDeclaration:
		return a.AsPropertyDeclaration(m).Name
	case ast.KindMethodSignature:
		return a.AsMethodSignatureDeclaration(m).Name
	case ast.KindMethodDeclaration:
		return a.AsMethodDeclaration(m).Name
	case ast.KindGetAccessor:
		return a.AsGetAccessorDeclaration(m).Name
	case ast.KindSetAccessor:
		return a.AsSetAccessorDeclaration(m).Name
	}
	return 0
}

// isEntityNameAST ports isLateBindableAST's shape check.
func isEntityNameAST(a *Arena, n NodeIndex) bool {
	for {
		switch a.Kind(n) {
		case ast.KindIdentifier:
			return true
		case ast.KindPropertyAccessExpression:
			n = a.AsPropertyAccessExpression(n).Expression
		case ast.KindElementAccessExpression:
			n = a.AsElementAccessExpression(n).Expression
		default:
			return false
		}
	}
}

// setMembers writes the resolved spans, re-fetching the payload after any
// slab appends.
func (tr *TypeResolver) setMembers(t TypeIndex, props []SymbolRef, callSigs, ctorSigs []SigIndex, indexInfos []IndexInfoSoa) {
	callStart := uint32(len(tr.ta.SigLists))
	tr.ta.SigLists = append(tr.ta.SigLists, callSigs...)
	ctorStart := uint32(len(tr.ta.SigLists))
	tr.ta.SigLists = append(tr.ta.SigLists, ctorSigs...)
	propsStart := uint32(len(tr.ta.PropLists))
	tr.ta.PropLists = append(tr.ta.PropLists, props...)
	indexStart := uint32(len(tr.ta.IndexInfoList))
	tr.ta.IndexInfoList = append(tr.ta.IndexInfoList, indexInfos...)

	o := tr.ta.Object(t)
	o.PropsStart, o.PropsCount = propsStart, uint32(len(props))
	o.CallStart, o.CallCount = callStart, uint32(len(callSigs))
	o.CtorStart, o.CtorCount = ctorStart, uint32(len(ctorSigs))
	o.IndexStart, o.IndexCount = indexStart, uint32(len(indexInfos))
}

// resolveDeclaredMembers materializes an interface target's declared members
// once (checker.resolveDeclaredMembers), before per-instantiation mapping.
func (tr *TypeResolver) resolveDeclaredMembers(target TypeIndex) {
	if tr.ta.Object(target).DeclResolved {
		return
	}
	tr.ta.Object(target).DeclResolved = true
	props, callSigs, ctorSigs, indexInfos := tr.declaredMembersOf(target)

	dCallStart := uint32(len(tr.ta.SigLists))
	tr.ta.SigLists = append(tr.ta.SigLists, callSigs...)
	dCtorStart := uint32(len(tr.ta.SigLists))
	tr.ta.SigLists = append(tr.ta.SigLists, ctorSigs...)
	dPropsStart := uint32(len(tr.ta.PropLists))
	tr.ta.PropLists = append(tr.ta.PropLists, props...)
	dIndexStart := uint32(len(tr.ta.IndexInfoList))
	tr.ta.IndexInfoList = append(tr.ta.IndexInfoList, indexInfos...)

	o := tr.ta.Object(target)
	o.DeclPropsStart, o.DeclPropsCount = dPropsStart, uint32(len(props))
	o.DeclCallStart, o.DeclCallCount = dCallStart, uint32(len(callSigs))
	o.DeclCtorStart, o.DeclCtorCount = dCtorStart, uint32(len(ctorSigs))
	o.DeclIndexStart, o.DeclIndexCount = dIndexStart, uint32(len(indexInfos))
}

// resolveTypeReferenceMembers mirrors checker.resolveTypeReferenceMembers.
func (tr *TypeResolver) resolveTypeReferenceMembers(t TypeIndex) {
	ta := tr.ta
	source := ta.Object(t).Target
	so := ta.Object(source)
	params := slices.Clone(ta.listSpan(so.AllTPStart, so.AllTPCount))
	args := slices.Clone(ta.typeArgsOf(t))
	if len(args) == len(params)-1 {
		args = append(args, t) // pad with the this-argument
	}
	tr.resolveObjectMembersWith(t, source, params, args)
}

// resolveObjectMembersWith mirrors checker.resolveObjectTypeMembers
// (including base-type inheritance).
func (tr *TypeResolver) resolveObjectMembersWith(t, source TypeIndex, params, args []TypeIndex) {
	ta := tr.ta
	tr.resolveDeclaredMembers(source)

	so := ta.Object(source)
	declProps := slices.Clone(ta.PropLists[so.DeclPropsStart : so.DeclPropsStart+so.DeclPropsCount])
	declCalls := slices.Clone(ta.SigLists[so.DeclCallStart : so.DeclCallStart+so.DeclCallCount])
	declCtors := slices.Clone(ta.SigLists[so.DeclCtorStart : so.DeclCtorStart+so.DeclCtorCount])
	declIndex := slices.Clone(ta.IndexInfoList[so.DeclIndexStart : so.DeclIndexStart+so.DeclIndexCount])

	var mapper MapperIndex
	props := declProps
	callSigs := declCalls
	ctorSigs := declCtors
	indexInfos := declIndex
	if !typeListEqual(params, args) {
		mapper = ta.NewArrayMapper(params, args)
		props = make([]SymbolRef, len(declProps))
		for i, p := range declProps {
			props[i] = tr.instantiateSymbol(p, mapper)
		}
		callSigs = tr.instantiateSignatures(declCalls, mapper)
		ctorSigs = tr.instantiateSignatures(declCtors, mapper)
		indexInfos = tr.instantiateIndexInfos(declIndex, mapper)
	}

	bases := tr.baseTypesOf(source)
	if len(bases) != 0 {
		// Write own members first so recursive lookups during base
		// resolution see them (the checker's UnresolvedMembers dance).
		tr.setMembers(t, props, callSigs, ctorSigs, indexInfos)
		var thisArg TypeIndex
		if len(args) != 0 {
			thisArg = args[len(args)-1]
		}
		names := map[GStrIndex]bool{}
		for _, p := range props {
			names[tr.ps.nameOf(p)] = true
		}
		for _, base := range bases {
			ib := base
			if thisArg != 0 {
				ib = tr.getTypeWithThisArgument(tr.InstantiateType(base, mapper), thisArg)
			}
			tr.ResolveMembers(ib)
			if ta.IsObject(ib) {
				for _, p := range ta.Props(ib) {
					if n := tr.ps.nameOf(p); !names[n] {
						names[n] = true
						props = append(props, p)
					}
				}
				callSigs = append(callSigs, ta.CallSignatures(ib)...)
				ctorSigs = append(ctorSigs, ta.ConstructSignatures(ib)...)
				for _, info := range ta.IndexInfos(ib) {
					if !findIndexInfoSoa(indexInfos, info.Key) {
						indexInfos = append(indexInfos, info)
					}
				}
			}
		}
	}
	tr.setMembers(t, props, callSigs, ctorSigs, indexInfos)
}

// resolveInstantiatedAnonymousMembers mirrors the instantiated branch of
// checker.resolveAnonymousTypeMembers.
func (tr *TypeResolver) resolveInstantiatedAnonymousMembers(t TypeIndex) {
	ta := tr.ta
	o := ta.Object(t)
	target, mapper := o.Target, o.Mapper
	tr.ResolveMembers(target)

	srcProps := slices.Clone(ta.Props(target))
	props := make([]SymbolRef, len(srcProps))
	for i, p := range srcProps {
		props[i] = tr.instantiateSymbol(p, mapper)
	}
	callSigs := tr.instantiateSignatures(slices.Clone(ta.CallSignatures(target)), mapper)
	ctorSigs := tr.instantiateSignatures(slices.Clone(ta.ConstructSignatures(target)), mapper)
	indexInfos := tr.instantiateIndexInfos(slices.Clone(ta.IndexInfos(target)), mapper)
	tr.setMembers(t, props, callSigs, ctorSigs, indexInfos)
}

// instantiateSignatures / instantiateSignature mirror the checker,
// including the fresh clone of the signature's own type parameters
// (cloneTypeParameter + combineTypeMappers), so generic-method constraints
// instantiate in context.
func (tr *TypeResolver) instantiateSignatures(sigs []SigIndex, m MapperIndex) []SigIndex {
	if len(sigs) == 0 {
		return nil
	}
	out := make([]SigIndex, len(sigs))
	for i, s := range sigs {
		out[i] = tr.instantiateSignature(s, m)
	}
	return out
}

// sigTypeParams returns the declared type parameter types of a signature's
// declaration.
func (tr *TypeResolver) sigTypeParams(d NodeRef) []TypeIndex {
	list := tr.declTypeParams(d)
	if list == 0 {
		return nil
	}
	a := tr.fileArena(d.Arena)
	nodes := a.ListNodes(list)
	out := make([]TypeIndex, 0, len(nodes))
	for _, n := range nodes {
		sym := tr.ps.Files[d.Arena].Syms.NodeSymbols[n]
		if sym == 0 {
			continue
		}
		out = append(out, tr.DeclaredTypeOfTypeParameter(tr.ps.getMerged(SymbolRef{Arena: d.Arena, Sym: sym})))
	}
	return out
}

func (tr *TypeResolver) instantiateSignature(s SigIndex, m MapperIndex) SigIndex {
	return tr.instantiateSignatureEx(s, m, false)
}

// signatureTypeParams returns a signature's own type parameters: the fresh
// clones for generic instantiations, none for erased instantiations, and the
// declared ones otherwise (checker Signature.typeParameters).
func (tr *TypeResolver) signatureTypeParams(s SigIndex) []TypeIndex {
	sig := tr.ta.Sigs[s]
	switch {
	case sig.Erased:
		return nil
	case sig.TPCount != 0:
		return tr.ta.listSpan(sig.TPStart, sig.TPCount)
	default:
		return tr.sigTypeParams(sig.Decl)
	}
}

// instantiateSignatureWithTypeArgs mirrors checker.getSignatureInstantiation:
// fill missing type arguments from defaults, then instantiate with
// eraseTypeParameters=true (the resulting signature is not generic).
func (tr *TypeResolver) instantiateSignatureWithTypeArgs(s SigIndex, typeArgs []TypeIndex) SigIndex {
	tps := tr.signatureTypeParams(s)
	filled := tr.fillMissingTypeArguments(typeArgs, tps)
	return tr.instantiateSignatureEx(s, tr.ta.NewArrayMapper(tps, filled), true)
}

func (tr *TypeResolver) instantiateSignatureEx(s SigIndex, m MapperIndex, erase bool) SigIndex {
	sig := tr.ta.Sigs[s] // copy
	var tpStart, tpCount uint32
	if tps := tr.signatureTypeParams(s); len(tps) != 0 && !erase {
		fresh := make([]TypeIndex, len(tps))
		for i, tp := range tps {
			fresh[i] = tr.ta.NewTypeParameter(tr.ta.Types[tp].Symbol)
		}
		m = tr.ta.CombineMappers(tr.ta.NewArrayMapper(tps, fresh), m)
		for i, tp := range tps {
			p := tr.ta.TypeParam(fresh[i])
			p.Target = tp
			p.Mapper = m
		}
		tpStart, tpCount = tr.ta.typeList(fresh)
	}
	params := slices.Clone(tr.ta.ParamLists[sig.ParamStart : sig.ParamStart+sig.ParamCount])
	for i, p := range params {
		params[i] = tr.instantiateSymbol(p, m)
	}
	start := uint32(len(tr.ta.ParamLists))
	tr.ta.ParamLists = append(tr.ta.ParamLists, params...)
	ns := SigIndex(len(tr.ta.Sigs))
	tr.ta.Sigs = append(tr.ta.Sigs, SignatureSoa{
		Flags:      sig.Flags & checker.SignatureFlagsPropagatingFlags,
		Decl:       sig.Decl,
		ParamStart: start,
		ParamCount: uint32(len(params)),
		ThisParam:  tr.instantiateSymbol(sig.ThisParam, m),
		MinArgs:    sig.MinArgs,
		Target:     s,
		Mapper:     m,
		TPStart:    tpStart,
		TPCount:    tpCount,
		Erased:     erase || sig.Erased,
	})
	return ns
}

func (tr *TypeResolver) instantiateIndexInfos(infos []IndexInfoSoa, m MapperIndex) []IndexInfoSoa {
	if len(infos) == 0 {
		return nil
	}
	out := make([]IndexInfoSoa, len(infos))
	for i, info := range infos {
		out[i] = IndexInfoSoa{Key: info.Key, Value: tr.InstantiateType(info.Value, m), IsReadonly: info.IsReadonly}
	}
	return out
}

// isNamedMember mirrors checker.isNamedMember: value symbols whose name is
// not reserved (\xFE-prefixed internal names other than well-known symbols
// and private identifiers).
func (tr *TypeResolver) isNamedMember(g GStrIndex, ref SymbolRef) bool {
	name := tr.ps.GString(g)
	if len(name) >= 2 && name[0] == '\xFE' && name[1] != '@' && name[1] != '#' {
		return false
	}
	return tr.ps.FlagsOf(ref)&ast.SymbolFlagsValue != 0
}

// ── member types (getTypeOfVariableOrParameterOrProperty subset) ───────────

// TypeOfMember computes a property/method member's type.
func (tr *TypeResolver) TypeOfMember(sym SymbolRef) TypeIndex {
	if t, ok := tr.memberTypes[sym]; ok {
		return t
	}
	t := tr.typeOfMemberWorker(sym)
	tr.memberTypes[sym] = t
	return t
}

func (tr *TypeResolver) typeOfMemberWorker(sym SymbolRef) TypeIndex {
	if info, ok := tr.instSyms[sym]; ok {
		// checker.getTypeOfInstantiatedSymbol: instantiate the target's type.
		return tr.InstantiateType(tr.typeOfTargetSymbol(info.target), info.mapper)
	}
	flags := tr.ps.FlagsOf(sym)
	if flags&ast.SymbolFlagsEnumMember != 0 {
		// getTypeOfEnumMember.
		return tr.declaredTypeOfEnumMember(sym)
	}
	if flags&ast.SymbolFlagsClass == 0 && flags&ast.SymbolFlagsEnum != 0 {
		// getTypeOfFuncClassEnumModule's anonymous-object arm (enum objects).
		return tr.typeOfFuncModule(sym)
	}
	if flags&(ast.SymbolFlagsVariable|ast.SymbolFlagsProperty) == 0 &&
		flags&(ast.SymbolFlagsClass|ast.SymbolFlagsEnum) == 0 &&
		flags&(ast.SymbolFlagsFunction|ast.SymbolFlagsMethod|ast.SymbolFlagsValueModule) != 0 {
		// getTypeOfFuncClassEnumModule: an anonymous type owned by the
		// function/method/namespace symbol (call signatures and exported
		// members materialize lazily in declaredMembersOf).
		return tr.typeOfFuncModule(sym)
	}
	decl := tr.ps.ValueDeclOf(sym)
	if decl.Node == 0 {
		return tr.ta.Unsupported("member:no-value-decl")
	}
	a := tr.fileArena(decl.Arena)
	switch a.Kind(decl.Node) {
	case ast.KindPropertySignature:
		p := a.AsPropertySignatureDeclaration(decl.Node)
		if p.Type == 0 {
			return tr.ta.Unsupported("member:no-annotation")
		}
		t := tr.TypeFromTypeNode(NodeRef{Arena: decl.Arena, Node: p.Type})
		if _, bad := tr.ta.IsUnsupported(t); bad {
			return t
		}
		optional := p.PostfixToken != 0 && a.Kind(p.PostfixToken) == ast.KindQuestionToken
		return tr.addOptionality(t, true, optional)
	case ast.KindVariableDeclaration:
		return tr.TypeOfVariable(sym)
	}
	return tr.ta.Unsupported("member:" + a.Kind(decl.Node).String())
}

// addOptionality mirrors checker.addOptionalityEx with
// exactOptionalPropertyTypes unset (undefinedOrMissingType == undefinedType).
func (tr *TypeResolver) addOptionality(t TypeIndex, isProperty bool, isOptional bool) TypeIndex {
	if !tr.strictNullChecks || !isOptional {
		return t
	}
	if t == tr.ta.UndefinedType {
		return t
	}
	if tr.ta.Flags(t)&checker.TypeFlagsUnion != 0 && tr.ta.UnionMembers(t)[0] == tr.ta.UndefinedType {
		return t
	}
	return tr.ta.GetUnionType([]TypeIndex{t, tr.ta.UndefinedType})
}

// ── signatures (getSignaturesOfSymbol / getSignatureFromDeclaration) ───────

func (tr *TypeResolver) signaturesOfSymbol(sym SymbolRef) []SigIndex {
	if sym.Sym == 0 {
		return nil
	}
	decls := tr.ps.DeclsOf(sym)
	var out []SigIndex
	for i, d := range decls {
		a := tr.fileArena(d.Arena)
		if !isFunctionLikeKind(a.Kind(d.Node)) {
			continue
		}
		// Overload-implementation elision (bodies can't occur in this slice's
		// declaration kinds, but keep the guard shape).
		if i > 0 && tr.declBody(d) != 0 {
			prev := decls[i-1]
			if prev.Arena == d.Arena && a.Parent(prev.Node) == a.Parent(d.Node) && a.Kind(prev.Node) == a.Kind(d.Node) &&
				a.Loc(d.Node).Pos() == a.Loc(prev.Node).End() {
				continue
			}
		}
		out = append(out, tr.signatureFromDeclaration(d))
	}
	return out
}

func isFunctionLikeKind(k ast.Kind) bool {
	switch k {
	case ast.KindMethodSignature, ast.KindCallSignature, ast.KindConstructSignature,
		ast.KindFunctionType, ast.KindConstructorType, ast.KindMethodDeclaration,
		ast.KindFunctionDeclaration, ast.KindFunctionExpression, ast.KindArrowFunction,
		ast.KindConstructor, ast.KindGetAccessor, ast.KindSetAccessor, ast.KindIndexSignature:
		return true
	}
	return false
}

// declParams returns the parameter list of a signature-bearing declaration.
func (tr *TypeResolver) declParams(d NodeRef) ListIndex {
	a := tr.fileArena(d.Arena)
	switch a.Kind(d.Node) {
	case ast.KindMethodSignature:
		return a.AsMethodSignatureDeclaration(d.Node).Parameters
	case ast.KindCallSignature:
		return a.AsCallSignatureDeclaration(d.Node).Parameters
	case ast.KindConstructSignature:
		return a.AsConstructSignatureDeclaration(d.Node).Parameters
	case ast.KindFunctionType:
		return a.AsFunctionTypeNode(d.Node).Parameters
	case ast.KindConstructorType:
		return a.AsConstructorTypeNode(d.Node).Parameters
	case ast.KindIndexSignature:
		return a.AsIndexSignatureDeclaration(d.Node).Parameters
	case ast.KindFunctionDeclaration:
		return a.AsFunctionDeclaration(d.Node).Parameters
	case ast.KindMethodDeclaration:
		return a.AsMethodDeclaration(d.Node).Parameters
	}
	return 0
}

// declTypeParams / declReturnTypeNode / declBody: per-kind accessors for the
// slice's signature declarations.
func (tr *TypeResolver) declTypeParams(d NodeRef) ListIndex {
	a := tr.fileArena(d.Arena)
	switch a.Kind(d.Node) {
	case ast.KindMethodSignature:
		return a.AsMethodSignatureDeclaration(d.Node).TypeParameters
	case ast.KindCallSignature:
		return a.AsCallSignatureDeclaration(d.Node).TypeParameters
	case ast.KindConstructSignature:
		return a.AsConstructSignatureDeclaration(d.Node).TypeParameters
	case ast.KindFunctionType:
		return a.AsFunctionTypeNode(d.Node).TypeParameters
	case ast.KindConstructorType:
		return a.AsConstructorTypeNode(d.Node).TypeParameters
	case ast.KindFunctionDeclaration:
		return a.AsFunctionDeclaration(d.Node).TypeParameters
	case ast.KindMethodDeclaration:
		return a.AsMethodDeclaration(d.Node).TypeParameters
	case ast.KindFunctionExpression:
		return a.AsFunctionExpression(d.Node).TypeParameters
	case ast.KindArrowFunction:
		return a.AsArrowFunction(d.Node).TypeParameters
	}
	return 0
}

func (tr *TypeResolver) declReturnTypeNode(d NodeRef) NodeIndex {
	a := tr.fileArena(d.Arena)
	switch a.Kind(d.Node) {
	case ast.KindMethodSignature:
		return a.AsMethodSignatureDeclaration(d.Node).Type
	case ast.KindCallSignature:
		return a.AsCallSignatureDeclaration(d.Node).Type
	case ast.KindConstructSignature:
		return a.AsConstructSignatureDeclaration(d.Node).Type
	case ast.KindFunctionType:
		return a.AsFunctionTypeNode(d.Node).Type
	case ast.KindConstructorType:
		return a.AsConstructorTypeNode(d.Node).Type
	case ast.KindIndexSignature:
		return a.AsIndexSignatureDeclaration(d.Node).Type
	case ast.KindFunctionDeclaration:
		return a.AsFunctionDeclaration(d.Node).Type
	case ast.KindMethodDeclaration:
		return a.AsMethodDeclaration(d.Node).Type
	}
	return 0
}

func (tr *TypeResolver) declBody(d NodeRef) NodeIndex {
	a := tr.fileArena(d.Arena)
	switch a.Kind(d.Node) {
	case ast.KindFunctionDeclaration:
		return a.AsFunctionDeclaration(d.Node).Body
	case ast.KindMethodDeclaration:
		return a.AsMethodDeclaration(d.Node).Body
	}
	return 0
}

// signatureFromDeclaration mirrors checker.getSignatureFromDeclaration for
// the slice scope (no JS, no accessors, no constructor classes).
func (tr *TypeResolver) signatureFromDeclaration(d NodeRef) SigIndex {
	if s, ok := tr.sigOfDecl[d]; ok {
		return s
	}
	a := tr.fileArena(d.Arena)
	kind := a.Kind(d.Node)

	var flags checker.SignatureFlags
	var thisParam SymbolRef
	var params []SymbolRef
	minArgs := 0

	bf := tr.ps.Files[d.Arena]
	for i, pn := range a.ListNodes(tr.declParams(d)) {
		p := a.AsParameterDeclaration(pn)
		paramSym := SymbolRef{Arena: d.Arena, Sym: bf.Syms.NodeSymbols[pn]}
		isThis := i == 0 && a.Kind(p.Name) == ast.KindIdentifier &&
			a.String(a.AsIdentifier(p.Name).Text) == ast.InternalSymbolNameThis
		if isThis {
			thisParam = paramSym
		} else {
			params = append(params, paramSym)
		}
		if p.Type != 0 && a.Kind(p.Type) == ast.KindLiteralType {
			flags |= checker.SignatureFlagsHasLiteralTypes
		}
		optional := p.QuestionToken != 0 || p.Initializer != 0 || p.DotDotDotToken != 0
		if !optional {
			minArgs = len(params)
		}
		if p.DotDotDotToken != 0 {
			flags |= checker.SignatureFlagsHasRestParameter
		}
	}
	if kind == ast.KindConstructorType || kind == ast.KindConstructSignature {
		flags |= checker.SignatureFlagsConstruct
	}
	if kind == ast.KindConstructorType {
		a2 := a.AsConstructorTypeNode(d.Node)
		if a.ListModifierFlags(a2.Modifiers)&ast.ModifierFlagsAbstract != 0 {
			flags |= checker.SignatureFlagsAbstract
		}
	}

	start := uint32(len(tr.ta.ParamLists))
	tr.ta.ParamLists = append(tr.ta.ParamLists, params...)
	s := SigIndex(len(tr.ta.Sigs))
	tr.ta.Sigs = append(tr.ta.Sigs, SignatureSoa{
		Flags:      flags,
		Decl:       d,
		ParamStart: start,
		ParamCount: uint32(len(params)),
		ThisParam:  thisParam,
		MinArgs:    uint32(minArgs),
	})
	tr.sigOfDecl[d] = s
	return s
}

// ReturnTypeOfSignature resolves a signature's return type lazily: the
// annotation if present, any for body-less declarations (interface members,
// type nodes), Unsupported for body inference.
func (tr *TypeResolver) ReturnTypeOfSignature(s SigIndex) TypeIndex {
	if tr.ta.Sigs[s].Return != 0 {
		return tr.ta.Sigs[s].Return
	}
	var t TypeIndex
	if target := tr.ta.Sigs[s].Target; target != 0 {
		// Instantiated signature: instantiate the target's return type.
		t = tr.InstantiateType(tr.ReturnTypeOfSignature(target), tr.ta.Sigs[s].Mapper)
	} else if d := tr.ta.Sigs[s].Decl; true {
		if rt := tr.declReturnTypeNode(d); rt != 0 {
			t = tr.TypeFromTypeNode(NodeRef{Arena: d.Arena, Node: rt})
		} else if tr.declBody(d) == 0 {
			t = tr.ta.AnyType
		} else {
			t = tr.ta.Unsupported("return-inference")
		}
	}
	tr.ta.Sigs[s].Return = t
	return t
}

// TypeOfParameter resolves a parameter symbol's type: annotation, or any.
func (tr *TypeResolver) TypeOfParameter(sym SymbolRef) TypeIndex {
	if t, ok := tr.memberTypes[sym]; ok {
		return t
	}
	t := tr.typeOfParameterWorker(sym)
	tr.memberTypes[sym] = t
	return t
}

// typeOfTargetSymbol routes an instantiation target to the right resolver
// by its declaration kind.
func (tr *TypeResolver) typeOfTargetSymbol(sym SymbolRef) TypeIndex {
	decl := tr.ps.ValueDeclOf(sym)
	if decl.Node != 0 && tr.ps.kindOf(decl) == ast.KindParameter {
		return tr.TypeOfParameter(sym)
	}
	return tr.TypeOfMember(sym)
}

func (tr *TypeResolver) typeOfParameterWorker(sym SymbolRef) TypeIndex {
	if info, ok := tr.instSyms[sym]; ok {
		return tr.InstantiateType(tr.typeOfTargetSymbol(info.target), info.mapper)
	}
	decl := tr.ps.ValueDeclOf(sym)
	if decl.Node == 0 {
		return tr.ta.Unsupported("param:no-decl")
	}
	a := tr.fileArena(decl.Arena)
	if a.Kind(decl.Node) != ast.KindParameter {
		return tr.ta.Unsupported("param:" + a.Kind(decl.Node).String())
	}
	p := a.AsParameterDeclaration(decl.Node)
	if p.Type == 0 {
		if p.DotDotDotToken != 0 {
			return tr.ta.Unsupported("param:untyped-rest")
		}
		if p.Initializer != 0 {
			// Unannotated initialized parameters infer the widened
			// initializer type (getTypeForVariableLikeDeclaration).
			init := tr.typeOfExpression(NodeRef{Arena: decl.Arena, Node: p.Initializer})
			if _, bad := tr.ta.IsUnsupported(init); bad {
				return init
			}
			if init == tr.ta.NullType || init == tr.ta.UndefinedType {
				return tr.ta.Unsupported("param:nullish-init")
			}
			return tr.addOptionality(tr.ta.GetWidenedLiteralType(init), false, p.QuestionToken != 0)
		}
		return tr.addOptionality(tr.ta.AnyType, false, p.QuestionToken != 0)
	}
	t := tr.TypeFromTypeNode(NodeRef{Arena: decl.Arena, Node: p.Type})
	if _, bad := tr.ta.IsUnsupported(t); bad {
		return t
	}
	// isOptionalDeclaration: only the question token adds undefined; an
	// initializer makes the parameter optional for calls but does not widen
	// its declared type.
	return tr.addOptionality(t, false, p.QuestionToken != 0)
}

// ── index infos (getIndexInfosOfIndexSymbol subset) ────────────────────────

func (tr *TypeResolver) indexInfosOfSymbol(sym SymbolRef) []IndexInfoSoa {
	indexSym := tr.ps.lookupHandle(tr.ps.membersOf(sym), tr.ps.Intern(ast.InternalSymbolNameIndex))
	if indexSym.Sym == 0 {
		return nil
	}
	var infos []IndexInfoSoa
	for _, d := range tr.ps.DeclsOf(indexSym) {
		a := tr.fileArena(d.Arena)
		if a.Kind(d.Node) != ast.KindIndexSignature {
			continue
		}
		sig := a.AsIndexSignatureDeclaration(d.Node)
		paramNodes := a.ListNodes(sig.Parameters)
		if len(paramNodes) != 1 {
			continue
		}
		p := a.AsParameterDeclaration(paramNodes[0])
		if p.Type == 0 {
			continue
		}
		valueType := tr.ta.AnyType
		if sig.Type != 0 {
			valueType = tr.TypeFromTypeNode(NodeRef{Arena: d.Arena, Node: sig.Type})
		}
		readonly := a.ListModifierFlags(sig.Modifiers)&ast.ModifierFlagsReadonly != 0
		keyType := tr.TypeFromTypeNode(NodeRef{Arena: d.Arena, Node: p.Type})
		tr.forEachType(keyType, func(kt TypeIndex) {
			if !tr.isValidIndexKeyType(kt) || findIndexInfoSoa(infos, kt) {
				return
			}
			infos = append(infos, IndexInfoSoa{Key: kt, Value: valueType, IsReadonly: readonly})
		})
	}
	return infos
}

func (tr *TypeResolver) forEachType(t TypeIndex, f func(TypeIndex)) {
	if tr.ta.Flags(t)&checker.TypeFlagsUnion != 0 {
		for _, m := range tr.ta.UnionMembers(t) {
			f(m)
		}
		return
	}
	f(t)
}

func (tr *TypeResolver) isValidIndexKeyType(t TypeIndex) bool {
	return tr.ta.Flags(t)&(checker.TypeFlagsString|checker.TypeFlagsNumber|checker.TypeFlagsESSymbol) != 0
}

func findIndexInfoSoa(infos []IndexInfoSoa, key TypeIndex) bool {
	for _, info := range infos {
		if info.Key == key {
			return true
		}
	}
	return false
}
