package astsoa

import (
	"slices"

	"github.com/microsoft/typescript-go/internal/ast"
	"github.com/microsoft/typescript-go/internal/checker"
)

// This file is the second type-world slice: declared types of non-generic
// interfaces and anonymous object types (type literals, function /
// constructor type nodes, interface methods), with lazily materialized
// members mirroring the checker's resolveStructuredTypeMembers.

// ── declared types (checker.getDeclaredTypeOfClassOrInterface subset) ──────

// DeclaredTypeOfInterface returns the declared type of a non-generic,
// heritage-free, this-less interface symbol. The type is cached before
// members resolve, so recursive and mutually recursive interfaces terminate.
func (tr *TypeResolver) DeclaredTypeOfInterface(sym SymbolRef) TypeIndex {
	if t, ok := tr.declared[sym]; ok {
		return t
	}
	for _, d := range tr.ps.DeclsOf(sym) {
		a := tr.fileArena(d.Arena)
		if a.Kind(d.Node) != ast.KindInterfaceDeclaration {
			continue
		}
		decl := a.AsInterfaceDeclaration(d.Node)
		switch {
		case decl.TypeParameters != 0:
			t := tr.ta.Unsupported("generic-interface")
			tr.declared[sym] = t
			return t
		case decl.HeritageClauses != 0:
			t := tr.ta.Unsupported("heritage")
			tr.declared[sym] = t
			return t
		case a.Flags(d.Node)&ast.NodeFlagsContainsThis != 0:
			// The checker gives such interfaces a this-type and the
			// ObjectFlagsReference shape (isThislessInterface).
			t := tr.ta.Unsupported("this-interface")
			tr.declared[sym] = t
			return t
		}
	}
	t := tr.ta.NewObjectType(checker.ObjectFlagsInterface, sym)
	tr.declared[sym] = t
	return t
}

// typeOfObjectNode mirrors getTypeFromTypeLiteralOrFunctionOrConstructorTypeNode.
// The caller (TypeFromTypeNode) caches the result per node; the pre-cache
// here makes self-references through aliases terminate.
func (tr *TypeResolver) typeOfObjectNode(nr NodeRef) TypeIndex {
	sym := tr.nodeSymbol(nr)
	if sym.Sym == 0 || tr.membersEmpty(sym) && !tr.isAliasedTypeNode(nr) {
		return tr.emptyTypeLiteral()
	}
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

// isAliasedTypeNode mirrors getAliasSymbolForTypeNode's host walk.
func (tr *TypeResolver) isAliasedTypeNode(nr NodeRef) bool {
	a := tr.fileArena(nr.Arena)
	host := a.Parent(nr.Node)
	for host != 0 && (a.Kind(host) == ast.KindParenthesizedType ||
		a.Kind(host) == ast.KindTypeOperator && a.AsTypeOperatorNode(host).Operator == ast.KindReadonlyKeyword) {
		host = a.Parent(host)
	}
	if host == 0 {
		return false
	}
	k := a.Kind(host)
	return k == ast.KindTypeAliasDeclaration || k == ast.KindJSTypeAliasDeclaration
}

func (tr *TypeResolver) nodeSymbol(nr NodeRef) SymbolRef {
	bf := tr.ps.Files[nr.Arena]
	s := bf.Syms.NodeSymbols[nr.Node]
	if s == 0 {
		return SymbolRef{}
	}
	return tr.ps.getMerged(SymbolRef{Arena: nr.Arena, Sym: s})
}

func (tr *TypeResolver) membersEmpty(sym SymbolRef) bool {
	n := 0
	tr.handleEntries(tr.ps.membersOf(sym), func(GStrIndex, SymbolRef) { n++ })
	return n == 0
}

// handleEntries iterates a symbol table handle in name-sorted order (the
// underlying maps are unordered; sorting keeps arena output deterministic).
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
	sym := tr.ta.Types[t].Symbol
	if sym.Sym == 0 {
		return
	}
	flags := tr.ps.FlagsOf(sym)

	var props []SymbolRef
	var callSigs, ctorSigs []SigIndex
	var indexInfos []IndexInfoSoa

	if flags&(ast.SymbolFlagsFunction|ast.SymbolFlagsMethod) != 0 {
		// resolveAnonymousTypeMembers "combinations of function..." branch:
		// members come from exports (empty for interface methods), call
		// signatures from the symbol's own declarations.
		tr.handleEntries(tr.ps.exportsOf(sym), func(g GStrIndex, ref SymbolRef) {
			if tr.isNamedMember(g, ref) {
				props = append(props, ref)
			}
		})
		callSigs = tr.signaturesOfSymbol(sym)
	} else {
		members := tr.ps.membersOf(sym)
		tr.handleEntries(members, func(g GStrIndex, ref SymbolRef) {
			if tr.isNamedMember(g, ref) {
				props = append(props, ref)
			}
		})
		callSigs = tr.signaturesOfSymbol(tr.ps.lookupHandle(members, tr.ps.Intern(ast.InternalSymbolNameCall)))
		ctorSigs = tr.signaturesOfSymbol(tr.ps.lookupHandle(members, tr.ps.Intern(ast.InternalSymbolNameNew)))
		indexInfos = tr.indexInfosOfSymbol(sym)
	}

	// Write the spans, re-fetching the payload after any slab appends.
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
	flags := tr.ps.FlagsOf(sym)
	if flags&ast.SymbolFlagsMethod != 0 {
		// getTypeOfFuncClassEnumModule: an anonymous type owned by the
		// method symbol whose call signatures are the declarations.
		t := tr.ta.NewObjectType(checker.ObjectFlagsAnonymous, sym)
		return tr.addOptionality(t, true, flags&ast.SymbolFlagsOptional != 0)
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
	d := tr.ta.Sigs[s].Decl
	var t TypeIndex
	if rt := tr.declReturnTypeNode(d); rt != 0 {
		t = tr.TypeFromTypeNode(NodeRef{Arena: d.Arena, Node: rt})
	} else if tr.declBody(d) == 0 {
		t = tr.ta.AnyType
	} else {
		t = tr.ta.Unsupported("return-inference")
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

func (tr *TypeResolver) typeOfParameterWorker(sym SymbolRef) TypeIndex {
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
		return tr.addOptionality(tr.ta.AnyType, false, p.QuestionToken != 0)
	}
	t := tr.TypeFromTypeNode(NodeRef{Arena: decl.Arena, Node: p.Type})
	if _, bad := tr.ta.IsUnsupported(t); bad {
		return t
	}
	return tr.addOptionality(t, false, p.QuestionToken != 0 || p.Initializer != 0)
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
