package astsoa

import (
	"fmt"

	"github.com/microsoft/typescript-go/internal/ast"
	"github.com/microsoft/typescript-go/internal/checker"
	"github.com/microsoft/typescript-go/internal/core"
	"github.com/microsoft/typescript-go/internal/jsnum"
)

// TypeResolver computes types from type nodes and variable symbols over the
// arena representation — the first vertical slice of the checker port. Out
// of scope constructs resolve to interned Unsupported markers, which the
// lockstep tests count as skips.
type TypeResolver struct {
	// exprChecker is ExprChecker.CheckExpression once attached; nil keeps
	// the literal-only fallback (pre-expression-slice consumers).
	exprChecker func(NodeRef) TypeIndex

	ps      *ProgramSymbols
	ta      *TypeArena
	options *core.CompilerOptions

	resolvers []*NameResolver // by ArenaId
	typeNodes map[NodeRef]TypeIndex
	aliases   map[SymbolRef]TypeIndex
	resolving map[SymbolRef]bool
	vars      map[SymbolRef]TypeIndex

	// Declared/object type state (second slice).
	declared    map[SymbolRef]TypeIndex
	memberTypes map[SymbolRef]TypeIndex
	sigOfDecl   map[NodeRef]SigIndex
	emptyObject TypeIndex

	// Expression-checking state (checkExpression slice).
	funcModuleTypes map[SymbolRef]TypeIndex

	// Generics state (third slice).
	declaredTP     map[SymbolRef]TypeIndex
	outerTPs       map[NodeRef][]TypeIndex
	instSyms       map[SymbolRef]symInst
	instSymCache   map[symInstKey]SymbolRef
	resolvingBases map[TypeIndex]bool
	lateBound      map[NodeRef]SymbolRef // late-bound member per declaration
	lateByName     map[lateKey]SymbolRef // same-name late members merge
	tpDefaults     map[TypeIndex]TypeIndex // type parameter defaults (resolvedDefault)
	instDepth      int

	// Enum state (enum slice): member values by member declaration, computed
	// once per enum declaration (checker's enumMemberLinks/NodeCheckFlags).
	enumValues     map[NodeRef]evalValue
	enumValuesDone map[NodeRef]bool

	strictNullChecks bool
}

func NewTypeResolver(ps *ProgramSymbols, options *core.CompilerOptions) *TypeResolver {
	ta := NewTypeArena(ps)
	ta.strictNullChecks = options.GetStrictOptionValue(options.StrictNullChecks)
	tr := &TypeResolver{
		ps:               ps,
		ta:               ta,
		options:          options,
		resolvers:        make([]*NameResolver, len(ps.Files)),
		typeNodes:        make(map[NodeRef]TypeIndex),
		aliases:          make(map[SymbolRef]TypeIndex),
		resolving:        make(map[SymbolRef]bool),
		vars:             make(map[SymbolRef]TypeIndex),
		declared:         make(map[SymbolRef]TypeIndex),
		memberTypes:      make(map[SymbolRef]TypeIndex),
		sigOfDecl:        make(map[NodeRef]SigIndex),
		funcModuleTypes:  make(map[SymbolRef]TypeIndex),
		declaredTP:       make(map[SymbolRef]TypeIndex),
		outerTPs:         make(map[NodeRef][]TypeIndex),
		instSyms:         make(map[SymbolRef]symInst),
		instSymCache:     make(map[symInstKey]SymbolRef),
		resolvingBases:   make(map[TypeIndex]bool),
		lateBound:        make(map[NodeRef]SymbolRef),
		lateByName:       make(map[lateKey]SymbolRef),
		tpDefaults:       make(map[TypeIndex]TypeIndex),
		enumValues:       make(map[NodeRef]evalValue),
		enumValuesDone:   make(map[NodeRef]bool),
		strictNullChecks: options.GetStrictOptionValue(options.StrictNullChecks),
	}
	ps.LocalResolver = tr.resolver // export-specifier targets (alias.go)
	ta.enumBase = tr.declaredTypeOfEnum
	return tr
}

func (tr *TypeResolver) Arena() *TypeArena { return tr.ta }

func (tr *TypeResolver) fileArena(aid ArenaId) *Arena { return tr.ps.Files[aid].Arena }

func (tr *TypeResolver) resolver(aid ArenaId) *NameResolver {
	if tr.resolvers[aid] == nil {
		tr.resolvers[aid] = NewProgramNameResolver(tr.ps, aid, tr.options)
	}
	return tr.resolvers[aid]
}

// ── type nodes (checker.getTypeFromTypeNodeWorker subset) ──────────────────

// TypeFromTypeNode resolves a type node to a type, caching per node like
// the checker's typeNodeLinks.resolvedType.
func (tr *TypeResolver) TypeFromTypeNode(nr NodeRef) TypeIndex {
	if t, ok := tr.typeNodes[nr]; ok {
		return t
	}
	t := tr.typeFromTypeNodeWorker(nr)
	tr.typeNodes[nr] = t
	return t
}

func (tr *TypeResolver) typeFromTypeNodeWorker(nr NodeRef) TypeIndex {
	a := tr.fileArena(nr.Arena)
	ta := tr.ta
	switch a.Kind(nr.Node) {
	case ast.KindAnyKeyword:
		return ta.AnyType
	case ast.KindUnknownKeyword:
		return ta.UnknownType
	case ast.KindStringKeyword:
		return ta.StringType
	case ast.KindNumberKeyword:
		return ta.NumberType
	case ast.KindBigIntKeyword:
		return ta.BigintType
	case ast.KindBooleanKeyword:
		return ta.BooleanType
	case ast.KindSymbolKeyword:
		return ta.ESSymbolType
	case ast.KindVoidKeyword:
		return ta.VoidType
	case ast.KindUndefinedKeyword:
		return ta.UndefinedType
	case ast.KindNullKeyword:
		return ta.NullType
	case ast.KindNeverKeyword:
		return ta.NeverType
	case ast.KindObjectKeyword:
		return ta.NonPrimitiveType
	case ast.KindTypeOperator:
		op := a.AsTypeOperatorNode(nr.Node)
		if op.Operator == ast.KindUniqueKeyword && a.Kind(op.Type) == ast.KindSymbolKeyword {
			return tr.esSymbolLikeTypeForNode(NodeRef{Arena: nr.Arena, Node: a.Parent(nr.Node)})
		}
		if op.Operator == ast.KindReadonlyKeyword && a.Kind(op.Type) == ast.KindArrayType {
			// getTypeFromTypeNode delegates to the operand; the readonly
			// operator selects globalReadonlyArrayType inside the array arm.
			return tr.typeFromArrayTypeNode(NodeRef{Arena: nr.Arena, Node: op.Type}, true)
		}
		return ta.Unsupported("typenode:" + a.Kind(nr.Node).String())
	case ast.KindArrayType:
		return tr.typeFromArrayTypeNode(nr, false)
	case ast.KindLiteralType:
		lit := a.AsLiteralTypeNode(nr.Node).Literal
		if a.Kind(lit) == ast.KindNullKeyword {
			return ta.NullType
		}
		expr := tr.typeOfExpression(NodeRef{Arena: nr.Arena, Node: lit})
		if _, bad := ta.IsUnsupported(expr); bad {
			return expr
		}
		return ta.GetRegularTypeOfLiteralType(expr)
	case ast.KindUnionType:
		members := a.ListNodes(a.AsUnionTypeNode(nr.Node).Types)
		types := make([]TypeIndex, len(members))
		for i, m := range members {
			types[i] = tr.TypeFromTypeNode(NodeRef{Arena: nr.Arena, Node: m})
			if _, bad := ta.IsUnsupported(types[i]); bad {
				return types[i]
			}
		}
		return ta.GetUnionType(types)
	case ast.KindParenthesizedType:
		return tr.TypeFromTypeNode(NodeRef{Arena: nr.Arena, Node: a.AsParenthesizedTypeNode(nr.Node).Type})
	case ast.KindThisType:
		// getTypeFromThisTypeNode: the this-type of the enclosing interface.
		for n := a.Parent(nr.Node); n != 0; n = a.Parent(n) {
			if a.Kind(n) != ast.KindInterfaceDeclaration {
				continue
			}
			sym := tr.nodeSymbol(NodeRef{Arena: nr.Arena, Node: n})
			if sym.Sym == 0 {
				break
			}
			it := tr.DeclaredTypeOfInterface(sym)
			if _, bad := ta.IsUnsupported(it); bad {
				return it
			}
			if this := ta.Object(it).ThisType; this != 0 {
				return this
			}
			break
		}
		return ta.Unsupported("this-outside-interface")
	case ast.KindTypeReference:
		return tr.typeFromTypeReference(nr)
	case ast.KindExpressionWithTypeArguments:
		// Heritage clause elements (getTypeFromTypeNode routes these the
		// same way as type references).
		return tr.typeFromExpressionWithTypeArguments(nr)
	case ast.KindTypeLiteral, ast.KindFunctionType, ast.KindConstructorType:
		return tr.typeOfObjectNode(nr)
	}
	return ta.Unsupported("typenode:" + a.Kind(nr.Node).String())
}

func (tr *TypeResolver) typeFromExpressionWithTypeArguments(nr NodeRef) TypeIndex {
	a := tr.fileArena(nr.Arena)
	e := a.AsExpressionWithTypeArguments(nr.Node)
	if a.Kind(e.Expression) != ast.KindIdentifier {
		return tr.ta.Unsupported("heritage-qualified")
	}
	sym := tr.resolveBaseSymbol(nr.Arena, e.Expression)
	if sym.Sym == 0 {
		return tr.ta.Unsupported("unresolved-ref")
	}
	return tr.referencedType(sym, nr, tr.argNodeRefs(nr.Arena, e.TypeArguments))
}

func (tr *TypeResolver) argNodeRefs(aid ArenaId, args ListIndex) []NodeRef {
	a := tr.fileArena(aid)
	nodes := a.ListNodes(args)
	if len(nodes) == 0 {
		return nil
	}
	out := make([]NodeRef, len(nodes))
	for i, n := range nodes {
		out[i] = NodeRef{Arena: aid, Node: n}
	}
	return out
}

func (tr *TypeResolver) typeFromTypeReference(nr NodeRef) TypeIndex {
	a := tr.fileArena(nr.Arena)
	ref := a.AsTypeReferenceNode(nr.Node)
	// resolveTypeReferenceName: resolveEntityName with the Type meaning
	// (identifiers and qualified names both; the alias-chain tail lives in
	// resolveEntityNameRef).
	sym := tr.resolveEntityNameRef(NodeRef{Arena: nr.Arena, Node: ref.TypeName}, ast.SymbolFlagsType)
	if sym.Sym == 0 {
		return tr.ta.Unsupported("unresolved-ref")
	}
	return tr.referencedType(sym, nr, tr.argNodeRefs(nr.Arena, ref.TypeArguments))
}

// referencedType mirrors checker.getTypeReferenceType.
func (tr *TypeResolver) referencedType(sym SymbolRef, nr NodeRef, argNodes []NodeRef) TypeIndex {
	flags := tr.ps.FlagsOf(sym)
	switch {
	case flags&ast.SymbolFlagsAlias != 0:
		return tr.ta.Unsupported("import-alias")
	case flags&ast.SymbolFlagsClass != 0:
		return tr.ta.Unsupported("class-declared-type")
	case flags&ast.SymbolFlagsInterface != 0:
		return tr.interfaceReference(sym, nr, argNodes)
	case flags&ast.SymbolFlagsTypeAlias != 0:
		if len(argNodes) != 0 {
			return tr.ta.Unsupported("generic-alias")
		}
		return tr.declaredTypeOfAlias(sym)
	case flags&ast.SymbolFlagsTypeParameter != 0:
		if len(argNodes) != 0 {
			return tr.ta.Unsupported("type-arg-count")
		}
		// tryGetDeclaredTypeOfSymbol + getRegularTypeOfLiteralType.
		return tr.ta.GetRegularTypeOfLiteralType(tr.DeclaredTypeOfTypeParameter(sym))
	case flags&ast.SymbolFlagsEnum != 0:
		// The "named type that cannot be generic" arm: declared type,
		// regularized (checkNoTypeArguments diagnoses; args still resolve to
		// the enum in the oracle, so extra args do not change the type).
		return tr.ta.GetRegularTypeOfLiteralType(tr.declaredTypeOfEnum(sym))
	case flags&ast.SymbolFlagsEnumMember != 0:
		return tr.ta.GetRegularTypeOfLiteralType(tr.declaredTypeOfEnumMember(sym))
	}
	return tr.ta.Unsupported("ref-flags:" + fmt.Sprint(uint32(flags)))
}

// propModifierFlags returns a property declaration's modifier flags.
func propModifierFlags(a *Arena, node NodeIndex) ast.ModifierFlags {
	switch a.Kind(node) {
	case ast.KindPropertySignature:
		return a.ListModifierFlags(a.AsPropertySignatureDeclaration(node).Modifiers)
	case ast.KindPropertyDeclaration:
		return a.ListModifierFlags(a.AsPropertyDeclaration(node).Modifiers)
	}
	return 0
}

// esSymbolLikeTypeForNode mirrors checker.getESSymbolLikeTypeForNode: a
// per-declaring-symbol `unique symbol` type on valid declarations (const
// variable, readonly property), the plain symbol type otherwise.
func (tr *TypeResolver) esSymbolLikeTypeForNode(decl NodeRef) TypeIndex {
	a := tr.fileArena(decl.Arena)
	for a.Kind(decl.Node) == ast.KindParenthesizedType {
		decl = NodeRef{Arena: decl.Arena, Node: a.Parent(decl.Node)}
	}
	valid := false
	switch a.Kind(decl.Node) {
	case ast.KindVariableDeclaration:
		valid = tr.isConstDeclaration(decl) && a.Kind(a.AsVariableDeclaration(decl.Node).Name) == ast.KindIdentifier
	case ast.KindPropertyDeclaration:
		flags := propModifierFlags(a, decl.Node)
		valid = flags&ast.ModifierFlagsReadonly != 0 && flags&ast.ModifierFlagsStatic != 0
	case ast.KindPropertySignature:
		valid = propModifierFlags(a, decl.Node)&ast.ModifierFlagsReadonly != 0
	}
	if !valid {
		return tr.ta.ESSymbolType
	}
	sym := tr.ps.Files[decl.Arena].Syms.NodeSymbols[decl.Node]
	if sym == 0 {
		return tr.ta.ESSymbolType
	}
	return tr.ta.GetUniqueESSymbolType(tr.ps.getMerged(SymbolRef{Arena: decl.Arena, Sym: sym}))
}

// declaredTypeOfAlias mirrors checker.getDeclaredTypeOfTypeAlias for
// non-generic aliases (typeAliasLinks caching plus a circularity guard).
func (tr *TypeResolver) declaredTypeOfAlias(sym SymbolRef) TypeIndex {
	if t, ok := tr.aliases[sym]; ok {
		return t
	}
	if tr.resolving[sym] {
		return tr.ta.Unsupported("alias-cycle")
	}
	tr.resolving[sym] = true
	defer delete(tr.resolving, sym)

	t := tr.ta.Unsupported("alias-no-decl")
	for _, d := range tr.ps.DeclsOf(sym) {
		a := tr.fileArena(d.Arena)
		if k := a.Kind(d.Node); k == ast.KindTypeAliasDeclaration || k == ast.KindJSTypeAliasDeclaration {
			alias := a.AsTypeAliasDeclaration(d.Node)
			switch {
			case alias.TypeParameters != 0:
				t = tr.ta.Unsupported("generic-alias")
			case a.Kind(alias.Type) == ast.KindIntrinsicKeyword:
				// getDeclaredTypeOfTypeAlias's intrinsic-marker arm: only
				// BuiltinIteratorReturn is non-generic among the intrinsics.
				if tr.ps.NameOf(sym) == "BuiltinIteratorReturn" {
					if tr.options.GetStrictOptionValue(tr.options.StrictBuiltinIteratorReturn) {
						t = tr.ta.UndefinedType
					} else {
						t = tr.ta.AnyType
					}
				} else {
					t = tr.ta.Unsupported("intrinsic-alias")
				}
			default:
				t = tr.TypeFromTypeNode(NodeRef{Arena: d.Arena, Node: alias.Type})
			}
			break
		}
	}
	tr.aliases[sym] = t
	return t
}

// ── expressions (checkExpression literal subset) ───────────────────────────

// exprChecker, when attached (NewExprChecker), replaces the literal-only
// fallback below with the full expression checker — initializer types then
// include flow narrowing, mirroring getTypeOfExpression.
func (tr *TypeResolver) typeOfExpression(nr NodeRef) TypeIndex {
	if tr.exprChecker != nil {
		return tr.exprChecker(nr)
	}
	return tr.typeOfExpressionFallback(nr)
}

func (tr *TypeResolver) typeOfExpressionFallback(nr NodeRef) TypeIndex {
	a := tr.fileArena(nr.Arena)
	ta := tr.ta
	switch a.Kind(nr.Node) {
	case ast.KindNumericLiteral:
		text := a.String(a.AsNumericLiteral(nr.Node).Text)
		return ta.GetFreshTypeOfLiteralType(ta.GetNumberLiteralType(jsnum.FromString(text)))
	case ast.KindStringLiteral:
		return ta.GetFreshTypeOfLiteralType(ta.GetStringLiteralType(a.String(a.AsStringLiteral(nr.Node).Text)))
	case ast.KindNoSubstitutionTemplateLiteral:
		return ta.GetFreshTypeOfLiteralType(ta.GetStringLiteralType(a.String(a.AsNoSubstitutionTemplateLiteral(nr.Node).Text)))
	case ast.KindBigIntLiteral:
		text := a.String(a.AsBigIntLiteral(nr.Node).Text)
		v := jsnum.NewPseudoBigInt(jsnum.ParsePseudoBigInt(text), false)
		return ta.GetFreshTypeOfLiteralType(ta.GetBigIntLiteralType(v))
	case ast.KindTrueKeyword:
		return ta.TrueType
	case ast.KindFalseKeyword:
		return ta.FalseType
	case ast.KindPrefixUnaryExpression:
		p := a.AsPrefixUnaryExpression(nr.Node)
		if p.Operator == ast.KindMinusToken {
			switch a.Kind(p.Operand) {
			case ast.KindNumericLiteral:
				text := a.String(a.AsNumericLiteral(p.Operand).Text)
				return ta.GetFreshTypeOfLiteralType(ta.GetNumberLiteralType(-jsnum.FromString(text)))
			case ast.KindBigIntLiteral:
				text := a.String(a.AsBigIntLiteral(p.Operand).Text)
				v := jsnum.NewPseudoBigInt(jsnum.ParsePseudoBigInt(text), true)
				return ta.GetFreshTypeOfLiteralType(ta.GetBigIntLiteralType(v))
			}
		}
		return ta.Unsupported("expr:prefix-" + p.Operator.String())
	case ast.KindParenthesizedExpression:
		return tr.typeOfExpressionFallback(NodeRef{Arena: nr.Arena, Node: a.AsParenthesizedExpression(nr.Node).Expression})
	}
	return ta.Unsupported("expr:" + a.Kind(nr.Node).String())
}

// ── variables (getTypeForVariableLikeDeclaration subset) ───────────────────

// TypeOfVariable computes the type of a variable declaration's symbol:
// annotation type if present, otherwise the widened initializer type
// (checker.widenTypeInferredFromInitializer semantics — const keeps the
// fresh literal, let/var widen).
func (tr *TypeResolver) TypeOfVariable(sym SymbolRef) TypeIndex {
	if t, ok := tr.vars[sym]; ok {
		return t
	}
	t := tr.typeOfVariableWorker(sym)
	tr.vars[sym] = t
	return t
}

func (tr *TypeResolver) typeOfVariableWorker(sym SymbolRef) TypeIndex {
	if tr.resolving[sym] {
		// checker reports a circularity error and falls back to anyType; the
		// port surfaces the site as a skip.
		return tr.ta.Unsupported("circular-init")
	}
	tr.resolving[sym] = true
	defer delete(tr.resolving, sym)
	decl := tr.ps.ValueDeclOf(sym)
	if decl.Arena == 0 {
		return tr.ta.Unsupported("no-value-decl")
	}
	a := tr.fileArena(decl.Arena)
	if a.Kind(decl.Node) != ast.KindVariableDeclaration {
		return tr.ta.Unsupported("decl:" + a.Kind(decl.Node).String())
	}
	v := a.AsVariableDeclaration(decl.Node)
	if v.Type != 0 {
		return tr.TypeFromTypeNode(NodeRef{Arena: decl.Arena, Node: v.Type})
	}
	if v.Initializer == 0 {
		return tr.ta.Unsupported("no-init")
	}
	init := tr.typeOfExpression(NodeRef{Arena: decl.Arena, Node: v.Initializer})
	if _, bad := tr.ta.IsUnsupported(init); bad {
		return init
	}
	if init == tr.ta.NullType || init == tr.ta.UndefinedType {
		return tr.ta.Unsupported("nullish-init")
	}
	if tr.isConstDeclaration(decl) {
		return init
	}
	return tr.ta.GetWidenedLiteralType(init)
}

// ── symbols (checker.getTypeOfSymbol dispatch) ─────────────────────────────

// TypeOfSymbol mirrors checker.getTypeOfSymbol for the ported scope:
// variables/parameters/properties by declaration kind, and the
// function/method/namespace arm of getTypeOfFuncClassEnumModule. Classes,
// enums, accessors, and aliases are declared out of scope.
func (tr *TypeResolver) TypeOfSymbol(sym SymbolRef) TypeIndex {
	if info, ok := tr.instSyms[sym]; ok {
		return tr.InstantiateType(tr.typeOfTargetSymbol(info.target), info.mapper)
	}
	flags := tr.ps.FlagsOf(sym)
	switch {
	case flags&ast.SymbolFlagsAccessor != 0:
		return tr.ta.Unsupported("symbol:accessor")
	case flags&(ast.SymbolFlagsVariable|ast.SymbolFlagsProperty) != 0:
		decl := tr.ps.ValueDeclOf(sym)
		if decl.Node == 0 {
			return tr.ta.Unsupported("symbol:no-value-decl")
		}
		switch tr.ps.kindOf(decl) {
		case ast.KindVariableDeclaration:
			return tr.TypeOfVariable(sym)
		case ast.KindParameter:
			return tr.TypeOfParameter(sym)
		case ast.KindPropertySignature:
			return tr.TypeOfMember(sym)
		}
		return tr.ta.Unsupported("symbol:decl-" + tr.ps.kindOf(decl).String())
	case flags&ast.SymbolFlagsClass != 0:
		// getTypeOfFuncClassEnumModule's class arm needs the base
		// constructor machinery.
		return tr.ta.Unsupported("symbol:class")
	case flags&ast.SymbolFlagsEnum != 0:
		// getTypeOfFuncClassEnumModule: enums take the same anonymous object
		// arm as functions and namespaces (members from exports).
		return tr.typeOfFuncModule(sym)
	case flags&(ast.SymbolFlagsFunction|ast.SymbolFlagsMethod|ast.SymbolFlagsValueModule) != 0:
		return tr.typeOfFuncModule(sym)
	case flags&ast.SymbolFlagsEnumMember != 0:
		// getTypeOfEnumMember: the member's declared (fresh literal) type.
		return tr.declaredTypeOfEnumMember(sym)
	case flags&ast.SymbolFlagsAlias != 0:
		return tr.typeOfAlias(sym)
	}
	return tr.ta.Unsupported("symbol:flags")
}

// typeOfAlias mirrors checker.getTypeOfAlias: the type of the alias target
// when it carries a value meaning, errorType otherwise (declared here).
func (tr *TypeResolver) typeOfAlias(sym SymbolRef) TypeIndex {
	target := tr.ps.ResolveAlias(sym)
	if target.Sym == 0 {
		return tr.ta.Unsupported("alias-unresolved")
	}
	target = tr.ps.getMerged(target)
	if tr.ps.SymbolFlagsWithAliases(target)&ast.SymbolFlagsValue == 0 {
		return tr.ta.Unsupported("alias-no-value") // oracle: errorType
	}
	return tr.TypeOfSymbol(target)
}

// typeOfFuncModule mirrors getTypeOfFuncClassEnumModuleWorker's non-class
// arm: an anonymous object type owned by the symbol (members materialize
// lazily from exports/declarations via declaredMembersOf).
func (tr *TypeResolver) typeOfFuncModule(sym SymbolRef) TypeIndex {
	if t, ok := tr.funcModuleTypes[sym]; ok {
		return t
	}
	t := tr.ta.NewObjectType(checker.ObjectFlagsAnonymous, sym)
	if tr.strictNullChecks && tr.ps.FlagsOf(sym)&ast.SymbolFlagsOptional != 0 {
		t = tr.addOptionality(t, true, true)
	}
	tr.funcModuleTypes[sym] = t
	return t
}

// isConstDeclaration mirrors getCombinedNodeFlags&NodeFlagsConstant for a
// variable declaration (the const bit lives on the VariableDeclarationList).
func (tr *TypeResolver) isConstDeclaration(decl NodeRef) bool {
	a := tr.fileArena(decl.Arena)
	list := a.Parent(decl.Node)
	if list == 0 || a.Kind(list) != ast.KindVariableDeclarationList {
		return false
	}
	return a.Flags(list)&ast.NodeFlagsConstant != 0
}
