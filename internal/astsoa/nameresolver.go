package astsoa

import (
	"github.com/microsoft/typescript-go/internal/ast"
	"github.com/microsoft/typescript-go/internal/core"
)

// NameResolver is the arena port of binder.NameResolver's core resolution
// algorithm. Structure mirrors internal/binder/nameresolver.go. With a
// ProgramSymbols attached (NewProgramNameResolver) it also applies the
// checker's merged-symbol redirect at each table lookup and falls back to
// the global symbol table, mirroring checker.getSymbol/createNameResolver.
//
// Scope limits (report-relevant):
//   - Diagnostics and the checker callbacks (Error, SymbolReferenced,
//     OnPropertyWithInvalidInitializer, On*ResolvedSymbol) are not ported;
//     with a nil nameNotFoundMessage the oracle's return value is unaffected
//     by them, so lockstep on return values is exact.
//   - The alias-target fallback in checker.getSymbol (returning an alias
//     whose *target's* flags match the meaning) is ported when a
//     ProgramSymbols is attached (see alias.go); single-file resolvers
//     still skip it.
//   - The JS require-call fallback (RequireSymbol) is not ported.
type NameResolver struct {
	b       *Binder // predicate/helper reuse; no bind state is touched
	options *core.CompilerOptions

	ps  *ProgramSymbols
	aid ArenaId

	nameArguments StrIndex
	nameConst     StrIndex

	// ArgumentsSymbol is the sentinel returned for `arguments` inside
	// functions (the oracle synthesizes a transient symbol).
	ArgumentsSymbol SymbolIndex
}

const argumentsSymbolSentinel = ^SymbolIndex(0)

// ArgumentsRef is the cross-arena sentinel for the `arguments` symbol.
var ArgumentsRef = SymbolRef{Arena: ^ArenaId(0), Sym: argumentsSymbolSentinel}

// NewNameResolver builds a per-file resolver over a bound arena (no globals).
func NewNameResolver(a *Arena, sa *SymbolArena, opts BindOptions, options *core.CompilerOptions) *NameResolver {
	return newNameResolver(a, sa, opts, options, nil, 1)
}

// NewProgramNameResolver builds a resolver for one file of a program, with
// merged-symbol redirects and the global symbol table.
func NewProgramNameResolver(ps *ProgramSymbols, aid ArenaId, options *core.CompilerOptions) *NameResolver {
	f := ps.Files[aid]
	return newNameResolver(f.Arena, f.Syms, f.Opts, options, ps, aid)
}

func newNameResolver(a *Arena, sa *SymbolArena, opts BindOptions, options *core.CompilerOptions, ps *ProgramSymbols, aid ArenaId) *NameResolver {
	b := &Binder{a: a, sa: sa, fa: sa.Flow, root: 1, opts: opts}
	// The resolver reuses Binder helpers; interned names they consult must be
	// populated on the shell too.
	b.nameDefault = a.Intern(ast.InternalSymbolNameDefault)
	b.nameMissing = a.Intern(ast.InternalSymbolNameMissing)
	return &NameResolver{
		b:               b,
		options:         options,
		ps:              ps,
		aid:             aid,
		nameArguments:   a.Intern("arguments"),
		nameConst:       a.Intern("const"),
		ArgumentsSymbol: argumentsSymbolSentinel,
	}
}

// Resolve is the per-file API (no globals): returns a SymbolIndex in this
// file's arena, or the ArgumentsSymbol sentinel.
func (r *NameResolver) Resolve(location NodeIndex, name StrIndex, meaning ast.SymbolFlags) SymbolIndex {
	ref := r.ResolveRef(location, name, meaning)
	if ref == ArgumentsRef {
		return argumentsSymbolSentinel
	}
	return ref.Sym
}

// ResolveRef mirrors (*binder.NameResolver).Resolve with nameNotFoundMessage
// nil and excludeGlobals = (r.ps == nil).
func (r *NameResolver) ResolveRef(location NodeIndex, name StrIndex, meaning ast.SymbolFlags) SymbolRef {
	b := r.b
	a := b.a
	var result SymbolRef
	var lastLocation NodeIndex
	nameIsConst := name == r.nameConst
loop:
	for location != 0 {
		if nameIsConst && r.isConstAssertion(location) {
			return SymbolRef{}
		}
		if (a.Kind(location) == ast.KindModuleDeclaration || a.Kind(location) == ast.KindEnumDeclaration) &&
			lastLocation != 0 && b.nameOfDeclaration(location) == lastLocation {
			// If lastLocation is the name of a namespace or enum, skip the parent since it will have is own locals that could
			// conflict.
			lastLocation = location
			location = a.Parent(location)
		}
		locals := b.sa.LocalsOf(location)
		// Locals of a source file are not in scope (because they get merged into the global symbol table)
		if locals != 0 && !r.isGlobalSourceFile(location) {
			result = r.lookup(locals, name, meaning)
			if result.Sym != 0 {
				useResult := true
				if b.isFunctionLikeKind(a.Kind(location)) && lastLocation != 0 && lastLocation != r.bodyOf(location) {
					// symbol lookup restrictions for function-like declarations (see the original for the full rationale)
					resultFlags := r.refFlags(result)
					if meaning&resultFlags&ast.SymbolFlagsType != 0 {
						useResult = resultFlags&ast.SymbolFlagsTypeParameter != 0 &&
							(a.Flags(lastLocation)&ast.NodeFlagsSynthesized != 0 ||
								lastLocation == r.typeOf(location) ||
								a.Kind(lastLocation) == ast.KindParameter ||
								a.Kind(lastLocation) == ast.KindJSDocParameterTag ||
								a.Kind(lastLocation) == ast.KindJSDocReturnTag ||
								a.Kind(lastLocation) == ast.KindTypeParameter)
					}
					if meaning&resultFlags&ast.SymbolFlagsVariable != 0 {
						// expression inside parameter will lookup as normal variable scope when targeting es2015+
						if r.useOuterVariableScopeInParameter(result, location, lastLocation) {
							useResult = false
						} else if resultFlags&ast.SymbolFlagsFunctionScopedVariable != 0 {
							// parameters are visible only inside function body, parameter list and return type
							useResult = a.Kind(lastLocation) == ast.KindParameter ||
								a.Flags(lastLocation)&ast.NodeFlagsSynthesized != 0 ||
								lastLocation == r.typeOf(location) && r.findAncestorParameterRef(r.refValueDecl(result))
						}
					}
				} else if a.Kind(location) == ast.KindConditionalType {
					// A type parameter declared using 'infer T' in a conditional type is visible only in
					// the true branch of the conditional type.
					useResult = lastLocation == a.AsConditionalTypeNode(location).TrueType
				}
				if useResult {
					break loop
				}
				result = SymbolRef{}
			}
		}
		switch a.Kind(location) {
		case ast.KindSourceFile:
			if !(b.opts.IsExternalModule || b.opts.IsCommonJSModule) {
				break
			}
			fallthrough
		case ast.KindModuleDeclaration:
			moduleSymbol := b.symbolOf(location)
			if moduleSymbol == 0 {
				break
			}
			moduleExports := b.sa.Symbols[moduleSymbol].Exports
			if a.Kind(location) == ast.KindSourceFile ||
				(a.Kind(location) == ast.KindModuleDeclaration && a.Flags(location)&ast.NodeFlagsAmbient != 0 && !b.isGlobalScopeAugmentation(location)) {
				// It's an external module. First see if the module has an export default and if the local
				// name of that export default matches.
				if defaultSym := b.sa.Table(moduleExports)[b.nameDefault]; defaultSym != 0 {
					localSymbol := r.localSymbolForExportDefault(defaultSym)
					if localSymbol != 0 && b.sa.Symbols[defaultSym].Flags&meaning != 0 && b.sa.Symbols[localSymbol].Name == name {
						result = r.localRef(defaultSym)
						break loop
					}
				}
				// If the name we find is purely an export specifier, it is not actually considered in scope.
				moduleExport := b.sa.Table(moduleExports)[name]
				if moduleExport != 0 && b.sa.Symbols[moduleExport].Flags == ast.SymbolFlagsAlias &&
					(r.declarationOfKind(moduleExport, ast.KindExportSpecifier) != 0 || r.declarationOfKind(moduleExport, ast.KindNamespaceExport) != 0) {
					break
				}
			}
			if name != b.nameDefault {
				if result = r.lookup(moduleExports, name, meaning&ast.SymbolFlagsModuleMember); result.Sym != 0 {
					if a.Kind(location) == ast.KindSourceFile && b.opts.IsCommonJSModule && r.refFlags(result)&ast.SymbolFlagsType == 0 {
						result = SymbolRef{}
					} else {
						break loop
					}
				}
			}
		case ast.KindEnumDeclaration:
			enumSymbol := b.symbolOf(location)
			if enumSymbol == 0 {
				break
			}
			// isolatedModules cross-file diagnostic elided (return value unaffected).
			result = r.lookup(b.sa.Symbols[enumSymbol].Exports, name, meaning&ast.SymbolFlagsEnumMember)
			if result.Sym != 0 {
				break loop
			}
		case ast.KindPropertyDeclaration:
			// propertyWithInvalidInitializer bookkeeping only feeds the
			// OnPropertyWithInvalidInitializer diagnostic callback; with a nil
			// nameNotFoundMessage it never affects the result.
		case ast.KindClassDeclaration, ast.KindClassExpression, ast.KindInterfaceDeclaration:
			result = r.lookup(b.sa.Symbols[b.symbolOf(location)].Members, name, meaning&ast.SymbolFlagsType)
			if result.Sym != 0 {
				if !r.isTypeParameterSymbolDeclaredInContainerRef(result, location) {
					// ignore type parameters not declared in this container
					result = SymbolRef{}
					break
				}
				if lastLocation != 0 && b.isStatic(lastLocation) {
					// Static members cannot reference class type parameters (error elided).
					return SymbolRef{}
				}
				break loop
			}
			if a.Kind(location) == ast.KindClassExpression && meaning&ast.SymbolFlagsClass != 0 {
				className := a.AsClassExpression(location).Name
				if className != 0 && name == a.AsIdentifier(className).Text {
					result = r.localRef(b.symbolOf(location))
					break loop
				}
			}
		case ast.KindExpressionWithTypeArguments:
			if lastLocation == a.AsExpressionWithTypeArguments(location).Expression &&
				a.Kind(a.Parent(location)) == ast.KindHeritageClause &&
				a.AsHeritageClause(a.Parent(location)).Token == ast.KindExtendsKeyword {
				container := a.Parent(a.Parent(location))
				if k := a.Kind(container); k == ast.KindClassDeclaration || k == ast.KindClassExpression {
					if r.lookup(b.sa.Symbols[b.symbolOf(container)].Members, name, meaning&ast.SymbolFlagsType).Sym != 0 {
						// Base class expressions cannot reference class type parameters (error elided).
						return SymbolRef{}
					}
				}
			}
		case ast.KindComputedPropertyName:
			grandparent := a.Parent(a.Parent(location))
			if k := a.Kind(grandparent); k == ast.KindClassDeclaration || k == ast.KindClassExpression || k == ast.KindInterfaceDeclaration {
				if r.lookup(b.sa.Symbols[b.symbolOf(grandparent)].Members, name, meaning&ast.SymbolFlagsType).Sym != 0 {
					// A computed property name cannot reference a type parameter
					// from its containing type (error elided).
					return SymbolRef{}
				}
			}
		case ast.KindMethodDeclaration, ast.KindConstructor, ast.KindGetAccessor, ast.KindSetAccessor, ast.KindFunctionDeclaration:
			if meaning&ast.SymbolFlagsVariable != 0 && name == r.nameArguments {
				result = ArgumentsRef
				break loop
			}
		case ast.KindFunctionExpression:
			if meaning&ast.SymbolFlagsVariable != 0 && name == r.nameArguments {
				result = ArgumentsRef
				break loop
			}
			if meaning&ast.SymbolFlagsFunction != 0 {
				functionName := a.AsFunctionExpression(location).Name
				if functionName != 0 && name == a.AsIdentifier(functionName).Text {
					result = r.localRef(b.symbolOf(location))
					break loop
				}
			}
		case ast.KindDecorator:
			// Decorators are resolved at the class declaration, not the
			// parameter or member.
			if parent := a.Parent(location); parent != 0 && a.Kind(parent) == ast.KindParameter {
				location = parent
			}
			if parent := a.Parent(location); parent != 0 && (r.isClassElement(parent) || a.Kind(parent) == ast.KindClassDeclaration) {
				location = parent
			}
		case ast.KindInferType:
			if meaning&ast.SymbolFlagsTypeParameter != 0 {
				typeParameter := a.AsInferTypeNode(location).TypeParameter
				parameterName := a.AsTypeParameterDeclaration(typeParameter).Name
				if parameterName != 0 && name == a.AsIdentifier(parameterName).Text {
					result = r.localRef(b.symbolOf(typeParameter))
					break loop
				}
			}
		case ast.KindExportSpecifier:
			// External-module re-export: names in the specifier resolve in the
			// target module, so skip to the grandparent.
			if lastLocation != 0 && lastLocation == a.AsExportSpecifier(location).PropertyName &&
				a.AsExportDeclaration(a.Parent(a.Parent(location))).ModuleSpecifier != 0 {
				location = a.Parent(a.Parent(a.Parent(location)))
			}
		}
		// Self-reference and deferred-context bookkeeping feed the checker
		// callbacks only; elided.
		lastLocation = location
		location = a.Parent(location)
	}
	if result.Sym == 0 && r.ps != nil {
		result = r.lookupGlobals(name, meaning|ast.SymbolFlagsGlobalLookup)
	}
	// The JS require fallback is out of scope.
	return result
}

func (r *NameResolver) localRef(s SymbolIndex) SymbolRef {
	if s == 0 {
		return SymbolRef{}
	}
	return SymbolRef{r.aid, s}
}

// redirect applies the checker's merged-symbol mapping (getMergedSymbol).
func (r *NameResolver) redirect(ref SymbolRef) SymbolRef {
	if r.ps == nil {
		return ref
	}
	return r.ps.getMerged(ref)
}

func (r *NameResolver) refFlags(ref SymbolRef) ast.SymbolFlags {
	if ref == ArgumentsRef {
		return ast.SymbolFlagsProperty
	}
	if ref.Arena == r.aid {
		return r.b.sa.Symbols[ref.Sym].Flags
	}
	return r.ps.FlagsOf(ref)
}

// refValueDecl returns a result's value declaration; only used by paths that
// are per-file in practice (parameter scoping), so a foreign ref yields nil.
func (r *NameResolver) refValueDecl(ref SymbolRef) NodeIndex {
	if ref.Arena == r.aid {
		return r.b.sa.Symbols[ref.Sym].ValueDeclaration
	}
	return 0
}

// lookup ports checker.getSymbol over a per-file table: merged redirect, the
// flags check, and the alias-target fallback (match an alias whose target
// carries the requested meaning; see alias.go).
func (r *NameResolver) lookup(symbols TableIndex, name StrIndex, meaning ast.SymbolFlags) SymbolRef {
	if meaning != 0 {
		if symbol := r.b.sa.Table(symbols)[name]; symbol != 0 {
			ref := r.redirect(SymbolRef{r.aid, symbol})
			if r.refFlags(ref)&meaning != 0 {
				return ref
			}
			if r.ps != nil && r.refFlags(ref)&ast.SymbolFlagsAlias != 0 &&
				r.ps.SymbolFlagsWithAliases(ref)&meaning != 0 {
				return ref
			}
		}
	}
	return SymbolRef{}
}

func (r *NameResolver) lookupGlobals(name StrIndex, meaning ast.SymbolFlags) SymbolRef {
	if meaning == 0 {
		return SymbolRef{}
	}
	gname := r.ps.GStr(r.aid, name)
	ref := r.ps.getMerged(r.ps.table(r.ps.Globals)[gname])
	if ref.Sym != 0 {
		if r.ps.FlagsOf(ref)&meaning != 0 {
			return ref
		}
		if r.ps.FlagsOf(ref)&ast.SymbolFlagsAlias != 0 && r.ps.SymbolFlagsWithAliases(ref)&meaning != 0 {
			return ref
		}
	}
	return SymbolRef{}
}

func (r *NameResolver) isGlobalSourceFile(location NodeIndex) bool {
	return r.b.a.Kind(location) == ast.KindSourceFile && !(r.b.opts.IsExternalModule || r.b.opts.IsCommonJSModule)
}

// isConstAssertion ports ast.IsConstAssertion.
func (r *NameResolver) isConstAssertion(location NodeIndex) bool {
	a := r.b.a
	var typeNode NodeIndex
	switch a.Kind(location) {
	case ast.KindAsExpression:
		typeNode = a.AsAsExpression(location).Type
	case ast.KindTypeAssertionExpression:
		typeNode = a.AsTypeAssertion(location).Type
	default:
		return false
	}
	if a.Kind(typeNode) != ast.KindTypeReference {
		return false
	}
	ref := a.AsTypeReferenceNode(typeNode)
	return len(a.ListNodes(ref.TypeArguments)) == 0 &&
		a.Kind(ref.TypeName) == ast.KindIdentifier &&
		a.AsIdentifier(ref.TypeName).Text == r.nameConst
}

func (r *NameResolver) bodyOf(location NodeIndex) NodeIndex {
	body, _, _ := r.b.bodyAndAsteriskOf(location)
	return body
}

// typeOf returns the return-type annotation of function-like nodes.
func (r *NameResolver) typeOf(node NodeIndex) NodeIndex {
	a := r.b.a
	switch a.Kind(node) {
	case ast.KindFunctionDeclaration:
		return a.AsFunctionDeclaration(node).Type
	case ast.KindFunctionExpression:
		return a.AsFunctionExpression(node).Type
	case ast.KindArrowFunction:
		return a.AsArrowFunction(node).Type
	case ast.KindMethodDeclaration:
		return a.AsMethodDeclaration(node).Type
	case ast.KindMethodSignature:
		return a.AsMethodSignatureDeclaration(node).Type
	case ast.KindConstructor:
		return a.AsConstructorDeclaration(node).Type
	case ast.KindGetAccessor:
		return a.AsGetAccessorDeclaration(node).Type
	case ast.KindSetAccessor:
		return a.AsSetAccessorDeclaration(node).Type
	case ast.KindCallSignature:
		return a.AsCallSignatureDeclaration(node).Type
	case ast.KindConstructSignature:
		return a.AsConstructSignatureDeclaration(node).Type
	case ast.KindIndexSignature:
		return a.AsIndexSignatureDeclaration(node).Type
	case ast.KindFunctionType:
		return a.AsFunctionTypeNode(node).Type
	case ast.KindConstructorType:
		return a.AsConstructorTypeNode(node).Type
	}
	return 0
}

func (r *NameResolver) findAncestorParameterRef(node NodeIndex) bool {
	for n := node; n != 0; n = r.b.a.Parent(n) {
		if r.b.a.Kind(n) == ast.KindParameter {
			return true
		}
	}
	return false
}

func (r *NameResolver) isClassElement(node NodeIndex) bool {
	switch r.b.a.Kind(node) {
	case ast.KindConstructor, ast.KindPropertyDeclaration, ast.KindMethodDeclaration, ast.KindGetAccessor,
		ast.KindSetAccessor, ast.KindIndexSignature, ast.KindClassStaticBlockDeclaration, ast.KindSemicolonClassElement:
		return true
	}
	return false
}

func (r *NameResolver) declarationOfKind(symbol SymbolIndex, kind ast.Kind) NodeIndex {
	sa := r.b.sa
	for li := sa.Symbols[symbol].FirstDecl; li != 0; li = sa.DeclLinks[li].Next {
		if r.b.a.Kind(sa.DeclLinks[li].Node) == kind {
			return sa.DeclLinks[li].Node
		}
	}
	return 0
}

// localSymbolForExportDefault ports binder.GetLocalSymbolForExportDefault.
func (r *NameResolver) localSymbolForExportDefault(symbol SymbolIndex) SymbolIndex {
	sa := r.b.sa
	first := sa.Symbols[symbol].FirstDecl
	if first == 0 || !r.b.hasSyntacticModifier(sa.DeclLinks[first].Node, ast.ModifierFlagsDefault) {
		return 0
	}
	for li := first; li != 0; li = sa.DeclLinks[li].Next {
		if local := sa.NodeLocalSymbols[sa.DeclLinks[li].Node]; local != 0 {
			return local
		}
	}
	return 0
}

func (r *NameResolver) isTypeParameterSymbolDeclaredInContainerRef(ref SymbolRef, container NodeIndex) bool {
	if ref.Arena == r.aid {
		sa := r.b.sa
		for li := sa.Symbols[ref.Sym].FirstDecl; li != 0; li = sa.DeclLinks[li].Next {
			decl := sa.DeclLinks[li].Node
			if r.b.a.Kind(decl) == ast.KindTypeParameter && r.b.a.Parent(decl) == container {
				return true
			}
		}
		return false
	}
	for _, d := range r.ps.DeclsOf(ref) {
		if d.Arena == r.aid && r.b.a.Kind(d.Node) == ast.KindTypeParameter && r.b.a.Parent(d.Node) == container {
			return true
		}
	}
	return false
}

// useOuterVariableScopeInParameter ports the ES2015+ parameter scope-change
// rule.
func (r *NameResolver) useOuterVariableScopeInParameter(result SymbolRef, location NodeIndex, lastLocation NodeIndex) bool {
	b := r.b
	a := b.a
	if a.Kind(lastLocation) != ast.KindParameter {
		return false
	}
	body := r.bodyOf(location)
	valueDeclaration := r.refValueDecl(result)
	if body != 0 && valueDeclaration != 0 && a.Loc(valueDeclaration).Pos() >= a.Loc(body).Pos() && a.Loc(valueDeclaration).End() <= a.Loc(body).End() {
		// The scope-change cache is a checker-side memoization; recompute.
		declarationRequiresScopeChange := false
		for _, p := range a.ListNodes(b.parametersOf(location)) {
			if r.requiresScopeChange(p) {
				declarationRequiresScopeChange = true
				break
			}
		}
		return !declarationRequiresScopeChange
	}
	return false
}

func (r *NameResolver) requiresScopeChange(node NodeIndex) bool {
	d := r.b.a.AsParameterDeclaration(node)
	return r.requiresScopeChangeWorker(d.Name) || (d.Initializer != 0 && r.requiresScopeChangeWorker(d.Initializer))
}

func (r *NameResolver) requiresScopeChangeWorker(node NodeIndex) bool {
	b := r.b
	a := b.a
	switch a.Kind(node) {
	case ast.KindArrowFunction, ast.KindFunctionExpression, ast.KindFunctionDeclaration, ast.KindConstructor:
		return false
	case ast.KindMethodDeclaration, ast.KindGetAccessor, ast.KindSetAccessor, ast.KindPropertyAssignment:
		return r.requiresScopeChangeWorker(b.nameOfDeclaration(node))
	case ast.KindPropertyDeclaration:
		if b.hasSyntacticModifier(node, ast.ModifierFlagsStatic) {
			return !r.options.GetEmitStandardClassFields()
		}
		return r.requiresScopeChangeWorker(a.AsPropertyDeclaration(node).Name)
	default:
		if b.isNullishCoalesce(node) || b.isOptionalChain(node) {
			return r.options.GetEmitScriptTarget() < core.ScriptTargetES2020
		}
		if a.Kind(node) == ast.KindBindingElement && a.AsBindingElement(node).DotDotDotToken != 0 &&
			a.Kind(a.Parent(node)) == ast.KindObjectBindingPattern {
			return r.options.GetEmitScriptTarget() < core.ScriptTargetES2017
		}
		if ast.IsTypeNodeKind(a.Kind(node)) {
			return false
		}
		return a.ForEachChild(node, r.requiresScopeChangeWorker)
	}
}
