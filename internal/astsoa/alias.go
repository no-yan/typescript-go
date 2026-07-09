package astsoa

// alias.go ports the checker's import/export alias resolution for the module
// shapes the compiler corpus uses: named imports, namespace imports, local
// export specifiers, and `export *` chains (checker.resolveAlias,
// getTargetOfAliasDeclaration, getExternalModuleMember,
// getExportsOfModuleWorker, getSymbolFlags). Resolution either succeeds or
// returns the nil SymbolRef, which callers surface as a declared Unsupported
// category — never a silent fallback to an outer scope.
//
// Scope limits (kept deliberately):
//   - export= / synthetic default / CommonJS require aliases resolve to nil
//   - type-only marking (markSymbolOfAliasDeclarationIfTypeOnly) and the
//     typeOnlyExportStarMap are elided: the corpus resolves aliases for
//     their targets only
//   - module resolution itself is compiler input, not checker logic: the
//     harness records specifier→file pairs from the real program via
//     SetModuleTarget

import (
	"slices"

	"github.com/microsoft/typescript-go/internal/ast"
)

// SetModuleTarget records that `specifier` imported from arena `from`
// resolves to the file bound as arena `to`.
func (ps *ProgramSymbols) SetModuleTarget(from ArenaId, specifier string, to ArenaId) {
	m := ps.Modules[from]
	if m == nil {
		m = make(map[GStrIndex]ArenaId)
		ps.Modules[from] = m
	}
	m[ps.Intern(specifier)] = to
}

// ModuleSymbolOf returns the merged source-file module symbol of an arena
// (the binder binds it on the root node), or nil for non-module files.
func (ps *ProgramSymbols) ModuleSymbolOf(aid ArenaId) SymbolRef {
	if aid == 0 || int(aid) >= len(ps.Files) || ps.Files[aid] == nil {
		return SymbolRef{}
	}
	sym := ps.Files[aid].Syms.NodeSymbols[1] // root node
	if sym == 0 {
		return SymbolRef{}
	}
	return ps.getMerged(SymbolRef{Arena: aid, Sym: sym})
}

// resolveModuleSpecifier mirrors checker.resolveExternalModuleName over the
// recorded module graph: the module symbol of the target file.
func (ps *ProgramSymbols) resolveModuleSpecifier(from ArenaId, specifier GStrIndex) SymbolRef {
	return ps.ModuleSymbolOf(ps.Modules[from][specifier])
}

// hasExportEquals reports whether a module symbol carries an `export =`
// (out of scope; see header).
func (ps *ProgramSymbols) hasExportEquals(module SymbolRef) bool {
	return ps.lookupHandle(ps.exportsOf(module), ps.Intern(ast.InternalSymbolNameExportEquals)).Sym != 0
}

// ExportsOfModule ports checker.getExportsOfModuleWorker: the module's own
// exports extended with `export *` re-exports (circular chains permitted,
// own exports win, `default` never re-exported). Diagnostics are elided.
func (ps *ProgramSymbols) ExportsOfModule(module SymbolRef) PTableIndex {
	module = ps.getMerged(module)
	if t, ok := ps.moduleExports[module]; ok {
		return t
	}
	exportStarName := ps.Intern(ast.InternalSymbolNameExportStar)
	var visited []SymbolRef
	var visit func(sym SymbolRef) map[GStrIndex]SymbolRef
	visit = func(sym SymbolRef) map[GStrIndex]SymbolRef {
		h := ps.exportsOf(sym)
		if sym.Sym == 0 || h.isNil() || slices.Contains(visited, sym) {
			return nil
		}
		visited = append(visited, sym)
		symbols := ps.handleEntries(h)
		if exportStars := symbols[exportStarName]; exportStars.Sym != 0 {
			nested := make(map[GStrIndex]SymbolRef)
			for _, node := range ps.DeclsOf(exportStars) {
				spec := ps.moduleSpecifierOf(node)
				if spec == 0 {
					continue
				}
				exported := visit(ps.resolveModuleSpecifier(node.Arena, spec))
				extendExportSymbolRefs(nested, exported, ps)
			}
			extendExportSymbolRefs(symbols, nested, ps)
		}
		return symbols
	}
	table := visit(module)
	pt := ps.newPTable()
	for name, ref := range table {
		ps.table(pt)[name] = ref
	}
	ps.moduleExports[module] = pt
	return pt
}

// extendExportSymbolRefs ports checker.extendExportSymbols: first entry
// wins, `default` is never carried through `export *`.
func extendExportSymbolRefs(target map[GStrIndex]SymbolRef, source map[GStrIndex]SymbolRef, ps *ProgramSymbols) {
	defaultName := ps.Intern(ast.InternalSymbolNameDefault)
	for name, ref := range source {
		if name == defaultName {
			continue
		}
		if _, ok := target[name]; !ok {
			target[name] = ref
		}
	}
}

// handleEntries materializes a symbol table handle as a program-keyed map.
func (ps *ProgramSymbols) handleEntries(h tableHandle) map[GStrIndex]SymbolRef {
	out := make(map[GStrIndex]SymbolRef)
	if h.isNil() {
		return out
	}
	if h.arena == 0 {
		for name, ref := range ps.table(h.pt) {
			out[name] = ref
		}
		return out
	}
	for name, sym := range ps.Files[h.arena].Syms.Table(h.ft) {
		out[ps.GStr(h.arena, name)] = SymbolRef{Arena: h.arena, Sym: sym}
	}
	return out
}

// moduleSpecifierOf returns the interned specifier text of an import/export
// declaration node, or 0.
func (ps *ProgramSymbols) moduleSpecifierOf(nr NodeRef) GStrIndex {
	a := ps.Files[nr.Arena].Arena
	var spec NodeIndex
	switch a.Kind(nr.Node) {
	case ast.KindImportDeclaration:
		spec = a.AsImportDeclaration(nr.Node).ModuleSpecifier
	case ast.KindExportDeclaration:
		spec = a.AsExportDeclaration(nr.Node).ModuleSpecifier
	}
	if spec == 0 || a.Kind(spec) != ast.KindStringLiteral {
		return 0
	}
	return ps.GStr(nr.Arena, a.AsStringLiteral(spec).Text)
}

// ResolveAlias ports checker.resolveAlias: resolve an alias symbol to the
// first target in the chain that carries a non-alias meaning. Returns the
// nil SymbolRef for unsupported alias kinds and on circularities.
func (ps *ProgramSymbols) ResolveAlias(sym SymbolRef) SymbolRef {
	sym = ps.getMerged(sym)
	if ps.FlagsOf(sym)&ast.SymbolFlagsAlias == 0 {
		return sym
	}
	if t, ok := ps.aliasTargets[sym]; ok {
		return t
	}
	if ps.aliasResolving[sym] {
		return SymbolRef{} // circular import alias → checker's unknownSymbol
	}
	ps.aliasResolving[sym] = true
	defer delete(ps.aliasResolving, sym)

	target := ps.targetOfAliasDeclaration(ps.declarationOfAliasSymbol(sym))
	// resolveIndirectionAlias: chase pure aliases transitively.
	if target.Sym != 0 && ps.isNonLocalAlias(target) {
		target = ps.getMerged(ps.ResolveAlias(target))
	}
	ps.aliasTargets[sym] = target
	return target
}

// isNonLocalAlias mirrors ast.IsNonLocalAlias with the checker's default
// excludes (Value|Type|Namespace): a pure alias with no other meaning.
func (ps *ProgramSymbols) isNonLocalAlias(sym SymbolRef) bool {
	flags := ps.FlagsOf(sym)
	const excludes = ast.SymbolFlagsValue | ast.SymbolFlagsType | ast.SymbolFlagsNamespace
	return flags&(ast.SymbolFlagsAlias|excludes) == ast.SymbolFlagsAlias ||
		flags&ast.SymbolFlagsAlias != 0 && flags&ast.SymbolFlagsAssignment != 0
}

// declarationOfAliasSymbol ports checker.getDeclarationOfAliasSymbol
// (FindLast over ast.IsAliasSymbolDeclaration, minus the JS require forms).
func (ps *ProgramSymbols) declarationOfAliasSymbol(sym SymbolRef) NodeRef {
	decls := ps.DeclsOf(sym)
	for i := len(decls) - 1; i >= 0; i-- {
		if ps.isAliasSymbolDeclaration(decls[i]) {
			return decls[i]
		}
	}
	return NodeRef{}
}

func (ps *ProgramSymbols) isAliasSymbolDeclaration(nr NodeRef) bool {
	a := ps.Files[nr.Arena].Arena
	switch a.Kind(nr.Node) {
	case ast.KindImportEqualsDeclaration, ast.KindNamespaceExportDeclaration, ast.KindNamespaceImport,
		ast.KindNamespaceExport, ast.KindImportSpecifier, ast.KindExportSpecifier:
		return true
	case ast.KindImportClause:
		return a.AsImportClause(nr.Node).Name != 0
	case ast.KindExportAssignment:
		return true // binder only assigns Alias flags when the expression is an alias
	}
	return false
}

// targetOfAliasDeclaration ports checker.getTargetOfAliasDeclaration for the
// corpus alias kinds; everything else resolves to nil (declared unsupported).
func (ps *ProgramSymbols) targetOfAliasDeclaration(nr NodeRef) SymbolRef {
	if nr.Node == 0 {
		return SymbolRef{}
	}
	switch ps.kindOf(nr) {
	case ast.KindImportSpecifier:
		return ps.targetOfImportSpecifier(nr)
	case ast.KindNamespaceImport:
		return ps.targetOfNamespaceImport(nr)
	case ast.KindExportSpecifier:
		return ps.targetOfExportSpecifier(nr)
	}
	return SymbolRef{}
}

// targetOfImportSpecifier ports checker.getTargetOfImportSpecifier →
// getExternalModuleMember for ES-module named imports (no export=, no
// synthetic default).
func (ps *ProgramSymbols) targetOfImportSpecifier(nr NodeRef) SymbolRef {
	a := ps.Files[nr.Arena].Arena
	s := a.AsImportSpecifier(nr.Node)
	name := s.Name
	if s.PropertyName != 0 {
		name = s.PropertyName
	}
	if a.Kind(name) != ast.KindIdentifier {
		return SymbolRef{}
	}
	nameText := ps.GStr(nr.Arena, a.AsIdentifier(name).Text)
	if nameText == ps.Intern(ast.InternalSymbolNameDefault) {
		return SymbolRef{} // getTargetOfModuleDefault is out of scope
	}
	root := a.Parent(a.Parent(a.Parent(nr.Node))) // NamedImports → ImportClause → ImportDeclaration
	return ps.externalModuleMember(NodeRef{Arena: nr.Arena, Node: root}, nameText)
}

// externalModuleMember ports the corpus arm of checker.getExternalModuleMember.
func (ps *ProgramSymbols) externalModuleMember(root NodeRef, name GStrIndex) SymbolRef {
	spec := ps.moduleSpecifierOf(root)
	if spec == 0 {
		return SymbolRef{}
	}
	module := ps.resolveModuleSpecifier(root.Arena, spec)
	if module.Sym == 0 || ps.hasExportEquals(module) {
		return SymbolRef{}
	}
	// getExportOfModule with dontResolveAlias=true: the table entry itself.
	return ps.table(ps.ExportsOfModule(module))[name]
}

// targetOfNamespaceImport ports checker.getTargetOfNamespaceImport: the
// module symbol itself (resolveESModuleSymbol's synthetic-default machinery
// never fires without export= or call signatures on the module).
func (ps *ProgramSymbols) targetOfNamespaceImport(nr NodeRef) SymbolRef {
	a := ps.Files[nr.Arena].Arena
	root := a.Parent(a.Parent(nr.Node)) // ImportClause → ImportDeclaration
	spec := ps.moduleSpecifierOf(NodeRef{Arena: nr.Arena, Node: root})
	if spec == 0 {
		return SymbolRef{}
	}
	module := ps.resolveModuleSpecifier(nr.Arena, spec)
	if module.Sym == 0 || ps.hasExportEquals(module) {
		return SymbolRef{}
	}
	return module
}

// targetOfExportSpecifier ports checker.getTargetOfExportSpecifier
// (dontRecursivelyResolve=true): module member for re-exports, local
// resolveEntityName otherwise.
func (ps *ProgramSymbols) targetOfExportSpecifier(nr NodeRef) SymbolRef {
	a := ps.Files[nr.Arena].Arena
	s := a.AsExportSpecifier(nr.Node)
	name := s.Name
	if s.PropertyName != 0 {
		name = s.PropertyName
	}
	if a.Kind(name) != ast.KindIdentifier {
		return SymbolRef{}
	}
	nameStr := a.AsIdentifier(name).Text
	decl := a.Parent(a.Parent(nr.Node)) // NamedExports → ExportDeclaration
	if ps.moduleSpecifierOf(NodeRef{Arena: nr.Arena, Node: decl}) != 0 {
		return ps.externalModuleMember(NodeRef{Arena: nr.Arena, Node: decl}, ps.GStr(nr.Arena, nameStr))
	}
	if ps.LocalResolver == nil {
		return SymbolRef{}
	}
	const meaning = ast.SymbolFlagsValue | ast.SymbolFlagsType | ast.SymbolFlagsNamespace
	return ps.LocalResolver(nr.Arena).ResolveRef(name, nameStr, meaning)
}

// SymbolFlagsWithAliases ports checker.getSymbolFlags: the union of flags
// along the alias chain. An unresolvable link yields SymbolFlagsAll,
// mirroring the checker's cascading-error suppression — the lookup then
// accepts the alias and the use site reports a declared Unsupported.
func (ps *ProgramSymbols) SymbolFlagsWithAliases(sym SymbolRef) ast.SymbolFlags {
	sym = ps.getMerged(sym)
	flags := ps.FlagsOf(sym)
	var seen map[SymbolRef]bool
	for ps.FlagsOf(sym)&ast.SymbolFlagsAlias != 0 {
		target := ps.getMerged(ps.exportTwinRef(ps.ResolveAlias(sym)))
		if target.Sym == 0 {
			return ast.SymbolFlagsAll
		}
		if ps.FlagsOf(target)&ast.SymbolFlagsAlias != 0 {
			if target == sym || seen[target] {
				break
			}
			if seen == nil {
				seen = map[SymbolRef]bool{sym: true}
			}
			seen[target] = true
		}
		flags |= ps.FlagsOf(target)
		sym = target
	}
	return flags
}

// exportTwinRef is getExportSymbolOfValueSymbolIfExported's unmerged half at
// the program layer (the ExprChecker keeps its own copy for flow identity).
func (ps *ProgramSymbols) exportTwinRef(sym SymbolRef) SymbolRef {
	if sym.Arena != 0 && ps.FlagsOf(sym)&ast.SymbolFlagsExportValue != 0 {
		if es := ps.Files[sym.Arena].Syms.Symbols[sym.Sym].ExportSymbol; es != 0 {
			return SymbolRef{Arena: sym.Arena, Sym: es}
		}
	}
	return sym
}
