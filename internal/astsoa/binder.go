package astsoa

import (
	"github.com/microsoft/typescript-go/internal/ast"
	"github.com/microsoft/typescript-go/internal/binder"
	"github.com/microsoft/typescript-go/internal/core"
	"github.com/microsoft/typescript-go/internal/tspath"
)

// This file is a faithful subset port of internal/binder/binder.go's
// declaration layer. Function structure and order mirror the original so the
// two can be diffed side by side. All diagnostics reporting is elided — but
// every effect diagnostics paths have on the symbol tables (e.g. creating a
// fresh symbol after a conflict) is preserved exactly.
//
// Representation: symbols live in a pointer-free SymbolArena (design doc §7);
// this file only ever passes SymbolIndex / TableIndex around.

// ── bind dispatch (subset of Binder.bind) ──────────────────────────────────

func (b *Binder) bind(node NodeIndex) bool {
	if node == 0 {
		return false
	}
	switch b.a.Kind(node) {
	case ast.KindIdentifier:
		b.fa.FlowOf[node] = b.currentFlow
	case ast.KindThisKeyword, ast.KindSuperKeyword:
		if b.a.Kind(node) == ast.KindThisKeyword {
			b.seenThisKeyword = true
		}
		b.fa.FlowOf[node] = b.currentFlow
	case ast.KindQualifiedName:
		if b.currentFlow != 0 && b.isPartOfTypeQuery(node) {
			b.fa.FlowOf[node] = b.currentFlow
		}
	case ast.KindMetaProperty:
		b.fa.FlowOf[node] = b.currentFlow
	case ast.KindPropertyAccessExpression, ast.KindElementAccessExpression:
		if b.currentFlow != 0 && b.isNarrowableReference(node) {
			b.setFlowNode(node, b.currentFlow)
		}
	case ast.KindThisType:
		b.seenThisKeyword = true
	case ast.KindTypeParameter:
		b.bindTypeParameter(node)
	case ast.KindParameter:
		b.bindParameter(node)
	case ast.KindVariableDeclaration:
		b.bindVariableDeclarationOrBindingElement(node)
	case ast.KindBindingElement:
		b.fa.FlowOf[node] = b.currentFlow
		b.bindVariableDeclarationOrBindingElement(node)
	case ast.KindPropertyDeclaration, ast.KindPropertySignature:
		b.bindPropertyWorker(node)
	case ast.KindPropertyAssignment, ast.KindShorthandPropertyAssignment:
		b.bindPropertyOrMethodOrAccessor(node, ast.SymbolFlagsProperty, ast.SymbolFlagsPropertyExcludes)
	case ast.KindEnumMember:
		b.bindPropertyOrMethodOrAccessor(node, ast.SymbolFlagsEnumMember, ast.SymbolFlagsEnumMemberExcludes)
	case ast.KindCallSignature, ast.KindConstructSignature, ast.KindIndexSignature:
		b.declareSymbolAndAddToSymbolTable(node, ast.SymbolFlagsSignature, ast.SymbolFlagsNone)
	case ast.KindMethodDeclaration, ast.KindMethodSignature:
		b.bindPropertyOrMethodOrAccessor(node, ast.SymbolFlagsMethod|b.getOptionalSymbolFlagForNode(node),
			core.IfElse(b.isObjectLiteralMethod(node), ast.SymbolFlagsValue, ast.SymbolFlagsMethodExcludes))
	case ast.KindFunctionDeclaration:
		b.bindFunctionDeclaration(node)
	case ast.KindConstructor:
		b.declareSymbolAndAddToSymbolTable(node, ast.SymbolFlagsConstructor, ast.SymbolFlagsNone)
	case ast.KindGetAccessor:
		b.bindPropertyOrMethodOrAccessor(node, ast.SymbolFlagsGetAccessor, ast.SymbolFlagsGetAccessorExcludes)
	case ast.KindSetAccessor:
		b.bindPropertyOrMethodOrAccessor(node, ast.SymbolFlagsSetAccessor, ast.SymbolFlagsSetAccessorExcludes)
	case ast.KindFunctionType, ast.KindConstructorType:
		b.bindFunctionOrConstructorType(node)
	case ast.KindTypeLiteral, ast.KindMappedType:
		b.bindAnonymousDeclaration(node, ast.SymbolFlagsTypeLiteral, b.nameType)
	case ast.KindObjectLiteralExpression:
		b.bindAnonymousDeclaration(node, ast.SymbolFlagsObjectLiteral, b.nameObject)
	case ast.KindFunctionExpression, ast.KindArrowFunction:
		b.bindFunctionExpression(node)
	case ast.KindClassExpression, ast.KindClassDeclaration:
		b.bindClassLikeDeclaration(node)
	case ast.KindJsxAttributes:
		b.bindAnonymousDeclaration(node, ast.SymbolFlagsObjectLiteral, b.nameJSXAttributes)
	case ast.KindJsxAttribute:
		b.declareSymbolAndAddToSymbolTable(node, ast.SymbolFlagsProperty, ast.SymbolFlagsPropertyExcludes)
	case ast.KindInterfaceDeclaration:
		b.bindBlockScopedDeclaration(node, ast.SymbolFlagsInterface, ast.SymbolFlagsInterfaceExcludes)
	case ast.KindTypeAliasDeclaration:
		b.bindBlockScopedDeclaration(node, ast.SymbolFlagsTypeAlias, ast.SymbolFlagsTypeAliasExcludes)
	case ast.KindJSTypeAliasDeclaration:
		// Top-level JSTypeAliasDeclaration nodes are processed in bindContainer
		if b.a.Kind(b.blockScopeContainer) != ast.KindSourceFile {
			b.bindBlockScopedDeclaration(node, ast.SymbolFlagsTypeAlias, ast.SymbolFlagsTypeAliasExcludes)
		}
	case ast.KindEnumDeclaration:
		b.bindEnumDeclaration(node)
	case ast.KindModuleDeclaration:
		b.bindModuleDeclaration(node)
	case ast.KindImportEqualsDeclaration, ast.KindNamespaceImport, ast.KindImportSpecifier, ast.KindExportSpecifier:
		b.declareSymbolAndAddToSymbolTable(node, ast.SymbolFlagsAlias, ast.SymbolFlagsAliasExcludes)
	case ast.KindImportClause:
		b.bindImportClause(node)
	case ast.KindExportDeclaration:
		b.bindExportDeclaration(node)
	case ast.KindExportAssignment:
		b.bindExportAssignment(node)
	case ast.KindSourceFile:
		b.bindSourceFileIfExternalModule()
		// TODO(astsoa): KindNamespaceExportDeclaration (GlobalExports), JS
		// assignment declarations (BinaryExpression/CallExpression), and
		// strict-mode checks are not ported yet.
	}
	thisNodeOrAnySubnodesHasError := b.a.Flags(node)&ast.NodeFlagsThisNodeHasError != 0
	if b.a.Kind(node) > ast.KindLastToken {
		saveSeenParseError := b.seenParseError
		b.seenParseError = false
		containerFlags := b.getContainerFlags(node)
		if containerFlags == binder.ContainerFlagsNone {
			b.bindChildren(node)
		} else {
			b.bindContainer(node, containerFlags)
		}
		if b.seenParseError {
			thisNodeOrAnySubnodesHasError = true
		}
		b.seenParseError = saveSeenParseError
	}
	if thisNodeOrAnySubnodesHasError {
		b.a.Headers[node].Flags |= ast.NodeFlagsThisNodeOrAnySubNodesHasError
		b.seenParseError = true
	}
	return false
}

func (b *Binder) bindSourceFileIfExternalModule() {
	b.setExportContextFlag(b.root)
	if b.opts.IsExternalModule || b.opts.IsCommonJSModule {
		b.bindSourceFileAsExternalModule()
	}
	// TODO(astsoa): JSON source files.
}

func (b *Binder) bindSourceFileAsExternalModule() {
	name := b.a.Intern("\"" + tspath.RemoveFileExtension(b.opts.FileName) + "\"")
	b.bindAnonymousDeclaration(b.root, ast.SymbolFlagsValueModule, name)
}

func (b *Binder) bindModuleDeclaration(node NodeIndex) {
	b.setExportContextFlag(node)
	if b.isAmbientModule(node) {
		if b.isModuleAugmentationExternal(node) {
			b.declareModuleSymbol(node)
		} else {
			b.declareSymbolAndAddToSymbolTable(node, ast.SymbolFlagsValueModule, ast.SymbolFlagsValueModuleExcludes)
			// TODO(astsoa): PatternAmbientModules bookkeeping for wildcard names.
		}
	} else {
		state := b.declareModuleSymbol(node)
		if state != ast.ModuleInstanceStateNonInstantiated {
			symbol := b.symbolOf(node)
			sd := &b.sa.Symbols[symbol]
			// if module was already merged with some function, class or non-const enum, treat it as non-const-enum-only
			constEnumOnlyModule := (sd.Flags&(ast.SymbolFlagsFunction|ast.SymbolFlagsClass|ast.SymbolFlagsRegularEnum) == 0) &&
				state == ast.ModuleInstanceStateConstEnumOnly &&
				!b.notConstEnumOnlyModules[symbol]
			if constEnumOnlyModule {
				sd.Flags |= ast.SymbolFlagsConstEnumOnlyModule
			} else {
				sd.Flags &^= ast.SymbolFlagsConstEnumOnlyModule
				b.notConstEnumOnlyModules[symbol] = true
			}
		}
	}
}

func (b *Binder) declareModuleSymbol(node NodeIndex) ast.ModuleInstanceState {
	state := GetModuleInstanceState(b.a, node)
	instantiated := state != ast.ModuleInstanceStateNonInstantiated
	b.declareSymbolAndAddToSymbolTable(node,
		core.IfElse(instantiated, ast.SymbolFlagsValueModule, ast.SymbolFlagsNamespaceModule),
		core.IfElse(instantiated, ast.SymbolFlagsValueModuleExcludes, ast.SymbolFlagsNamespaceModuleExcludes))
	return state
}

func (b *Binder) bindImportClause(node NodeIndex) {
	if b.a.AsImportClause(node).Name != 0 {
		b.declareSymbolAndAddToSymbolTable(node, ast.SymbolFlagsAlias, ast.SymbolFlagsAliasExcludes)
	}
}

func (b *Binder) bindExportDeclaration(node NodeIndex) {
	decl := b.a.AsExportDeclaration(node)
	containerSymbol := b.symbolOf(b.container)
	if containerSymbol == 0 {
		// Export * in some sort of block construct
		b.bindAnonymousDeclaration(node, ast.SymbolFlagsExportStar, b.getDeclarationName(node))
	} else if decl.ExportClause == 0 {
		// All export * declarations are collected in an __export symbol
		b.declareSymbol(b.exportsOf(containerSymbol), containerSymbol, node, ast.SymbolFlagsExportStar, ast.SymbolFlagsNone)
	} else if b.a.Kind(decl.ExportClause) == ast.KindNamespaceExport {
		b.declareSymbol(b.exportsOf(containerSymbol), containerSymbol, decl.ExportClause, ast.SymbolFlagsAlias, ast.SymbolFlagsAliasExcludes)
	}
}

func (b *Binder) bindExportAssignment(node NodeIndex) {
	container := b.container
	containerSymbol := b.symbolOf(container)
	if containerSymbol == 0 {
		// Incorrect export assignment in some sort of block construct
		b.bindAnonymousDeclaration(node, ast.SymbolFlagsValue, b.getDeclarationName(node))
	} else {
		flags := core.IfElse(b.expressionIsAlias(b.a.AsExportAssignment(node).Expression), ast.SymbolFlagsAlias, ast.SymbolFlagsProperty)
		symbol := b.declareSymbol(b.exportsOf(containerSymbol), containerSymbol, node, flags, ast.SymbolFlagsAll)
		if b.a.AsExportAssignment(node).IsExportEquals {
			// Ensure export assignments have a ValueDeclaration set.
			b.setValueDeclaration(symbol, node)
		}
	}
}

func (b *Binder) setExportContextFlag(node NodeIndex) {
	// A declaration source file or ambient module declaration that contains no export declarations (but possibly regular
	// declarations with export modifiers) is an export context in which declarations are implicitly exported.
	if b.a.Flags(node)&ast.NodeFlagsAmbient != 0 && !b.hasExportDeclarations(node) {
		b.a.Headers[node].Flags |= ast.NodeFlagsExportContext
	} else {
		b.a.Headers[node].Flags &^= ast.NodeFlagsExportContext
	}
}

func (b *Binder) hasExportDeclarations(node NodeIndex) bool {
	var statements []NodeIndex
	switch b.a.Kind(node) {
	case ast.KindSourceFile:
		statements = b.a.ListNodes(b.a.AsSourceFile(node).Statements)
	case ast.KindModuleDeclaration:
		body := b.a.AsModuleDeclaration(node).Body
		if body != 0 && b.a.Kind(body) == ast.KindModuleBlock {
			statements = b.a.ListNodes(b.a.AsModuleBlock(body).Statements)
		}
	}
	for _, s := range statements {
		if k := b.a.Kind(s); k == ast.KindExportDeclaration || k == ast.KindExportAssignment {
			return true
		}
	}
	return false
}

func (b *Binder) bindClassLikeDeclaration(node NodeIndex) {
	switch b.a.Kind(node) {
	case ast.KindClassDeclaration:
		b.bindBlockScopedDeclaration(node, ast.SymbolFlagsClass, ast.SymbolFlagsClassExcludes)
	case ast.KindClassExpression:
		// TODO(astsoa): classifiableNames bookkeeping.
		nameText := b.nameClass
		if name := b.a.AsClassExpression(node).Name; name != 0 {
			nameText = b.a.AsIdentifier(name).Text
		}
		b.bindAnonymousDeclaration(node, ast.SymbolFlagsClass, nameText)
	}
	symbol := b.symbolOf(node)
	// Duplicate-'prototype' diagnostic elided; the table overwrite matches the
	// original.
	prototypeSymbol := b.newSymbol(ast.SymbolFlagsProperty|ast.SymbolFlagsPrototype, b.namePrototype)
	b.sa.Tables[b.exportsOf(symbol)][b.namePrototype] = prototypeSymbol
	b.sa.Symbols[prototypeSymbol].Parent = symbol
}

func (b *Binder) bindEnumDeclaration(node NodeIndex) {
	if b.a.ListModifierFlags(b.a.AsEnumDeclaration(node).Modifiers)&ast.ModifierFlagsConst != 0 {
		b.bindBlockScopedDeclaration(node, ast.SymbolFlagsConstEnum, ast.SymbolFlagsConstEnumExcludes)
	} else {
		b.bindBlockScopedDeclaration(node, ast.SymbolFlagsRegularEnum, ast.SymbolFlagsRegularEnumExcludes)
	}
}

func (b *Binder) bindVariableDeclarationOrBindingElement(node NodeIndex) {
	name := b.declarationNameOfBindable(node)
	if name != 0 && !b.isBindingPattern(name) {
		switch {
		// TODO(astsoa): IsVariableDeclarationInitializedToRequire (JS alias).
		case b.isBlockOrCatchScoped(node):
			b.bindBlockScopedDeclaration(node, ast.SymbolFlagsBlockScopedVariable, ast.SymbolFlagsBlockScopedVariableExcludes)
		case b.isPartOfParameterDeclaration(node):
			b.declareSymbolAndAddToSymbolTable(node, ast.SymbolFlagsFunctionScopedVariable, ast.SymbolFlagsParameterExcludes)
		default:
			b.declareSymbolAndAddToSymbolTable(node, ast.SymbolFlagsFunctionScopedVariable, ast.SymbolFlagsFunctionScopedVariableExcludes)
		}
	}
}

func (b *Binder) bindFunctionDeclaration(node NodeIndex) {
	if !b.opts.IsDeclarationFile && b.a.Flags(node)&ast.NodeFlagsAmbient == 0 && b.isAsyncFunction(node) {
		b.emitFlags |= ast.NodeFlagsHasAsyncFunctions
	}
	b.bindBlockScopedDeclaration(node, ast.SymbolFlagsFunction, ast.SymbolFlagsFunctionExcludes)
}

func (b *Binder) bindFunctionExpression(node NodeIndex) {
	if !b.opts.IsDeclarationFile && b.a.Flags(node)&ast.NodeFlagsAmbient == 0 && b.isAsyncFunction(node) {
		b.emitFlags |= ast.NodeFlagsHasAsyncFunctions
	}
	b.setFlowNode(node, b.currentFlow)
	bindingName := b.nameFunction
	if b.a.Kind(node) == ast.KindFunctionExpression {
		if name := b.a.AsFunctionExpression(node).Name; name != 0 {
			bindingName = b.a.AsIdentifier(name).Text
		}
	}
	b.bindAnonymousDeclaration(node, ast.SymbolFlagsFunction, bindingName)
}

func (b *Binder) bindAnonymousDeclaration(node NodeIndex, symbolFlags ast.SymbolFlags, name StrIndex) {
	symbol := b.newSymbol(symbolFlags, name)
	if symbolFlags&(ast.SymbolFlagsEnumMember|ast.SymbolFlagsClassMember) != 0 {
		b.sa.Symbols[symbol].Parent = b.symbolOf(b.container)
	}
	b.addDeclarationToSymbol(symbol, node, symbolFlags)
}

func (b *Binder) bindBlockScopedDeclaration(node NodeIndex, symbolFlags ast.SymbolFlags, symbolExcludes ast.SymbolFlags) {
	switch b.a.Kind(b.blockScopeContainer) {
	case ast.KindModuleDeclaration:
		b.declareModuleMember(node, symbolFlags, symbolExcludes)
	case ast.KindSourceFile:
		if b.opts.IsExternalModule || b.opts.IsCommonJSModule {
			b.declareModuleMember(node, symbolFlags, symbolExcludes)
			break
		}
		fallthrough
	default:
		b.declareSymbol(b.getLocals(b.blockScopeContainer), 0 /*parent*/, node, symbolFlags, symbolExcludes)
	}
}

// ── symbol declaration (subset of declareSymbolEx and friends) ─────────────

func (b *Binder) declareSymbol(symbolTable TableIndex, parent SymbolIndex, node NodeIndex, includes ast.SymbolFlags, excludes ast.SymbolFlags) SymbolIndex {
	// Mirrors declareSymbolEx with isReplaceableByMethod=false, isComputedName=false.
	isDefaultExport := b.hasSyntacticModifier(node, ast.ModifierFlagsDefault) ||
		b.a.Kind(node) == ast.KindExportSpecifier && b.moduleExportNameIsDefault(b.a.AsExportSpecifier(node).Name)
	var name StrIndex
	switch {
	case isDefaultExport && parent != 0:
		name = b.nameDefault
	default:
		name = b.getDeclarationName(node)
	}
	var symbol SymbolIndex
	if name == b.nameMissing {
		symbol = b.newSymbol(ast.SymbolFlagsNone, b.nameMissing)
	} else {
		table := b.sa.Tables[symbolTable]
		symbol = table[name]
		// TODO(astsoa): classifiableNames bookkeeping.
		if symbol == 0 {
			symbol = b.newSymbol(ast.SymbolFlagsNone, name)
			table[name] = symbol
		} else if b.sa.Symbols[symbol].Flags&excludes != 0 {
			flags := b.sa.Symbols[symbol].Flags
			if !(includes&ast.SymbolFlagsVariable != 0 && flags&ast.SymbolFlagsAssignment != 0 ||
				includes&ast.SymbolFlagsAssignment != 0 && flags&ast.SymbolFlagsVariable != 0) {
				// Diagnostics elided; the table effect (fresh symbol replacing
				// participation in the merged one) is preserved exactly.
				if flags&ast.SymbolFlagsAccessor != 0 && flags&ast.SymbolFlagsAccessor != includes&ast.SymbolFlagsAccessor {
					b.sa.Symbols[symbol].Flags |= ast.SymbolFlagsAccessor
				}
				symbol = b.newSymbol(ast.SymbolFlagsNone, name)
			}
		}
	}
	b.addDeclarationToSymbol(symbol, node, includes)
	sd := &b.sa.Symbols[symbol]
	if sd.Parent == 0 {
		sd.Parent = parent
	} else if sd.Parent != parent {
		panic("Existing symbol parent should match new one")
	}
	return symbol
}

func (b *Binder) addDeclarationToSymbol(symbol SymbolIndex, node NodeIndex, symbolFlags ast.SymbolFlags) {
	b.sa.Symbols[symbol].Flags |= symbolFlags
	b.sa.NodeSymbols[node] = symbol
	if !b.sa.containsDecl(symbol, node) {
		b.sa.appendDecl(symbol, node)
	}
	// On merge of const enum module with class or function, reset const enum only flag (namespaces will already recalculate)
	sd := &b.sa.Symbols[symbol]
	if sd.Flags&ast.SymbolFlagsConstEnumOnlyModule != 0 && sd.Flags&(ast.SymbolFlagsFunction|ast.SymbolFlagsClass|ast.SymbolFlagsRegularEnum) != 0 {
		sd.Flags &^= ast.SymbolFlagsConstEnumOnlyModule
		b.notConstEnumOnlyModules[symbol] = true
	}
	if symbolFlags&ast.SymbolFlagsValue != 0 {
		b.setValueDeclaration(symbol, node)
	}
}

func (b *Binder) setValueDeclaration(symbol SymbolIndex, node NodeIndex) {
	sd := &b.sa.Symbols[symbol]
	valueDeclaration := sd.ValueDeclaration
	// TODO(astsoa): assignment declarations (JS) never reach this port, so
	// only the effective-module precedence rule is needed.
	if valueDeclaration == 0 ||
		(b.a.Kind(valueDeclaration) != b.a.Kind(node) && b.a.Kind(valueDeclaration) == ast.KindModuleDeclaration) {
		sd.ValueDeclaration = node
	}
}

func (b *Binder) declareModuleMember(node NodeIndex, symbolFlags ast.SymbolFlags, symbolExcludes ast.SymbolFlags) SymbolIndex {
	container := b.container
	containerSymbol := b.symbolOf(container)
	hasExportModifier := b.getCombinedModifierFlags(node)&ast.ModifierFlagsExport != 0 || b.isImplicitlyExportedJSDocDeclaration(node)
	if symbolFlags&ast.SymbolFlagsAlias != 0 {
		if b.a.Kind(node) == ast.KindExportSpecifier || (b.a.Kind(node) == ast.KindImportEqualsDeclaration && hasExportModifier) {
			return b.declareSymbol(b.exportsOf(containerSymbol), containerSymbol, node, symbolFlags, symbolExcludes)
		}
		return b.declareSymbol(b.getLocals(container), 0 /*parent*/, node, symbolFlags, symbolExcludes)
	}
	if !b.isAmbientModule(node) && (hasExportModifier || b.a.Flags(container)&ast.NodeFlagsExportContext != 0) {
		if !b.isLocalsContainer(container) || (b.hasSyntacticModifier(node, ast.ModifierFlagsDefault) && b.getDeclarationName(node) == b.nameMissing) {
			return b.declareSymbol(b.exportsOf(containerSymbol), containerSymbol, node, symbolFlags, symbolExcludes)
			// No local symbol for an unnamed default!
		}
		exportKind := ast.SymbolFlagsNone
		if symbolFlags&ast.SymbolFlagsValue != 0 {
			exportKind = ast.SymbolFlagsExportValue
		}
		local := b.declareSymbol(b.getLocals(container), 0 /*parent*/, node, exportKind, symbolExcludes)
		b.sa.Symbols[local].ExportSymbol = b.declareSymbol(b.exportsOf(containerSymbol), containerSymbol, node, symbolFlags, symbolExcludes)
		b.sa.NodeLocalSymbols[node] = local
		return local
	}
	return b.declareSymbol(b.getLocals(container), 0 /*parent*/, node, symbolFlags, symbolExcludes)
}

func (b *Binder) declareSourceFileMember(node NodeIndex, symbolFlags ast.SymbolFlags, symbolExcludes ast.SymbolFlags) SymbolIndex {
	if b.opts.IsExternalModule || b.opts.IsCommonJSModule {
		return b.declareModuleMember(node, symbolFlags, symbolExcludes)
	}
	return b.declareSymbol(b.getLocals(b.root), 0 /*parent*/, node, symbolFlags, symbolExcludes)
}

func (b *Binder) declareSymbolAndAddToSymbolTable(node NodeIndex, symbolFlags ast.SymbolFlags, symbolExcludes ast.SymbolFlags) SymbolIndex {
	switch b.a.Kind(b.container) {
	case ast.KindModuleDeclaration:
		return b.declareModuleMember(node, symbolFlags, symbolExcludes)
	case ast.KindSourceFile:
		return b.declareSourceFileMember(node, symbolFlags, symbolExcludes)
	case ast.KindEnumDeclaration:
		return b.declareSymbol(b.exportsOf(b.symbolOf(b.container)), b.symbolOf(b.container), node, symbolFlags, symbolExcludes)
	case ast.KindTypeLiteral, ast.KindObjectLiteralExpression, ast.KindInterfaceDeclaration, ast.KindJsxAttributes:
		return b.declareSymbol(b.membersOf(b.symbolOf(b.container)), b.symbolOf(b.container), node, symbolFlags, symbolExcludes)
	case ast.KindClassExpression, ast.KindClassDeclaration:
		// declareClassMember: static members go to exports, instance members
		// to members.
		if b.isStatic(node) {
			return b.declareSymbol(b.exportsOf(b.symbolOf(b.container)), b.symbolOf(b.container), node, symbolFlags, symbolExcludes)
		}
		return b.declareSymbol(b.membersOf(b.symbolOf(b.container)), b.symbolOf(b.container), node, symbolFlags, symbolExcludes)
	default:
		return b.declareSymbol(b.getLocals(b.container), 0 /*parent*/, node, symbolFlags, symbolExcludes)
	}
}

// ── declaration names ──────────────────────────────────────────────────────

func (b *Binder) getDeclarationName(node NodeIndex) StrIndex {
	if b.a.Kind(node) == ast.KindExportAssignment {
		return core.IfElse(b.a.AsExportAssignment(node).IsExportEquals, b.nameExportEquals, b.nameDefault)
	}
	name := b.nameOfDeclaration(node)
	if name != 0 {
		if b.isAmbientModule(node) {
			if b.isGlobalScopeAugmentation(node) {
				return b.nameGlobal
			}
			return b.a.Intern("\"" + b.a.String(b.a.AsStringLiteral(name).Text) + "\"")
		}
		switch b.a.Kind(name) {
		case ast.KindPrivateIdentifier:
			// containingClass exists because private names are only allowed
			// inside classes (nil only under prior parse errors).
			containingClass := b.containingClassOf(node)
			if containingClass == 0 {
				return b.nameMissing
			}
			return b.getSymbolNameForPrivateIdentifier(b.symbolOf(containingClass), b.a.AsPrivateIdentifier(name).Text)
		case ast.KindIdentifier, ast.KindStringLiteral, ast.KindNoSubstitutionTemplateLiteral, ast.KindNumericLiteral:
			text, _ := b.textOfName(name)
			return text
		case ast.KindJsxNamespacedName:
			jn := b.a.AsJsxNamespacedName(name)
			return b.a.Intern(b.a.String(b.a.AsIdentifier(jn.Namespace).Text) + ":" + b.a.String(b.a.AsIdentifier(jn.Name).Text))
		case ast.KindComputedPropertyName:
			expr := b.a.AsComputedPropertyName(name).Expression
			// treat computed property names where expression is string/numeric literal as just string/numeric literal
			if b.isStringOrNumericLiteralLike(expr) {
				text, _ := b.textOfName(expr)
				return text
			}
			if b.isSignedNumericLiteral(expr) {
				u := b.a.AsPrefixUnaryExpression(expr)
				operand, _ := b.textOfName(u.Operand)
				return b.a.Intern(core.IfElse(u.Operator == ast.KindPlusToken, "+", "-") + b.a.String(operand))
			}
			panic("Only computed properties with literal names have declaration names")
		}
		return b.nameMissing
	}
	switch b.a.Kind(node) {
	case ast.KindConstructor:
		return b.nameConstructor
	case ast.KindFunctionType, ast.KindCallSignature:
		return b.nameCall
	case ast.KindConstructorType, ast.KindConstructSignature:
		return b.nameNew
	case ast.KindIndexSignature:
		return b.nameIndex
	case ast.KindExportDeclaration:
		return b.nameExportStar
	case ast.KindSourceFile:
		return b.nameExportEquals
	}
	return b.nameMissing
}

// nameOfDeclaration extends declarationNameOf with the import/export kinds
// the binder subset declares.
func (b *Binder) nameOfDeclaration(node NodeIndex) NodeIndex {
	switch b.a.Kind(node) {
	case ast.KindImportClause:
		return b.a.AsImportClause(node).Name
	case ast.KindNamespaceImport:
		return b.a.AsNamespaceImport(node).Name
	case ast.KindNamespaceExport:
		return b.a.AsNamespaceExport(node).Name
	case ast.KindImportSpecifier:
		return b.a.AsImportSpecifier(node).Name
	case ast.KindExportSpecifier:
		return b.a.AsExportSpecifier(node).Name
	case ast.KindBindingElement:
		return b.a.AsBindingElement(node).Name
	case ast.KindEnumMember:
		return b.a.AsEnumMember(node).Name
	case ast.KindTypeParameter:
		return b.a.AsTypeParameterDeclaration(node).Name
	case ast.KindParameter:
		return b.a.AsParameterDeclaration(node).Name
	case ast.KindPropertyDeclaration:
		return b.a.AsPropertyDeclaration(node).Name
	case ast.KindPropertySignature:
		return b.a.AsPropertySignatureDeclaration(node).Name
	case ast.KindMethodDeclaration:
		return b.a.AsMethodDeclaration(node).Name
	case ast.KindMethodSignature:
		return b.a.AsMethodSignatureDeclaration(node).Name
	case ast.KindGetAccessor:
		return b.a.AsGetAccessorDeclaration(node).Name
	case ast.KindSetAccessor:
		return b.a.AsSetAccessorDeclaration(node).Name
	case ast.KindPropertyAssignment:
		return b.a.AsPropertyAssignment(node).Name
	case ast.KindShorthandPropertyAssignment:
		return b.a.AsShorthandPropertyAssignment(node).Name
	case ast.KindJsxAttribute:
		return b.a.AsJsxAttribute(node).Name
	case ast.KindClassExpression:
		return b.a.AsClassExpression(node).Name
	case ast.KindFunctionExpression:
		return b.a.AsFunctionExpression(node).Name
	}
	return b.a.declarationNameOf(node)
}

// declarationNameOfBindable is nameOfDeclaration for variable-like nodes.
func (b *Binder) declarationNameOfBindable(node NodeIndex) NodeIndex {
	if b.a.Kind(node) == ast.KindBindingElement {
		return b.a.AsBindingElement(node).Name
	}
	return b.a.AsVariableDeclaration(node).Name
}

// ── containers and traversal ───────────────────────────────────────────────

func (b *Binder) bindContainer(node NodeIndex, containerFlags binder.ContainerFlags) {
	saveContainer := b.container
	saveThisContainer := b.thisContainer
	savedBlockScopeContainer := b.blockScopeContainer
	if containerFlags&binder.ContainerFlagsIsContainer != 0 {
		b.container = node
		b.blockScopeContainer = node
		// TODO(astsoa): addToContainerChain (NextContainer side table).
	} else if containerFlags&binder.ContainerFlagsIsBlockScopedContainer != 0 {
		b.blockScopeContainer = node
	}
	if containerFlags&binder.ContainerFlagsIsThisContainer != 0 {
		b.thisContainer = node
	}
	if containerFlags&binder.ContainerFlagsIsControlFlowContainer != 0 {
		saveCurrentFlow := b.currentFlow
		saveBreakTarget := b.currentBreakTarget
		saveContinueTarget := b.currentContinueTarget
		saveReturnTarget := b.currentReturnTarget
		saveExceptionTarget := b.currentExceptionTarget
		saveActiveLabelList := b.activeLabelList
		saveHasExplicitReturn := b.hasExplicitReturn
		saveSeenThisKeyword := b.seenThisKeyword
		isImmediatelyInvoked := (containerFlags&binder.ContainerFlagsIsFunctionExpression != 0 &&
			!b.hasSyntacticModifier(node, ast.ModifierFlagsAsync) &&
			!b.isGeneratorFunctionExpression(node) &&
			b.getImmediatelyInvokedFunctionExpression(node) != 0) || b.a.Kind(node) == ast.KindClassStaticBlockDeclaration
		// A non-async, non-generator IIFE is considered part of the containing control flow. Return statements behave
		// similarly to break statements that exit to a label just past the statement body.
		if !isImmediatelyInvoked {
			flowStart := b.fa.newFlowNode(ast.FlowFlagsStart)
			b.currentFlow = flowStart
			if containerFlags&(binder.ContainerFlagsIsFunctionExpression|binder.ContainerFlagsIsObjectLiteralOrClassExpressionMethodOrAccessor) != 0 {
				b.fa.Flows[flowStart].Node = node
			}
		}
		// We create a return control flow graph for IIFEs and constructors. For constructors
		// we use the return control flow graph in strict property initialization checks.
		if isImmediatelyInvoked || b.a.Kind(node) == ast.KindConstructor {
			b.currentReturnTarget = b.fa.newFlowNode(ast.FlowFlagsBranchLabel)
		} else {
			b.currentReturnTarget = 0
		}
		b.currentExceptionTarget = 0
		b.currentBreakTarget = 0
		b.currentContinueTarget = 0
		b.activeLabelList = nil
		b.hasExplicitReturn = false
		b.seenThisKeyword = false
		b.bindChildren(node)
		// Reset flags (for incremental scenarios)
		b.a.Headers[node].Flags &^= ast.NodeFlagsReachabilityAndEmitFlags | ast.NodeFlagsContainsThis
		if b.fa.Flows[b.currentFlow].Flags&ast.FlowFlagsUnreachable == 0 && containerFlags&binder.ContainerFlagsIsFunctionLike != 0 {
			if body, _, ok := b.bodyAndAsteriskOf(node); ok && b.nodeIsPresent(body) {
				b.a.Headers[node].Flags |= ast.NodeFlagsHasImplicitReturn
				if b.hasExplicitReturn {
					b.a.Headers[node].Flags |= ast.NodeFlagsHasExplicitReturn
				}
				b.fa.EndFlow[node] = b.currentFlow
			}
		}
		if b.seenThisKeyword {
			b.a.Headers[node].Flags |= ast.NodeFlagsContainsThis
		}
		if b.a.Kind(node) == ast.KindSourceFile {
			b.a.Headers[node].Flags |= b.emitFlags
			b.fa.EndFlow[node] = b.currentFlow
		}
		if b.currentReturnTarget != 0 {
			b.fa.addAntecedent(b.currentReturnTarget, b.currentFlow)
			b.currentFlow = b.finishFlowLabel(b.currentReturnTarget)
			if b.a.Kind(node) == ast.KindConstructor || b.a.Kind(node) == ast.KindClassStaticBlockDeclaration {
				b.setReturnFlowNode(node, b.currentFlow)
			}
		}
		if !isImmediatelyInvoked {
			b.currentFlow = saveCurrentFlow
		}
		b.currentBreakTarget = saveBreakTarget
		b.currentContinueTarget = saveContinueTarget
		b.currentReturnTarget = saveReturnTarget
		b.currentExceptionTarget = saveExceptionTarget
		b.activeLabelList = saveActiveLabelList
		b.hasExplicitReturn = saveHasExplicitReturn
		if containerFlags&binder.ContainerFlagsPropagatesThisKeyword != 0 {
			b.seenThisKeyword = saveSeenThisKeyword || b.seenThisKeyword
		} else {
			b.seenThisKeyword = saveSeenThisKeyword
		}
	} else if containerFlags&binder.ContainerFlagsIsInterface != 0 {
		saveSeenThisKeyword := b.seenThisKeyword
		b.seenThisKeyword = false
		b.bindChildren(node)
		if b.seenThisKeyword {
			b.a.Headers[node].Flags |= ast.NodeFlagsContainsThis
		} else {
			b.a.Headers[node].Flags &^= ast.NodeFlagsContainsThis
		}
		b.seenThisKeyword = saveSeenThisKeyword
	} else {
		b.bindChildren(node)
	}
	if b.a.Kind(node) == ast.KindSourceFile && b.a.Flags(node)&ast.NodeFlagsJavaScriptFile != 0 {
		// Binding of top-level JSTypeAliasDeclaration nodes is deferred to ensure CommonJS module
		// indicators, if any, are processed first.
		for _, statement := range b.a.ListNodes(b.a.AsSourceFile(node).Statements) {
			if b.a.Kind(statement) == ast.KindJSTypeAliasDeclaration {
				b.bindBlockScopedDeclaration(statement, ast.SymbolFlagsTypeAlias, ast.SymbolFlagsTypeAliasExcludes)
			}
		}
		// TODO(astsoa): declareCommonJSVariable("module"/"exports") for CommonJS files.
	}
	if b.a.Kind(node) == ast.KindSourceFile && (b.opts.IsExternalModule || b.opts.IsCommonJSModule) || b.isAmbientModule(node) {
		b.bindCommonJSTypeExports(b.symbolOf(node))
	}
	b.container = saveContainer
	b.thisContainer = saveThisContainer
	b.blockScopeContainer = savedBlockScopeContainer
}

func (b *Binder) bindCommonJSTypeExports(moduleSymbol SymbolIndex) {
	if moduleSymbol == 0 {
		return
	}
	moduleExports := b.sa.Table(b.sa.Symbols[moduleSymbol].Exports)
	if exportEquals := moduleExports[b.nameExportEquals]; exportEquals != 0 {
		for _, symbol := range moduleExports {
			sd := &b.sa.Symbols[symbol]
			if sd.Name != b.nameExportEquals && sd.Flags&(ast.SymbolFlagsType|ast.SymbolFlagsNamespace) != 0 {
				b.sa.Tables[b.exportsOf(exportEquals)][sd.Name] = symbol
				b.sa.Symbols[exportEquals].Flags |= ast.SymbolFlagsNamespaceModule
			}
		}
	}
}

func (b *Binder) bindEachStatementFunctionsFirst(statements []NodeIndex) {
	for _, node := range statements {
		if b.a.Kind(node) == ast.KindFunctionDeclaration {
			b.bind(node)
		}
	}
	for _, node := range statements {
		if b.a.Kind(node) != ast.KindFunctionDeclaration {
			b.bind(node)
		}
	}
}

// getContainerFlags ports binder.GetContainerFlags.
func (b *Binder) getContainerFlags(node NodeIndex) binder.ContainerFlags {
	switch b.a.Kind(node) {
	case ast.KindClassExpression, ast.KindClassDeclaration, ast.KindEnumDeclaration, ast.KindObjectLiteralExpression, ast.KindTypeLiteral,
		ast.KindJsxAttributes:
		return binder.ContainerFlagsIsContainer
	case ast.KindInterfaceDeclaration:
		return binder.ContainerFlagsIsContainer | binder.ContainerFlagsIsInterface
	case ast.KindModuleDeclaration, ast.KindTypeAliasDeclaration, ast.KindJSTypeAliasDeclaration, ast.KindMappedType, ast.KindIndexSignature:
		return binder.ContainerFlagsIsContainer | binder.ContainerFlagsHasLocals
	case ast.KindSourceFile:
		return binder.ContainerFlagsIsContainer | binder.ContainerFlagsIsControlFlowContainer | binder.ContainerFlagsHasLocals
	case ast.KindGetAccessor, ast.KindSetAccessor, ast.KindMethodDeclaration:
		if b.isObjectLiteralOrClassExpressionMethodOrAccessor(node) {
			return binder.ContainerFlagsIsContainer | binder.ContainerFlagsIsControlFlowContainer | binder.ContainerFlagsHasLocals | binder.ContainerFlagsIsFunctionLike | binder.ContainerFlagsIsObjectLiteralOrClassExpressionMethodOrAccessor | binder.ContainerFlagsIsThisContainer
		}
		return binder.ContainerFlagsIsContainer | binder.ContainerFlagsIsControlFlowContainer | binder.ContainerFlagsHasLocals | binder.ContainerFlagsIsFunctionLike | binder.ContainerFlagsIsThisContainer
	case ast.KindConstructor, ast.KindFunctionDeclaration, ast.KindClassStaticBlockDeclaration:
		return binder.ContainerFlagsIsContainer | binder.ContainerFlagsIsControlFlowContainer | binder.ContainerFlagsHasLocals | binder.ContainerFlagsIsFunctionLike | binder.ContainerFlagsIsThisContainer
	case ast.KindMethodSignature, ast.KindCallSignature, ast.KindFunctionType, ast.KindConstructSignature, ast.KindConstructorType:
		return binder.ContainerFlagsIsContainer | binder.ContainerFlagsIsControlFlowContainer | binder.ContainerFlagsHasLocals | binder.ContainerFlagsIsFunctionLike | binder.ContainerFlagsPropagatesThisKeyword
	case ast.KindFunctionExpression:
		return binder.ContainerFlagsIsContainer | binder.ContainerFlagsIsControlFlowContainer | binder.ContainerFlagsHasLocals | binder.ContainerFlagsIsFunctionLike | binder.ContainerFlagsIsFunctionExpression | binder.ContainerFlagsIsThisContainer
	case ast.KindArrowFunction:
		return binder.ContainerFlagsIsContainer | binder.ContainerFlagsIsControlFlowContainer | binder.ContainerFlagsHasLocals | binder.ContainerFlagsIsFunctionLike | binder.ContainerFlagsIsFunctionExpression | binder.ContainerFlagsPropagatesThisKeyword
	case ast.KindModuleBlock:
		return binder.ContainerFlagsIsControlFlowContainer
	case ast.KindPropertyDeclaration:
		if b.a.AsPropertyDeclaration(node).Initializer != 0 {
			return binder.ContainerFlagsIsControlFlowContainer | binder.ContainerFlagsIsThisContainer
		}
		return binder.ContainerFlagsNone
	case ast.KindCatchClause, ast.KindForStatement, ast.KindForInStatement, ast.KindForOfStatement, ast.KindCaseBlock:
		return binder.ContainerFlagsIsBlockScopedContainer | binder.ContainerFlagsHasLocals
	case ast.KindBlock:
		if b.isFunctionLikeKind(b.a.Kind(b.a.Parent(node))) || b.a.Kind(b.a.Parent(node)) == ast.KindClassStaticBlockDeclaration {
			return binder.ContainerFlagsNone
		}
		return binder.ContainerFlagsIsBlockScopedContainer | binder.ContainerFlagsHasLocals
	}
	return binder.ContainerFlagsNone
}

// ── predicate ports (from internal/ast/utilities.go) ───────────────────────

func (b *Binder) isAmbientModule(node NodeIndex) bool {
	if b.a.Kind(node) != ast.KindModuleDeclaration {
		return false
	}
	return b.a.Kind(b.a.AsModuleDeclaration(node).Name) == ast.KindStringLiteral || b.isGlobalScopeAugmentation(node)
}

func (b *Binder) isGlobalScopeAugmentation(node NodeIndex) bool {
	return b.a.AsModuleDeclaration(node).Keyword == ast.KindGlobalKeyword
}

func (b *Binder) isModuleAugmentationExternal(node NodeIndex) bool {
	switch b.a.Kind(b.a.Parent(node)) {
	case ast.KindSourceFile:
		return b.opts.IsExternalModule
	case ast.KindModuleBlock:
		grandParent := b.a.Parent(b.a.Parent(node))
		return b.isAmbientModule(grandParent) && b.a.Kind(b.a.Parent(grandParent)) == ast.KindSourceFile && !b.opts.IsExternalModule
	}
	return false
}

func (b *Binder) isImplicitlyExportedJSDocDeclaration(node NodeIndex) bool {
	if b.a.Kind(b.a.Parent(node)) != ast.KindSourceFile || !(b.opts.IsExternalModule || b.opts.IsCommonJSModule) {
		return false
	}
	if b.a.Kind(node) == ast.KindJSTypeAliasDeclaration {
		return true
	}
	// A reparsed ModuleDeclaration synthesized from a JSDoc @typedef/@callback
	// dotted name should also be treated as implicitly exported in modules.
	return b.a.Kind(node) == ast.KindModuleDeclaration && b.a.Flags(node)&ast.NodeFlagsReparsed != 0
}

func (b *Binder) isBindingPattern(name NodeIndex) bool {
	k := b.a.Kind(name)
	return k == ast.KindObjectBindingPattern || k == ast.KindArrayBindingPattern
}

// getRootDeclaration walks BindingElement chains up to the declaration.
func (b *Binder) getRootDeclaration(node NodeIndex) NodeIndex {
	for b.a.Kind(node) == ast.KindBindingElement {
		node = b.a.Parent(b.a.Parent(node)) // BindingElement -> BindingPattern -> declaration
	}
	return node
}

func (b *Binder) getCombinedNodeFlags(node NodeIndex) ast.NodeFlags {
	return getCombinedFlagsSoA(b.a, node, func(i NodeIndex) ast.NodeFlags { return b.a.Flags(i) })
}

func (b *Binder) getCombinedModifierFlags(node NodeIndex) ast.ModifierFlags {
	return getCombinedFlagsSoA(b.a, node, func(i NodeIndex) ast.ModifierFlags { return b.a.ListModifierFlags(b.modifiersOf(i)) })
}

func getCombinedFlagsSoA[T ~uint32](a *Arena, node NodeIndex, getFlags func(NodeIndex) T) T {
	for a.Kind(node) == ast.KindBindingElement {
		node = a.Parent(a.Parent(node))
	}
	flags := getFlags(node)
	if a.Kind(node) == ast.KindVariableDeclaration {
		node = a.Parent(node)
	}
	if node != 0 && a.Kind(node) == ast.KindVariableDeclarationList {
		flags |= getFlags(node)
		node = a.Parent(node)
	}
	if node != 0 && a.Kind(node) == ast.KindVariableStatement {
		flags |= getFlags(node)
	}
	return flags
}

func (b *Binder) isBlockOrCatchScoped(node NodeIndex) bool {
	if b.getCombinedNodeFlags(node)&ast.NodeFlagsBlockScoped != 0 {
		return true
	}
	root := b.getRootDeclaration(node)
	return b.a.Kind(root) == ast.KindVariableDeclaration && b.a.Kind(b.a.Parent(root)) == ast.KindCatchClause
}

func (b *Binder) isPartOfParameterDeclaration(node NodeIndex) bool {
	return b.a.Kind(b.getRootDeclaration(node)) == ast.KindParameter
}

func (b *Binder) hasSyntacticModifier(node NodeIndex, flags ast.ModifierFlags) bool {
	return b.a.ListModifierFlags(b.modifiersOf(node))&flags != 0
}

// modifiersOf returns the modifier list of the kinds the subset binds.
func (b *Binder) modifiersOf(node NodeIndex) ListIndex {
	switch b.a.Kind(node) {
	case ast.KindFunctionDeclaration:
		return b.a.AsFunctionDeclaration(node).Modifiers
	case ast.KindClassDeclaration:
		return b.a.AsClassDeclaration(node).Modifiers
	case ast.KindClassExpression:
		return b.a.AsClassExpression(node).Modifiers
	case ast.KindInterfaceDeclaration:
		return b.a.AsInterfaceDeclaration(node).Modifiers
	case ast.KindTypeAliasDeclaration, ast.KindJSTypeAliasDeclaration:
		return b.a.AsTypeAliasDeclaration(node).Modifiers
	case ast.KindEnumDeclaration:
		return b.a.AsEnumDeclaration(node).Modifiers
	case ast.KindModuleDeclaration:
		return b.a.AsModuleDeclaration(node).Modifiers
	case ast.KindVariableStatement:
		return b.a.AsVariableStatement(node).Modifiers
	case ast.KindImportDeclaration, ast.KindJSImportDeclaration:
		return b.a.AsImportDeclaration(node).Modifiers
	case ast.KindImportEqualsDeclaration:
		return b.a.AsImportEqualsDeclaration(node).Modifiers
	case ast.KindExportDeclaration:
		return b.a.AsExportDeclaration(node).Modifiers
	case ast.KindExportAssignment:
		return b.a.AsExportAssignment(node).Modifiers
	case ast.KindFunctionExpression:
		return b.a.AsFunctionExpression(node).Modifiers
	case ast.KindArrowFunction:
		return b.a.AsArrowFunction(node).Modifiers
	case ast.KindMethodDeclaration:
		return b.a.AsMethodDeclaration(node).Modifiers
	case ast.KindGetAccessor:
		return b.a.AsGetAccessorDeclaration(node).Modifiers
	case ast.KindSetAccessor:
		return b.a.AsSetAccessorDeclaration(node).Modifiers
	case ast.KindConstructor:
		return b.a.AsConstructorDeclaration(node).Modifiers
	case ast.KindPropertyDeclaration:
		return b.a.AsPropertyDeclaration(node).Modifiers
	case ast.KindClassStaticBlockDeclaration:
		return b.a.AsClassStaticBlockDeclaration(node).Modifiers
	case ast.KindParameter:
		return b.a.AsParameterDeclaration(node).Modifiers
	case ast.KindTypeParameter:
		return b.a.AsTypeParameterDeclaration(node).Modifiers
	case ast.KindPropertySignature:
		return b.a.AsPropertySignatureDeclaration(node).Modifiers
	case ast.KindMethodSignature:
		return b.a.AsMethodSignatureDeclaration(node).Modifiers
	case ast.KindIndexSignature:
		return b.a.AsIndexSignatureDeclaration(node).Modifiers
	case ast.KindPropertyAssignment:
		return b.a.AsPropertyAssignment(node).Modifiers
	case ast.KindShorthandPropertyAssignment:
		return b.a.AsShorthandPropertyAssignment(node).Modifiers
	}
	return 0
}

func (b *Binder) moduleExportNameIsDefault(name NodeIndex) bool {
	switch b.a.Kind(name) {
	case ast.KindIdentifier:
		return b.a.AsIdentifier(name).Text == b.nameDefault
	case ast.KindStringLiteral:
		return b.a.AsStringLiteral(name).Text == b.nameDefault
	}
	return false
}

func (b *Binder) expressionIsAlias(node NodeIndex) bool {
	return b.isEntityNameExpression(node) || b.a.Kind(node) == ast.KindClassExpression
}

func (b *Binder) isEntityNameExpression(node NodeIndex) bool {
	if b.a.Kind(node) == ast.KindIdentifier {
		return true
	}
	if b.a.Kind(node) == ast.KindPropertyAccessExpression {
		p := b.a.AsPropertyAccessExpression(node)
		return b.a.Kind(p.Name) == ast.KindIdentifier && b.isEntityNameExpression(p.Expression)
	}
	return false
}

// isLocalsContainer mirrors ast.IsLocalsContainer for the kinds reachable as
// b.container in this subset.
func (b *Binder) isLocalsContainer(node NodeIndex) bool {
	switch b.a.Kind(node) {
	case ast.KindSourceFile, ast.KindModuleDeclaration, ast.KindBlock, ast.KindModuleBlock,
		ast.KindTypeAliasDeclaration, ast.KindJSTypeAliasDeclaration, ast.KindMappedType, ast.KindIndexSignature,
		ast.KindFunctionDeclaration, ast.KindFunctionExpression, ast.KindArrowFunction, ast.KindMethodDeclaration,
		ast.KindMethodSignature, ast.KindConstructor, ast.KindGetAccessor, ast.KindSetAccessor,
		ast.KindCallSignature, ast.KindConstructSignature, ast.KindFunctionType, ast.KindConstructorType,
		ast.KindClassStaticBlockDeclaration, ast.KindCatchClause, ast.KindForStatement, ast.KindForInStatement,
		ast.KindForOfStatement, ast.KindCaseBlock:
		return true
	}
	return false
}

func (b *Binder) isFunctionLikeKind(k ast.Kind) bool {
	switch k {
	case ast.KindFunctionDeclaration, ast.KindFunctionExpression, ast.KindArrowFunction, ast.KindMethodDeclaration,
		ast.KindMethodSignature, ast.KindConstructor, ast.KindGetAccessor, ast.KindSetAccessor,
		ast.KindCallSignature, ast.KindConstructSignature, ast.KindIndexSignature, ast.KindFunctionType,
		ast.KindConstructorType:
		return true
	}
	return false
}
