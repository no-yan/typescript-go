package astsoa

import (
	"strconv"

	"github.com/microsoft/typescript-go/internal/ast"
	"github.com/microsoft/typescript-go/internal/core"
)

// This file completes the declaration layer with member-level symbols:
// class/interface/object-literal members, parameters, and type parameters.
// It mirrors the corresponding functions in internal/binder/binder.go.

func (b *Binder) bindPropertyWorker(node NodeIndex) {
	isAutoAccessor := b.isAutoAccessorPropertyDeclaration(node)
	includes := core.IfElse(isAutoAccessor, ast.SymbolFlagsAccessor, ast.SymbolFlagsProperty)
	excludes := core.IfElse(isAutoAccessor, ast.SymbolFlagsAccessorExcludes, ast.SymbolFlagsPropertyExcludes)
	b.bindPropertyOrMethodOrAccessor(node, includes|b.getOptionalSymbolFlagForNode(node), excludes)
}

func (b *Binder) bindPropertyOrMethodOrAccessor(node NodeIndex, symbolFlags ast.SymbolFlags, symbolExcludes ast.SymbolFlags) {
	if !b.opts.IsDeclarationFile && b.a.Flags(node)&ast.NodeFlagsAmbient == 0 && b.isAsyncFunction(node) {
		b.emitFlags |= ast.NodeFlagsHasAsyncFunctions
	}
	if b.currentFlow != 0 && b.isObjectLiteralOrClassExpressionMethodOrAccessor(node) {
		b.setFlowNode(node, b.currentFlow)
	}
	if b.hasDynamicName(node) {
		b.bindAnonymousDeclaration(node, symbolFlags, b.nameComputed)
	} else {
		b.declareSymbolAndAddToSymbolTable(node, symbolFlags, symbolExcludes)
	}
}

func (b *Binder) bindFunctionOrConstructorType(node NodeIndex) {
	// For a given function symbol "<...>(...) => T" we want to generate a symbol identical
	// to the one we would get for: { <...>(...): T }
	symbol := b.newSymbol(ast.SymbolFlagsSignature, b.getDeclarationName(node))
	b.addDeclarationToSymbol(symbol, node, ast.SymbolFlagsSignature)
	typeLiteralSymbol := b.newSymbol(ast.SymbolFlagsTypeLiteral, b.nameType)
	b.addDeclarationToSymbol(typeLiteralSymbol, node, ast.SymbolFlagsTypeLiteral)
	members := b.membersOf(typeLiteralSymbol)
	b.sa.Tables[members][b.sa.Symbols[symbol].Name] = symbol
}

func (b *Binder) bindTypeParameter(node NodeIndex) {
	if b.a.Kind(b.a.Parent(node)) == ast.KindInferType {
		container := b.getInferTypeContainer(b.a.Parent(node))
		if container != 0 {
			b.declareSymbol(b.getLocals(container), 0 /*parent*/, node, ast.SymbolFlagsTypeParameter, ast.SymbolFlagsTypeParameterExcludes)
		} else {
			b.bindAnonymousDeclaration(node, ast.SymbolFlagsTypeParameter, b.getDeclarationName(node))
		}
	} else {
		b.declareSymbolAndAddToSymbolTable(node, ast.SymbolFlagsTypeParameter, ast.SymbolFlagsTypeParameterExcludes)
	}
}

// getInferTypeContainer finds the conditional type whose extends-type
// position contains node (mirrors Binder.getInferTypeContainer).
func (b *Binder) getInferTypeContainer(node NodeIndex) NodeIndex {
	for n := node; n != 0; n = b.a.Parent(n) {
		parent := b.a.Parent(n)
		if parent != 0 && b.a.Kind(parent) == ast.KindConditionalType && b.a.AsConditionalTypeNode(parent).ExtendsType == n {
			return parent
		}
	}
	return 0
}

func (b *Binder) bindParameter(node NodeIndex) {
	// Strict-mode eval/arguments checks are elided (diagnostics only).
	decl := b.a.AsParameterDeclaration(node)
	if b.isBindingPattern(decl.Name) {
		index := b.parameterIndex(node)
		b.bindAnonymousDeclaration(node, ast.SymbolFlagsFunctionScopedVariable, b.a.Intern("__"+strconv.Itoa(index)))
	} else {
		b.declareSymbolAndAddToSymbolTable(node, ast.SymbolFlagsFunctionScopedVariable, ast.SymbolFlagsParameterExcludes)
	}
	// If this is a property-parameter, then also declare the property symbol into the
	// containing class.
	if b.isParameterPropertyDeclaration(node) {
		classDeclaration := b.a.Parent(b.a.Parent(node))
		classSymbol := b.symbolOf(classDeclaration)
		flags := ast.SymbolFlagsProperty | core.IfElse(decl.QuestionToken != 0, ast.SymbolFlagsOptional, ast.SymbolFlagsNone)
		b.declareSymbol(b.membersOf(classSymbol), classSymbol, node, flags, ast.SymbolFlagsPropertyExcludes)
	}
}

// parameterIndex returns node's position in its parent's parameter list.
func (b *Binder) parameterIndex(node NodeIndex) int {
	for i, p := range b.a.ListNodes(b.parametersOf(b.a.Parent(node))) {
		if p == node {
			return i
		}
	}
	return -1
}

func (b *Binder) parametersOf(node NodeIndex) ListIndex {
	switch b.a.Kind(node) {
	case ast.KindFunctionDeclaration:
		return b.a.AsFunctionDeclaration(node).Parameters
	case ast.KindFunctionExpression:
		return b.a.AsFunctionExpression(node).Parameters
	case ast.KindArrowFunction:
		return b.a.AsArrowFunction(node).Parameters
	case ast.KindMethodDeclaration:
		return b.a.AsMethodDeclaration(node).Parameters
	case ast.KindMethodSignature:
		return b.a.AsMethodSignatureDeclaration(node).Parameters
	case ast.KindConstructor:
		return b.a.AsConstructorDeclaration(node).Parameters
	case ast.KindGetAccessor:
		return b.a.AsGetAccessorDeclaration(node).Parameters
	case ast.KindSetAccessor:
		return b.a.AsSetAccessorDeclaration(node).Parameters
	case ast.KindCallSignature:
		return b.a.AsCallSignatureDeclaration(node).Parameters
	case ast.KindConstructSignature:
		return b.a.AsConstructSignatureDeclaration(node).Parameters
	case ast.KindIndexSignature:
		return b.a.AsIndexSignatureDeclaration(node).Parameters
	case ast.KindFunctionType:
		return b.a.AsFunctionTypeNode(node).Parameters
	case ast.KindConstructorType:
		return b.a.AsConstructorTypeNode(node).Parameters
	}
	return 0
}

// ── name/member predicates (ports of internal/ast/utilities.go) ────────────

func (b *Binder) getOptionalSymbolFlagForNode(node NodeIndex) ast.SymbolFlags {
	if postfix := b.postfixTokenOf(node); postfix != 0 && b.a.Kind(postfix) == ast.KindQuestionToken {
		return ast.SymbolFlagsOptional
	}
	return ast.SymbolFlagsNone
}

func (b *Binder) postfixTokenOf(node NodeIndex) NodeIndex {
	switch b.a.Kind(node) {
	case ast.KindPropertyDeclaration:
		return b.a.AsPropertyDeclaration(node).PostfixToken
	case ast.KindPropertySignature:
		return b.a.AsPropertySignatureDeclaration(node).PostfixToken
	case ast.KindMethodDeclaration:
		return b.a.AsMethodDeclaration(node).PostfixToken
	case ast.KindMethodSignature:
		return b.a.AsMethodSignatureDeclaration(node).PostfixToken
	case ast.KindPropertyAssignment:
		return b.a.AsPropertyAssignment(node).PostfixToken
	case ast.KindShorthandPropertyAssignment:
		return b.a.AsShorthandPropertyAssignment(node).PostfixToken
	}
	return 0
}

func (b *Binder) hasDynamicName(node NodeIndex) bool {
	name := b.nameOfDeclaration(node)
	return name != 0 && b.isDynamicName(name)
}

func (b *Binder) isDynamicName(name NodeIndex) bool {
	// The ElementAccessExpression form only arises from JS assignment
	// declarations, which are not ported.
	if b.a.Kind(name) != ast.KindComputedPropertyName {
		return false
	}
	expr := b.a.AsComputedPropertyName(name).Expression
	return !b.isStringOrNumericLiteralLike(expr) && !b.isSignedNumericLiteral(expr)
}

func (b *Binder) isSignedNumericLiteral(node NodeIndex) bool {
	if b.a.Kind(node) != ast.KindPrefixUnaryExpression {
		return false
	}
	u := b.a.AsPrefixUnaryExpression(node)
	return (u.Operator == ast.KindPlusToken || u.Operator == ast.KindMinusToken) && b.a.Kind(u.Operand) == ast.KindNumericLiteral
}

func (b *Binder) isAutoAccessorPropertyDeclaration(node NodeIndex) bool {
	return b.a.Kind(node) == ast.KindPropertyDeclaration && b.hasSyntacticModifier(node, ast.ModifierFlagsAccessor)
}

func (b *Binder) isObjectLiteralMethod(node NodeIndex) bool {
	return b.a.Kind(node) == ast.KindMethodDeclaration && b.a.Kind(b.a.Parent(node)) == ast.KindObjectLiteralExpression
}

func (b *Binder) isParameterPropertyDeclaration(node NodeIndex) bool {
	return b.hasSyntacticModifier(node, ast.ModifierFlagsParameterPropertyModifier) &&
		b.a.Kind(b.a.Parent(node)) == ast.KindConstructor
}

// isStatic ports ast.IsStatic: class elements with a static modifier, plus
// static blocks.
func (b *Binder) isStatic(node NodeIndex) bool {
	switch b.a.Kind(node) {
	case ast.KindClassStaticBlockDeclaration:
		return true
	case ast.KindPropertyDeclaration, ast.KindMethodDeclaration, ast.KindGetAccessor, ast.KindSetAccessor,
		ast.KindIndexSignature, ast.KindConstructor, ast.KindSemicolonClassElement:
		return b.hasSyntacticModifier(node, ast.ModifierFlagsStatic)
	}
	return false
}

// containingClassOf ports ast.GetContainingClass.
func (b *Binder) containingClassOf(node NodeIndex) NodeIndex {
	for n := b.a.Parent(node); n != 0; n = b.a.Parent(n) {
		if k := b.a.Kind(n); k == ast.KindClassDeclaration || k == ast.KindClassExpression {
			return n
		}
	}
	return 0
}

// getSymbolNameForPrivateIdentifier mirrors binder.GetSymbolNameForPrivateIdentifier
// with the arena's SymbolIndex standing in for the global symbol ID. The
// numeric component therefore differs from the oracle; the lockstep comparer
// normalizes it.
func (b *Binder) getSymbolNameForPrivateIdentifier(containingClassSymbol SymbolIndex, description StrIndex) StrIndex {
	return b.a.Intern(ast.InternalSymbolNamePrefix + "#" + strconv.Itoa(int(containingClassSymbol)) + "@" + b.a.String(description))
}

// textOfName returns the text of literal-like name nodes.
func (b *Binder) textOfName(name NodeIndex) (StrIndex, bool) {
	switch b.a.Kind(name) {
	case ast.KindIdentifier:
		return b.a.AsIdentifier(name).Text, true
	case ast.KindPrivateIdentifier:
		return b.a.AsPrivateIdentifier(name).Text, true
	case ast.KindStringLiteral:
		return b.a.AsStringLiteral(name).Text, true
	case ast.KindNoSubstitutionTemplateLiteral:
		return b.a.AsNoSubstitutionTemplateLiteral(name).Text, true
	case ast.KindNumericLiteral:
		return b.a.AsNumericLiteral(name).Text, true
	}
	return 0, false
}
