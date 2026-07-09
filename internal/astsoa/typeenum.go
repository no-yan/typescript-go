package astsoa

// Enum declared types, the constant-expression evaluator behind enum member
// values, entity-name resolution for qualified references, and array type
// nodes. Ports (checker.go / evaluator.go): getDeclaredTypeOfEnum,
// getDeclaredTypeOfEnumMember, computeEnumMemberValues, evaluator.NewEvaluator,
// evaluateEntity, resolveEntityName/resolveQualifiedName, and
// getTypeFromArrayTypeNode/createArrayType.

import (
	"github.com/microsoft/typescript-go/internal/ast"
	"github.com/microsoft/typescript-go/internal/checker"
	"github.com/microsoft/typescript-go/internal/jsnum"
)

// ── constant evaluation (internal/evaluator port over arena nodes) ──────────

type evalKind uint8

const (
	evalNone evalKind = iota
	evalNum
	evalStr
)

// evalValue is the pointer-free analogue of evaluator.Result's Value: a JS
// number, an interned string, or no value.
type evalValue struct {
	kind evalKind
	num  jsnum.Number
	str  GStrIndex
}

func numValue(n jsnum.Number) evalValue { return evalValue{kind: evalNum, num: n} }

// evalEnumExpr ports the evaluator.NewEvaluator closure body (value tracking
// only — the syntactically-string and cross-file bits feed diagnostics, which
// are out of scope). location is the enum member whose initializer is being
// computed, or zero from constant-variable initializers.
func (tr *TypeResolver) evalEnumExpr(nr NodeRef, location NodeRef) evalValue {
	a := tr.fileArena(nr.Arena)
	for a.Kind(nr.Node) == ast.KindParenthesizedExpression {
		nr = NodeRef{Arena: nr.Arena, Node: a.AsParenthesizedExpression(nr.Node).Expression}
	}
	switch a.Kind(nr.Node) {
	case ast.KindPrefixUnaryExpression:
		p := a.AsPrefixUnaryExpression(nr.Node)
		v := tr.evalEnumExpr(NodeRef{Arena: nr.Arena, Node: p.Operand}, location)
		if v.kind == evalNum {
			switch p.Operator {
			case ast.KindPlusToken:
				return numValue(v.num)
			case ast.KindMinusToken:
				return numValue(-v.num)
			case ast.KindTildeToken:
				return numValue(v.num.BitwiseNOT())
			}
		}
	case ast.KindBinaryExpression:
		b := a.AsBinaryExpression(nr.Node)
		left := tr.evalEnumExpr(NodeRef{Arena: nr.Arena, Node: b.Left}, location)
		right := tr.evalEnumExpr(NodeRef{Arena: nr.Arena, Node: b.Right}, location)
		op := a.Kind(b.OperatorToken)
		if left.kind == evalNum && right.kind == evalNum {
			l, r := left.num, right.num
			switch op {
			case ast.KindBarToken:
				return numValue(l.BitwiseOR(r))
			case ast.KindAmpersandToken:
				return numValue(l.BitwiseAND(r))
			case ast.KindGreaterThanGreaterThanToken:
				return numValue(l.SignedRightShift(r))
			case ast.KindGreaterThanGreaterThanGreaterThanToken:
				return numValue(l.UnsignedRightShift(r))
			case ast.KindLessThanLessThanToken:
				return numValue(l.LeftShift(r))
			case ast.KindCaretToken:
				return numValue(l.BitwiseXOR(r))
			case ast.KindAsteriskToken:
				return numValue(l * r)
			case ast.KindSlashToken:
				return numValue(l / r)
			case ast.KindPlusToken:
				return numValue(l + r)
			case ast.KindMinusToken:
				return numValue(l - r)
			case ast.KindPercentToken:
				return numValue(l.Remainder(r))
			case ast.KindAsteriskAsteriskToken:
				return numValue(l.Exponentiate(r))
			}
		}
		if op == ast.KindPlusToken && (left.kind != evalNone && right.kind != evalNone) &&
			(left.kind == evalStr || right.kind == evalStr) {
			return evalValue{kind: evalStr, str: tr.ps.Intern(tr.evalString(left) + tr.evalString(right))}
		}
	case ast.KindStringLiteral:
		return evalValue{kind: evalStr, str: tr.ps.GStr(nr.Arena, a.AsStringLiteral(nr.Node).Text)}
	case ast.KindNoSubstitutionTemplateLiteral:
		return evalValue{kind: evalStr, str: tr.ps.GStr(nr.Arena, a.AsNoSubstitutionTemplateLiteral(nr.Node).Text)}
	case ast.KindTemplateExpression:
		return tr.evalTemplate(nr, location)
	case ast.KindNumericLiteral:
		return numValue(jsnum.FromString(a.String(a.AsNumericLiteral(nr.Node).Text)))
	case ast.KindIdentifier:
		return tr.evalEntity(nr, location)
	case ast.KindPropertyAccessExpression, ast.KindElementAccessExpression:
		return tr.evalEntity(nr, location)
	}
	return evalValue{}
}

func (tr *TypeResolver) evalString(v evalValue) string {
	if v.kind == evalNum {
		return v.num.String()
	}
	return tr.ps.GString(v.str)
}

// evalTemplate ports evaluateTemplateExpression: every span must evaluate to
// a value; numbers stringify into the result.
func (tr *TypeResolver) evalTemplate(nr NodeRef, location NodeRef) evalValue {
	a := tr.fileArena(nr.Arena)
	e := a.AsTemplateExpression(nr.Node)
	out := a.String(a.AsTemplateHead(e.Head).Text)
	for _, span := range a.ListNodes(e.TemplateSpans) {
		s := a.AsTemplateSpan(span)
		v := tr.evalEnumExpr(NodeRef{Arena: nr.Arena, Node: s.Expression}, location)
		if v.kind == evalNone {
			return evalValue{}
		}
		out += tr.evalString(v)
		switch a.Kind(s.Literal) {
		case ast.KindTemplateMiddle:
			out += a.String(a.AsTemplateMiddle(s.Literal).Text)
		case ast.KindTemplateTail:
			out += a.String(a.AsTemplateTail(s.Literal).Text)
		}
	}
	return evalValue{kind: evalStr, str: tr.ps.Intern(out)}
}

// evalEntity ports checker.evaluateEntity: identifiers and dotted names that
// resolve to enum members or constant variables.
func (tr *TypeResolver) evalEntity(nr NodeRef, location NodeRef) evalValue {
	a := tr.fileArena(nr.Arena)
	var sym SymbolRef
	switch a.Kind(nr.Node) {
	case ast.KindIdentifier, ast.KindPropertyAccessExpression:
		sym = tr.resolveEntityNameRef(nr, ast.SymbolFlagsValue)
	case ast.KindElementAccessExpression:
		e := a.AsElementAccessExpression(nr.Node)
		if a.Kind(e.ArgumentExpression) != ast.KindStringLiteral {
			return evalValue{}
		}
		root := tr.resolveEntityNameRef(NodeRef{Arena: nr.Arena, Node: e.Expression}, ast.SymbolFlagsValue)
		if root.Sym == 0 || tr.ps.FlagsOf(root)&ast.SymbolFlagsEnum == 0 {
			return evalValue{}
		}
		name := tr.ps.GStr(nr.Arena, a.AsStringLiteral(e.ArgumentExpression).Text)
		sym = tr.ps.lookupHandle(tr.ps.exportsOf(root), name)
		if sym.Sym != 0 {
			sym = tr.ps.getMerged(sym)
		}
	}
	if sym.Sym == 0 {
		return evalValue{}
	}
	if tr.ps.FlagsOf(sym)&ast.SymbolFlagsEnumMember != 0 {
		decl := tr.ps.ValueDeclOf(sym)
		if decl.Node == 0 || decl == location {
			return evalValue{}
		}
		return tr.getEnumMemberValue(decl)
	}
	// isConstantVariable arm: const, unannotated, initialized.
	if tr.ps.FlagsOf(sym)&ast.SymbolFlagsVariable != 0 {
		decl := tr.ps.ValueDeclOf(sym)
		if decl.Node != 0 && decl != location && tr.ps.kindOf(decl) == ast.KindVariableDeclaration && tr.isConstDeclaration(decl) {
			da := tr.fileArena(decl.Arena)
			v := da.AsVariableDeclaration(decl.Node)
			if v.Type == 0 && v.Initializer != 0 {
				return tr.evalEnumExpr(NodeRef{Arena: decl.Arena, Node: v.Initializer}, decl)
			}
		}
	}
	return evalValue{}
}

// ── enum member values (computeEnumMemberValues) ────────────────────────────

// getEnumMemberValue mirrors checker.getEnumMemberValue: values compute once
// per enum declaration, in member order.
func (tr *TypeResolver) getEnumMemberValue(member NodeRef) evalValue {
	a := tr.fileArena(member.Arena)
	tr.computeEnumMemberValues(NodeRef{Arena: member.Arena, Node: a.Parent(member.Node)})
	return tr.enumValues[member]
}

func (tr *TypeResolver) computeEnumMemberValues(decl NodeRef) {
	if tr.enumValuesDone[decl] {
		return
	}
	tr.enumValuesDone[decl] = true
	a := tr.fileArena(decl.Arena)
	if a.Kind(decl.Node) != ast.KindEnumDeclaration {
		return
	}
	ed := a.AsEnumDeclaration(decl.Node)
	autoValue := jsnum.Number(0)
	hasAuto := true
	for _, m := range a.ListNodes(ed.Members) {
		member := NodeRef{Arena: decl.Arena, Node: m}
		result := tr.computeEnumMemberValue(decl, member, autoValue, hasAuto)
		tr.enumValues[member] = result
		if result.kind == evalNum {
			autoValue = result.num + 1
			hasAuto = true
		} else {
			hasAuto = false
		}
	}
}

func (tr *TypeResolver) computeEnumMemberValue(decl, member NodeRef, autoValue jsnum.Number, hasAuto bool) evalValue {
	a := tr.fileArena(member.Arena)
	em := a.AsEnumMember(member.Node)
	if em.Initializer != 0 {
		// computeConstantEnumMemberValue (its error arms only diagnose).
		return tr.evalEnumExpr(NodeRef{Arena: member.Arena, Node: em.Initializer}, member)
	}
	// Ambient non-const enum members without initializers are computed.
	if a.Flags(decl.Node)&ast.NodeFlagsAmbient != 0 && !tr.isEnumConst(decl) {
		return evalValue{}
	}
	if !hasAuto {
		return evalValue{}
	}
	return numValue(autoValue)
}

func (tr *TypeResolver) isEnumConst(decl NodeRef) bool {
	a := tr.fileArena(decl.Arena)
	return a.ListModifierFlags(a.AsEnumDeclaration(decl.Node).Modifiers)&ast.ModifierFlagsConst != 0
}

// ── enum declared types (getDeclaredTypeOfEnum / ...OfEnumMember) ───────────

// declaredTypeOfEnum mirrors checker.getDeclaredTypeOfEnum: the union of the
// member literal types (with the enum symbol as alias), each member's
// declared type recorded as the fresh literal along the way.
func (tr *TypeResolver) declaredTypeOfEnum(sym SymbolRef) TypeIndex {
	if t, ok := tr.declared[sym]; ok {
		return t
	}
	var memberTypes []TypeIndex
	for _, d := range tr.ps.DeclsOf(sym) {
		a := tr.fileArena(d.Arena)
		if a.Kind(d.Node) != ast.KindEnumDeclaration {
			continue
		}
		for _, m := range a.ListNodes(a.AsEnumDeclaration(d.Node).Members) {
			member := NodeRef{Arena: d.Arena, Node: m}
			if !tr.hasBindableEnumName(member) {
				continue
			}
			memberSym := tr.nodeSymbol(member)
			if memberSym.Sym == 0 {
				continue
			}
			v := tr.getEnumMemberValue(member)
			var mt TypeIndex
			if v.kind != evalNone {
				mt = tr.ta.GetEnumLiteralType(v, sym, memberSym)
			} else {
				mt = tr.ta.NewComputedEnumType(memberSym)
			}
			if _, ok := tr.declared[memberSym]; !ok {
				tr.declared[memberSym] = tr.ta.GetFreshTypeOfLiteralType(mt)
			}
			memberTypes = append(memberTypes, mt)
		}
	}
	var enumType TypeIndex
	if len(memberTypes) != 0 {
		enumType = tr.ta.GetEnumUnionType(memberTypes, sym)
	} else {
		enumType = tr.ta.NewComputedEnumType(sym)
	}
	tr.declared[sym] = enumType
	return enumType
}

// declaredTypeOfEnumMember mirrors checker.getDeclaredTypeOfEnumMember: the
// member's fresh literal, populated as a side effect of the enum's declared
// type (with the enum type itself as the no-bindable-name fallback).
func (tr *TypeResolver) declaredTypeOfEnumMember(sym SymbolRef) TypeIndex {
	if t, ok := tr.declared[sym]; ok {
		return t
	}
	parent := tr.ps.parentOf(sym)
	if parent.Sym == 0 {
		// Fall back through the declaration's enclosing enum declaration.
		decl := tr.ps.ValueDeclOf(sym)
		if decl.Node == 0 {
			return tr.ta.Unsupported("enum-member:no-decl")
		}
		a := tr.fileArena(decl.Arena)
		parent = tr.nodeSymbol(NodeRef{Arena: decl.Arena, Node: a.Parent(decl.Node)})
		if parent.Sym == 0 {
			return tr.ta.Unsupported("enum-member:no-parent")
		}
	}
	enumType := tr.declaredTypeOfEnum(tr.ps.getMerged(parent))
	if t, ok := tr.declared[sym]; ok {
		return t
	}
	tr.declared[sym] = enumType
	return enumType
}

// hasBindableEnumName mirrors hasBindableName for enum members: everything
// except computed names with non-literal expressions (which the checker
// diagnoses and skips).
func (tr *TypeResolver) hasBindableEnumName(member NodeRef) bool {
	a := tr.fileArena(member.Arena)
	name := a.AsEnumMember(member.Node).Name
	if a.Kind(name) != ast.KindComputedPropertyName {
		return true
	}
	inner := a.AsComputedPropertyName(name).Expression
	switch a.Kind(inner) {
	case ast.KindStringLiteral, ast.KindNoSubstitutionTemplateLiteral, ast.KindNumericLiteral:
		return true
	}
	return false
}

// ── entity names (resolveEntityName / resolveQualifiedName) ─────────────────

// resolveEntityNameRef ports checker.resolveEntityName for identifiers,
// qualified names, and property-access entity expressions (ignoreErrors
// semantics — nil resolution surfaces as a zero ref).
func (tr *TypeResolver) resolveEntityNameRef(nr NodeRef, meaning ast.SymbolFlags) SymbolRef {
	a := tr.fileArena(nr.Arena)
	var sym SymbolRef
	switch a.Kind(nr.Node) {
	case ast.KindIdentifier:
		name := a.AsIdentifier(nr.Node).Text
		sym = tr.resolver(nr.Arena).ResolveRef(nr.Node, name, meaning)
	case ast.KindQualifiedName:
		q := a.AsQualifiedName(nr.Node)
		sym = tr.resolveQualifiedNameRef(nr, q.Left, q.Right, meaning)
	case ast.KindPropertyAccessExpression:
		p := a.AsPropertyAccessExpression(nr.Node)
		sym = tr.resolveQualifiedNameRef(nr, p.Expression, p.Name, meaning)
	default:
		return SymbolRef{}
	}
	if sym.Sym == 0 {
		return SymbolRef{}
	}
	sym = tr.ps.getMerged(sym)
	// We know a symbol with the requested meaning exists along the alias
	// chain; resolve until we find it.
	for tr.ps.FlagsOf(sym)&meaning == 0 && tr.ps.FlagsOf(sym)&ast.SymbolFlagsAlias != 0 {
		next := tr.ps.ResolveAlias(sym)
		if next.Sym == 0 {
			return SymbolRef{}
		}
		sym = tr.ps.getMerged(next)
	}
	return sym
}

// resolveQualifiedNameRef ports checker.resolveQualifiedName: resolve the
// left side as a namespace, then the right name among its exports.
func (tr *TypeResolver) resolveQualifiedNameRef(nr NodeRef, left, right NodeIndex, meaning ast.SymbolFlags) SymbolRef {
	a := tr.fileArena(nr.Arena)
	ns := tr.resolveEntityNameRef(NodeRef{Arena: nr.Arena, Node: left}, ast.SymbolFlagsNamespace)
	if ns.Sym == 0 || a.Kind(right) != ast.KindIdentifier {
		return SymbolRef{}
	}
	name := tr.ps.GStr(nr.Arena, a.AsIdentifier(right).Text)
	sym := tr.getExportedSymbol(ns, name, meaning)
	if sym.Sym == 0 && tr.ps.FlagsOf(ns)&ast.SymbolFlagsAlias != 0 {
		if target := tr.ps.ResolveAlias(ns); target.Sym != 0 {
			sym = tr.getExportedSymbol(tr.ps.getMerged(target), name, meaning)
		}
	}
	return sym
}

// getExportedSymbol ports getSymbol(getExportsOfSymbol(ns), name, meaning):
// the meaning check accepts aliases whose target carries the meaning.
func (tr *TypeResolver) getExportedSymbol(ns SymbolRef, name GStrIndex, meaning ast.SymbolFlags) SymbolRef {
	exports := tr.ps.exportsOf(ns)
	if tr.ps.FlagsOf(ns)&ast.SymbolFlagsModule != 0 {
		exports = tableHandle{pt: tr.ps.ExportsOfModule(ns)}
	}
	found := tr.ps.lookupHandle(exports, name)
	if found.Sym == 0 {
		return SymbolRef{}
	}
	found = tr.ps.getMerged(found)
	flags := tr.ps.FlagsOf(found)
	if flags&meaning != 0 {
		return found
	}
	if flags&ast.SymbolFlagsAlias != 0 && tr.ps.SymbolFlagsWithAliases(found)&meaning != 0 {
		return found
	}
	return SymbolRef{}
}

// ── array type nodes (getTypeFromArrayTypeNode / createArrayType) ───────────

// globalType mirrors checker.getGlobalType for the interface globals the
// ported type nodes need (Array, ReadonlyArray).
func (tr *TypeResolver) globalType(name string) TypeIndex {
	sym := tr.ps.lookupHandle(tableHandle{pt: tr.ps.Globals}, tr.ps.Intern(name))
	if sym.Sym == 0 {
		return tr.ta.Unsupported("global:" + name)
	}
	sym = tr.ps.getMerged(sym)
	if tr.ps.FlagsOf(sym)&ast.SymbolFlagsInterface == 0 {
		return tr.ta.Unsupported("global-non-interface:" + name)
	}
	return tr.DeclaredTypeOfInterface(sym)
}

// createArrayType mirrors checker.createArrayTypeEx via
// createTypeFromGenericGlobalType.
func (tr *TypeResolver) createArrayType(elem TypeIndex, readonly bool) TypeIndex {
	name := "Array"
	if readonly {
		name = "ReadonlyArray"
	}
	g := tr.globalType(name)
	if _, bad := tr.ta.IsUnsupported(g); bad {
		return g
	}
	return tr.CreateTypeReference(g, []TypeIndex{elem}, checker.ObjectFlagsNone)
}

// typeFromArrayTypeNode is getTypeFromArrayOrTupleTypeNode's plain-array arm
// (the deferred-reference variant produces structurally identical types).
func (tr *TypeResolver) typeFromArrayTypeNode(nr NodeRef, readonly bool) TypeIndex {
	a := tr.fileArena(nr.Arena)
	elem := tr.TypeFromTypeNode(NodeRef{Arena: nr.Arena, Node: a.AsArrayTypeNode(nr.Node).ElementType})
	if _, bad := tr.ta.IsUnsupported(elem); bad {
		return elem
	}
	return tr.createArrayType(elem, readonly)
}
