package astsoa

import (
	"github.com/microsoft/typescript-go/internal/ast"
)

// GetModuleInstanceState is the arena port of ast.GetModuleInstanceState —
// the first semantic (binder-feeding) computation running on the SoA
// representation. Structure and semantics mirror internal/ast/utilities.go;
// the arena's Parent links are always set, but the virtual-ancestor stack is
// kept so the two implementations stay structurally comparable.
func GetModuleInstanceState(a *Arena, module NodeIndex) ast.ModuleInstanceState {
	return getModuleInstanceState(a, module, nil, nil)
}

func getModuleInstanceState(a *Arena, node NodeIndex, ancestors []NodeIndex, visited map[NodeIndex]ast.ModuleInstanceState) ast.ModuleInstanceState {
	if body := a.AsModuleDeclaration(node).Body; body != 0 {
		return getModuleInstanceStateCached(a, body, append(ancestors, node), visited)
	}
	return ast.ModuleInstanceStateInstantiated
}

func getModuleInstanceStateCached(a *Arena, node NodeIndex, ancestors []NodeIndex, visited map[NodeIndex]ast.ModuleInstanceState) ast.ModuleInstanceState {
	if visited == nil {
		visited = make(map[NodeIndex]ast.ModuleInstanceState)
	}
	if cached, ok := visited[node]; ok {
		if cached != ast.ModuleInstanceStateUnknown {
			return cached
		}
		return ast.ModuleInstanceStateNonInstantiated
	}
	visited[node] = ast.ModuleInstanceStateUnknown
	result := getModuleInstanceStateWorker(a, node, ancestors, visited)
	visited[node] = result
	return result
}

func getModuleInstanceStateWorker(a *Arena, node NodeIndex, ancestors []NodeIndex, visited map[NodeIndex]ast.ModuleInstanceState) ast.ModuleInstanceState {
	switch a.Kind(node) {
	case ast.KindInterfaceDeclaration, ast.KindTypeAliasDeclaration, ast.KindJSTypeAliasDeclaration:
		return ast.ModuleInstanceStateNonInstantiated
	case ast.KindEnumDeclaration:
		if a.ListModifierFlags(a.AsEnumDeclaration(node).Modifiers)&ast.ModifierFlagsConst != 0 {
			return ast.ModuleInstanceStateConstEnumOnly
		}
	case ast.KindImportDeclaration, ast.KindJSImportDeclaration:
		if a.ListModifierFlags(a.AsImportDeclaration(node).Modifiers)&ast.ModifierFlagsExport == 0 {
			return ast.ModuleInstanceStateNonInstantiated
		}
	case ast.KindImportEqualsDeclaration:
		if a.ListModifierFlags(a.AsImportEqualsDeclaration(node).Modifiers)&ast.ModifierFlagsExport == 0 {
			return ast.ModuleInstanceStateNonInstantiated
		}
	case ast.KindExportDeclaration:
		decl := a.AsExportDeclaration(node)
		if decl.ModuleSpecifier == 0 && decl.ExportClause != 0 && a.Kind(decl.ExportClause) == ast.KindNamedExports {
			state := ast.ModuleInstanceStateNonInstantiated
			ancestors = append(ancestors, node, decl.ExportClause)
			for _, specifier := range a.ListNodes(a.AsNamedExports(decl.ExportClause).Elements) {
				specifierState := getModuleInstanceStateForAliasTarget(a, specifier, ancestors, visited)
				if specifierState > state {
					state = specifierState
				}
				if state == ast.ModuleInstanceStateInstantiated {
					return state
				}
			}
			return state
		}
	case ast.KindModuleBlock:
		state := ast.ModuleInstanceStateNonInstantiated
		ancestors = append(ancestors, node)
		a.ForEachChild(node, func(n NodeIndex) bool {
			childState := getModuleInstanceStateCached(a, n, ancestors, visited)
			switch childState {
			case ast.ModuleInstanceStateNonInstantiated:
				return false
			case ast.ModuleInstanceStateConstEnumOnly:
				state = ast.ModuleInstanceStateConstEnumOnly
				return false
			case ast.ModuleInstanceStateInstantiated:
				state = ast.ModuleInstanceStateInstantiated
				return true
			}
			panic("Unhandled case in getModuleInstanceStateWorker")
		})
		return state
	case ast.KindModuleDeclaration:
		return getModuleInstanceState(a, node, ancestors, visited)
	}
	return ast.ModuleInstanceStateInstantiated
}

// popAncestor mirrors ast.popAncestor: virtual ancestors win over the
// arena's Parent links.
func popAncestor(a *Arena, ancestors []NodeIndex, node NodeIndex) ([]NodeIndex, NodeIndex) {
	if len(ancestors) == 0 {
		return nil, a.Parent(node)
	}
	n := len(ancestors) - 1
	return ancestors[:n], ancestors[n]
}

func getModuleInstanceStateForAliasTarget(a *Arena, specifier NodeIndex, ancestors []NodeIndex, visited map[NodeIndex]ast.ModuleInstanceState) ast.ModuleInstanceState {
	spec := a.AsExportSpecifier(specifier)
	name := spec.PropertyName
	if name == 0 {
		name = spec.Name
	}
	if a.Kind(name) != ast.KindIdentifier {
		// Skip for invalid syntax like this: export { "x" }
		return ast.ModuleInstanceStateInstantiated
	}
	for ancestors, p := popAncestor(a, ancestors, specifier); p != 0; ancestors, p = popAncestor(a, ancestors, p) {
		switch a.Kind(p) {
		case ast.KindBlock, ast.KindModuleBlock, ast.KindSourceFile:
		default:
			continue
		}
		found := ast.ModuleInstanceStateUnknown
		statementsAncestors := append(ancestors, p)
		for _, statement := range a.statementsOf(p) {
			if a.nodeHasName(statement, name) {
				state := getModuleInstanceStateCached(a, statement, statementsAncestors, visited)
				if found == ast.ModuleInstanceStateUnknown || state > found {
					found = state
				}
				if found == ast.ModuleInstanceStateInstantiated {
					return found
				}
				if a.Kind(statement) == ast.KindImportEqualsDeclaration {
					// Treat re-exports of import aliases as instantiated (see ast.getModuleInstanceStateForAliasTarget).
					found = ast.ModuleInstanceStateInstantiated
				}
			}
		}
		if found != ast.ModuleInstanceStateUnknown {
			return found
		}
	}
	// Couldn't locate, assume could refer to a value
	return ast.ModuleInstanceStateInstantiated
}

func (a *Arena) statementsOf(i NodeIndex) []NodeIndex {
	switch a.Kind(i) {
	case ast.KindBlock:
		return a.ListNodes(a.AsBlock(i).Statements)
	case ast.KindModuleBlock:
		return a.ListNodes(a.AsModuleBlock(i).Statements)
	case ast.KindSourceFile:
		return a.ListNodes(a.AsSourceFile(i).Statements)
	}
	return nil
}

// declarationNameOf returns the name node of statement kinds that can carry
// a name inside a module body (the set nodeHasName can encounter there).
func (a *Arena) declarationNameOf(i NodeIndex) NodeIndex {
	switch a.Kind(i) {
	case ast.KindFunctionDeclaration:
		return a.AsFunctionDeclaration(i).Name
	case ast.KindClassDeclaration:
		return a.AsClassDeclaration(i).Name
	case ast.KindInterfaceDeclaration:
		return a.AsInterfaceDeclaration(i).Name
	case ast.KindTypeAliasDeclaration, ast.KindJSTypeAliasDeclaration:
		return a.AsTypeAliasDeclaration(i).Name
	case ast.KindEnumDeclaration:
		return a.AsEnumDeclaration(i).Name
	case ast.KindModuleDeclaration:
		return a.AsModuleDeclaration(i).Name
	case ast.KindImportEqualsDeclaration:
		return a.AsImportEqualsDeclaration(i).Name
	case ast.KindVariableDeclaration:
		return a.AsVariableDeclaration(i).Name
	}
	return 0
}

func (a *Arena) nodeHasName(statement NodeIndex, id NodeIndex) bool {
	if name := a.declarationNameOf(statement); name != 0 {
		return a.Kind(name) == ast.KindIdentifier &&
			a.String(a.AsIdentifier(name).Text) == a.String(a.AsIdentifier(id).Text)
	}
	if a.Kind(statement) == ast.KindVariableStatement {
		declList := a.AsVariableStatement(statement).DeclarationList
		for _, d := range a.ListNodes(a.AsVariableDeclarationList(declList).Declarations) {
			if a.nodeHasName(d, id) {
				return true
			}
		}
	}
	return false
}
