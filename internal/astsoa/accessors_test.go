package astsoa

import (
	"testing"

	"github.com/microsoft/typescript-go/internal/ast"
	"github.com/microsoft/typescript-go/internal/core"
)

// TestAccessors exercises the generated typed accessor layer on a small
// hand-checked snippet: header getters, payload accessors, list and string
// resolution.
func TestAccessors(t *testing.T) {
	f := parseSource(t, "/acc.ts", `if (cond) { doIt(alpha, beta); } else fallback();`, core.ScriptKindTS)
	a := FromSourceFile(f)

	// Root is index 1 (SourceFile).
	if got := a.Kind(1); got != ast.KindSourceFile {
		t.Fatalf("root kind: %v", got)
	}
	sf := a.AsSourceFile(1)
	stmts := a.ListNodes(sf.Statements)
	if len(stmts) != 1 {
		t.Fatalf("statements: %d", len(stmts))
	}

	ifIdx := stmts[0]
	if a.Kind(ifIdx) != ast.KindIfStatement {
		t.Fatalf("first statement kind: %v", a.Kind(ifIdx))
	}
	if a.Parent(ifIdx) != 1 {
		t.Errorf("if parent: %d", a.Parent(ifIdx))
	}
	ifs := a.AsIfStatement(ifIdx)
	if a.Kind(ifs.Expression) != ast.KindIdentifier {
		t.Errorf("condition kind: %v", a.Kind(ifs.Expression))
	}
	if got := a.String(a.AsIdentifier(ifs.Expression).Text); got != "cond" {
		t.Errorf("condition text: %q", got)
	}
	if a.Kind(ifs.ThenStatement) != ast.KindBlock {
		t.Errorf("then kind: %v", a.Kind(ifs.ThenStatement))
	}
	if ifs.ElseStatement == 0 || a.Kind(ifs.ElseStatement) != ast.KindExpressionStatement {
		t.Errorf("else: %d %v", ifs.ElseStatement, a.Kind(ifs.ElseStatement))
	}

	// Drill into the call: doIt(alpha, beta)
	call := a.AsExpressionStatement(a.ListNodes(a.AsBlock(ifs.ThenStatement).Statements)[0]).Expression
	if a.Kind(call) != ast.KindCallExpression {
		t.Fatalf("call kind: %v", a.Kind(call))
	}
	args := a.ListNodes(a.AsCallExpression(call).Arguments)
	if len(args) != 2 || a.String(a.AsIdentifier(args[1]).Text) != "beta" {
		t.Errorf("args: %d", len(args))
	}

	// Loc getters must mirror the AoS tree.
	if a.Loc(1) != f.AsNode().Loc {
		t.Errorf("root loc: %v vs %v", a.Loc(1), f.AsNode().Loc)
	}
}
