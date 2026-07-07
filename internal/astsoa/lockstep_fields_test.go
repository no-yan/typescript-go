package astsoa

import (
	"fmt"
	"testing"

	"github.com/microsoft/typescript-go/internal/ast"
	"github.com/microsoft/typescript-go/internal/core"
)

// ── comparison helpers used by the generated checkFields ───────────────────

func fcNode(a *Arena, what string, got NodeIndex, want *ast.Node, idx map[*ast.Node]NodeIndex, report func(string)) {
	var expected NodeIndex
	if want != nil {
		expected = idx[want]
	}
	if got != expected {
		report(fmt.Sprintf("%s: index %d, want %d", what, got, expected))
	}
}

func fcNodes(a *Arena, what string, got []NodeIndex, want []*ast.Node, idx map[*ast.Node]NodeIndex, report func(string)) {
	if len(got) != len(want) {
		report(fmt.Sprintf("%s: %d elements, want %d", what, len(got), len(want)))
		return
	}
	for k := range want {
		if got[k] != idx[want[k]] {
			report(fmt.Sprintf("%s[%d]: index %d, want %d", what, k, got[k], idx[want[k]]))
		}
	}
}

func fcList(a *Arena, what string, got ListIndex, want *ast.NodeList, idx map[*ast.Node]NodeIndex, report func(string)) {
	if (got == 0) != (want == nil) {
		report(fmt.Sprintf("%s: nil-ness mismatch (got %d, want %v)", what, got, want != nil))
		return
	}
	if want == nil {
		return
	}
	if a.ListLoc(got) != want.Loc {
		report(fmt.Sprintf("%s: loc %v, want %v", what, a.ListLoc(got), want.Loc))
	}
	fcNodes(a, what, a.ListNodes(got), want.Nodes, idx, report)
}

func fcModifiers(a *Arena, what string, got ListIndex, want *ast.ModifierList, idx map[*ast.Node]NodeIndex, report func(string)) {
	if want == nil {
		if got != 0 {
			report(fmt.Sprintf("%s: expected nil modifiers, got list %d", what, got))
		}
		return
	}
	if a.ListModifierFlags(got) != want.ModifierFlags {
		report(fmt.Sprintf("%s: modifier flags %v, want %v", what, a.ListModifierFlags(got), want.ModifierFlags))
	}
	fcList(a, what, got, &want.NodeList, idx, report)
}

func fcRawNodes(a *Arena, what string, got ListIndex, want []*ast.Node, idx map[*ast.Node]NodeIndex, report func(string)) {
	if (got == 0) != (want == nil) {
		report(fmt.Sprintf("%s: nil-ness mismatch", what))
		return
	}
	if want == nil {
		return
	}
	fcNodes(a, what, a.ListNodes(got), want, idx, report)
}

func fcStr(a *Arena, what string, got StrIndex, want string, report func(string)) {
	if a.String(got) != want {
		report(fmt.Sprintf("%s: %q, want %q", what, a.String(got), want))
	}
}

func fcEq[T comparable](what string, got, want T, report func(string)) {
	if got != want {
		report(fmt.Sprintf("%s: %v, want %v", what, got, want))
	}
}

// buildIndexMap reconstructs the AoS→arena index correspondence by walking
// both trees in lockstep (order equality is guaranteed by TestLockstepWalk).
func buildIndexMap(a *Arena, root *ast.Node) map[*ast.Node]NodeIndex {
	idx := make(map[*ast.Node]NodeIndex, a.NodeCount())
	var walk func(n *ast.Node, i NodeIndex)
	walk = func(n *ast.Node, i NodeIndex) {
		idx[n] = i
		old := collectOldChildren(n)
		new_ := collectNewChildren(a, i)
		if len(old) != len(new_) {
			panic("walk lockstep broken; run TestLockstepWalk first")
		}
		for k := range old {
			walk(old[k], new_[k])
		}
	}
	walk(root, 1)
	return idx
}

// TestLockstepFields verifies every payload field of every node against the
// AoS tree: child fields land in the right member (not just the right visit
// order), and strings / bools / enums round-trip exactly.
func TestLockstepFields(t *testing.T) {
	for _, c := range corpus(t) {
		t.Run(c.name, func(t *testing.T) {
			f := parseSource(t, c.name, c.text, c.kind)
			a := FromSourceFile(f)
			idx := buildIndexMap(a, f.AsNode())

			mismatches := 0
			report := func(msg string) {
				mismatches++
				if mismatches <= 20 {
					t.Error(msg)
				}
			}
			for n, i := range idx {
				checkFields(a, i, n, idx, report)
			}
			if mismatches > 20 {
				t.Errorf("... and %d more mismatches", mismatches-20)
			}
			t.Logf("%s: %d nodes field-checked", c.name, len(idx))
		})
	}
}

var _ = core.TextRange{} // keep import if helpers change
