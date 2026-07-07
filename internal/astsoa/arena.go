// Package astsoa is an experimental structure-of-arrays (SoA) representation
// of the AST. Nodes live in per-file arenas as pointer-free structs so the Go
// GC can skip scanning them entirely (noscan spans). The representation is
// generated from _scripts/ast.json — the same schema that generates
// internal/ast — and is validated against the existing AST by lockstep tests.
package astsoa

//go:generate go run ./gen -schema ../../_scripts/ast.json -out .

import (
	"github.com/microsoft/typescript-go/internal/ast"
	"github.com/microsoft/typescript-go/internal/core"
)

// NodeIndex identifies a node within an Arena. 0 is the nil node.
type NodeIndex uint32

// ListIndex identifies a node list within an Arena. 0 is the nil list.
type ListIndex uint32

// StrIndex identifies an interned string within an Arena. 0 is "".
type StrIndex uint32

// NodeHeader is the per-node fixed-size record. It contains no pointers.
type NodeHeader struct {
	Kind    ast.Kind
	Flags   ast.NodeFlags
	Loc     core.TextRange
	Parent  NodeIndex
	Payload uint32 // index into the per-kind payload slice; meaning depends on Kind
}

// List is a flattened NodeList: a Loc plus a span in Arena.Children.
// ModifierFlags carries the precomputed flags for modifier lists and is
// zero for ordinary lists.
type List struct {
	Loc           core.TextRange
	Start, Count  uint32
	ModifierFlags ast.ModifierFlags
}

// Visitor visits node indices; returning true stops the walk (same contract
// as ast.Visitor).
type Visitor func(NodeIndex) bool

func (a *Arena) visitNode(i NodeIndex, v Visitor) bool {
	if i == 0 {
		return false
	}
	return v(i)
}

func (a *Arena) visitList(li ListIndex, v Visitor) bool {
	if li == 0 {
		return false
	}
	l := &a.Lists[li]
	for _, c := range a.Children[l.Start : l.Start+l.Count] {
		if v(c) {
			return true
		}
	}
	return false
}

// NodeCount returns the number of nodes in the arena (excluding the nil
// sentinel at index 0).
func (a *Arena) NodeCount() int { return len(a.Headers) - 1 }

// String resolves an interned string.
func (a *Arena) String(i StrIndex) string { return a.Strings[i] }

// ── Header getters ─────────────────────────────────────────────────────────

func (a *Arena) Kind(i NodeIndex) ast.Kind       { return a.Headers[i].Kind }
func (a *Arena) Flags(i NodeIndex) ast.NodeFlags { return a.Headers[i].Flags }
func (a *Arena) Loc(i NodeIndex) core.TextRange  { return a.Headers[i].Loc }
func (a *Arena) Parent(i NodeIndex) NodeIndex    { return a.Headers[i].Parent }

// ListNodes returns a list's elements (nil for the nil list).
func (a *Arena) ListNodes(li ListIndex) []NodeIndex {
	if li == 0 {
		return nil
	}
	l := &a.Lists[li]
	return a.Children[l.Start : l.Start+l.Count]
}

// ListLoc returns a list's source range.
func (a *Arena) ListLoc(li ListIndex) core.TextRange { return a.Lists[li].Loc }

// ListModifierFlags returns the precomputed flags of a modifier list
// (ModifierFlagsNone for the nil list and for ordinary node lists).
func (a *Arena) ListModifierFlags(li ListIndex) ast.ModifierFlags {
	if li == 0 {
		return ast.ModifierFlagsNone
	}
	return a.Lists[li].ModifierFlags
}

// Intern returns the index of s in the arena's string table, adding it if
// needed. Identifier and literal texts are interned during conversion, so
// binder-synthesized names can be compared by index.
func (a *Arena) Intern(s string) StrIndex {
	if i, ok := a.strs[s]; ok {
		return i
	}
	i := StrIndex(len(a.Strings))
	a.Strings = append(a.Strings, s)
	a.strs[s] = i
	return i
}

// Lookup returns the index of s if it is already interned, without adding it.
func (a *Arena) Lookup(s string) (StrIndex, bool) {
	i, ok := a.strs[s]
	return i, ok
}

// ── Conversion from the existing AST ──────────────────────────────────────

type builder struct {
	a       *Arena
	idx     map[*ast.Node]NodeIndex
	visitor ast.Visitor // reused closure for index assignment
}

// FromSourceFile builds an Arena from a parsed SourceFile. The conversion
// walks the existing AST via ForEachChild, so the arena contains exactly the
// ForEachChild-reachable tree.
func FromSourceFile(f *ast.SourceFile) *Arena {
	a := newArena()
	// Sentinels: index 0 means nil for nodes, lists, and strings.
	a.Headers = append(a.Headers, NodeHeader{})
	a.Lists = append(a.Lists, List{})
	a.Strings = append(a.Strings, "")

	b := &builder{a: a, idx: make(map[*ast.Node]NodeIndex)}
	root := f.AsNode()
	b.assign(root)
	b.fill(root)
	return a
}

// assign gives every ForEachChild-reachable node a preorder index and its
// header (Kind/Flags/Loc). Payload and Parent are filled in the second pass.
func (b *builder) assign(n *ast.Node) {
	i := NodeIndex(len(b.a.Headers))
	b.a.Headers = append(b.a.Headers, NodeHeader{Kind: n.Kind, Flags: n.Flags, Loc: n.Loc})
	b.idx[n] = i
	if b.visitor == nil {
		b.visitor = func(c *ast.Node) bool { b.assign(c); return false }
	}
	n.ForEachChild(b.visitor)
}

func (b *builder) fill(n *ast.Node) {
	i := b.idx[n]
	if p := n.Parent; p != nil {
		if pi, ok := b.idx[p]; ok {
			b.a.Headers[i].Parent = pi
		}
	}
	b.fillPayload(i, n)
	n.ForEachChild(func(c *ast.Node) bool { b.fill(c); return false })
}

func (b *builder) node(n *ast.Node) NodeIndex {
	if n == nil {
		return 0
	}
	return b.idx[n]
}

func (b *builder) nodes(nodes []*ast.Node, loc core.TextRange) ListIndex {
	li := ListIndex(len(b.a.Lists))
	start := uint32(len(b.a.Children))
	for _, c := range nodes {
		b.a.Children = append(b.a.Children, b.node(c))
	}
	b.a.Lists = append(b.a.Lists, List{Loc: loc, Start: start, Count: uint32(len(nodes))})
	return li
}

func (b *builder) list(l *ast.NodeList) ListIndex {
	if l == nil {
		return 0
	}
	return b.nodes(l.Nodes, l.Loc)
}

func (b *builder) modifiers(m *ast.ModifierList) ListIndex {
	if m == nil {
		return 0
	}
	li := b.nodes(m.Nodes, m.Loc)
	b.a.Lists[li].ModifierFlags = m.ModifierFlags
	return li
}

func (b *builder) rawNodes(nodes []*ast.Node) ListIndex {
	if nodes == nil {
		return 0
	}
	return b.nodes(nodes, core.UndefinedTextRange())
}

func (b *builder) str(s string) StrIndex {
	return b.a.Intern(s)
}
