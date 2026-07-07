// Command gen generates the SoA (structure-of-arrays) AST representation in
// internal/astsoa from the canonical node schema in _scripts/ast.json — the
// same schema that generates internal/ast/ast_generated.go. Using one schema
// for both representations is what keeps them structurally in lockstep.
package main

import (
	"encoding/json"
	"fmt"
	"os"
	"sort"
	"strings"
)

// MemberClass classifies how a schema member is represented in the SoA arena.
type MemberClass int

const (
	ClassNode         MemberClass = iota // single child node → NodeIndex
	ClassNodeList                        // *NodeList → ListIndex
	ClassModifierList                    // *ModifierList → ListIndex
	ClassRawNodes                        // []*Node → ListIndex (no Loc)
	ClassString                          // string → StrIndex
	ClassBool                            // bool → bool
	ClassEnum                            // integer-valued enum (ast.NodeFlags etc.) → stored directly
	ClassSkip                            // not represented (goOnly pointers, any, raw string lists)
)

func (c MemberClass) String() string {
	switch c {
	case ClassNode:
		return "Node"
	case ClassNodeList:
		return "NodeList"
	case ClassModifierList:
		return "ModifierList"
	case ClassRawNodes:
		return "RawNodes"
	case ClassString:
		return "String"
	case ClassBool:
		return "Bool"
	case ClassEnum:
		return "Enum"
	default:
		return "Skip"
	}
}

// rawMember mirrors a member entry in ast.json. Type is string or []string.
type rawMember struct {
	Name      string          `json:"name"`
	Type      json.RawMessage `json:"type"`
	List      string          `json:"list"`
	Optional  bool            `json:"optional"`
	Inherited bool            `json:"inherited"`
	Private   bool            `json:"private"`
	GoOnly    bool            `json:"goOnly"`
	NoTS      bool            `json:"noTS"`
	NoFactory bool            `json:"noFactory"`
	Visit     string          `json:"visit"`
}

type rawBaseField struct {
	Type     json.RawMessage `json:"type"`
	List     string          `json:"list"`
	Optional bool            `json:"optional"`
	NoGo     bool            `json:"noGo"`
}

type rawBase struct {
	Extends []string                `json:"extends"`
	Fields  map[string]rawBaseField `json:"fields"`
}

// Def is one node definition from ast.json.
type Def struct {
	Name               string
	KindOverride       json.RawMessage // string or []string
	Extends            []string
	Members            []rawMember
	Arena              bool
	HandWritten        bool
	HandWrittenVisitor bool
}

type rawDef struct {
	Kind               json.RawMessage `json:"kind"` // string or []string; overrides the def-name kind
	Extends            []string        `json:"extends"`
	Members            []rawMember     `json:"members"`
	Arena              bool            `json:"arena"`
	HandWritten        bool            `json:"handWritten"`
	HandWrittenVisitor bool            `json:"handWrittenVisitor"`
}

type Schema struct {
	Kinds       []string
	Defs        map[string]*Def
	DefNames    []string // sorted, for deterministic output
	Bases       map[string]rawBase
	Aliases     map[string]json.RawMessage
	ListAliases map[string]json.RawMessage
}

// ResolvedMember is a member with its inherited type resolved and classified.
type ResolvedMember struct {
	Name     string
	Class    MemberClass
	EnumType string // Go type for ClassEnum members, e.g. "ast.NodeFlags"
	Optional bool
	Private  bool
}

func LoadSchema(path string) (*Schema, error) {
	data, err := os.ReadFile(path)
	if err != nil {
		return nil, err
	}
	var root struct {
		Kinds struct {
			Elements []json.RawMessage `json:"elements"`
		} `json:"kinds"`
		Bases map[string]rawBase `json:"bases"`
		Nodes struct {
			Definitions map[string]rawDef          `json:"definitions"`
			Aliases     map[string]json.RawMessage `json:"aliases"`
			ListAliases map[string]json.RawMessage `json:"listAliases"`
		} `json:"nodes"`
	}
	if err := json.Unmarshal(data, &root); err != nil {
		return nil, err
	}

	s := &Schema{
		Defs:        make(map[string]*Def, len(root.Nodes.Definitions)),
		Bases:       root.Bases,
		Aliases:     root.Nodes.Aliases,
		ListAliases: root.Nodes.ListAliases,
	}
	for _, el := range root.Kinds.Elements {
		var name string
		if json.Unmarshal(el, &name) == nil {
			s.Kinds = append(s.Kinds, name)
		}
		// objects are comments; skip
	}
	for name, rd := range root.Nodes.Definitions {
		s.Defs[name] = &Def{
			Name:               name,
			KindOverride:       rd.Kind,
			Extends:            rd.Extends,
			Members:            rd.Members,
			Arena:              rd.Arena,
			HandWritten:        rd.HandWritten,
			HandWrittenVisitor: rd.HandWrittenVisitor,
		}
		s.DefNames = append(s.DefNames, name)
	}
	sort.Strings(s.DefNames)
	return s, nil
}

// typeString decodes a member type that may be a string or a union array.
// For union arrays it returns "".
func typeString(raw json.RawMessage) string {
	if raw == nil {
		return ""
	}
	var s string
	if json.Unmarshal(raw, &s) == nil {
		return s
	}
	return ""
}

type unionKind int

const (
	notUnion  unionKind = iota
	nodeUnion           // ["QuestionToken", "ExclamationToken"] → *Node child
	kindUnion           // ["SyntaxKind.PlusToken", ...] → ast.Kind value
)

// classifyUnion distinguishes the two union forms in the schema: unions of
// type names are single *Node children in Go, while unions of SyntaxKind.*
// names are stored as plain ast.Kind values.
func classifyUnion(raw json.RawMessage) unionKind {
	if raw == nil {
		return notUnion
	}
	var union []string
	if json.Unmarshal(raw, &union) != nil || len(union) == 0 {
		return notUnion
	}
	if strings.HasPrefix(union[0], "SyntaxKind.") {
		return kindUnion
	}
	return nodeUnion
}

// findBaseField searches the extends chain (breadth-first) for a field.
func (s *Schema) findBaseField(extends []string, name string) (rawBaseField, bool) {
	queue := append([]string(nil), extends...)
	for len(queue) > 0 {
		bn := queue[0]
		queue = queue[1:]
		b, ok := s.Bases[bn]
		if !ok {
			continue
		}
		if f, ok := b.Fields[name]; ok && !f.NoGo {
			return f, true
		}
		queue = append(queue, b.Extends...)
	}
	return rawBaseField{}, false
}

// enumTypes maps schema value-enum type names to their Go types. These are
// plain integers, so they are stored directly in the payload.
var enumTypes = map[string]string{
	"NodeFlags":                     "ast.NodeFlags",
	"TokenFlags":                    "ast.TokenFlags",
	"ModifierFlags":                 "ast.ModifierFlags",
	"ImportPhaseModifierSyntaxKind": "ast.Kind",
}

// classify maps a resolved (type, list) pair to a MemberClass.
func (s *Schema) classify(typ string, list string) (MemberClass, string) {
	switch list {
	case "NodeList":
		return ClassNodeList, ""
	case "ModifierList":
		return ClassModifierList, ""
	case "raw":
		if typ == "string" {
			return ClassSkip, "" // e.g. JSDocCommentBase.text []string — not a child, deferred
		}
		return ClassRawNodes, ""
	}
	switch typ {
	case "string":
		return ClassString, ""
	case "bool":
		return ClassBool, ""
	case "any", "", "SymbolTable":
		return ClassSkip, ""
	}
	if goType, ok := enumTypes[typ]; ok {
		return ClassEnum, goType
	}
	if strings.HasPrefix(typ, "*") || strings.Contains(typ, ".") {
		return ClassSkip, "" // Go-only pointer types like *FlowNode
	}
	if _, ok := s.ListAliases[typ]; ok {
		return ClassNodeList, ""
	}
	return ClassNode, "" // definitions, aliases, token kinds, generic Node — all *Node in Go
}

// ResolveMembers returns the definition's members in schema (= visit) order,
// with inherited types resolved via the extends chain and each member
// classified. The "Kind" pseudo-member is dropped.
func (s *Schema) ResolveMembers(d *Def) []ResolvedMember {
	var out []ResolvedMember
	for _, m := range d.Members {
		if m.Name == "Kind" {
			continue
		}
		typ := typeString(m.Type)
		union := classifyUnion(m.Type)
		list := m.List
		if m.Inherited && (typ == "" && union == notUnion || list == "") {
			if f, ok := s.findBaseField(d.Extends, m.Name); ok {
				if typ == "" && union == notUnion {
					typ = typeString(f.Type)
					union = classifyUnion(f.Type)
				}
				if list == "" {
					list = f.List
				}
			}
		}
		var class MemberClass
		var enumType string
		switch {
		case union == nodeUnion && list == "":
			class = ClassNode
		case union == kindUnion && list == "":
			class, enumType = ClassEnum, "ast.Kind"
		default:
			class, enumType = s.classify(typ, list)
		}
		if m.GoOnly && class == ClassNode {
			// goOnly members are Go-side extras (e.g. flow nodes) — never children
			class = ClassSkip
		}
		out = append(out, ResolvedMember{
			Name:     m.Name,
			Class:    class,
			EnumType: enumType,
			Optional: m.Optional,
			Private:  m.Private || isLowercase(m.Name),
		})
	}
	return out
}

// KindsForDef returns the Kind names a definition covers, resolved from (in
// priority order): the def-level "kind" override (string or array), the
// "Kind" pseudo-member's SyntaxKind.* union, or the definition name itself.
func (s *Schema) KindsForDef(d *Def) []string {
	if d.KindOverride != nil {
		var one string
		if json.Unmarshal(d.KindOverride, &one) == nil {
			return []string{one}
		}
		var many []string
		if json.Unmarshal(d.KindOverride, &many) == nil && len(many) > 0 {
			return many
		}
	}
	for _, m := range d.Members {
		if m.Name != "Kind" {
			continue
		}
		var union []string
		if json.Unmarshal(m.Type, &union) == nil && len(union) > 0 {
			out := make([]string, 0, len(union))
			for _, u := range union {
				out = append(out, strings.TrimPrefix(u, "SyntaxKind."))
			}
			return out
		}
	}
	return []string{d.Name}
}

func isLowercase(name string) bool {
	return len(name) > 0 && name[0] >= 'a' && name[0] <= 'z'
}

var _ = fmt.Sprintf // placeholder until emit.go lands
