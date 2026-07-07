package main

import (
	"testing"
)

func loadTestSchema(t *testing.T) *Schema {
	t.Helper()
	s, err := LoadSchema("../../../_scripts/ast.json")
	if err != nil {
		t.Fatal(err)
	}
	return s
}

func TestLoadSchemaCounts(t *testing.T) {
	s := loadTestSchema(t)
	if len(s.Defs) != 192 {
		t.Errorf("expected 192 definitions, got %d", len(s.Defs))
	}
	if len(s.Bases) == 0 || len(s.ListAliases) == 0 {
		t.Errorf("bases/listAliases not loaded: %d, %d", len(s.Bases), len(s.ListAliases))
	}
}

func TestResolveIfStatement(t *testing.T) {
	s := loadTestSchema(t)
	d := s.Defs["IfStatement"]
	if d == nil {
		t.Fatal("IfStatement not found")
	}
	ms := s.ResolveMembers(d)
	want := []struct {
		name  string
		class MemberClass
	}{
		{"Expression", ClassNode},
		{"ThenStatement", ClassNode},
		{"ElseStatement", ClassNode},
	}
	if len(ms) != len(want) {
		t.Fatalf("expected %d members, got %d: %+v", len(want), len(ms), ms)
	}
	for i, w := range want {
		if ms[i].Name != w.name || ms[i].Class != w.class {
			t.Errorf("member %d: got (%s, %v), want (%s, %v)", i, ms[i].Name, ms[i].Class, w.name, w.class)
		}
	}
}

// FunctionDeclaration exercises inherited members, private name, modifiers,
// list members, and goOnly skipping. Expected order matches the generated
// (*FunctionDeclaration).ForEachChild in internal/ast/ast_generated.go.
func TestResolveFunctionDeclaration(t *testing.T) {
	s := loadTestSchema(t)
	ms := s.ResolveMembers(s.Defs["FunctionDeclaration"])
	want := []struct {
		name  string
		class MemberClass
	}{
		{"modifiers", ClassModifierList},
		{"AsteriskToken", ClassNode},
		{"name", ClassNode},
		{"TypeParameters", ClassNodeList},
		{"Parameters", ClassNodeList},
		{"Type", ClassNode},
		{"FullSignature", ClassNode},
		{"Body", ClassNode},
		{"ReturnFlowNode", ClassSkip},
	}
	if len(ms) != len(want) {
		t.Fatalf("expected %d members, got %d: %+v", len(want), len(ms), ms)
	}
	for i, w := range want {
		if ms[i].Name != w.name || ms[i].Class != w.class {
			t.Errorf("member %d: got (%s, %v), want (%s, %v)", i, ms[i].Name, ms[i].Class, w.name, w.class)
		}
	}
	if !ms[2].Private {
		t.Error("name should be private")
	}
}

func TestResolveValueMembers(t *testing.T) {
	s := loadTestSchema(t)
	// Identifier.Text is a string member
	ms := s.ResolveMembers(s.Defs["Identifier"])
	foundText := false
	for _, m := range ms {
		if m.Name == "Text" {
			foundText = true
			if m.Class != ClassString {
				t.Errorf("Identifier.Text: got %v, want ClassString", m.Class)
			}
		}
	}
	if !foundText {
		t.Error("Identifier.Text not found")
	}

	// JSDocParameterOrPropertyTag has bools and a private name
	ms = s.ResolveMembers(s.Defs["JSDocParameterOrPropertyTag"])
	byName := map[string]ResolvedMember{}
	for _, m := range ms {
		byName[m.Name] = m
	}
	if byName["IsNameFirst"].Class != ClassBool || byName["IsBracketed"].Class != ClassBool {
		t.Errorf("bool members misclassified: %+v", byName)
	}
	if _, ok := byName["Kind"]; ok {
		t.Error("Kind pseudo-member must be skipped entirely")
	}
}

func TestKindsForDef(t *testing.T) {
	s := loadTestSchema(t)
	if got := s.KindsForDef(s.Defs["IfStatement"]); len(got) != 1 || got[0] != "IfStatement" {
		t.Errorf("IfStatement kinds: %v", got)
	}
	got := s.KindsForDef(s.Defs["JSDocParameterOrPropertyTag"])
	if len(got) != 2 || got[0] != "JSDocParameterTag" || got[1] != "JSDocPropertyTag" {
		t.Errorf("JSDocParameterOrPropertyTag kinds: %v", got)
	}
}
