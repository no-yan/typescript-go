package astsoa

import (
	"github.com/microsoft/typescript-go/internal/ast"
)

// Symbol is the arena binder's symbol model. It mirrors ast.Symbol but
// refers to declarations by NodeIndex. Symbols are the pointer-side world by
// design (design doc §2.6); flattening them is out of scope for this stage.
type Symbol struct {
	Flags            ast.SymbolFlags
	Name             string
	Declarations     []NodeIndex
	ValueDeclaration NodeIndex
	Parent           *Symbol
	Exports          map[string]*Symbol
	Members          map[string]*Symbol
	ExportSymbol     *Symbol
}

func (s *Symbol) exports() map[string]*Symbol {
	if s.Exports == nil {
		s.Exports = make(map[string]*Symbol)
	}
	return s.Exports
}

func (s *Symbol) members() map[string]*Symbol {
	if s.Members == nil {
		s.Members = make(map[string]*Symbol)
	}
	return s.Members
}

// BindOptions carries the SourceFile-level facts the binder needs that are
// not part of the node tree (they come from parse options and module
// detection, which are orthogonal to the SoA representation).
type BindOptions struct {
	FileName          string
	IsExternalModule  bool // ast.IsExternalModule(file)
	IsCommonJSModule  bool // file.CommonJSModuleIndicator != nil
	IsDeclarationFile bool
}

// Binder is the arena port of the declaration layer of internal/binder.
// Out of scope (TODO for later stages): control-flow graph construction,
// strict-mode checks, bind diagnostics, JS assignment declarations
// (module.exports/expando/this-property), JSDoc @typedef binding, and
// classifiableNames/PatternAmbientModules bookkeeping.
type Binder struct {
	a    *Arena
	root NodeIndex
	opts BindOptions

	container           NodeIndex
	blockScopeContainer NodeIndex

	// Side tables (design doc §2.6): what the AoS binder writes into nodes.
	symbols      map[NodeIndex]*Symbol            // DeclarationData().Symbol
	localSymbols map[NodeIndex]*Symbol            // ExportableData().LocalSymbol
	locals       map[NodeIndex]map[string]*Symbol // LocalsContainerData().Locals

	notConstEnumOnlyModules map[*Symbol]bool
}

// BindArena binds a converted SourceFile arena and returns the binder with
// its symbol side tables populated.
func BindArena(a *Arena, opts BindOptions) *Binder {
	b := &Binder{
		a:                       a,
		root:                    1,
		opts:                    opts,
		symbols:                 make(map[NodeIndex]*Symbol),
		localSymbols:            make(map[NodeIndex]*Symbol),
		locals:                  make(map[NodeIndex]map[string]*Symbol),
		notConstEnumOnlyModules: make(map[*Symbol]bool),
	}
	b.bind(b.root)
	return b
}

// Symbols returns the node→symbol side table.
func (b *Binder) Symbols() map[NodeIndex]*Symbol { return b.symbols }

// Locals returns a container's locals table (nil if none was created).
func (b *Binder) Locals(container NodeIndex) map[string]*Symbol { return b.locals[container] }

func (b *Binder) newSymbol(flags ast.SymbolFlags, name string) *Symbol {
	return &Symbol{Flags: flags, Name: name}
}

func (b *Binder) getLocals(container NodeIndex) map[string]*Symbol {
	t := b.locals[container]
	if t == nil {
		t = make(map[string]*Symbol)
		b.locals[container] = t
	}
	return t
}

func (b *Binder) symbolOf(i NodeIndex) *Symbol { return b.symbols[i] }
