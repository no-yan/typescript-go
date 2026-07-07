package astsoa

import (
	"github.com/microsoft/typescript-go/internal/ast"
)

// SymbolIndex identifies a symbol within a SymbolArena. 0 is the nil symbol.
type SymbolIndex uint32

// TableIndex identifies a symbol table within a SymbolArena. 0 is the nil
// table.
type TableIndex uint32

// SymbolData is the per-symbol record (design doc §7). It contains no
// pointers: names are interned strings, declaration lists are index-linked
// chains in the DeclLinks slab, and tables are indices into Tables.
type SymbolData struct {
	Flags               ast.SymbolFlags
	Name                StrIndex
	FirstDecl, LastDecl uint32 // chain in DeclLinks; 0 = empty
	ValueDeclaration    NodeIndex
	Parent              SymbolIndex
	Exports             TableIndex
	Members             TableIndex
	ExportSymbol        SymbolIndex
}

// declLink is one element of a symbol's declaration chain. Next=0 ends the
// chain; entry 0 of the slab is a sentinel.
type declLink struct {
	Node NodeIndex
	Next uint32
}

// SymbolArena holds the binder's output for one file. Symbols, DeclLinks and
// the node side tables are pointer-free; Tables' buckets are noscan because
// both key and value are integers (only the map headers — one pointer per
// table — remain scannable).
type SymbolArena struct {
	Symbols   []SymbolData
	DeclLinks []declLink
	Tables    []map[StrIndex]SymbolIndex

	// Side tables (design doc §2.6): what the AoS binder writes into nodes.
	NodeSymbols      []SymbolIndex            // DeclarationData().Symbol, dense by NodeIndex
	NodeLocalSymbols []SymbolIndex            // ExportableData().LocalSymbol, dense by NodeIndex
	Locals           map[NodeIndex]TableIndex // LocalsContainerData().Locals (int→int: noscan)

	// Flow is the control flow graph built alongside the symbol tables.
	Flow *FlowArena
}

func newSymbolArena(nodeCount int) *SymbolArena {
	return &SymbolArena{
		Symbols:          make([]SymbolData, 1), // 0 = nil symbol
		DeclLinks:        make([]declLink, 1),   // 0 = sentinel
		Tables:           make([]map[StrIndex]SymbolIndex, 1),
		NodeSymbols:      make([]SymbolIndex, nodeCount),
		NodeLocalSymbols: make([]SymbolIndex, nodeCount),
		Locals:           make(map[NodeIndex]TableIndex),
		Flow:             newFlowArena(nodeCount),
	}
}

// ── views (for tests and future consumers) ─────────────────────────────────

func (sa *SymbolArena) SymbolFlags(s SymbolIndex) ast.SymbolFlags { return sa.Symbols[s].Flags }

// SymbolName resolves a symbol's interned name.
func (sa *SymbolArena) SymbolName(a *Arena, s SymbolIndex) string {
	return a.String(sa.Symbols[s].Name)
}

// Declarations materializes a symbol's declaration chain in insertion order.
func (sa *SymbolArena) Declarations(s SymbolIndex) []NodeIndex {
	var out []NodeIndex
	for li := sa.Symbols[s].FirstDecl; li != 0; li = sa.DeclLinks[li].Next {
		out = append(out, sa.DeclLinks[li].Node)
	}
	return out
}

// Table returns a table's map (nil for the nil table).
func (sa *SymbolArena) Table(t TableIndex) map[StrIndex]SymbolIndex {
	if t == 0 {
		return nil
	}
	return sa.Tables[t]
}

// LocalsOf returns a container's locals table index (0 if none was created).
func (sa *SymbolArena) LocalsOf(container NodeIndex) TableIndex { return sa.Locals[container] }

func (sa *SymbolArena) newTable() TableIndex {
	t := TableIndex(len(sa.Tables))
	sa.Tables = append(sa.Tables, make(map[StrIndex]SymbolIndex))
	return t
}

// containsDecl walks the (short) declaration chain.
func (sa *SymbolArena) containsDecl(s SymbolIndex, node NodeIndex) bool {
	for li := sa.Symbols[s].FirstDecl; li != 0; li = sa.DeclLinks[li].Next {
		if sa.DeclLinks[li].Node == node {
			return true
		}
	}
	return false
}

func (sa *SymbolArena) appendDecl(s SymbolIndex, node NodeIndex) {
	li := uint32(len(sa.DeclLinks))
	sa.DeclLinks = append(sa.DeclLinks, declLink{Node: node})
	sd := &sa.Symbols[s]
	if sd.LastDecl == 0 {
		sd.FirstDecl = li
	} else {
		sa.DeclLinks[sd.LastDecl].Next = li
	}
	sd.LastDecl = li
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

// Binder is the arena port of the declaration and control-flow layers of
// internal/binder. It is transient scaffolding: the durable results are the
// SymbolArena and its FlowArena.
// Out of scope (TODO for later stages): strict-mode checks, bind
// diagnostics, JS assignment declarations (module.exports/expando/
// this-property), class/interface member symbols, and
// classifiableNames/PatternAmbientModules bookkeeping.
type Binder struct {
	a        *Arena
	sa       *SymbolArena
	fa       *FlowArena
	root     NodeIndex
	opts     BindOptions
	bindFunc Visitor

	container           NodeIndex
	thisContainer       NodeIndex
	blockScopeContainer NodeIndex

	unreachableFlow        FlowIndex
	currentFlow            FlowIndex
	currentBreakTarget     FlowIndex
	currentContinueTarget  FlowIndex
	currentReturnTarget    FlowIndex
	currentTrueTarget      FlowIndex
	currentFalseTarget     FlowIndex
	currentExceptionTarget FlowIndex
	preSwitchCaseFlow      FlowIndex
	activeLabelList        *activeLabel
	emitFlags              ast.NodeFlags
	seenThisKeyword        bool
	hasExplicitReturn      bool
	hasFlowEffects         bool
	inAssignmentPattern    bool
	seenParseError         bool

	notConstEnumOnlyModules map[SymbolIndex]bool

	// Interned names used by the binder itself.
	nameMissing       StrIndex
	nameDefault       StrIndex
	nameExportEquals  StrIndex
	nameExportStar    StrIndex
	nameGlobal        StrIndex
	namePrototype     StrIndex
	nameFunction      StrIndex
	nameComputed      StrIndex
	nameClass         StrIndex
	nameObject        StrIndex
	nameType          StrIndex
	nameJSXAttributes StrIndex
	nameConstructor   StrIndex
	nameCall          StrIndex
	nameNew           StrIndex
	nameIndex         StrIndex
}

// BindArena binds a converted SourceFile arena and returns the populated
// SymbolArena (including its FlowArena).
func BindArena(a *Arena, opts BindOptions) *SymbolArena {
	sa := newSymbolArena(len(a.Headers))
	b := &Binder{
		a:                       a,
		sa:                      sa,
		fa:                      sa.Flow,
		root:                    1,
		opts:                    opts,
		notConstEnumOnlyModules: make(map[SymbolIndex]bool),
		nameMissing:             a.Intern(ast.InternalSymbolNameMissing),
		nameDefault:             a.Intern(ast.InternalSymbolNameDefault),
		nameExportEquals:        a.Intern(ast.InternalSymbolNameExportEquals),
		nameExportStar:          a.Intern(ast.InternalSymbolNameExportStar),
		nameGlobal:              a.Intern(ast.InternalSymbolNameGlobal),
		namePrototype:           a.Intern("prototype"),
		nameFunction:            a.Intern(ast.InternalSymbolNameFunction),
		nameComputed:            a.Intern(ast.InternalSymbolNameComputed),
		nameClass:               a.Intern(ast.InternalSymbolNameClass),
		nameObject:              a.Intern(ast.InternalSymbolNameObject),
		nameType:                a.Intern(ast.InternalSymbolNameType),
		nameJSXAttributes:       a.Intern(ast.InternalSymbolNameJSXAttributes),
		nameConstructor:         a.Intern(ast.InternalSymbolNameConstructor),
		nameCall:                a.Intern(ast.InternalSymbolNameCall),
		nameNew:                 a.Intern(ast.InternalSymbolNameNew),
		nameIndex:               a.Intern(ast.InternalSymbolNameIndex),
	}
	b.bindFunc = b.bind
	b.unreachableFlow = b.fa.newFlowNode(ast.FlowFlagsUnreachable)
	b.bind(b.root)
	return b.sa
}

func (b *Binder) newSymbol(flags ast.SymbolFlags, name StrIndex) SymbolIndex {
	i := SymbolIndex(len(b.sa.Symbols))
	b.sa.Symbols = append(b.sa.Symbols, SymbolData{Flags: flags, Name: name})
	return i
}

func (b *Binder) getLocals(container NodeIndex) TableIndex {
	t := b.sa.Locals[container]
	if t == 0 {
		t = b.sa.newTable()
		b.sa.Locals[container] = t
	}
	return t
}

// exportsOf returns (creating if needed) a symbol's exports table.
func (b *Binder) exportsOf(s SymbolIndex) TableIndex {
	sd := &b.sa.Symbols[s]
	if sd.Exports == 0 {
		sd.Exports = b.sa.newTable()
	}
	return sd.Exports
}

// membersOf returns (creating if needed) a symbol's members table.
func (b *Binder) membersOf(s SymbolIndex) TableIndex {
	sd := &b.sa.Symbols[s]
	if sd.Members == 0 {
		sd.Members = b.sa.newTable()
	}
	return sd.Members
}

func (b *Binder) symbolOf(i NodeIndex) SymbolIndex { return b.sa.NodeSymbols[i] }
