package astsoa

import (
	"unsafe"

	"github.com/microsoft/typescript-go/internal/ast"
)

// This file is the cross-arena layer (design doc §7 follow-up): program-wide
// interned names, cross-file symbol references, the checker's global symbol
// table, and the mergeSymbol machinery. Per-file arenas stay immutable —
// merging always copies into the program-level storage, mirroring how the
// checker builds transient clones instead of mutating binder output.
//
// Scope limits (kept deliberately, see the lockstep test for coverage):
//   - alias resolution during merge (checker resolveSymbol) is identity: a
//     merge target that is an unresolved alias is not chased
//   - UMD GlobalExports, pattern ambient modules, and non-global module
//     augmentations (which need module resolution) are not built
//   - merge diagnostics are elided; conflicting merges keep the oracle's
//     control flow (return source / return target) without reporting

// ArenaId identifies a bound file within ProgramSymbols. Id 0 is the
// program-level arena holding merged (checker-transient) symbols.
type ArenaId uint32

// GStrIndex is a program-wide interned string. 0 is "".
type GStrIndex uint32

// SymbolRef is a cross-arena symbol handle. Sym==0 means nil regardless of
// Arena; Arena==0 refers to program-level symbols.
type SymbolRef struct {
	Arena ArenaId
	Sym   SymbolIndex
}

// NodeRef is a cross-arena node handle. Node==0 means nil.
type NodeRef struct {
	Arena ArenaId
	Node  NodeIndex
}

// PTableIndex indexes ProgramSymbols.PTables. 0 is the nil table.
type PTableIndex uint32

// PSymbolData is a program-level symbol: the result of cross-file merging or
// synthesis (globalThis, undefined). Pointer-free; declaration lists are
// chains in PDecls and tables are indices into PTables.
type PSymbolData struct {
	Flags               ast.SymbolFlags
	Name                GStrIndex
	FirstDecl, LastDecl uint32
	ValueDeclaration    NodeRef
	Parent              SymbolRef
	Exports             PTableIndex
	Members             PTableIndex
}

type pdeclLink struct {
	Node NodeRef
	Next uint32
}

// BoundFile pairs one file's arena with its binder output.
type BoundFile struct {
	Arena *Arena
	Syms  *SymbolArena
	Opts  BindOptions
}

// ProgramSymbols is the checker-lifetime symbol layer over immutable
// per-file arenas.
type ProgramSymbols struct {
	Files []*BoundFile // indexed by ArenaId; Files[0] == nil

	gstrs  map[string]GStrIndex
	gdata  []byte   // interned string bytes, concatenated
	goff   []uint32 // string g spans gdata[goff[g]:goff[g+1]]
	strMap [][]GStrIndex // per ArenaId: dense StrIndex → GStrIndex

	PSymbols []PSymbolData
	PDecls   []pdeclLink
	PTables  []map[GStrIndex]SymbolRef

	Globals    PTableIndex
	Merged     map[SymbolRef]SymbolRef // source → merge target (single hop)
	GlobalThis SymbolRef
	Undefined  SymbolRef

	// Module graph input (compiler-resolved, not checker logic): importing
	// arena → module specifier text → target arena. See alias.go.
	Modules map[ArenaId]map[GStrIndex]ArenaId
	// LocalResolver lets alias resolution look up local export-specifier
	// targets; wired by NewTypeResolver.
	LocalResolver func(aid ArenaId) *NameResolver

	aliasTargets   map[SymbolRef]SymbolRef
	aliasResolving map[SymbolRef]bool
	moduleExports  map[SymbolRef]PTableIndex
}

// tableHandle designates either a per-file symbol table or a program table.
type tableHandle struct {
	arena ArenaId // 0 → pt is meaningful
	ft    TableIndex
	pt    PTableIndex
}

func (h tableHandle) isNil() bool { return h.arena == 0 && h.pt == 0 || h.arena != 0 && h.ft == 0 }

// ── construction ───────────────────────────────────────────────────────────

// BuildProgramSymbols builds the global symbol table over the given files
// (program order), mirroring the checker's initializeChecker merge sequence:
// script-file locals (ambient modules deferred), `declare global`
// augmentations, `undefined`, then ambient modules.
func BuildProgramSymbols(files []*BoundFile) *ProgramSymbols {
	ps := &ProgramSymbols{
		Files:    append([]*BoundFile{nil}, files...),
		gstrs:    map[string]GStrIndex{"": 0},
		goff:     []uint32{0, 0}, // the "" sentinel at GStrIndex 0
		PSymbols: make([]PSymbolData, 1),
		PDecls:   make([]pdeclLink, 1),
		PTables:  make([]map[GStrIndex]SymbolRef, 1),
		Merged:   make(map[SymbolRef]SymbolRef),

		Modules:        make(map[ArenaId]map[GStrIndex]ArenaId),
		aliasTargets:   make(map[SymbolRef]SymbolRef),
		aliasResolving: make(map[SymbolRef]bool),
		moduleExports:  make(map[SymbolRef]PTableIndex),
	}
	ps.strMap = make([][]GStrIndex, len(ps.Files))
	for aid := 1; aid < len(ps.Files); aid++ {
		a := ps.Files[aid].Arena
		m := make([]GStrIndex, a.NumStrings())
		for si := range m {
			m[si] = ps.Intern(a.String(StrIndex(si)))
		}
		ps.strMap[aid] = m
	}

	ps.Globals = ps.newPTable()
	ps.GlobalThis = ps.newPSymbol(ast.SymbolFlagsModule, ps.Intern("globalThis"))
	ps.PSymbols[ps.GlobalThis.Sym].Exports = ps.Globals
	ps.table(ps.Globals)[ps.nameOf(ps.GlobalThis)] = ps.GlobalThis

	var ambient []SymbolRef
	var globalAugs []NodeRef
	for aid := ArenaId(1); int(aid) < len(ps.Files); aid++ {
		f := ps.Files[aid]
		if !(f.Opts.IsExternalModule || f.Opts.IsCommonJSModule) {
			locals := f.Syms.Table(f.Syms.LocalsOf(1))
			for name, sym := range locals {
				ref := SymbolRef{aid, sym}
				if f.Syms.Symbols[sym].Flags&ast.SymbolFlagsModule != 0 && ast.IsAmbientModuleSymbolName(f.Arena.String(name)) {
					ambient = append(ambient, ref)
					continue
				}
				ps.mergeGlobalSymbol(ref)
			}
		}
		globalAugs = append(globalAugs, ps.collectGlobalAugmentations(aid)...)
	}
	for _, aug := range globalAugs {
		ps.mergeGlobalAugmentation(aug)
	}
	// addUndefinedToGlobalsOrErrorOnRedeclaration (error elided)
	undefinedName := ps.Intern("undefined")
	if _, ok := ps.table(ps.Globals)[undefinedName]; !ok {
		ps.Undefined = ps.newPSymbol(ast.SymbolFlagsProperty, undefinedName)
		ps.table(ps.Globals)[undefinedName] = ps.Undefined
	}
	for _, ref := range ambient {
		ps.mergeGlobalSymbol(ref)
	}
	return ps
}

// collectGlobalAugmentations finds `declare global` blocks in module files
// (the parser's SourceFile.ModuleAugmentations, reconstructed by scanning).
func (ps *ProgramSymbols) collectGlobalAugmentations(aid ArenaId) []NodeRef {
	f := ps.Files[aid]
	if !f.Opts.IsExternalModule && !f.Opts.IsCommonJSModule {
		return nil
	}
	var out []NodeRef
	for i := NodeIndex(1); int(i) < len(f.Arena.Headers); i++ {
		h := &f.Arena.Headers[i]
		if h.Kind != ast.KindModuleDeclaration || h.Flags&ast.NodeFlagsAmbient == 0 {
			continue
		}
		if f.Arena.AsModuleDeclaration(i).Keyword != ast.KindGlobalKeyword {
			continue
		}
		// First-declaration guard: a symbol spanning several `declare global`
		// blocks in one file merges its exports once.
		sym := f.Syms.NodeSymbols[i]
		if sym == 0 || f.Syms.DeclLinks[f.Syms.Symbols[sym].FirstDecl].Node != i {
			continue
		}
		out = append(out, NodeRef{aid, i})
	}
	return out
}

func (ps *ProgramSymbols) mergeGlobalAugmentation(aug NodeRef) {
	f := ps.Files[aug.Arena]
	sym := f.Syms.NodeSymbols[aug.Node]
	exports := tableHandle{arena: aug.Arena, ft: f.Syms.Symbols[sym].Exports}
	ps.mergeSymbolTableInto(ps.Globals, exports, false, SymbolRef{})
}

func (ps *ProgramSymbols) mergeGlobalSymbol(ref SymbolRef) {
	name := ps.nameOf(ref)
	globals := ps.table(ps.Globals)
	var merged SymbolRef
	if existing := globals[name]; existing.Sym != 0 {
		merged = ps.mergeSymbol(existing, ref, false)
	} else {
		merged = ps.getMerged(ref)
	}
	globals[name] = merged
}

// ── interning and accessors ────────────────────────────────────────────────

func (ps *ProgramSymbols) Intern(s string) GStrIndex {
	if i, ok := ps.gstrs[s]; ok {
		return i
	}
	i := GStrIndex(len(ps.goff) - 1)
	ps.gdata = append(ps.gdata, s...)
	ps.goff = append(ps.goff, uint32(len(ps.gdata)))
	// Key with the slab-backed copy so the map never retains the caller's
	// backing buffer.
	ps.gstrs[ps.GString(i)] = i
	return i
}

// GStr converts a per-file interned string to the program-wide index.
func (ps *ProgramSymbols) GStr(aid ArenaId, s StrIndex) GStrIndex { return ps.strMap[aid][s] }

// GString resolves a program-wide interned string as a zero-copy view into
// the slab. Safe because gdata is append-only.
func (ps *ProgramSymbols) GString(g GStrIndex) string {
	start, end := ps.goff[g], ps.goff[g+1]
	if start == end {
		return ""
	}
	return unsafe.String(&ps.gdata[start], end-start)
}

func (ps *ProgramSymbols) table(t PTableIndex) map[GStrIndex]SymbolRef { return ps.PTables[t] }

func (ps *ProgramSymbols) newPTable() PTableIndex {
	ps.PTables = append(ps.PTables, make(map[GStrIndex]SymbolRef))
	return PTableIndex(len(ps.PTables) - 1)
}

func (ps *ProgramSymbols) newPSymbol(flags ast.SymbolFlags, name GStrIndex) SymbolRef {
	ps.PSymbols = append(ps.PSymbols, PSymbolData{Flags: flags, Name: name})
	return SymbolRef{0, SymbolIndex(len(ps.PSymbols) - 1)}
}

// FlagsOf returns a symbol's flags across arenas.
func (ps *ProgramSymbols) FlagsOf(ref SymbolRef) ast.SymbolFlags {
	if ref.Sym == 0 {
		return ast.SymbolFlagsNone
	}
	if ref.Arena == 0 {
		return ps.PSymbols[ref.Sym].Flags
	}
	return ps.Files[ref.Arena].Syms.Symbols[ref.Sym].Flags
}

func (ps *ProgramSymbols) nameOf(ref SymbolRef) GStrIndex {
	if ref.Arena == 0 {
		return ps.PSymbols[ref.Sym].Name
	}
	return ps.GStr(ref.Arena, ps.Files[ref.Arena].Syms.Symbols[ref.Sym].Name)
}

// NameOf returns a symbol's name across arenas.
func (ps *ProgramSymbols) NameOf(ref SymbolRef) string { return ps.GString(ps.nameOf(ref)) }

// ValueDeclOf returns a symbol's value declaration across arenas.
func (ps *ProgramSymbols) ValueDeclOf(ref SymbolRef) NodeRef {
	if ref.Arena == 0 {
		return ps.PSymbols[ref.Sym].ValueDeclaration
	}
	return NodeRef{ref.Arena, ps.Files[ref.Arena].Syms.Symbols[ref.Sym].ValueDeclaration}
}

// DeclsOf returns a symbol's declarations across arenas, in order.
func (ps *ProgramSymbols) DeclsOf(ref SymbolRef) []NodeRef {
	var out []NodeRef
	if ref.Arena == 0 {
		for li := ps.PSymbols[ref.Sym].FirstDecl; li != 0; li = ps.PDecls[li].Next {
			out = append(out, ps.PDecls[li].Node)
		}
		return out
	}
	sa := ps.Files[ref.Arena].Syms
	for li := sa.Symbols[ref.Sym].FirstDecl; li != 0; li = sa.DeclLinks[li].Next {
		out = append(out, NodeRef{ref.Arena, sa.DeclLinks[li].Node})
	}
	return out
}

func (ps *ProgramSymbols) exportsOf(ref SymbolRef) tableHandle {
	if ref.Arena == 0 {
		return tableHandle{pt: ps.PSymbols[ref.Sym].Exports}
	}
	return tableHandle{arena: ref.Arena, ft: ps.Files[ref.Arena].Syms.Symbols[ref.Sym].Exports}
}

func (ps *ProgramSymbols) membersOf(ref SymbolRef) tableHandle {
	if ref.Arena == 0 {
		return tableHandle{pt: ps.PSymbols[ref.Sym].Members}
	}
	return tableHandle{arena: ref.Arena, ft: ps.Files[ref.Arena].Syms.Symbols[ref.Sym].Members}
}

// lookupHandle reads one name from either table form (no merge redirect).
func (ps *ProgramSymbols) lookupHandle(h tableHandle, name GStrIndex) SymbolRef {
	if h.isNil() {
		return SymbolRef{}
	}
	if h.arena == 0 {
		return ps.table(h.pt)[name]
	}
	f := ps.Files[h.arena]
	// Per-file tables are keyed by per-file StrIndex; translate.
	local, ok := f.Arena.Lookup(ps.GString(name))
	if !ok {
		return SymbolRef{}
	}
	return SymbolRef{h.arena, f.Syms.Table(h.ft)[local]}
}

func (ps *ProgramSymbols) kindOf(nr NodeRef) ast.Kind {
	return ps.Files[nr.Arena].Arena.Kind(nr.Node)
}

func (ps *ProgramSymbols) appendPDecl(sym SymbolIndex, nr NodeRef) {
	li := uint32(len(ps.PDecls))
	ps.PDecls = append(ps.PDecls, pdeclLink{Node: nr})
	d := &ps.PSymbols[sym]
	if d.FirstDecl == 0 {
		d.FirstDecl = li
	} else {
		ps.PDecls[d.LastDecl].Next = li
	}
	d.LastDecl = li
}

// ── merge machinery (ports checker.mergeSymbol et al.) ─────────────────────

func (ps *ProgramSymbols) getMerged(ref SymbolRef) SymbolRef {
	if ref.Sym == 0 {
		return ref
	}
	if m, ok := ps.Merged[ref]; ok {
		return m
	}
	return ref
}

func (ps *ProgramSymbols) recordMerged(target, source SymbolRef) { ps.Merged[source] = target }

func (ps *ProgramSymbols) isTransient(ref SymbolRef) bool { return ref.Arena == 0 }

// cloneSymbol ports checker.cloneSymbol: a transient copy in the program
// arena sharing the source's declarations and (shallow) tables.
func (ps *ProgramSymbols) cloneSymbol(ref SymbolRef) SymbolRef {
	clone := ps.newPSymbol(ps.FlagsOf(ref), ps.nameOf(ref))
	for _, d := range ps.DeclsOf(ref) {
		ps.appendPDecl(clone.Sym, d)
	}
	parent := ps.parentOf(ref)
	vd := ps.ValueDeclOf(ref)
	members := ps.clonePTable(ps.membersOf(ref))
	exports := ps.clonePTable(ps.exportsOf(ref))
	d := &ps.PSymbols[clone.Sym]
	d.Parent = parent
	d.ValueDeclaration = vd
	d.Members = members
	d.Exports = exports
	ps.recordMerged(clone, ref)
	return clone
}

// cloneForInstantiation creates the transient copy checker.instantiateSymbol
// makes: same flags, name, declarations, parent, and value declaration, but
// no members/exports tables and no merge-redirect (the copy is a distinct
// instantiated symbol, not a merge target).
func (ps *ProgramSymbols) cloneForInstantiation(ref SymbolRef) SymbolRef {
	clone := ps.newPSymbol(ps.FlagsOf(ref), ps.nameOf(ref))
	for _, d := range ps.DeclsOf(ref) {
		ps.appendPDecl(clone.Sym, d)
	}
	parent := ps.parentOf(ref)
	vd := ps.ValueDeclOf(ref)
	d := &ps.PSymbols[clone.Sym]
	d.Parent = parent
	d.ValueDeclaration = vd
	return clone
}

func (ps *ProgramSymbols) parentOf(ref SymbolRef) SymbolRef {
	if ref.Arena == 0 {
		return ps.PSymbols[ref.Sym].Parent
	}
	p := ps.Files[ref.Arena].Syms.Symbols[ref.Sym].Parent
	if p == 0 {
		return SymbolRef{}
	}
	return SymbolRef{ref.Arena, p}
}

func (ps *ProgramSymbols) clonePTable(h tableHandle) PTableIndex {
	if h.isNil() {
		return 0
	}
	t := ps.newPTable()
	m := ps.table(t)
	if h.arena == 0 {
		for k, v := range ps.table(h.pt) {
			m[k] = v
		}
		return t
	}
	f := ps.Files[h.arena]
	for name, sym := range f.Syms.Table(h.ft) {
		m[ps.GStr(h.arena, name)] = SymbolRef{h.arena, sym}
	}
	return t
}

// mergeSymbol ports checker.mergeSymbol (diagnostics elided; alias
// resolution of the target is identity — see file header).
func (ps *ProgramSymbols) mergeSymbol(target, source SymbolRef, unidirectional bool) SymbolRef {
	sourceFlags := ps.FlagsOf(source)
	if ps.FlagsOf(target)&getExcludedFlags(sourceFlags) == 0 ||
		(sourceFlags|ps.FlagsOf(target))&ast.SymbolFlagsAssignment != 0 {
		if source == target {
			return target
		}
		if !ps.isTransient(target) {
			resolved := target // resolveSymbol: identity (aliases out of scope)
			if !(ps.FlagsOf(resolved)&getExcludedFlags(sourceFlags) == 0 ||
				(sourceFlags|ps.FlagsOf(resolved))&ast.SymbolFlagsAssignment != 0) {
				return source // conflicting merge (error elided)
			}
			target = ps.cloneSymbol(resolved)
		}
		td := &ps.PSymbols[target.Sym]
		if sourceFlags&ast.SymbolFlagsValueModule != 0 && td.Flags&ast.SymbolFlagsValueModule != 0 &&
			td.Flags&ast.SymbolFlagsConstEnumOnlyModule != 0 && sourceFlags&ast.SymbolFlagsConstEnumOnlyModule == 0 {
			td.Flags &^= ast.SymbolFlagsConstEnumOnlyModule
		}
		sf := sourceFlags
		if td.Flags&ast.SymbolFlagsConstEnumOnlyModule == 0 {
			sf &^= ast.SymbolFlagsConstEnumOnlyModule
		}
		td.Flags |= sf
		if vd := ps.ValueDeclOf(source); vd.Node != 0 {
			ps.setValueDeclaration(target.Sym, vd)
		}
		for _, d := range ps.DeclsOf(source) {
			ps.appendPDecl(target.Sym, d)
		}
		if src := ps.membersOf(source); !src.isNil() {
			ps.mergeSymbolTableInto(ps.ensureMembers(target.Sym), src, unidirectional, SymbolRef{})
		}
		if src := ps.exportsOf(source); !src.isNil() {
			ps.mergeSymbolTableInto(ps.ensureExports(target.Sym), src, unidirectional, target)
		}
		if !unidirectional {
			ps.recordMerged(target, source)
		}
		return target
	}
	// NamespaceModule / duplicate-declaration errors elided; the oracle
	// returns target on both paths.
	return target
}

func (ps *ProgramSymbols) ensureMembers(sym SymbolIndex) PTableIndex {
	if ps.PSymbols[sym].Members == 0 {
		t := ps.newPTable()
		ps.PSymbols[sym].Members = t
	}
	return ps.PSymbols[sym].Members
}

func (ps *ProgramSymbols) ensureExports(sym SymbolIndex) PTableIndex {
	if ps.PSymbols[sym].Exports == 0 {
		t := ps.newPTable()
		ps.PSymbols[sym].Exports = t
	}
	return ps.PSymbols[sym].Exports
}

// mergeSymbolTableInto ports checker.mergeSymbolTable.
func (ps *ProgramSymbols) mergeSymbolTableInto(target PTableIndex, source tableHandle, unidirectional bool, mergedParent SymbolRef) {
	visit := func(name GStrIndex, srcRef SymbolRef) {
		tm := ps.table(target)
		existing := tm[name]
		var merged SymbolRef
		if existing.Sym != 0 {
			merged = ps.mergeSymbol(existing, srcRef, unidirectional)
		} else {
			merged = ps.getMerged(srcRef)
		}
		if mergedParent.Sym != 0 && existing.Sym != 0 && ps.isTransient(merged) {
			ps.PSymbols[merged.Sym].Parent = mergedParent
		}
		ps.table(target)[name] = merged
	}
	if source.arena == 0 {
		for name, ref := range ps.table(source.pt) {
			visit(name, ref)
		}
		return
	}
	f := ps.Files[source.arena]
	for name, sym := range f.Syms.Table(source.ft) {
		visit(ps.GStr(source.arena, name), SymbolRef{source.arena, sym})
	}
}

// setValueDeclaration ports binder.SetValueDeclaration for program symbols
// (assignment declarations are JS-only and out of scope).
func (ps *ProgramSymbols) setValueDeclaration(sym SymbolIndex, nr NodeRef) {
	vd := ps.PSymbols[sym].ValueDeclaration
	if vd.Node == 0 || (ps.kindOf(vd) != ps.kindOf(nr) && ps.kindOf(vd) == ast.KindModuleDeclaration) {
		ps.PSymbols[sym].ValueDeclaration = nr
	}
}

// getExcludedFlags ports checker.getExcludedSymbolFlags.
func getExcludedFlags(flags ast.SymbolFlags) ast.SymbolFlags {
	var result ast.SymbolFlags
	if flags&ast.SymbolFlagsBlockScopedVariable != 0 {
		result |= ast.SymbolFlagsBlockScopedVariableExcludes
	}
	if flags&ast.SymbolFlagsFunctionScopedVariable != 0 {
		result |= ast.SymbolFlagsFunctionScopedVariableExcludes
	}
	if flags&ast.SymbolFlagsProperty != 0 {
		result |= ast.SymbolFlagsPropertyExcludes
	}
	if flags&ast.SymbolFlagsEnumMember != 0 {
		result |= ast.SymbolFlagsEnumMemberExcludes
	}
	if flags&ast.SymbolFlagsFunction != 0 {
		result |= ast.SymbolFlagsFunctionExcludes
	}
	if flags&ast.SymbolFlagsClass != 0 {
		result |= ast.SymbolFlagsClassExcludes
	}
	if flags&ast.SymbolFlagsInterface != 0 {
		result |= ast.SymbolFlagsInterfaceExcludes
	}
	if flags&ast.SymbolFlagsRegularEnum != 0 {
		result |= ast.SymbolFlagsRegularEnumExcludes
	}
	if flags&ast.SymbolFlagsConstEnum != 0 {
		result |= ast.SymbolFlagsConstEnumExcludes
	}
	if flags&ast.SymbolFlagsValueModule != 0 {
		result |= ast.SymbolFlagsValueModuleExcludes
	}
	if flags&ast.SymbolFlagsMethod != 0 {
		result |= ast.SymbolFlagsMethodExcludes
	}
	if flags&ast.SymbolFlagsGetAccessor != 0 {
		result |= ast.SymbolFlagsGetAccessorExcludes
	}
	if flags&ast.SymbolFlagsSetAccessor != 0 {
		result |= ast.SymbolFlagsSetAccessorExcludes
	}
	if flags&ast.SymbolFlagsTypeParameter != 0 {
		result |= ast.SymbolFlagsTypeParameterExcludes
	}
	if flags&ast.SymbolFlagsTypeAlias != 0 {
		result |= ast.SymbolFlagsTypeAliasExcludes
	}
	if flags&ast.SymbolFlagsAlias != 0 {
		result |= ast.SymbolFlagsAliasExcludes
	}
	if flags&ast.SymbolFlagsReplaceableByMethod != 0 {
		result &^= ast.SymbolFlagsMethod
	}
	return result
}
