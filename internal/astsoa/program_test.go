package astsoa

import (
	"fmt"
	"slices"
	"testing"

	"github.com/microsoft/typescript-go/internal/ast"
	"github.com/microsoft/typescript-go/internal/bundled"
	"github.com/microsoft/typescript-go/internal/checker"
	"github.com/microsoft/typescript-go/internal/compiler"
	"github.com/microsoft/typescript-go/internal/core"
	"github.com/microsoft/typescript-go/internal/tsoptions"
	"github.com/microsoft/typescript-go/internal/vfs/vfstest"
)

// programCase is one multi-file program for the cross-arena lockstep.
type programCase struct {
	name   string
	files  map[string]string // path (without leading slash) → contents
	config string            // compilerOptions JSON fragment
}

var programCases = []programCase{
	{
		name: "interface-merge",
		files: map[string]string{
			"a.ts": `interface Shape { a: number }
namespace NS { export const x = 1; }
var dup = 1;
function fn(): Shape { return { a: 1, b: "" } as Shape; }
enum Color { Red }
`,
			"b.ts": `interface Shape { b: string }
namespace NS { export function y(): void {} }
var dup = 2;
namespace fn { export const inner = 1; }
namespace Color { export const extra = 2; }
const use: Shape = { a: 1, b: "" };
const useNS = NS.x;
const useFn = fn();
const useColor = Color.Red;
const useDup = dup;
`,
		},
	},
	{
		name: "global-augmentation",
		files: map[string]string{
			"env.d.ts": `export {};
declare global {
	interface Window { title: string }
	var globalVar: number;
	function globalFn(s: string): void;
}
`,
			"main.ts": `export {};
const w: Window = { title: "t" } as Window;
globalFn(w.title);
const n = globalVar;
`,
		},
	},
	{
		name: "script-and-module",
		files: map[string]string{
			"script.ts": `var fromScript = 1;
interface Mixed { s: string }
`,
			"mod.ts": `export const local = 1;
const useGlobal = fromScript;
const m: Mixed = { s: "" };
interface Mixed { onlyInModule: boolean }
const useLocal = local;
`,
		},
	},
	{
		name: "ambient-module-and-undefined",
		files: map[string]string{
			"decls.d.ts": `declare module "external-lib" {
	export function helper(): number;
}
declare var ambientVar: string;
type GlobalAlias = string;
`,
			"use.ts": `const v = ambientVar;
const u = undefined;
const g: GlobalAlias = "x";
const gt = globalThis;
function scoped() {
	const undefinedShadow = arguments;
	return undefinedShadow;
}
`,
		},
	},
}

// buildOracle builds a real Program+Checker over the case files.
func buildOracle(t *testing.T, pc programCase) (*compiler.Program, *checker.Checker, func()) {
	t.Helper()
	fsFiles := map[string]string{}
	names := make([]string, 0, len(pc.files))
	for name := range pc.files {
		names = append(names, name)
	}
	slices.Sort(names)
	filesJSON := ""
	for _, name := range names {
		fsFiles["/"+name] = pc.files[name]
		if filesJSON != "" {
			filesJSON += ", "
		}
		filesJSON += fmt.Sprintf("%q", name)
	}
	config := pc.config
	if config == "" {
		config = `"noLib": true`
	}
	fsFiles["/tsconfig.json"] = fmt.Sprintf(`{"compilerOptions": {%s}, "files": [%s]}`, config, filesJSON)

	fs := bundled.WrapFS(vfstest.FromMap(fsFiles, false /*useCaseSensitiveFileNames*/))
	host := compiler.NewCompilerHost("/", fs, bundled.LibPath(), nil, nil)
	parsed, errs := tsoptions.GetParsedCommandLineOfConfigFile("/tsconfig.json", &core.CompilerOptions{}, nil, host, nil)
	if len(errs) != 0 {
		t.Fatalf("config errors: %v", errs)
	}
	p := compiler.NewProgram(compiler.ProgramOptions{Config: parsed, Host: host})
	p.BindSourceFiles()
	c, done := p.GetTypeChecker(t.Context())
	return p, c, done
}

// buildArenaProgram converts and binds every program file into arenas and
// assembles the cross-arena globals layer.
func buildArenaProgram(t *testing.T, p *compiler.Program) (*ProgramSymbols, []map[*ast.Node]NodeIndex) {
	t.Helper()
	sourceFiles := p.GetSourceFiles()
	files := make([]*BoundFile, 0, len(sourceFiles))
	idxMaps := make([]map[*ast.Node]NodeIndex, 1, len(sourceFiles)+1) // [0] = nil
	idxMaps[0] = nil
	for _, f := range sourceFiles {
		a := FromSourceFile(f)
		opts := bindOptionsFor(f.FileName(), f)
		sa := BindArena(a, opts)
		files = append(files, &BoundFile{Arena: a, Syms: sa, Opts: opts})
		idxMaps = append(idxMaps, buildIndexMap(a, f.AsNode()))
	}
	ps := BuildProgramSymbols(files)
	// Record the compiler's module resolution (input data, not checker
	// logic): specifier text → target arena, per importing file.
	arenaByPath := make(map[string]ArenaId, len(sourceFiles))
	for i, f := range sourceFiles {
		arenaByPath[f.FileName()] = ArenaId(i + 1)
	}
	for i, f := range sourceFiles {
		for _, spec := range f.Imports() {
			if resolved := p.GetResolvedModuleFromModuleSpecifier(f, spec); resolved != nil && resolved.IsResolved() {
				if to, ok := arenaByPath[resolved.ResolvedFileName]; ok {
					ps.SetModuleTarget(ArenaId(i+1), spec.Text(), to)
				}
			}
		}
	}
	return ps, idxMaps
}

// mapOracleDecl converts an oracle declaration node to a NodeRef.
func mapOracleDecl(p *compiler.Program, idxMaps []map[*ast.Node]NodeIndex, d *ast.Node) (NodeRef, bool) {
	file := ast.GetSourceFileOfNode(d)
	for i, f := range p.GetSourceFiles() {
		if f == file {
			ni, ok := idxMaps[i+1][d]
			return NodeRef{ArenaId(i + 1), ni}, ok
		}
	}
	return NodeRef{}, false
}

// TestProgramGlobalsLockstep resolves every identifier of every program file
// against checker.ResolveName (real globals, real merging) and requires the
// cross-arena resolver to produce the equivalent symbol.
func TestProgramGlobalsLockstep(t *testing.T) {
	meanings := []struct {
		name    string
		meaning ast.SymbolFlags
	}{
		{"value", ast.SymbolFlagsValue},
		{"type", ast.SymbolFlagsType},
		{"namespace", ast.SymbolFlagsNamespace},
	}

	for _, pc := range programCases {
		t.Run(pc.name, func(t *testing.T) {
			p, c, done := buildOracle(t, pc)
			defer done()
			ps, idxMaps := buildArenaProgram(t, p)

			resolved, nils, merged, aliasSkips := 0, 0, 0, 0
			mismatches := 0
			report := func(format string, args ...any) {
				mismatches++
				if mismatches <= 20 {
					t.Errorf(format, args...)
				}
			}

			for fi, f := range p.GetSourceFiles() {
				aid := ArenaId(fi + 1)
				bf := ps.Files[aid]
				r := NewProgramNameResolver(ps, aid, p.Options())
				idx := idxMaps[aid]
				for n, i := range idx {
					if n.Kind != ast.KindIdentifier {
						continue
					}
					name := n.Text()
					nameIdx, interned := bf.Arena.Lookup(name)
					if !interned {
						t.Fatalf("identifier text %q not interned", name)
					}
					for _, m := range meanings {
						want := c.ResolveName(name, n, m.meaning, false /*excludeGlobals*/)
						got := r.ResolveRef(i, nameIdx, m.meaning)
						what := fmt.Sprintf("%s: %q (%s) at %v", f.FileName(), name, m.name, n.Loc)

						if want == nil || got.Sym == 0 {
							if (want == nil) != (got.Sym == 0) {
								if want != nil && want.Flags&ast.SymbolFlagsAlias != 0 && m.meaning&ast.SymbolFlagsAlias == 0 {
									// checker.getSymbol's alias-target fallback
									// (unported alias resolution).
									aliasSkips++
									continue
								}
								report("%s: oracle %v, port %v", what, want != nil, got.Sym != 0)
							} else {
								nils++
							}
							continue
						}
						resolved++
						if isMergedAcrossFiles(want) {
							merged++
						}
						compareProgramResolved(report, ps, p, idxMaps, what, want, got)
					}
				}
			}
			if mismatches > 20 {
				t.Errorf("... and %d more mismatches", mismatches-20)
			}
			t.Logf("%s: %d resolved (%d cross-file-merged), %d both-nil, %d alias-skips",
				pc.name, resolved, merged, nils, aliasSkips)
		})
	}
}

func isMergedAcrossFiles(sym *ast.Symbol) bool {
	var first *ast.SourceFile
	for _, d := range sym.Declarations {
		f := ast.GetSourceFileOfNode(d)
		if first == nil {
			first = f
		} else if f != first {
			return true
		}
	}
	return false
}

// compareProgramResolved checks cross-arena symbol equivalence: sentinel
// identity for synthesized symbols, otherwise name + flags (modulo the
// Transient marker) + the ordered declaration list mapped through the node
// correspondences.
func compareProgramResolved(report func(string, ...any), ps *ProgramSymbols, p *compiler.Program, idxMaps []map[*ast.Node]NodeIndex, what string, want *ast.Symbol, got SymbolRef) {
	// Synthesized sentinels: arguments, undefined, globalThis.
	if len(want.Declarations) == 0 {
		switch {
		case want.Name == "arguments" && want.Flags&ast.SymbolFlagsProperty != 0:
			if got != ArgumentsRef {
				report("%s: oracle resolved arguments, port returned %v", what, got)
			}
			return
		case want.Name == "undefined":
			if got != ps.Undefined {
				report("%s: oracle resolved undefined, port returned %v", what, got)
			}
			return
		case want.Name == "globalThis":
			if got != ps.GlobalThis {
				report("%s: oracle resolved globalThis, port returned %v", what, got)
			}
			return
		}
	}
	if got == ArgumentsRef {
		report("%s: port resolved arguments, oracle resolved %q", what, want.Name)
		return
	}
	if ps.NameOf(got) != want.Name {
		report("%s: name %q, want %q", what, ps.NameOf(got), want.Name)
	}
	wantFlags := want.Flags &^ ast.SymbolFlagsTransient
	if ps.FlagsOf(got) != wantFlags {
		report("%s: flags %v, want %v", what, ps.FlagsOf(got), wantFlags)
	}
	var wantDecls []NodeRef
	for _, d := range want.Declarations {
		nr, ok := mapOracleDecl(p, idxMaps, d)
		if !ok {
			report("%s: oracle declaration %v not mapped", what, d.Loc)
			return
		}
		wantDecls = append(wantDecls, nr)
	}
	gotDecls := ps.DeclsOf(got)
	if !slices.Equal(gotDecls, wantDecls) {
		report("%s: declarations %v, want %v", what, gotDecls, wantDecls)
	}
}

// TestProgramGlobalsLockstepWithLibs stresses the merge machinery with the
// real bundled libs: global interfaces like Array span several lib files
// (and a user augmentation in a script file), so resolving them exercises
// deep cross-file merging. Only user-file identifiers are compared; the lib
// files still participate fully in globals construction on both sides.
func TestProgramGlobalsLockstepWithLibs(t *testing.T) {
	if testing.Short() {
		t.Skip("short mode")
	}
	pc := programCase{
		name: "with-libs",
		files: map[string]string{
			"user.ts": `const arr: Array<number> = [1, 2];
const p: Promise<string> = Promise.resolve("x");
Math.max(...arr);
const m: Map<string, number> = new Map();
parseInt("42", 10);
JSON.stringify({ arr });
const re: RegExp = /x/;
const sym: symbol = Symbol();
interface Array<T> { userExtra?: T }
const useExtra = arr.userExtra;
let d: Date = new Date(0);
const wm = new WeakMap<object, string>();
`,
		},
		config: `"target": "es2020"`,
	}

	p, c, done := buildOracle(t, pc)
	defer done()
	ps, idxMaps := buildArenaProgram(t, p)

	resolved, nils, merged, aliasSkips := 0, 0, 0, 0
	mismatches := 0
	report := func(format string, args ...any) {
		mismatches++
		if mismatches <= 20 {
			t.Errorf(format, args...)
		}
	}

	for fi, f := range p.GetSourceFiles() {
		if f.FileName() != "/user.ts" {
			continue // lib files participate via globals; identifiers compared on user files
		}
		aid := ArenaId(fi + 1)
		bf := ps.Files[aid]
		r := NewProgramNameResolver(ps, aid, p.Options())
		for n, i := range idxMaps[aid] {
			if n.Kind != ast.KindIdentifier {
				continue
			}
			name := n.Text()
			nameIdx, interned := bf.Arena.Lookup(name)
			if !interned {
				t.Fatalf("identifier text %q not interned", name)
			}
			for _, m := range []struct {
				name    string
				meaning ast.SymbolFlags
			}{{"value", ast.SymbolFlagsValue}, {"type", ast.SymbolFlagsType}, {"namespace", ast.SymbolFlagsNamespace}} {
				want := c.ResolveName(name, n, m.meaning, false)
				got := r.ResolveRef(i, nameIdx, m.meaning)
				what := fmt.Sprintf("%s: %q (%s) at %v", f.FileName(), name, m.name, n.Loc)
				if want == nil || got.Sym == 0 {
					if (want == nil) != (got.Sym == 0) {
						if want != nil && want.Flags&ast.SymbolFlagsAlias != 0 && m.meaning&ast.SymbolFlagsAlias == 0 {
							aliasSkips++
							continue
						}
						report("%s: oracle %v, port %v", what, want != nil, got.Sym != 0)
					} else {
						nils++
					}
					continue
				}
				resolved++
				if isMergedAcrossFiles(want) {
					merged++
				}
				compareProgramResolved(report, ps, p, idxMaps, what, want, got)
			}
		}
	}
	if mismatches > 20 {
		t.Errorf("... and %d more mismatches", mismatches-20)
	}
	t.Logf("with-libs: %d lib+user files, %d resolved (%d cross-file-merged), %d both-nil, %d alias-skips",
		len(p.GetSourceFiles()), resolved, merged, nils, aliasSkips)
}
