package astsoa

import (
	"fmt"
	"path/filepath"
	"testing"

	"github.com/microsoft/typescript-go/internal/ast"
	"github.com/microsoft/typescript-go/internal/checker"
	"github.com/microsoft/typescript-go/internal/compiler"
)

// relationCases build a pool of types per program; the lockstep compares the
// oracle's IsTypeAssignableTo verdict against the arena's for every ordered
// pair (pairs whose arena verdict touches unported machinery are skips).
var relationCases = []programCase{
	{
		name: "relation-primitives",
		files: map[string]string{
			"main.ts": `let a: string; let b: number; let c: boolean; let d: "lit"; let e: 42; let f: true;
let g: string | number; let h: "a" | "b"; let i: null; let j: undefined; let k: void;
let l: any; let m: unknown; let n: never; let o: object; let p: bigint; let q: 10n; let r: symbol;
let s: string | undefined; let t: number | null | undefined;
export {};
`,
		},
	},
	{
		name: "relation-enums",
		files: map[string]string{
			"main.ts": `enum E { A, B }
enum F { A, B }
enum S { X = "x", Y = "y" }
const enum CE { P = 1 }
let a: E; let b: E.A; let c: F; let d: S; let e: S.X; let f: CE;
let g: 0; let h: 1; let i: number; let j: "x"; let k: string;
let l: E | undefined; let m: E.A | E.B;
export {};
`,
		},
	},
	{
		name: "relation-objects",
		files: map[string]string{
			"main.ts": `interface P { x: number; y: number }
interface P3 extends P { z: number }
interface Q { x: number; y?: number }
interface RO { readonly x: number; y: number }
interface W { a?: string; b?: number }
interface IdxS { [k: string]: number }
type NumBad = { 0: string };
type NumGood = { 0: number; 1: number };
interface IdxN { [k: number]: string }
interface Callable { (x: number): string }
interface Callable2 { (x: number | string): string }
interface Ctor { new (x: number): P }
type Fn = (x: number) => string;
type Fn2 = (x: "lit") => string;
type FnV = () => void;
type FnU = (x: unknown) => number;
type Rest = (...xs: number[]) => void;
type Opt = (x?: number) => void;
let a: P; let b: P3; let c: Q; let d: RO; let e: W; let f: IdxS; let g: IdxN;
let h: Callable; let h2: Callable2; let i: Ctor; let j: Fn; let j2: Fn2; let k: FnV; let l: FnU;
let m: Rest; let n: Opt; let o: { x: number }; let p: {};
let nb: NumBad; let ng: NumGood;
export {};
`,
		},
	},
	{
		name:   "relation-arrays",
		config: `"target": "es5", "lib": ["es5"]`,
		files: map[string]string{
			"main.ts": `enum E { A, B }
let a: number[]; let b: string[]; let c: (number | string)[]; let d: readonly number[];
let e: E[]; let f: number[][]; let g: Array<number>; let h: ReadonlyArray<string>;
let i: 1[]; let j: (1 | 2)[];
export {};
`,
		},
	},
	{
		name: "relation-discriminated",
		files: map[string]string{
			"main.ts": `interface Circle { kind: "circle"; radius: number }
interface Square { kind: "square"; side: number }
type Shape = Circle | Square;
interface Both { kind: "circle" | "square"; radius: number; side: number }
interface WrongKind { kind: "oval"; radius: number }
let a: Shape; let b: Circle; let c: Square; let d: Both; let e: WrongKind;
let f: { kind: "circle"; radius: number };
export {};
`,
		},
	},
	{
		name:   "relation-enum-crossmodule",
		config: nodenextConfig,
		files: map[string]string{
			"a.ts": `export enum K { A = 1, B = 2 }
export enum L { A = 1 }
export enum M { A = 1, B = 2 }
`,
			"b.ts": `export enum K { A = 1, B = 2 }
export enum L { A = 9 }
export enum M { A = 1, B = 3 }
`,
			"main.ts": `import { K as KA, L as LA, M as MA } from "./a.js";
import { K as KB, L as LB, M as MB } from "./b.js";
let a: KA; let b: KB; let c: LA; let d: LB; let e: KA.A; let f: KB.A;
let g: MA; let h: MB; let i: MA.B; let j: MB.B;
export {};
`,
		},
	},
	{
		name: "relation-generics",
		files: map[string]string{
			"main.ts": `interface Box<T> { v: T; get(): T }
interface Pair<A, B> { a: A; b: B }
interface Rec<T> { v: T; next: Rec<T> }
let a: Box<string>; let b: Box<number>; let c: Box<"lit">; let d: Box<string | number>;
let e: Pair<string, number>; let f: Pair<string, string>;
let g: Rec<string>; let h: Rec<number>; let i: Box<Box<string>>;
export {};
`,
		},
	},
}

// collectRelationPool gathers (oracle type, arena type) pairs from every
// variable annotation in the program's non-lib files.
func collectRelationPool(p *compiler.Program, c *checker.Checker, tr *TypeResolver, idxMaps []map[*ast.Node]NodeIndex) ([]oracleArenaType, int) {
	var pool []oracleArenaType
	skipped := 0
	for fi, f := range p.GetSourceFiles() {
		if f.IsDeclarationFile {
			continue
		}
		aid := ArenaId(fi + 1)
		idx := idxMaps[aid]
		for n := range idx {
			if n.Kind != ast.KindVariableDeclaration {
				continue
			}
			decl := n.AsVariableDeclaration()
			if decl.Type == nil {
				continue
			}
			ti := idx[decl.Type]
			at := tr.TypeFromTypeNode(NodeRef{Arena: aid, Node: ti})
			if _, bad := tr.Arena().IsUnsupported(at); bad {
				skipped++
				continue
			}
			pool = append(pool, oracleArenaType{
				name:   decl.Name().Text(),
				oracle: c.GetTypeAtLocation(decl.Type),
				arena:  at,
			})
		}
	}
	return pool, skipped
}

type oracleArenaType struct {
	name   string
	oracle *checker.Type
	arena  TypeIndex
}

// TestRelationLockstep compares assignability verdicts over the full ordered
// pair matrix of each case's type pool.
func TestRelationLockstep(t *testing.T) {
	for _, pc := range relationCases {
		t.Run(pc.name, func(t *testing.T) {
			p, c, done := buildOracle(t, pc)
			defer done()
			ps, idxMaps := buildArenaProgram(t, p)
			tr := NewTypeResolver(ps, p.Options())
			ec := NewExprChecker(tr)

			pool, poolSkips := collectRelationPool(p, c, tr, idxMaps)
			compared, skips, mismatches := 0, 0, 0
			for _, s := range pool {
				for _, tt := range pool {
					want := c.IsTypeAssignableTo(s.oracle, tt.oracle)
					got, ok := ec.IsTypeAssignableTo(s.arena, tt.arena)
					if !ok {
						skips++
						continue
					}
					compared++
					if want != got {
						mismatches++
						if mismatches <= 20 {
							t.Errorf("%s ⟶ %s: oracle %v, arena %v", s.name, tt.name, want, got)
						}
					}
				}
			}
			if mismatches > 20 {
				t.Errorf("... and %d more mismatches", mismatches-20)
			}
			t.Logf("%s: pool %d (%d unsupported), %d verdicts compared, %d pair skips", pc.name, len(pool), poolSkips, compared, skips)
			if compared == 0 {
				t.Errorf("no verdicts compared — harness wiring is broken")
			}
		})
	}
}

// TestRelationCorpusLockstep replays the pair matrix over real compiler
// sources: every annotated variable declaration contributes its annotation
// type, and initializer⟶annotation pairs replay real assignments.
func TestRelationCorpusLockstep(t *testing.T) {
	if testing.Short() {
		t.Skip("short mode")
	}
	corpus := loadCompilerCorpus(t)
	pc := programCase{
		name:   "compiler-corpus",
		config: `"target": "es2020", "lib": ["es2020"], "module": "nodenext", "moduleResolution": "nodenext"`,
		files:  corpus,
	}
	p, c, done := buildOracle(t, pc)
	defer done()
	ps, idxMaps := buildArenaProgram(t, p)
	tr := NewTypeResolver(ps, p.Options())
	ec := NewExprChecker(tr)

	var pool []oracleArenaType
	poolSkips := 0
	initPairs, initSkips, mismatches := 0, 0, 0
	compareVerdict := func(what string, sOracle, tOracle *checker.Type, sArena, tArena TypeIndex) bool {
		want := c.IsTypeAssignableTo(sOracle, tOracle)
		got, ok := ec.IsTypeAssignableTo(sArena, tArena)
		if !ok {
			return false
		}
		if want != got {
			mismatches++
			if mismatches <= 20 {
				t.Errorf("%s: oracle %v, arena %v", what, want, got)
			}
		}
		return true
	}

	for fi, f := range p.GetSourceFiles() {
		if f.IsDeclarationFile {
			continue
		}
		base := filepath.Base(f.FileName())
		if base != "scanner.ts" && base != "binder.ts" {
			continue
		}
		aid := ArenaId(fi + 1)
		idx := idxMaps[aid]
		for n := range idx {
			if n.Kind != ast.KindVariableDeclaration {
				continue
			}
			decl := n.AsVariableDeclaration()
			if decl.Type == nil {
				continue
			}
			ti := idx[decl.Type]
			at := tr.TypeFromTypeNode(NodeRef{Arena: aid, Node: ti})
			if _, bad := tr.Arena().IsUnsupported(at); bad {
				poolSkips++
				continue
			}
			entry := oracleArenaType{
				name:   fmt.Sprintf("%s:%s", base, decl.Name().Text()),
				oracle: c.GetTypeAtLocation(decl.Type),
				arena:  at,
			}
			pool = append(pool, entry)
			// Initializer ⟶ annotation: the real assignment the checker
			// validates at this declaration.
			if decl.Initializer != nil {
				init := ec.CheckExpression(NodeRef{Arena: aid, Node: idx[decl.Initializer]})
				if _, bad := tr.Arena().IsUnsupported(init); bad {
					initSkips++
				} else if compareVerdict("init "+entry.name, c.GetTypeAtLocation(decl.Initializer), entry.oracle, init, entry.arena) {
					initPairs++
				} else {
					initSkips++
				}
			}
		}
	}
	// Pairwise matrix over a bounded sample of the pool.
	const maxPool = 80
	stride := max(1, len(pool)/maxPool)
	var sample []oracleArenaType
	for i := 0; i < len(pool); i += stride {
		sample = append(sample, pool[i])
	}
	compared, skips := 0, 0
	for _, s := range sample {
		for _, tt := range sample {
			if compareVerdict(s.name+" ⟶ "+tt.name, s.oracle, tt.oracle, s.arena, tt.arena) {
				compared++
			} else {
				skips++
			}
		}
	}
	if mismatches > 20 {
		t.Errorf("... and %d more mismatches", mismatches-20)
	}
	t.Logf("corpus relation: pool %d (%d unsupported), matrix sample %d → %d verdicts (%d skips), init pairs %d (%d skips)",
		len(pool), poolSkips, len(sample), compared, skips, initPairs, initSkips)
	if compared == 0 || initPairs == 0 {
		t.Errorf("no verdicts compared — harness wiring is broken")
	}
}
