package astsoa

import (
	"fmt"
	"testing"

	"github.com/microsoft/typescript-go/internal/ast"
	"github.com/microsoft/typescript-go/internal/checker"
)

var genericsCases = []programCase{
	{
		name:   "generics-basic",
		config: `"noLib": true, "target": "es2020"`,
		files: map[string]string{
			"g.ts": `interface Box<T> {
	v: T;
	m(x: T, other: string): T;
	pair(a: T, b: T): Box<T>;
}
let bs: Box<string>;
let bs2: Box<string>;
let bn: Box<number>;
let bb: Box<Box<number>>;
let bu: Box<1 | 2>;
interface Two<A, B> { a: A; b: B; swap(): Two<B, A> }
let t2: Two<string, number>;
`,
		},
	},
	{
		name:   "generics-recursive",
		config: `"noLib": true, "target": "es2020"`,
		files: map[string]string{
			"r.ts": `interface List<T> {
	val: T;
	next: List<T>;
	prev?: List<T>;
	map(f: (x: T) => T): List<T>;
}
interface MA<T> { b: MB<T> }
interface MB<U> { a: MA<U>; deep: MB<MB<U>> }
let ln: List<number>;
let ls: List<string>;
let ma: MA<boolean>;
interface SelfRef<T> { self: this; sibling: SelfRef<T> }
let sr: SelfRef<number>;
`,
		},
	},
	{
		name:   "generics-heritage",
		config: `"noLib": true, "target": "es2020"`,
		files: map[string]string{
			"h.ts": `interface Base { x: number; shared(): string }
interface Derived extends Base { y: string }
interface GenBase<T> { v: T; get(): T }
interface GenDerivedFixed extends GenBase<string> { z: 1 }
interface Chain<T> extends GenBase<T> { t: T }
interface I1 { a: number }
interface I2 extends I1 { b: string }
interface I3 extends I1 { c: boolean }
interface Diamond extends I2, I3 { d: 1 }
let d: Derived;
let gdf: GenDerivedFixed;
let cn: Chain<number>;
let dia: Diamond;
let cb: Chain<Base>;
`,
		},
	},
	{
		name:   "generics-constraints",
		config: `"noLib": true, "target": "es2020"`,
		files: map[string]string{
			"c.ts": `interface Named { name: string }
interface Registry<T extends Named> { get(key: string): T; all: T }
interface Pair<K extends string, V> { k: K; v: V }
let r: Registry<Named>;
let p: Pair<"id", number>;
`,
		},
	},
	{
		name:   "generics-cross-file",
		config: `"noLib": true, "target": "es2020"`,
		files: map[string]string{
			"a.ts": `interface Wrap<T> { inner: T }
interface Merged<T> { first: T }`,
			"b.ts": `interface Merged<T> { second: Wrap<T> }
let w: Wrap<number>;
let m: Merged<string>;
`,
		},
	},
}

// TestTypeGenericsLockstep verifies generic declared types, references,
// instantiation, and heritage against the real checker, plus the
// identity direction: types the oracle shares must be shared in the arena.
func TestTypeGenericsLockstep(t *testing.T) {
	for _, pc := range genericsCases {
		t.Run(pc.name, func(t *testing.T) {
			p, c, done := buildOracle(t, pc)
			defer done()
			ps, idxMaps := buildArenaProgram(t, p)
			tr := NewTypeResolver(ps, p.Options())

			cc := &cmpCtx{t: t, c: c, tr: tr, memo: map[cmpKey]bool{}, skips: map[string]int{}}

			// oracle *Type → arena TypeIndex: if the oracle returns the same
			// type object at two positions, the arena must return the same
			// index (the reverse is allowed: the arena canonicalizes
			// eagerly where the checker defers).
			identity := map[*checker.Type]TypeIndex{}
			recordIdentity := func(what string, want *checker.Type, got TypeIndex) {
				if _, bad := tr.Arena().IsUnsupported(got); bad {
					return
				}
				if prev, ok := identity[want]; ok {
					if prev != got {
						t.Errorf("%s: oracle shares this type but arena has %d and %d", what, prev, got)
					}
					return
				}
				identity[want] = got
			}

			for fi, f := range p.GetSourceFiles() {
				aid := ArenaId(fi + 1)
				bf := ps.Files[aid]
				idx := idxMaps[aid]
				for n, i := range idx {
					switch n.Kind {
					case ast.KindInterfaceDeclaration:
						name := n.AsInterfaceDeclaration().Name()
						sym := c.GetSymbolAtLocation(name)
						if sym == nil {
							continue
						}
						local := SymbolRef{Arena: aid, Sym: bf.Syms.NodeSymbols[i]}
						if local.Sym == 0 {
							continue
						}
						what := fmt.Sprintf("%s: interface %s", f.FileName(), name.Text())
						want := c.GetDeclaredTypeOfSymbol(sym)
						got := tr.DeclaredTypeOfInterface(ps.getMerged(local))
						recordIdentity(what, want, got)
						cc.compare(what, want, got)
					case ast.KindVariableDeclaration:
						decl := n.AsVariableDeclaration()
						if decl.Name().Kind != ast.KindIdentifier || decl.Type == nil {
							continue
						}
						what := fmt.Sprintf("%s: %s", f.FileName(), decl.Name().Text())
						want := c.GetTypeAtLocation(decl.Type)
						got := tr.TypeFromTypeNode(NodeRef{Arena: aid, Node: idx[decl.Type]})
						recordIdentity(what, want, got)
						cc.compare(what+" (annotation)", want, got)
					}
				}
			}

			// Arena invariant: same target + same arguments → same index.
			ta := tr.Arena()
			for key, cands := range ta.refInsts {
				seen := map[string]TypeIndex{}
				for _, cand := range cands {
					k := fmt.Sprint(ta.typeArgsOf(cand))
					if prev, ok := seen[k]; ok && prev != cand {
						t.Errorf("target %d: duplicate instantiation for args %s", key.target, k)
					}
					seen[k] = cand
				}
			}

			if cc.mismatches > 20 {
				t.Errorf("... and %d more mismatches", cc.mismatches-20)
			}
			t.Logf("%s: %d comparisons, %d identity-tracked types, skips: %v", pc.name, cc.compared, len(identity), cc.skips)
		})
	}
}
