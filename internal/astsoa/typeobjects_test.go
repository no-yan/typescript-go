package astsoa

import (
	"fmt"
	"slices"
	"strings"
	"testing"

	"github.com/microsoft/typescript-go/internal/ast"
	"github.com/microsoft/typescript-go/internal/checker"
)

var objectCases = []programCase{
	{
		name:   "iface-basic",
		config: `"noLib": true, "target": "es2020"`,
		files: map[string]string{
			"i.ts": `interface Point {
	x: number;
	y: number;
	label?: string;
	readonly id: 1 | 2;
	m(a: string, b?: boolean): number;
	overloaded(a: number): void;
	overloaded(a: string, b: 1): Point;
}
interface Callable {
	(x: number): string;
	new (s: string): Point;
	[k: string]: number | string;
	[n: number]: number;
}
let p: Point;
let c: Callable;
let f: (a: 1, b?: string) => void;
let ctor: new (x: number) => Point;
let abstractCtor: abstract new () => Point;
let tl: { a: number; m(q: Point): void };
let empty: {};
let nested: { inner: { deep: number } };
let withThis: (this: Point, v: number) => void;
let defaulted: { m(a?: string): void };
interface WithThisType { self(): this; }
let wt: WithThisType;
interface Extended extends Point { z: number }
let e: Extended;
interface Gen<T> { v: T }
let g: Gen<number>;
let restFn: (...xs: number[]) => void;
`,
		},
	},
	{
		name:   "iface-recursive",
		config: `"noLib": true, "target": "es2020"`,
		files: map[string]string{
			"r.ts": `interface Node2 {
	value: number;
	next: Node2;
	prev?: Node2;
	find(v: number): Node2;
}
interface A2 { b: B2; make(): B2 }
interface B2 { a: A2 }
type TreeAlias = { val: number; kids: TreeAlias };
let n: Node2;
let a: A2;
let t: TreeAlias;
let u: Node2 | A2 | 1;
`,
		},
	},
	{
		name:   "iface-merged",
		config: `"noLib": true, "target": "es2020"`,
		files: map[string]string{
			"m1.ts": `interface Shape { kind: string }`,
			"m2.ts": `interface Shape { size: number; scale(f: 2): Shape }
let s: Shape;
`,
		},
	},
	{
		name:   "strict-optional",
		config: `"noLib": true, "target": "es2020", "strict": true`,
		files: map[string]string{
			"o.ts": `interface O {
	a?: number;
	b?: 1 | 2;
	c: string;
	m?(x?: string): void;
}
let o: O;
let f2: (x?: number, y?: "k") => void;
let tl2: { p?: boolean };
`,
		},
	},
}

// ── cycle-safe structural comparison ────────────────────────────────────────

type cmpKey struct {
	o *checker.Type
	a TypeIndex
}

type cmpCtx struct {
	t          *testing.T
	c          *checker.Checker
	tr         *TypeResolver
	memo       map[cmpKey]bool
	skips      map[string]int
	compared   int
	mismatches int
	depth      int
}

// maxCmpDepth bounds structural descent: lazily-evaluated types can expand
// forever (e.g. `deep: MB<MB<U>>`), which both implementations represent
// lazily but an eager comparator would chase without end.
const maxCmpDepth = 9

func (cc *cmpCtx) fail(path, format string, args ...any) {
	cc.mismatches++
	if cc.mismatches <= 20 {
		cc.t.Errorf("%s: %s", path, fmt.Sprintf(format, args...))
	}
}

// unionSortKey gives a stable, symbol-aware key so union members can be
// paired across implementations before recursing. Reference types include
// their type-argument keys (bounded depth): same-symbol instantiations like
// ConcatArray<E> vs ConcatArray<ConcatArray<E>> would otherwise tie and pair
// arbitrarily.
const unionKeyDepth = 3

func oracleUnionKey(c *checker.Checker, m *checker.Type) string {
	return oracleUnionKeyAtDepth(c, m, unionKeyDepth)
}

func oracleUnionKeyAtDepth(c *checker.Checker, m *checker.Type, depth int) string {
	if m.Flags()&checker.TypeFlagsObject != 0 {
		name := ""
		if m.Symbol() != nil {
			name = m.Symbol().Name
		}
		key := "object:" + name
		if depth > 0 && m.ObjectFlags()&checker.ObjectFlagsReference != 0 {
			key += "<"
			for i, arg := range c.GetTypeArguments(m) {
				if i > 0 {
					key += ","
				}
				key += oracleUnionKeyAtDepth(c, arg, depth-1)
			}
			key += ">"
		}
		return key
	}
	return descOracleType(m)
}

func arenaUnionKey(tr *TypeResolver, m TypeIndex) string {
	return arenaUnionKeyAtDepth(tr, m, unionKeyDepth)
}

func arenaUnionKeyAtDepth(tr *TypeResolver, m TypeIndex, depth int) string {
	ta := tr.Arena()
	if ta.IsObject(m) {
		name := ""
		if sym := ta.Types[m].Symbol; sym.Sym != 0 {
			name = tr.ps.NameOf(sym)
		}
		key := "object:" + name
		if depth > 0 && ta.Types[m].ObjectFlags&checker.ObjectFlagsReference != 0 {
			o := ta.Object(m)
			key += "<"
			for i, arg := range ta.listSpan(o.ArgsStart, o.ArgsCount) {
				if i > 0 {
					key += ","
				}
				key += arenaUnionKeyAtDepth(tr, arg, depth-1)
			}
			key += ">"
		}
		return key
	}
	return descArenaType(ta, m)
}

func (cc *cmpCtx) compare(path string, want *checker.Type, got TypeIndex) {
	ta := cc.tr.Arena()
	if reason, bad := ta.IsUnsupported(got); bad {
		cc.skips[reason]++
		return
	}
	key := cmpKey{want, got}
	if cc.memo[key] {
		return
	}
	if cc.depth >= maxCmpDepth {
		return
	}
	cc.depth++
	defer func() { cc.depth-- }()
	cc.memo[key] = true
	cc.compared++

	switch {
	case want.Flags()&checker.TypeFlagsTypeParameter != 0:
		if !ta.IsTypeParameter(got) {
			cc.fail(path, "oracle type parameter, arena %s", descArenaType(ta, got))
			return
		}
		// The this-type's symbol is the owning interface; ordinary type
		// parameters carry SymbolFlagsTypeParameter.
		wantThis := want.Symbol() != nil && want.Symbol().Flags&ast.SymbolFlagsTypeParameter == 0
		gotThis := ta.TypeParam(got).IsThisType
		if wantThis != gotThis {
			cc.fail(path, "this-type-ness: oracle %v, arena %v", wantThis, gotThis)
			return
		}
		wname := ""
		if want.Symbol() != nil {
			wname = want.Symbol().Name
		}
		if gname := cc.tr.ps.NameOf(ta.Types[got].Symbol); wname != gname {
			cc.fail(path, "type parameter symbol: oracle %q, arena %q", wname, gname)
		}
		oc := cc.c.GetConstraintOfTypeParameter(want)
		var ac TypeIndex
		if gotThis {
			ac = ta.TypeParam(got).Constraint
		} else {
			ac = cc.tr.ConstraintOfTypeParameter(got)
		}
		if (oc == nil) != (ac == 0) {
			cc.fail(path, "constraint presence: oracle %v, arena %v", oc != nil, ac != 0)
		} else if oc != nil {
			cc.compare(path+"<:", oc, ac)
		}
	case want.Flags()&checker.TypeFlagsObject != 0:
		if !ta.IsObject(got) {
			cc.fail(path, "oracle object type, arena %s", descArenaType(ta, got))
			return
		}
		wantIface := want.ObjectFlags()&checker.ObjectFlagsInterface != 0
		gotIface := ta.Types[got].ObjectFlags&checker.ObjectFlagsInterface != 0
		if wantIface != gotIface {
			cc.fail(path, "interface-ness: oracle %v, arena %v", wantIface, gotIface)
		}
		cc.compareMembers(path, want, got)
	case want.Flags()&checker.TypeFlagsUnion != 0:
		if ta.Flags(got)&checker.TypeFlagsUnion == 0 {
			cc.fail(path, "oracle union, arena %s", descArenaType(ta, got))
			return
		}
		om := slices.Clone(want.Types())
		am := slices.Clone(ta.UnionMembers(got))
		if len(om) != len(am) {
			cc.fail(path, "union size: oracle %d, arena %d", len(om), len(am))
			return
		}
		slices.SortStableFunc(om, func(x, y *checker.Type) int {
			return strings.Compare(oracleUnionKey(cc.c, x), oracleUnionKey(cc.c, y))
		})
		slices.SortStableFunc(am, func(x, y TypeIndex) int {
			return strings.Compare(arenaUnionKey(cc.tr, x), arenaUnionKey(cc.tr, y))
		})
		for i := range om {
			cc.compare(fmt.Sprintf("%s|%d", path, i), om[i], am[i])
		}
	default:
		wd := descOracleType(want)
		gd := descArenaType(ta, got)
		if wd != gd {
			cc.fail(path, "oracle %s, arena %s", wd, gd)
		}
	}
}

// canonicalMemberName strips the symbol-id suffix from late-bound names:
// the oracle uses its symbol ids, the arena its (arena, index) pairs.
func canonicalMemberName(name string) string {
	if strings.HasPrefix(name, "\xFE@") {
		if i := strings.LastIndexByte(name, '@'); i > 1 {
			return name[:i]
		}
	}
	return name
}

func (cc *cmpCtx) compareMembers(path string, want *checker.Type, got TypeIndex) {
	ta := cc.tr.Arena()
	cc.tr.ResolveMembers(got)
	if ta.HasUnresolvedBase(got) {
		// A base failed on an unported construct: the arena member set is
		// declared incomplete, not comparable.
		cc.skips["members:base-unresolved"]++
		return
	}

	// Properties, matched by name. Late-bound unique-symbol members carry
	// implementation-specific id suffixes on both sides; canonicalize to the
	// "\xFE@name" stem before pairing.
	oProps := map[string]*ast.Symbol{}
	for _, p := range cc.c.GetPropertiesOfType(want) {
		oProps[canonicalMemberName(p.Name)] = p
	}
	aProps := map[string]SymbolRef{}
	for _, ref := range ta.Props(got) {
		aProps[canonicalMemberName(cc.tr.ps.NameOf(ref))] = ref
	}
	if len(oProps) != len(aProps) {
		cc.fail(path, "prop count: oracle %d (%v), arena %d (%v)", len(oProps), keysOf(oProps), len(aProps), keysOf(aProps))
		return
	}
	for name, op := range oProps {
		ap, ok := aProps[name]
		if !ok {
			cc.fail(path, "prop %q missing in arena", name)
			continue
		}
		if (op.Flags&ast.SymbolFlagsOptional != 0) != (cc.tr.ps.FlagsOf(ap)&ast.SymbolFlagsOptional != 0) {
			cc.fail(path, "prop %q optionality mismatch", name)
		}
		cc.compare(path+"."+name, cc.c.GetTypeOfSymbol(op), cc.tr.TypeOfMember(ap))
	}

	// Signatures, in declaration order on both sides.
	cc.compareSigList(path+"()", cc.c.GetSignaturesOfType(want, checker.SignatureKindCall), ta.CallSignatures(got))
	cc.compareSigList(path+"new()", cc.c.GetSignaturesOfType(want, checker.SignatureKindConstruct), ta.ConstructSignatures(got))

	// Index infos, matched by key descriptor.
	oInfos := cc.c.GetIndexInfosOfType(want)
	aInfos := ta.IndexInfos(got)
	if len(oInfos) != len(aInfos) {
		cc.fail(path, "index info count: oracle %d, arena %d", len(oInfos), len(aInfos))
		return
	}
	for _, oi := range oInfos {
		keyDesc := descOracleType(oi.KeyType())
		found := false
		for _, ai := range aInfos {
			if descArenaType(ta, ai.Key) != keyDesc {
				continue
			}
			found = true
			if oi.IsReadonly() != ai.IsReadonly {
				cc.fail(path, "index [%s] readonly mismatch", keyDesc)
			}
			cc.compare(path+"["+keyDesc+"]", oi.ValueType(), ai.Value)
			break
		}
		if !found {
			cc.fail(path, "index key %s missing in arena", keyDesc)
		}
	}
}

func (cc *cmpCtx) compareSigList(path string, want []*checker.Signature, got []SigIndex) {
	ta := cc.tr.Arena()
	if len(want) != len(got) {
		cc.fail(path, "signature count: oracle %d, arena %d", len(want), len(got))
		return
	}
	for i := range want {
		ws, gs := want[i], got[i]
		p := fmt.Sprintf("%s#%d", path, i)
		sig := ta.Sigs[gs]
		if ws.MinArgumentCount() != int(sig.MinArgs) {
			cc.fail(p, "minArgs: oracle %d, arena %d", ws.MinArgumentCount(), sig.MinArgs)
		}
		wRest := ws.Flags()&checker.SignatureFlagsHasRestParameter != 0
		gRest := sig.Flags&checker.SignatureFlagsHasRestParameter != 0
		if wRest != gRest {
			cc.fail(p, "rest flag: oracle %v, arena %v", wRest, gRest)
		}
		wAbstract := ws.Flags()&checker.SignatureFlagsAbstract != 0
		gAbstract := sig.Flags&checker.SignatureFlagsAbstract != 0
		if wAbstract != gAbstract {
			cc.fail(p, "abstract flag mismatch")
		}
		if (ws.ThisParameter() != nil) != (sig.ThisParam.Sym != 0) {
			cc.fail(p, "this-parameter presence mismatch")
		}
		wParams := ws.Parameters()
		gParams := ta.SigParams(gs)
		if len(wParams) != len(gParams) {
			cc.fail(p, "param count: oracle %d, arena %d", len(wParams), len(gParams))
			continue
		}
		for j := range wParams {
			cc.compare(fmt.Sprintf("%s@%d", p, j), cc.c.GetTypeOfSymbol(wParams[j]), cc.tr.TypeOfParameter(gParams[j]))
		}
		cc.compare(p+"->", cc.c.GetReturnTypeOfSignature(ws), cc.tr.ReturnTypeOfSignature(gs))
	}
}

func keysOf[V any](m map[string]V) []string {
	out := make([]string, 0, len(m))
	for k := range m {
		out = append(out, k)
	}
	slices.Sort(out)
	return out
}

// TestTypeObjectsLockstep verifies declared interface types, type literals,
// and function/constructor type nodes against the real checker, including
// recursive and cross-file-merged interfaces.
func TestTypeObjectsLockstep(t *testing.T) {
	for _, pc := range objectCases {
		t.Run(pc.name, func(t *testing.T) {
			p, c, done := buildOracle(t, pc)
			defer done()
			ps, idxMaps := buildArenaProgram(t, p)
			tr := NewTypeResolver(ps, p.Options())

			cc := &cmpCtx{t: t, c: c, tr: tr, memo: map[cmpKey]bool{}, skips: map[string]int{}}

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
						cc.compare(what, c.GetDeclaredTypeOfSymbol(sym), tr.DeclaredTypeOfInterface(ps.getMerged(local)))
					case ast.KindVariableDeclaration:
						decl := n.AsVariableDeclaration()
						if decl.Name().Kind != ast.KindIdentifier || decl.Type == nil {
							continue
						}
						what := fmt.Sprintf("%s: %s", f.FileName(), decl.Name().Text())
						cc.compare(what+" (annotation)", c.GetTypeAtLocation(decl.Type),
							tr.TypeFromTypeNode(NodeRef{Arena: aid, Node: idx[decl.Type]}))
					}
				}
			}
			if cc.mismatches > 20 {
				t.Errorf("... and %d more mismatches", cc.mismatches-20)
			}
			t.Logf("%s: %d comparisons, skips: %v", pc.name, cc.compared, cc.skips)
		})
	}
}
