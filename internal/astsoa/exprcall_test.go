package astsoa

import (
	"fmt"
	"slices"
	"testing"

	"github.com/microsoft/typescript-go/internal/ast"
)

// callCases drive the non-generic call slice: overload ordering (specialized
// signatures first), the subtype-then-assignable overload passes, arity with
// optional/rest/void parameters, this-parameters, call/construct signatures
// on interfaces, and untyped (any) calls.
var callCases = []programCase{
	{
		name:   "call-basic",
		config: `"target": "es5", "lib": ["es5"]`,
		files: map[string]string{
			"main.ts": `declare function f(x: number): string;
declare function g(): number;
declare function opt(x?: number): boolean;
declare function rest(...xs: number[]): string;
declare function both(a: string, b?: number, ...rest: boolean[]): void;
enum E { A, B }
declare function takesEnum(e: E): E;
const r1 = f(1);
const r2 = g();
const r3 = opt();
const r4 = opt(2);
const r5 = rest();
const r6 = rest(1, 2, 3);
both("a");
both("a", 1, true, false);
const r7 = takesEnum(E.A);
declare const anyFn: any;
const r8 = anyFn(1, "x");
export {};
`,
		},
	},
	{
		name: "call-overloads",
		files: map[string]string{
			"main.ts": `declare function pick(x: string): "s";
declare function pick(x: number): "n";
declare function pick(x: boolean): "b";
const o1 = pick("hello");
const o2 = pick(42);
const o3 = pick(true);
declare function lit(x: "a"): 1;
declare function lit(x: string): 2;
const o4 = lit("a");
const o5 = lit("z");
interface Over {
	(x: number): string;
	(x: string): number;
}
declare const over: Over;
const o6 = over(1);
const o7 = over("x");
declare function sub(x: { a: number }): 1;
declare function sub(x: { a: number; b?: string }): 2;
const o8 = sub({ a: 1 } as { a: number });
declare function lit2(x: string): 2;
declare function lit2(x: "a"): 1;
const o9 = lit2("a");
const o10 = lit2("z");
declare function vp(x: void): "v";
const o11 = vp();
export {};
`,
		},
	},
	{
		name:   "call-members",
		config: `"target": "es5", "lib": ["es5"]`,
		files: map[string]string{
			"main.ts": `interface Calc {
	add(x: number, y: number): number;
	name(): string;
}
declare const calc: Calc;
const m1 = calc.add(1, 2);
const m2 = calc.name();
interface WithThis {
	go(this: WithThis, n: number): boolean;
}
declare const wt: WithThis;
const m3 = wt.go(3);
namespace NS {
	export function helper(s: string): number { return s.length; }
	export function noRet(s: string) { return s; }
}
const m4 = NS.helper("x");
interface Ctor { new (x: number): Calc }
declare const C: Ctor;
const m5 = new C(1);
const m6 = m5.add(1, 2);
enum E { A = 1 }
declare function overEnum(e: E): "e";
declare function overEnum(n: number): "n";
const m7 = overEnum(E.A);
const m8 = overEnum(5);
const m9 = overEnum(1);
export {};
`,
		},
	},
	{
		name:   "call-typeargs",
		config: `"target": "es5", "lib": ["es5"]`,
		files: map[string]string{
			"main.ts": `declare function id<T>(x: T): T;
declare const s: string;
declare const n: number;
const t1 = id<string>(s);
const t2 = id<number>(n);
declare function pair<A, B>(a: A, b: B): { first: A; second: B };
const t3 = pair<string, number>(s, n);
declare function wrap<T, U = T[]>(x: T): U;
const t4 = wrap<string>(s);
declare function bounded<T extends number>(x: T): T[];
const t5 = bounded<1>(1);
declare function twice<T extends string>(x: T): 1;
declare function twice<T extends number>(x: T): 2;
const t6 = twice<number>(n);
interface Box<T> { get<U extends T>(fallback: U): T | U }
declare const box: Box<string | number>;
const t7 = box.get<"z">("z");
namespace NS {
	export function mk<T>(x: T): T[] { return [x]; }
}
const t8 = NS.mk<boolean>(true);
interface GenCtor { new <T>(v: T): Box<T> }
declare const GC: GenCtor;
const t9 = new GC<string>(s);
const t10 = t9.get<"a">("a");
export {};
`,
		},
	},
	{
		name:   "call-infer",
		config: `"target": "es5", "lib": ["es5"]`,
		files: map[string]string{
			"main.ts": `declare function id<T>(x: T): T;
declare const s: string;
declare const n: number;
const i1 = id(s);
const i2 = id("a");
const i3 = id(42);
declare function tag<T>(x: T): T[];
const i4 = tag("a");
const i5 = tag(n);
declare function max2<T>(a: T, b: T): T;
const i6 = max2(1, 2);
const i7 = max2(s, s);
declare function orDefault<T>(x: T | undefined, d: T): T;
declare const maybe: string | undefined;
const i8 = orDefault(maybe, "z");
declare function first<T>(xs: T[]): T;
declare const nums: number[];
const i9 = first(nums);
interface Box<T> { v: T }
declare function unbox<T>(b: Box<T>): T;
declare const bs: Box<string>;
const i10 = unbox(bs);
interface Fn<T> { f: (x: T) => void }
declare function drain<T>(g: Fn<T>): T;
declare const fnum: Fn<number>;
const i11 = drain(fnum);
declare function getV<T>(o: { v: T }): T;
declare const ov: { v: boolean };
const i12 = getV(ov);
declare function call1<T>(f: () => T): T;
declare const gnum: () => number;
const i13 = call1(gnum);
declare function wrap<T, U = T[]>(x: T): U;
const i14 = wrap(s);
enum E { A, B }
declare function takeE<T>(e: T): T[];
const i15 = takeE(E.A);
declare function pick<T>(a: T, b: T): T;
declare const sOrN: string | number;
const i16 = pick(sOrN, s);
declare function over<T>(x: T[]): 1;
declare function over<T>(x: T): 2;
const i17 = over(nums);
const i18 = over(s);
interface Sink<T> { f: (x: T) => void }
declare function inSink<T>(a: Sink<T>, b: Sink<T>): T;
declare const sinkN: Sink<number>;
declare const sink1: Sink<1>;
const i19 = inSink(sinkN, sink1);
declare function pref<T>(a: T | number, b: T): T;
const i20 = pref(42, "x");
declare function both2<T>(a: (x: T) => void, b: (x: T) => void): T;
declare const cbN: (x: number) => void;
declare const cb1: (x: 1) => void;
const i21 = both2(cbN, cb1);
interface GFn { <T>(x: T): T }
declare function take(f: GFn): "g";
declare const idf: <U>(u: U) => U;
const i22 = take(idf);
interface HasAB { a: { c: number }; b: string }
declare function propPrim<T>(x: { a: T; b: string }): T;
declare const hab: HasAB;
const i23 = propPrim(hab);
declare const flag: boolean;
const c1 = flag ? maybe : "dflt";
const c2 = flag ? "a" : 1;
const c3 = maybe !== undefined ? maybe : "dflt";
const c4 = flag ? E.A : E.B;
export {};
`,
		},
	},
	{
		name:   "call-lib",
		config: `"target": "es5", "lib": ["es5"]`,
		files: map[string]string{
			"main.ts": `declare const s: string;
const c1 = s.charCodeAt(0);
const c2 = s.indexOf("x");
const c3 = s.charAt(1).toUpperCase();
declare const n: number;
const c4 = n.toFixed(2);
const c5 = Math.floor(1.5);
const c6 = Math.max(1, 2, 3);
const c7 = isNaN(0);
const c8 = String.fromCharCode(65, 66);
const c9 = parseInt("42", 10);
export {};
`,
		},
	},
}

// callProbeExprKind: everything the enum probes cover plus call/new sites
// and conditional expressions.
func callProbeExprKind(k ast.Kind) bool {
	return enumProbeExprKind(k) || k == ast.KindCallExpression || k == ast.KindNewExpression ||
		k == ast.KindConditionalExpression
}

var allowedCallSkips = []string{
	"return-inference", // NS.noRet: body inference is out of scope
	"expr:object-literal",
	"typenode:KindTypePredicate", // lib type nodes reached through instantiated members
}

// TestCallLockstep compares call/new expression types (and every other
// ported expression kind reached by the probes) against GetTypeAtLocation.
func TestCallLockstep(t *testing.T) {
	for _, pc := range callCases {
		t.Run(pc.name, func(t *testing.T) {
			p, c, done := buildOracle(t, pc)
			defer done()
			ps, idxMaps := buildArenaProgram(t, p)
			tr := NewTypeResolver(ps, p.Options())
			ec := NewExprChecker(tr)

			cc := &cmpCtx{t: t, c: c, tr: tr, memo: map[cmpKey]bool{}, skips: map[string]int{}}
			calls := 0
			for fi, f := range p.GetSourceFiles() {
				if f.IsDeclarationFile {
					continue
				}
				aid := ArenaId(fi + 1)
				idx := idxMaps[aid]
				for n, i := range idx {
					if !ast.IsExpressionNode(n) || !callProbeExprKind(n.Kind) {
						continue
					}
					if ast.IsPropertyAccessExpression(n.Parent) && n.Parent.Name() == n {
						continue
					}
					if n.Kind == ast.KindCallExpression || n.Kind == ast.KindNewExpression {
						calls++
					}
					what := fmt.Sprintf("%s: %s at %v", f.FileName(), n.Kind, n.Loc)
					got := ec.CheckExpression(NodeRef{Arena: aid, Node: i})
					if _, bad := tr.Arena().IsUnsupported(got); !bad {
						got = tr.Arena().GetRegularTypeOfLiteralType(got)
					}
					cc.compare(what, c.GetTypeAtLocation(n), got)
				}
			}
			if cc.mismatches > 20 {
				t.Errorf("... and %d more mismatches", cc.mismatches-20)
			}
			t.Logf("%s: %d compared (%d call sites), skips: %v", pc.name, cc.compared, calls, cc.skips)
			if cc.compared == 0 {
				t.Errorf("no comparisons ran — probe wiring is broken")
			}
			for reason, n := range cc.skips {
				if !slices.Contains(allowedEnumSkips, reason) && !slices.Contains(allowedCallSkips, reason) {
					t.Errorf("unexpected skip %q ×%d", reason, n)
				}
			}
		})
	}
}
