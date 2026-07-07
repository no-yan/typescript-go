package astsoa

import (
	"fmt"
	"os"
	"path/filepath"
	"reflect"
	"testing"

	"github.com/microsoft/typescript-go/internal/ast"
	"github.com/microsoft/typescript-go/internal/core"
	"github.com/microsoft/typescript-go/internal/parser"
	"github.com/microsoft/typescript-go/internal/tspath"
)

// parseSource parses one source text the same way the compiler does.
func parseSource(t *testing.T, fileName string, text string, scriptKind core.ScriptKind) *ast.SourceFile {
	t.Helper()
	path := tspath.ToPath(fileName, "/", true)
	return parser.ParseSourceFile(ast.SourceFileParseOptions{
		FileName: fileName,
		Path:     path,
	}, text, scriptKind)
}

// corpus returns (name, text, kind) tuples: real compiler sources from the
// TypeScript submodule plus targeted snippets for syntax the compiler
// sources do not exercise (JSX, JSDoc-in-JS, etc.).
func corpus(t *testing.T) []struct {
	name string
	text string
	kind core.ScriptKind
} {
	t.Helper()
	var out []struct {
		name string
		text string
		kind core.ScriptKind
	}

	submodule := filepath.Join("..", "..", "_submodules", "TypeScript", "src", "compiler")
	for _, f := range []string{"parser.ts", "scanner.ts", "utilities.ts", "types.ts", "checker.ts", "binder.ts"} {
		text, err := os.ReadFile(filepath.Join(submodule, f))
		if err != nil {
			t.Logf("skipping %s: %v", f, err)
			continue
		}
		out = append(out, struct {
			name string
			text string
			kind core.ScriptKind
		}{"/" + f, string(text), core.ScriptKindTS})
	}

	snippets := []struct {
		name string
		text string
		kind core.ScriptKind
	}{
		{"/jsx.tsx", `
import * as React from "react";
export function App({ items }: { items: string[] }) {
	return <div className="app" data-x={1}>
		{items.map(i => <span key={i}>{i}</span>)}
		<>{items.length > 0 ? <b>yes</b> : null}</>
	</div>;
}
`, core.ScriptKindTSX},
		{"/jsdoc.js", `
/**
 * Adds numbers.
 * @param {number} a - first
 * @param {number=} b second
 * @returns {number} the sum
 * @deprecated use addAll
 * @template T
 * @typedef {{x: number}} Point
 * @callback Cb
 */
export function add(a, b) { return a + b; }
/** @type {Point} */
const p = { x: 1 };
/** @enum {string} */
const E = { A: "a" };
class C {
	/** @param {Cb} cb */
	run(cb) { cb(); }
}
`, core.ScriptKindJS},
		{"/syntax.ts", `
@decorator({ option: 1 })
export abstract class Widget<T extends object = {}> extends Base implements IWidget {
	static #count = 0;
	readonly [Symbol.iterator]!: () => Iterator<T>;
	accessor label: string = "w";
	constructor(private readonly opts?: T, ...rest: unknown[]) { super(); }
	get count(): number { return Widget.#count; }
	set count(v) { Widget.#count = v; }
}
enum Color { Red = 1, Green = Red << 1 }
const enum Fast { A }
namespace NS { export import X = NS.Y; export namespace Y {} }
declare module "mod" { export type A = string; }
type Cond<T> = T extends string ? { [K in keyof T as ` + "`k${K & string}`" + `]: T[K] } : never;
type Tpl = ` + "`a${string}b`" + `;
function* gen(): Generator<number> { yield* [1, 2]; }
async function main() { for await (const x of gen()) { using d = { [Symbol.dispose]() {} }; } }
label: for (const k in { a: 1 }) { if (k) continue label; else break label; }
switch (1 as unknown) { case 1: break; default: }
try { throw new Error(); } catch ({ message = "m" }) {} finally {}
const { a = 1, ...others } = { a: 2, b: 3 } satisfies Record<string, number>;
const [x, , ...ys] = [1, 2, 3];
let tagged = String.raw` + "`{$}{x}`" + `;
export * as ns from "./m";
export { x as y };
import def, { a as b } from "./m2";
import type { T2 } from "./m3";
import m4 = require("./m4");
export = NS;
`, core.ScriptKindTS},
		{"/decl.d.ts", `
declare global { interface Window { x: number } }
declare const g: unique symbol;
declare function f(this: void, ...args: number[]): asserts args is number[];
interface I { new (x: number): I; (y: string): void; readonly [k: string]: unknown }
type U = { a: 1 }["a"] | keyof I | typeof g | infer2;
type infer2 = string;
export {};
`, core.ScriptKindTS},
	}
	out = append(out, snippets...)
	return out
}

func collectOldChildren(n *ast.Node) []*ast.Node {
	var out []*ast.Node
	n.ForEachChild(func(c *ast.Node) bool {
		out = append(out, c)
		return false
	})
	return out
}

func collectNewChildren(a *Arena, i NodeIndex) []NodeIndex {
	var out []NodeIndex
	a.ForEachChild(i, func(c NodeIndex) bool {
		out = append(out, c)
		return false
	})
	return out
}

// TestLockstepWalk builds an Arena for every corpus file and verifies that
// walking the arena visits exactly the same (Kind, Loc) tree as walking the
// original AST with ForEachChild. The existing AST is the oracle; any
// discrepancy is a bug in the SoA generator or converter.
func TestLockstepWalk(t *testing.T) {
	for _, c := range corpus(t) {
		t.Run(c.name, func(t *testing.T) {
			f := parseSource(t, c.name, c.text, c.kind)
			a := FromSourceFile(f)

			mismatches := map[string]int{}
			var totalNodes int
			kindsSeen := map[ast.Kind]bool{}

			var walk func(n *ast.Node, i NodeIndex, parentIdx NodeIndex, oldParent *ast.Node)
			walk = func(n *ast.Node, i NodeIndex, parentIdx NodeIndex, oldParent *ast.Node) {
				totalNodes++
				kindsSeen[n.Kind] = true
				h := a.Headers[i]
				if h.Kind != n.Kind || h.Loc != n.Loc {
					mismatches[fmt.Sprintf("header %v vs %v", h.Kind, n.Kind)]++
					return
				}
				if n.Parent == oldParent && h.Parent != parentIdx {
					mismatches[fmt.Sprintf("parent of %v", n.Kind)]++
				}
				oldKids := collectOldChildren(n)
				newKids := collectNewChildren(a, i)
				if len(oldKids) != len(newKids) {
					mismatches[fmt.Sprintf("children of %v: old %d new %d", n.Kind, len(oldKids), len(newKids))]++
					return
				}
				for k := range oldKids {
					walk(oldKids[k], newKids[k], i, n)
				}
			}
			root := f.AsNode()
			walk(root, 1, 0, nil) // root is the first assigned index

			if a.NodeCount() != totalNodes {
				// Not fatal by itself (mismatched subtrees are skipped), but a
				// clean run must visit every arena node exactly once.
				if len(mismatches) == 0 {
					t.Errorf("arena has %d nodes but walk visited %d", a.NodeCount(), totalNodes)
				}
			}
			for m, count := range mismatches {
				t.Errorf("%d× %s", count, m)
			}
			t.Logf("%s: %d nodes, %d kinds, %d strings, %d lists", c.name, totalNodes, len(kindsSeen), len(a.Strings)-1, len(a.Lists)-1)
		})
	}
}

// TestPayloadsArePointerFree verifies the property the whole design exists
// for: payload structs must contain no pointers, so their backing arrays are
// noscan for the GC. This guards against schema or generator regressions.
func TestPayloadsArePointerFree(t *testing.T) {
	var check func(t *testing.T, typ reflect.Type, path string)
	check = func(t *testing.T, typ reflect.Type, path string) {
		switch typ.Kind() {
		case reflect.Bool, reflect.Int, reflect.Int8, reflect.Int16, reflect.Int32, reflect.Int64,
			reflect.Uint, reflect.Uint8, reflect.Uint16, reflect.Uint32, reflect.Uint64, reflect.Float32, reflect.Float64:
			return
		case reflect.Struct:
			for i := range typ.NumField() {
				f := typ.Field(i)
				check(t, f.Type, path+"."+f.Name)
			}
		default:
			t.Errorf("%s: kind %v is not pointer-free", path, typ.Kind())
		}
	}
	for _, p := range payloadTypesForTest {
		typ := reflect.TypeOf(p)
		check(t, typ, typ.Name())
	}
	// The header must be pointer-free too.
	check(t, reflect.TypeOf(NodeHeader{}), "NodeHeader")
	check(t, reflect.TypeOf(List{}), "List")
	// Flow slabs must stay pointer-free too.
	check(t, reflect.TypeOf(FlowData{}), "FlowData")
	check(t, reflect.TypeOf(flowListEntry{}), "flowListEntry")
	check(t, reflect.TypeOf(flowSwitchData{}), "flowSwitchData")
	check(t, reflect.TypeOf(flowReduceData{}), "flowReduceData")
	// Symbol arena records (design doc §7) must stay pointer-free as well.
	check(t, reflect.TypeOf(SymbolData{}), "SymbolData")
	check(t, reflect.TypeOf(declLink{}), "declLink")
}
