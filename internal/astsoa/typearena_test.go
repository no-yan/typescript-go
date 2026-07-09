package astsoa

import (
	"fmt"
	"math"
	"reflect"
	"slices"
	"strings"
	"testing"

	"github.com/microsoft/typescript-go/internal/ast"
	"github.com/microsoft/typescript-go/internal/checker"
	"github.com/microsoft/typescript-go/internal/jsnum"
)

// typeCases exercise the first checker slice: literal typing and widening,
// union normalization, and (cross-file) alias resolution.
var typeCases = []programCase{
	{
		// Type parameter defaults must come from the declared default type,
		// instantiated in context (fillMissingTypeArguments) — pinned here
		// because the corpus only exercises defaults behind generic-alias
		// skips, where a wrong default would be invisible.
		name:   "type-param-defaults",
		config: `"noLib": true, "target": "es2020"`,
		files: map[string]string{
			"a.ts": `interface Box<T, U = string, V = U> { v: T; u: U; w: V }
let b: Box<number>;
let c: Box<number, boolean>;
`,
		},
	},
	{
		name:   "literals-widening",
		config: `"noLib": true, "target": "es2020"`,
		files: map[string]string{
			"a.ts": `const c1 = 1;
const c2 = "s";
const c3 = true;
const c4 = -2;
const c5 = 10n;
const c6 = (((42)));
const c7 = ` + "`tpl`" + `;
let l1 = 1;
let l2 = "s";
let l3 = false;
let l4 = -0;
let l5 = 2n;
var v1 = 1.5;
var v2 = "x";
let big = 123456789012345678901234567890n;
`,
			"b.ts": `let a1: 1 = 1;
let a2: -1 = -1;
let a3: "lit" = "lit";
let a4: true = true;
let a5: 3n = 3n;
let a6: -4n = -4n;
let a7: null = null;
let a8: (7) = 7;
let a9: string = "s";
let a10: number = 0;
let a11: boolean = true;
let a12: undefined;
let a13: any = 1;
let a14: unknown = 1;
let a15: never;
let a16: void;
let a17: symbol;
let a18: object;
let a19: bigint = 1n;
`,
		},
	},
	{
		name:   "unions",
		config: `"noLib": true, "target": "es2020"`,
		files: map[string]string{
			"u.ts": `let u1: 1 | 2;
let u2: 1 | 1 | 2;
let u3: (1 | 2) | 3;
let u4: "a" | "b" | string;
let u5: 1 | 2 | number;
let u6: true | false;
let u7: never | 1;
let u8: any | 1;
let u9: unknown | 1;
let u10: undefined | void;
let u11: null | undefined;
let u12: 1 | "a" | true | 2n;
let u13: boolean | true | false;
let u14: number | string | number;
let u15: 1n | 2n | bigint;
`,
		},
	},
	{
		name:   "alias-cross-file",
		config: `"noLib": true, "target": "es2020"`,
		files: map[string]string{
			"defs.ts": `type Small = 1 | 2;
type Name = "x" | "y";
type Chained = Small;
type Deep = Chained;
type CircA = CircB;
type CircB = CircA;
type Generic<T> = T | 1;
interface Iface { a: number }
type UsesIface = Iface;
`,
			"use.ts": `let t1: Small;
let t2: Name | "z";
let t3: Deep;
let t4: Chained | 3;
let t5: CircA;
let t6: Generic<number>;
let t7: Iface;
let t8: UsesIface;
type Local = Small | Name;
let t9: Local;
`,
		},
	},
}

// ── structural descriptors (order-insensitive comparison) ──────────────────

func oracleEnumName(t *checker.Type) string {
	s := t.Symbol()
	if s == nil {
		return ""
	}
	if s.Parent != nil {
		return s.Parent.Name + "." + s.Name
	}
	return s.Name
}

func descOracleType(t *checker.Type) string {
	flags := t.Flags()
	switch {
	case flags&checker.TypeFlagsUnion != 0:
		members := make([]string, 0, len(t.Types()))
		for _, m := range t.Types() {
			members = append(members, descOracleType(m))
		}
		slices.Sort(members)
		b := ""
		if flags&checker.TypeFlagsBoolean != 0 {
			b = ":boolean"
		}
		if flags&checker.TypeFlagsEnumLiteral != 0 {
			b += ":enum(" + oracleEnumName(t) + ")"
		}
		return "union" + b + "{" + strings.Join(members, ",") + "}"
	case flags&checker.TypeFlagsEnum != 0:
		// Computed enum literal types (createComputedEnumType) carry no value.
		return litDesc("enum:"+oracleEnumName(t), "", t.AsLiteralType().FreshType() == t)
	case flags&checker.TypeFlagsEnumLiteral != 0:
		fresh := t.AsLiteralType().FreshType() == t
		switch v := t.AsLiteralType().Value().(type) {
		case string:
			return litDesc("enumlit:"+oracleEnumName(t), fmt.Sprintf("%q", v), fresh)
		case jsnum.Number:
			return litDesc("enumlit:"+oracleEnumName(t), numDesc(float64(v)), fresh)
		}
		return "enumlit:?"
	case flags&checker.TypeFlagsStringLiteral != 0:
		return litDesc("str", fmt.Sprintf("%q", t.AsLiteralType().Value().(string)), t.AsLiteralType().FreshType() == t)
	case flags&checker.TypeFlagsNumberLiteral != 0:
		v := float64(t.AsLiteralType().Value().(jsnum.Number))
		return litDesc("num", numDesc(v), t.AsLiteralType().FreshType() == t)
	case flags&checker.TypeFlagsBooleanLiteral != 0:
		return litDesc("bool", fmt.Sprint(t.AsLiteralType().Value().(bool)), t.AsLiteralType().FreshType() == t)
	case flags&checker.TypeFlagsBigIntLiteral != 0:
		return litDesc("bigint", t.AsLiteralType().Value().(jsnum.PseudoBigInt).String(), t.AsLiteralType().FreshType() == t)
	case flags&checker.TypeFlagsAny != 0:
		return "any"
	case flags&checker.TypeFlagsUnknown != 0:
		return "unknown"
	case flags&checker.TypeFlagsString != 0:
		return "string"
	case flags&checker.TypeFlagsNumber != 0:
		return "number"
	case flags&checker.TypeFlagsBigInt != 0:
		return "bigint"
	case flags&checker.TypeFlagsESSymbol != 0:
		return "symbol"
	case flags&checker.TypeFlagsUniqueESSymbol != 0:
		name := ""
		if t.Symbol() != nil {
			name = t.Symbol().Name
		}
		return "unique-symbol:" + name
	case flags&checker.TypeFlagsTypeParameter != 0:
		name := ""
		if t.Symbol() != nil {
			name = t.Symbol().Name
		}
		return "type-param:" + name
	case flags&checker.TypeFlagsVoid != 0:
		return "void"
	case flags&checker.TypeFlagsUndefined != 0:
		return "undefined"
	case flags&checker.TypeFlagsNull != 0:
		return "null"
	case flags&checker.TypeFlagsNever != 0:
		return "never"
	case flags&checker.TypeFlagsNonPrimitive != 0:
		return "object"
	}
	return fmt.Sprintf("other(flags=%v)", uint32(flags))
}

func arenaEnumName(ta *TypeArena, t TypeIndex) string {
	sym := ta.Types[t].Symbol
	if sym.Sym == 0 {
		return ""
	}
	if parent := ta.ps.parentOf(sym); parent.Sym != 0 {
		return ta.ps.NameOf(parent) + "." + ta.ps.NameOf(sym)
	}
	return ta.ps.NameOf(sym)
}

func descArenaType(ta *TypeArena, t TypeIndex) string {
	flags := ta.Flags(t)
	switch {
	case ta.Types[t].Kind == typeKindUnion:
		members := make([]string, 0)
		for _, m := range ta.UnionMembers(t) {
			members = append(members, descArenaType(ta, m))
		}
		slices.Sort(members)
		b := ""
		if flags&checker.TypeFlagsBoolean != 0 {
			b = ":boolean"
		}
		if flags&checker.TypeFlagsEnumLiteral != 0 {
			b += ":enum(" + arenaEnumName(ta, t) + ")"
		}
		return "union" + b + "{" + strings.Join(members, ",") + "}"
	case ta.Types[t].Kind == typeKindLiteral:
		lit := ta.Literal(t)
		fresh := ta.isFresh(t)
		if flags&checker.TypeFlagsEnum != 0 {
			return litDesc("enum:"+arenaEnumName(ta, t), "", fresh)
		}
		enumTag := ""
		if flags&checker.TypeFlagsEnumLiteral != 0 {
			enumTag = "enumlit:" + arenaEnumName(ta, t)
		}
		switch lit.Kind {
		case litString:
			if enumTag != "" {
				return litDesc(enumTag, fmt.Sprintf("%q", ta.ps.GString(lit.Str)), fresh)
			}
			return litDesc("str", fmt.Sprintf("%q", ta.ps.GString(lit.Str)), fresh)
		case litNumber:
			if enumTag != "" {
				return litDesc(enumTag, numDesc(math.Float64frombits(lit.NumBits)), fresh)
			}
			return litDesc("num", numDesc(math.Float64frombits(lit.NumBits)), fresh)
		case litBoolean:
			return litDesc("bool", fmt.Sprint(lit.BoolVal), fresh)
		case litBigInt:
			return litDesc("bigint", jsnum.PseudoBigInt{Negative: lit.Neg, Base10Value: ta.ps.GString(lit.Str)}.String(), fresh)
		}
	case flags&checker.TypeFlagsAny != 0:
		return "any"
	case flags&checker.TypeFlagsUnknown != 0:
		return "unknown"
	case flags&checker.TypeFlagsString != 0:
		return "string"
	case flags&checker.TypeFlagsNumber != 0:
		return "number"
	case flags&checker.TypeFlagsBigInt != 0:
		return "bigint"
	case flags&checker.TypeFlagsESSymbol != 0:
		return "symbol"
	case ta.Types[t].Kind == typeKindUniqueSymbol:
		return "unique-symbol:" + ta.ps.NameOf(ta.Types[t].Symbol)
	case ta.Types[t].Kind == typeKindTypeParameter:
		return "type-param:" + ta.ps.NameOf(ta.Types[t].Symbol)
	case flags&checker.TypeFlagsVoid != 0:
		return "void"
	case flags&checker.TypeFlagsUndefined != 0:
		return "undefined"
	case flags&checker.TypeFlagsNull != 0:
		return "null"
	case flags&checker.TypeFlagsNever != 0:
		return "never"
	case flags&checker.TypeFlagsNonPrimitive != 0:
		return "object"
	}
	return fmt.Sprintf("arena-other(flags=%v)", uint32(ta.Flags(t)))
}

func litDesc(kind, val string, fresh bool) string {
	f := ":reg"
	if fresh {
		f = ":fresh"
	}
	return kind + ":" + val + f
}

func numDesc(v float64) string {
	if math.Signbit(v) && v == 0 {
		return "-0"
	}
	return fmt.Sprintf("%g", v)
}

// stressCase deterministically generates a few hundred declarations mixing
// literal kinds, widening contexts, and union shapes.
func stressCase() programCase {
	var a, b strings.Builder
	a.WriteString("type Pick1 = 11 | 12;\ntype Pick2 = \"p\" | \"q\";\n")
	kinds := []string{"const", "let", "var"}
	for i := range 60 {
		v := float64(i)*1.5 - 30
		fmt.Fprintf(&a, "%s n%d = %s;\n", kinds[i%3], i, numDesc(v))
		fmt.Fprintf(&a, "%s s%d = \"v%d\";\n", kinds[i%3], i, i%7)
		if i%4 == 0 {
			fmt.Fprintf(&a, "%s g%d = %dn;\n", kinds[i%3], i, i*13)
		}
	}
	for i := range 40 {
		members := []string{}
		for j := range i%5 + 2 {
			switch (i + j) % 6 {
			case 0:
				members = append(members, fmt.Sprint(i*j%9))
			case 1:
				members = append(members, fmt.Sprintf("%q", string(rune('a'+(i+j)%4))))
			case 2:
				members = append(members, "true")
			case 3:
				members = append(members, []string{"number", "string", "boolean"}[j%3])
			case 4:
				members = append(members, fmt.Sprintf("-%d", j+1))
			case 5:
				members = append(members, []string{"Pick1", "Pick2", "undefined", "null"}[j%4])
			}
		}
		fmt.Fprintf(&b, "let u%d: %s;\n", i, strings.Join(members, " | "))
	}
	return programCase{
		name:   "stress",
		config: `"noLib": true, "target": "es2020"`,
		files:  map[string]string{"gen-a.ts": a.String(), "gen-b.ts": b.String()},
	}
}

// TestTypeArenaLockstep compares the arena type resolver against the real
// checker for every variable declaration symbol and every type annotation
// in the cases above. Unsupported constructs are counted per reason.
func TestTypeArenaLockstep(t *testing.T) {
	for _, pc := range append(slices.Clone(typeCases), stressCase()) {
		t.Run(pc.name, func(t *testing.T) {
			p, c, done := buildOracle(t, pc)
			defer done()
			ps, idxMaps := buildArenaProgram(t, p)
			tr := NewTypeResolver(ps, p.Options())

			cc := &cmpCtx{t: t, c: c, tr: tr, memo: map[cmpKey]bool{}, skips: map[string]int{}}
			check := func(what string, want *checker.Type, got TypeIndex) {
				cc.compare(what, want, got)
			}

			for fi, f := range p.GetSourceFiles() {
				aid := ArenaId(fi + 1)
				bf := ps.Files[aid]
				idx := idxMaps[aid]
				for n, i := range idx {
					if n.Kind != ast.KindVariableDeclaration {
						continue
					}
					decl := n.AsVariableDeclaration()
					if decl.Name().Kind != ast.KindIdentifier {
						continue
					}
					what := fmt.Sprintf("%s: %s at %v", f.FileName(), decl.Name().Text(), n.Loc)

					// Variable symbol type.
					if sym := n.Symbol(); sym != nil {
						local := SymbolRef{Arena: aid, Sym: bf.Syms.NodeSymbols[i]}
						if local.Sym != 0 {
							check(what, c.GetTypeOfSymbol(sym), tr.TypeOfVariable(ps.getMerged(local)))
						}
					}
					// Annotation type node.
					if decl.Type != nil {
						ti := idx[decl.Type]
						check(what+" (annotation)", c.GetTypeAtLocation(decl.Type),
							tr.TypeFromTypeNode(NodeRef{Arena: aid, Node: ti}))
					}
				}
			}
			if cc.mismatches > 20 {
				t.Errorf("... and %d more mismatches", cc.mismatches-20)
			}
			t.Logf("%s: %d types compared, skips: %v", pc.name, cc.compared, cc.skips)
		})
	}
}

// TestTypeArenaPointerFree extends the noscan guarantee to the type world.
func TestTypeArenaPointerFree(t *testing.T) {
	var check func(t *testing.T, typ reflect.Type, path string)
	check = func(t *testing.T, typ reflect.Type, path string) {
		switch typ.Kind() {
		case reflect.Bool, reflect.Int, reflect.Int8, reflect.Int16, reflect.Int32, reflect.Int64,
			reflect.Uint, reflect.Uint8, reflect.Uint16, reflect.Uint32, reflect.Uint64, reflect.Float32, reflect.Float64:
			return
		case reflect.Struct:
			for i := range typ.NumField() {
				check(t, typ.Field(i).Type, path+"."+typ.Field(i).Name)
			}
		default:
			t.Errorf("%s: kind %v is not pointer-free", path, typ.Kind())
		}
	}
	for _, p := range []any{
		TypeData{}, LiteralTypeSoa{}, UnionTypeSoa{}, IntrinsicTypeSoa{}, UnsupportedTypeSoa{},
		ObjectTypeSoa{}, SignatureSoa{}, IndexInfoSoa{},
		TypeParameterSoa{}, MapperSoa{},
	} {
		typ := reflect.TypeOf(p)
		check(t, typ, typ.Name())
	}
}
