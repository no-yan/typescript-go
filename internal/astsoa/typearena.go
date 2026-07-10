package astsoa

import (
	"encoding/binary"
	"math"
	"slices"

	"github.com/microsoft/typescript-go/internal/ast"
	"github.com/microsoft/typescript-go/internal/checker"
	"github.com/microsoft/typescript-go/internal/jsnum"
	"github.com/zeebo/xxh3"
)

// TypeIndex identifies a type within a TypeArena. 0 is the nil type.
type TypeIndex uint32

// typeKind selects the payload slice for a TypeData entry.
type typeKind uint8

const (
	typeKindIntrinsic typeKind = iota
	typeKindLiteral
	typeKindUnion
	typeKindObject
	typeKindTypeParameter
	typeKindUniqueSymbol
	typeKindUnsupported
)

// TypeData is the per-type fixed-size record. It contains no pointers.
type TypeData struct {
	Flags       checker.TypeFlags
	ObjectFlags checker.ObjectFlags
	Symbol      SymbolRef
	Kind        typeKind
	Payload     uint32
}

type literalKind uint8

const (
	litNumber literalKind = iota
	litString
	litBoolean
	litBigInt
	// litComputedEnum mirrors checker.createComputedEnumType: a freshable
	// TypeFlagsEnum literal with no value (non-literal enum members).
	litComputedEnum
)

// LiteralTypeSoa mirrors checker.LiteralType without pointers. The value is
// encoded by kind: numbers as float64 bits, strings and bigint digits as
// GStrIndex, booleans in BoolVal. Fresh/Regular mirror the checker's
// freshness pairing (a type is fresh iff Fresh == its own index).
type LiteralTypeSoa struct {
	Kind    literalKind
	BoolVal bool
	Neg     bool // bigint sign
	NumBits uint64
	Str     GStrIndex
	Fresh   TypeIndex
	Regular TypeIndex
}

// UnionTypeSoa's members are a span in TypeArena.TypeLists.
type UnionTypeSoa struct {
	Start, Count uint32
}

type IntrinsicTypeSoa struct {
	Name GStrIndex
}

// ObjectTypeSoa is the payload of interfaces, type references, and anonymous
// object types (type literals, function/constructor type nodes, method
// types). Members come from the symbol in TypeData.Symbol and are
// materialized lazily into the Props/SigLists/IndexInfoList slabs, mirroring
// the checker's deferred resolveStructuredTypeMembers.
type ObjectTypeSoa struct {
	Resolved               bool
	PropsStart, PropsCount uint32 // span in TypeArena.PropLists
	CallStart, CallCount   uint32 // span in TypeArena.SigLists
	CtorStart, CtorCount   uint32 // span in TypeArena.SigLists
	IndexStart, IndexCount uint32 // span in TypeArena.IndexInfoList

	// Generics (third slice). For declared interfaces with the reference
	// shape (checker.getDeclaredTypeOfClassOrInterface), Target is the type
	// itself, AllTPs spans allTypeParameters (this-type last), and Args
	// spans resolvedTypeArguments. For type references, Target is the
	// generic interface and Args spans the type arguments. For instantiated
	// anonymous types, Target is the uninstantiated type and Mapper the
	// combined mapper.
	Target                 TypeIndex
	ThisType               TypeIndex
	AllTPStart, AllTPCount uint32 // span in TypeArena.TypeLists
	OuterCount             uint32
	ArgsStart, ArgsCount   uint32 // span in TypeArena.TypeLists
	Mapper                 MapperIndex
	BasesStart, BasesCount uint32 // span in TypeArena.TypeLists (resolvedBaseTypes)
	BasesResolved          bool
	// BaseUnresolved marks that at least one extends clause resolved to an
	// unported construct: the member set is declared-incomplete (lockstep
	// counts it as a skip instead of comparing properties).
	BaseUnresolved bool

	// Declared members of an interface target (resolveDeclaredMembers),
	// before per-instantiation mapping. Valid when DeclResolved.
	DeclResolved                   bool
	DeclPropsStart, DeclPropsCount uint32
	DeclCallStart, DeclCallCount   uint32
	DeclCtorStart, DeclCtorCount   uint32
	DeclIndexStart, DeclIndexCount uint32
}

// TypeParameterSoa mirrors checker.TypeParameter for the slice scope:
// constraints resolve lazily from the declaration.
type TypeParameterSoa struct {
	IsThisType         bool
	ConstraintResolved bool
	Constraint         TypeIndex // valid when ConstraintResolved (0 = no constraint)
	// Fresh clones from signature instantiation (checker.cloneTypeParameter):
	// constraint = instantiate(constraintOf(Target), Mapper), resolved lazily.
	Target TypeIndex
	Mapper MapperIndex
}

// MapperIndex identifies a type mapper within a TypeArena. 0 is the nil
// mapper (identity).
type MapperIndex uint32

type mapperKind uint8

const (
	mapperArray     mapperKind = iota // sources/targets spans (checker newTypeMapper)
	mapperComposite                   // m1 then instantiate with m2 (checker combineTypeMappers)
)

// MapperSoa is a pointer-free type mapper: either parallel source/target
// spans in TypeLists, or a composition of two mappers.
type MapperSoa struct {
	Kind               mapperKind
	SrcStart, TgtStart uint32 // spans in TypeArena.TypeLists (same Count)
	Count              uint32
	M1, M2             MapperIndex
}

// SigIndex identifies a signature within a TypeArena. 0 is the nil signature.
type SigIndex uint32

// SignatureSoa mirrors checker.Signature for the declared-type slice:
// parameters are symbol refs, the return type resolves lazily from the
// annotation (or, for instantiated signatures, from Target through Mapper).
type SignatureSoa struct {
	Flags                  checker.SignatureFlags
	Decl                   NodeRef
	ParamStart, ParamCount uint32 // span in TypeArena.ParamLists
	ThisParam              SymbolRef
	MinArgs                uint32
	Return                 TypeIndex // 0 = not yet resolved
	Target                 SigIndex  // instantiated signatures: the source signature
	Mapper                 MapperIndex
	TPStart, TPCount       uint32 // fresh type parameters of a generic instantiation
	Erased                 bool   // type parameters consumed by type arguments
}

// IndexInfoSoa mirrors checker.IndexInfo without the declaration pointer.
type IndexInfoSoa struct {
	Key, Value TypeIndex
	IsReadonly bool
}

// UnsupportedTypeSoa marks constructs outside the current vertical slice;
// lockstep tests count these as skips rather than comparing them.
type UnsupportedTypeSoa struct {
	Reason GStrIndex
}

type bigintKey struct {
	digits GStrIndex
	neg    bool
}

// enumLitKey interns enum literal types per (enum symbol, value), mirroring
// checker.enumLiteralTypes' EnumLiteralKey. Values are encoded like
// LiteralTypeSoa: number bits or interned string. All fields are integers —
// the bucket stays noscan.
type enumLitKey struct {
	enumSym SymbolRef
	isStr   bool
	bits    uint64
	str     GStrIndex
}

// TypeArena holds one check run's types as pointer-free arrays, mirroring
// the checker's per-Checker type universe (design doc §7 follow-up: the
// type world was measured at ~2/3 of checked-state scan cost).
type TypeArena struct {
	ps *ProgramSymbols

	Types          []TypeData
	TypeLists      []TypeIndex
	pIntrinsic     []IntrinsicTypeSoa
	pLiteral       []LiteralTypeSoa
	pUnion         []UnionTypeSoa
	pObject        []ObjectTypeSoa
	pTypeParameter []TypeParameterSoa
	pUnsupported   []UnsupportedTypeSoa
	Mappers        []MapperSoa

	// Structured-type slabs (all pointer-free).
	Sigs          []SignatureSoa
	SigLists      []SigIndex
	ParamLists    []SymbolRef
	PropLists     []SymbolRef
	IndexInfoList []IndexInfoSoa

	// Interning tables. Integer keys/values keep the buckets noscan.
	numberLits map[uint64]TypeIndex
	nanLit     TypeIndex
	stringLits map[GStrIndex]TypeIndex
	bigintLits map[bigintKey]TypeIndex
	unions     map[uint64][]TypeIndex
	unsupp     map[GStrIndex]TypeIndex
	uniqueSyms map[SymbolRef]TypeIndex // `unique symbol` per declaring symbol
	enumLits   map[enumLitKey]TypeIndex
	enumNaN    map[SymbolRef]TypeIndex // NaN-valued enum literals per enum symbol

	// enumBase is TypeResolver.declaredTypeOfEnum once attached — the
	// getBaseTypeOfEnumLikeType arm of literal widening needs the resolver.
	enumBase func(sym SymbolRef) TypeIndex

	// strictNullChecks mirrors the checker option: outside strict mode,
	// union construction drops nullable members (checker.addTypeToUnion).
	strictNullChecks bool

	// Instantiation caches (integer keys — noscan buckets, mirroring the
	// checker's per-target instantiations maps keyed by type-list hashes).
	// Values are candidate lists; hash collisions resolve by comparing spans.
	refInsts  map[instKey][]TypeIndex // type references by (target, args-hash)
	anonInsts map[instKey][]TypeIndex // anonymous instantiations by (target, args-hash)
	instCache map[instPair]TypeIndex  // instantiateType memo by (type, mapper)

	// Intrinsics, in the checker's creation order.
	AnyType          TypeIndex
	ErrorType        TypeIndex
	UnknownType      TypeIndex
	UndefinedType    TypeIndex
	NullType         TypeIndex
	StringType       TypeIndex
	NumberType       TypeIndex
	BigintType       TypeIndex
	RegularFalseType TypeIndex
	FalseType        TypeIndex
	RegularTrueType  TypeIndex
	TrueType         TypeIndex
	BooleanType      TypeIndex
	ESSymbolType     TypeIndex
	VoidType         TypeIndex
	NeverType        TypeIndex
	NonPrimitiveType TypeIndex
}

func NewTypeArena(ps *ProgramSymbols) *TypeArena {
	ta := &TypeArena{
		ps:             ps,
		Types:          make([]TypeData, 1), // 0 = nil
		TypeLists:      make([]TypeIndex, 1),
		pIntrinsic:     make([]IntrinsicTypeSoa, 1),
		pLiteral:       make([]LiteralTypeSoa, 1),
		pUnion:         make([]UnionTypeSoa, 1),
		pObject:        make([]ObjectTypeSoa, 1),
		pTypeParameter: make([]TypeParameterSoa, 1),
		pUnsupported:   make([]UnsupportedTypeSoa, 1),
		Mappers:        make([]MapperSoa, 1),
		Sigs:           make([]SignatureSoa, 1),
		numberLits:     make(map[uint64]TypeIndex),
		stringLits:     make(map[GStrIndex]TypeIndex),
		bigintLits:     make(map[bigintKey]TypeIndex),
		unions:         make(map[uint64][]TypeIndex),
		unsupp:         make(map[GStrIndex]TypeIndex),
		uniqueSyms:     make(map[SymbolRef]TypeIndex),
		enumLits:       make(map[enumLitKey]TypeIndex),
		enumNaN:        make(map[SymbolRef]TypeIndex),
		refInsts:       make(map[instKey][]TypeIndex),
		anonInsts:      make(map[instKey][]TypeIndex),
		instCache:      make(map[instPair]TypeIndex),
	}
	// Mirror the checker's intrinsic initialization order (checker.go:975+)
	// for the intrinsics inside this slice's scope.
	ta.AnyType = ta.newIntrinsic(checker.TypeFlagsAny, "any")
	ta.ErrorType = ta.newIntrinsic(checker.TypeFlagsAny, "error")
	ta.UnknownType = ta.newIntrinsic(checker.TypeFlagsUnknown, "unknown")
	ta.UndefinedType = ta.newIntrinsic(checker.TypeFlagsUndefined, "undefined")
	ta.NullType = ta.newIntrinsic(checker.TypeFlagsNull, "null")
	ta.StringType = ta.newIntrinsic(checker.TypeFlagsString, "string")
	ta.NumberType = ta.newIntrinsic(checker.TypeFlagsNumber, "number")
	ta.BigintType = ta.newIntrinsic(checker.TypeFlagsBigInt, "bigint")
	ta.RegularFalseType, ta.FalseType = ta.newBooleanPair(false)
	ta.RegularTrueType, ta.TrueType = ta.newBooleanPair(true)
	ta.BooleanType = ta.GetUnionType([]TypeIndex{ta.RegularFalseType, ta.RegularTrueType})
	ta.ESSymbolType = ta.newIntrinsic(checker.TypeFlagsESSymbol, "symbol")
	ta.VoidType = ta.newIntrinsic(checker.TypeFlagsVoid, "void")
	ta.NeverType = ta.newIntrinsic(checker.TypeFlagsNever, "never")
	ta.NonPrimitiveType = ta.newIntrinsic(checker.TypeFlagsNonPrimitive, "object")
	return ta
}

func (ta *TypeArena) newType(flags checker.TypeFlags, objectFlags checker.ObjectFlags, kind typeKind, payload uint32) TypeIndex {
	i := TypeIndex(len(ta.Types))
	ta.Types = append(ta.Types, TypeData{Flags: flags, ObjectFlags: objectFlags, Kind: kind, Payload: payload})
	return i
}

func (ta *TypeArena) newIntrinsic(flags checker.TypeFlags, name string) TypeIndex {
	p := uint32(len(ta.pIntrinsic))
	ta.pIntrinsic = append(ta.pIntrinsic, IntrinsicTypeSoa{Name: ta.ps.Intern(name)})
	return ta.newType(flags, checker.ObjectFlagsNone, typeKindIntrinsic, p)
}

// HasUnresolvedBase reports whether a type's member set is declared
// incomplete because an extends clause resolved to an unported construct
// (checks the target chain for references and instantiations).
func (ta *TypeArena) HasUnresolvedBase(t TypeIndex) bool {
	for t != 0 && ta.IsObject(t) {
		o := ta.Object(t)
		if o.BaseUnresolved {
			return true
		}
		if o.Target == 0 || o.Target == t {
			return false
		}
		t = o.Target
	}
	return false
}

// GetUniqueESSymbolType mirrors checker.getESSymbolLikeTypeForNode's
// uniqueESSymbolTypes interning: one `unique symbol` type per declaring
// symbol (integer-keyed, noscan bucket).
func (ta *TypeArena) GetUniqueESSymbolType(sym SymbolRef) TypeIndex {
	if t, ok := ta.uniqueSyms[sym]; ok {
		return t
	}
	t := ta.newType(checker.TypeFlagsUniqueESSymbol, checker.ObjectFlagsNone, typeKindUniqueSymbol, 0)
	ta.Types[t].Symbol = sym
	ta.uniqueSyms[sym] = t
	return t
}

// Flags returns a type's flags.
func (ta *TypeArena) Flags(t TypeIndex) checker.TypeFlags { return ta.Types[t].Flags }

// Literal returns a literal type's payload.
func (ta *TypeArena) Literal(t TypeIndex) *LiteralTypeSoa { return &ta.pLiteral[ta.Types[t].Payload] }

// numberLiteralValue returns a number literal type's value.
func (ta *TypeArena) numberLiteralValue(t TypeIndex) jsnum.Number {
	return jsnum.Number(math.Float64frombits(ta.Literal(t).NumBits))
}

// UnionMembers returns a union type's members.
func (ta *TypeArena) UnionMembers(t TypeIndex) []TypeIndex {
	u := ta.pUnion[ta.Types[t].Payload]
	return ta.TypeLists[u.Start : u.Start+u.Count]
}

// NewObjectType creates an unresolved structured type owned by symbol.
func (ta *TypeArena) NewObjectType(objectFlags checker.ObjectFlags, symbol SymbolRef) TypeIndex {
	p := uint32(len(ta.pObject))
	ta.pObject = append(ta.pObject, ObjectTypeSoa{})
	t := ta.newType(checker.TypeFlagsObject, objectFlags, typeKindObject, p)
	ta.Types[t].Symbol = symbol
	return t
}

// Object returns a structured type's payload. The pointer is only valid
// until the next pObject append (callers must not hold it across NewObjectType).
// Payload indexes are per-kind: reading through the wrong kind would silently
// alias another type's payload, so the kind is asserted.
func (ta *TypeArena) Object(t TypeIndex) *ObjectTypeSoa {
	if ta.Types[t].Kind != typeKindObject {
		panic("TypeArena.Object on non-object type")
	}
	return &ta.pObject[ta.Types[t].Payload]
}

// IsObject reports whether t is a structured object type.
func (ta *TypeArena) IsObject(t TypeIndex) bool { return ta.Types[t].Kind == typeKindObject }

// Props returns a resolved object type's properties.
func (ta *TypeArena) Props(t TypeIndex) []SymbolRef {
	o := ta.Object(t)
	return ta.PropLists[o.PropsStart : o.PropsStart+o.PropsCount]
}

// CallSignatures / ConstructSignatures return a resolved object type's signatures.
func (ta *TypeArena) CallSignatures(t TypeIndex) []SigIndex {
	o := ta.Object(t)
	return ta.SigLists[o.CallStart : o.CallStart+o.CallCount]
}

func (ta *TypeArena) ConstructSignatures(t TypeIndex) []SigIndex {
	o := ta.Object(t)
	return ta.SigLists[o.CtorStart : o.CtorStart+o.CtorCount]
}

// IndexInfos returns a resolved object type's index signatures.
func (ta *TypeArena) IndexInfos(t TypeIndex) []IndexInfoSoa {
	o := ta.Object(t)
	return ta.IndexInfoList[o.IndexStart : o.IndexStart+o.IndexCount]
}

// SigParams returns a signature's parameter symbols.
func (ta *TypeArena) SigParams(s SigIndex) []SymbolRef {
	sig := &ta.Sigs[s]
	return ta.ParamLists[sig.ParamStart : sig.ParamStart+sig.ParamCount]
}

// IsUnsupported reports whether t is outside the ported scope, with the
// reason recorded at creation.
func (ta *TypeArena) IsUnsupported(t TypeIndex) (string, bool) {
	if ta.Types[t].Kind != typeKindUnsupported {
		return "", false
	}
	return ta.ps.GString(ta.pUnsupported[ta.Types[t].Payload].Reason), true
}

// Unsupported returns the interned marker type for an out-of-scope construct.
func (ta *TypeArena) Unsupported(reason string) TypeIndex {
	g := ta.ps.Intern(reason)
	if t, ok := ta.unsupp[g]; ok {
		return t
	}
	p := uint32(len(ta.pUnsupported))
	ta.pUnsupported = append(ta.pUnsupported, UnsupportedTypeSoa{Reason: g})
	t := ta.newType(0, 0, typeKindUnsupported, p)
	ta.unsupp[g] = t
	return t
}

// ── literal types (checker.go getXxxLiteralType / freshness) ───────────────

func (ta *TypeArena) newLiteral(flags checker.TypeFlags, lit LiteralTypeSoa, regular TypeIndex) TypeIndex {
	p := uint32(len(ta.pLiteral))
	ta.pLiteral = append(ta.pLiteral, lit)
	t := ta.newType(flags, checker.ObjectFlagsNone, typeKindLiteral, p)
	if regular != 0 {
		ta.pLiteral[p].Regular = regular
	} else {
		ta.pLiteral[p].Regular = t
	}
	return t
}

// newBooleanPair mirrors the regular/fresh true/false initialization where
// both point at the fresh type via freshType.
func (ta *TypeArena) newBooleanPair(v bool) (regular, fresh TypeIndex) {
	regular = ta.newLiteral(checker.TypeFlagsBooleanLiteral, LiteralTypeSoa{Kind: litBoolean, BoolVal: v}, 0)
	fresh = ta.newLiteral(checker.TypeFlagsBooleanLiteral, LiteralTypeSoa{Kind: litBoolean, BoolVal: v}, regular)
	ta.pLiteral[ta.Types[regular].Payload].Fresh = fresh
	ta.pLiteral[ta.Types[fresh].Payload].Fresh = fresh
	return regular, fresh
}

func (ta *TypeArena) GetNumberLiteralType(value jsnum.Number) TypeIndex {
	if value.IsNaN() {
		if ta.nanLit == 0 {
			ta.nanLit = ta.newLiteral(checker.TypeFlagsNumberLiteral, LiteralTypeSoa{Kind: litNumber, NumBits: math.Float64bits(float64(value))}, 0)
		}
		return ta.nanLit
	}
	if value == 0 {
		// The checker interns zeroType at initialization and its map keys
		// compare -0 == 0, so a -0 literal always resolves to the +0 type.
		value = 0
	}
	bits := math.Float64bits(float64(value))
	if t, ok := ta.numberLits[bits]; ok {
		return t
	}
	t := ta.newLiteral(checker.TypeFlagsNumberLiteral, LiteralTypeSoa{Kind: litNumber, NumBits: bits}, 0)
	ta.numberLits[bits] = t
	return t
}

func (ta *TypeArena) GetStringLiteralType(value string) TypeIndex {
	g := ta.ps.Intern(value)
	if t, ok := ta.stringLits[g]; ok {
		return t
	}
	t := ta.newLiteral(checker.TypeFlagsStringLiteral, LiteralTypeSoa{Kind: litString, Str: g}, 0)
	ta.stringLits[g] = t
	return t
}

func (ta *TypeArena) GetBigIntLiteralType(value jsnum.PseudoBigInt) TypeIndex {
	key := bigintKey{digits: ta.ps.Intern(value.Base10Value), neg: value.Negative}
	if t, ok := ta.bigintLits[key]; ok {
		return t
	}
	t := ta.newLiteral(checker.TypeFlagsBigIntLiteral, LiteralTypeSoa{Kind: litBigInt, Str: key.digits, Neg: key.neg}, 0)
	ta.bigintLits[key] = t
	return t
}

// GetEnumLiteralType mirrors checker.getEnumLiteralType: enum literal types
// intern per (enum symbol, value); the type's symbol is the member symbol.
// NaN values intern per enum symbol (checker's enumNaNLiteralTypes), and -0
// collapses onto +0 exactly like the oracle's any-keyed map (Go interface
// equality compares -0 == 0).
func (ta *TypeArena) GetEnumLiteralType(v evalValue, enumSym, memberSym SymbolRef) TypeIndex {
	var flags checker.TypeFlags
	key := enumLitKey{enumSym: enumSym}
	switch v.kind {
	case evalStr:
		flags = checker.TypeFlagsEnumLiteral | checker.TypeFlagsStringLiteral
		key.isStr = true
		key.str = v.str
	case evalNum:
		flags = checker.TypeFlagsEnumLiteral | checker.TypeFlagsNumberLiteral
		if v.num.IsNaN() {
			if t, ok := ta.enumNaN[enumSym]; ok {
				return t
			}
			t := ta.newLiteral(flags, LiteralTypeSoa{Kind: litNumber, NumBits: math.Float64bits(float64(v.num))}, 0)
			ta.Types[t].Symbol = memberSym
			ta.enumNaN[enumSym] = t
			return t
		}
		if v.num == 0 {
			v.num = 0 // -0 == +0 under the oracle's map key
		}
		key.bits = math.Float64bits(float64(v.num))
	default:
		panic("GetEnumLiteralType called without a value")
	}
	if t, ok := ta.enumLits[key]; ok {
		return t
	}
	lit := LiteralTypeSoa{Kind: litNumber, NumBits: key.bits}
	if v.kind == evalStr {
		lit = LiteralTypeSoa{Kind: litString, Str: v.str}
	}
	t := ta.newLiteral(flags, lit, 0)
	ta.Types[t].Symbol = memberSym
	ta.enumLits[key] = t
	return t
}

// NewComputedEnumType mirrors checker.createComputedEnumType: a fresh/regular
// pair of valueless TypeFlagsEnum literals owned by the symbol. Returns the
// regular type.
func (ta *TypeArena) NewComputedEnumType(sym SymbolRef) TypeIndex {
	regular := ta.newLiteral(checker.TypeFlagsEnum, LiteralTypeSoa{Kind: litComputedEnum}, 0)
	fresh := ta.newLiteral(checker.TypeFlagsEnum, LiteralTypeSoa{Kind: litComputedEnum}, regular)
	ta.pLiteral[ta.Types[regular].Payload].Fresh = fresh
	ta.pLiteral[ta.Types[fresh].Payload].Fresh = fresh
	ta.Types[regular].Symbol = sym
	ta.Types[fresh].Symbol = sym
	return regular
}

// GetFreshTypeOfLiteralType mirrors checker.getFreshTypeOfLiteralType.
func (ta *TypeArena) GetFreshTypeOfLiteralType(t TypeIndex) TypeIndex {
	if ta.Types[t].Flags&checker.TypeFlagsFreshable != 0 {
		p := ta.Types[t].Payload
		if ta.pLiteral[p].Fresh == 0 {
			lit := ta.pLiteral[p]
			lit.Fresh = 0
			f := ta.newLiteral(ta.Types[t].Flags, lit, t)
			ta.pLiteral[ta.Types[f].Payload].Fresh = f
			ta.Types[f].Symbol = ta.Types[t].Symbol
			ta.pLiteral[p].Fresh = f
		}
		return ta.pLiteral[p].Fresh
	}
	return t
}

// GetRegularTypeOfLiteralType mirrors checker.getRegularTypeOfLiteralType,
// including the union branch (members map to their regular types).
func (ta *TypeArena) GetRegularTypeOfLiteralType(t TypeIndex) TypeIndex {
	if ta.Types[t].Flags&checker.TypeFlagsFreshable != 0 {
		return ta.pLiteral[ta.Types[t].Payload].Regular
	}
	if ta.Types[t].Flags&checker.TypeFlagsUnion != 0 {
		members := slices.Clone(ta.UnionMembers(t))
		changed := false
		for i, m := range members {
			members[i] = ta.GetRegularTypeOfLiteralType(m)
			changed = changed || members[i] != m
		}
		if !changed {
			return t
		}
		return ta.GetUnionType(members)
	}
	return t
}

func (ta *TypeArena) isFresh(t TypeIndex) bool {
	return ta.Types[t].Flags&checker.TypeFlagsFreshable != 0 && ta.pLiteral[ta.Types[t].Payload].Fresh == t
}

// baseTypeOfEnumLikeType mirrors checker.getBaseTypeOfEnumLikeType: the
// declared type of the owning enum for member-owned enum-like types.
func (ta *TypeArena) baseTypeOfEnumLikeType(t TypeIndex) TypeIndex {
	sym := ta.Types[t].Symbol
	if ta.Types[t].Flags&checker.TypeFlagsEnumLike != 0 && sym.Sym != 0 &&
		ta.ps.FlagsOf(sym)&ast.SymbolFlagsEnumMember != 0 && ta.enumBase != nil {
		if parent := ta.ps.parentOf(sym); parent.Sym != 0 {
			return ta.enumBase(ta.ps.getMerged(parent))
		}
	}
	return t
}

// GetWidenedLiteralType mirrors checker.getWidenedLiteralType.
func (ta *TypeArena) GetWidenedLiteralType(t TypeIndex) TypeIndex {
	flags := ta.Types[t].Flags
	switch {
	case flags&checker.TypeFlagsEnumLike != 0 && ta.isFresh(t):
		return ta.baseTypeOfEnumLikeType(t)
	case flags&checker.TypeFlagsStringLiteral != 0 && ta.isFresh(t):
		return ta.StringType
	case flags&checker.TypeFlagsNumberLiteral != 0 && ta.isFresh(t):
		return ta.NumberType
	case flags&checker.TypeFlagsBigIntLiteral != 0 && ta.isFresh(t):
		return ta.BigintType
	case flags&checker.TypeFlagsBooleanLiteral != 0 && ta.isFresh(t):
		return ta.BooleanType
	case flags&checker.TypeFlagsUnion != 0:
		members := ta.UnionMembers(t)
		mapped := make([]TypeIndex, len(members))
		for i, m := range members {
			mapped[i] = ta.GetWidenedLiteralType(m)
		}
		return ta.GetUnionType(mapped)
	}
	return t
}

// ── union types (checker.go getUnionTypeWorker subset) ─────────────────────

// GetUnionType mirrors checker.getUnionType with UnionReductionLiteral for
// the slice scope: never elision, nested-union flattening, sorted dedup,
// any/unknown collapse, literal-redundancy removal, fresh-vs-regular
// reduction, and the boolean pair flag.
func (ta *TypeArena) GetUnionType(types []TypeIndex) TypeIndex {
	return ta.getUnionTypeEx(types, SymbolRef{})
}

// GetEnumUnionType builds an enum's declared union (getDeclaredTypeOfEnum's
// getUnionTypeEx call with the enum symbol as alias): the alias participates
// in interning — `E.A | E.B` and a plain `0 | 1` stay distinct types — and
// the created union carries TypeFlagsEnumLiteral plus the enum symbol.
func (ta *TypeArena) GetEnumUnionType(types []TypeIndex, enumSym SymbolRef) TypeIndex {
	return ta.getUnionTypeEx(types, enumSym)
}

func (ta *TypeArena) getUnionTypeEx(types []TypeIndex, alias SymbolRef) TypeIndex {
	if len(types) == 0 {
		return ta.NeverType
	}
	if len(types) == 1 {
		return types[0]
	}
	var set []TypeIndex
	var includes checker.TypeFlags
	set, includes = ta.addTypesToUnion(set, includes, types)

	if includes&checker.TypeFlagsAnyOrUnknown != 0 {
		if includes&checker.TypeFlagsAny != 0 {
			if includes&checker.TypeFlagsIncludesError != 0 {
				return ta.ErrorType
			}
			return ta.AnyType
		}
		return ta.UnknownType
	}
	if includes&(checker.TypeFlagsEnum|checker.TypeFlagsLiteral|checker.TypeFlagsUniqueESSymbol|checker.TypeFlagsTemplateLiteral|checker.TypeFlagsStringMapping) != 0 ||
		includes&checker.TypeFlagsVoid != 0 && includes&checker.TypeFlagsUndefined != 0 {
		set = ta.removeRedundantLiteralTypes(set, includes)
	}
	if len(set) == 0 {
		if !ta.strictNullChecks && includes&checker.TypeFlagsNullable != 0 {
			if includes&checker.TypeFlagsUndefined != 0 {
				return ta.UndefinedType
			}
			return ta.NullType
		}
		return ta.NeverType
	}
	if len(set) == 1 {
		return set[0]
	}

	// Intern on the normalized member list (plus the alias symbol — the
	// checker's union id includes getAliasId, keeping enum unions distinct
	// from structurally identical plain unions).
	var keyBytes []byte
	for _, t := range set {
		keyBytes = binary.LittleEndian.AppendUint32(keyBytes, uint32(t))
	}
	if alias.Sym != 0 {
		keyBytes = binary.LittleEndian.AppendUint32(keyBytes, uint32(alias.Arena))
		keyBytes = binary.LittleEndian.AppendUint32(keyBytes, uint32(alias.Sym))
	}
	key := xxh3.Hash(keyBytes)
	for _, cand := range ta.unions[key] {
		if slicesEqual(ta.UnionMembers(cand), set) && ta.Types[cand].Symbol == alias {
			return cand
		}
	}

	objectFlags := checker.ObjectFlagsNone
	if includes&checker.TypeFlagsNotPrimitiveUnion == 0 {
		objectFlags = checker.ObjectFlagsPrimitiveUnion
	}
	flags := checker.TypeFlagsUnion
	if len(set) == 2 && ta.Types[set[0]].Flags&checker.TypeFlagsBooleanLiteral != 0 && ta.Types[set[1]].Flags&checker.TypeFlagsBooleanLiteral != 0 {
		flags |= checker.TypeFlagsBoolean
	}
	if alias.Sym != 0 {
		// getDeclaredTypeOfEnum's post-union fixup.
		flags |= checker.TypeFlagsEnumLiteral
	}
	start := uint32(len(ta.TypeLists))
	ta.TypeLists = append(ta.TypeLists, set...)
	p := uint32(len(ta.pUnion))
	ta.pUnion = append(ta.pUnion, UnionTypeSoa{Start: start, Count: uint32(len(set))})
	u := ta.newType(flags, objectFlags, typeKindUnion, p)
	ta.Types[u].Symbol = alias
	ta.unions[key] = append(ta.unions[key], u)
	return u
}

func (ta *TypeArena) addTypesToUnion(set []TypeIndex, includes checker.TypeFlags, types []TypeIndex) ([]TypeIndex, checker.TypeFlags) {
	var last TypeIndex
	for _, t := range types {
		if t != last {
			if ta.Types[t].Flags&checker.TypeFlagsUnion != 0 {
				set, includes = ta.addTypesToUnion(set, includes, ta.UnionMembers(t))
			} else {
				set, includes = ta.addTypeToUnion(set, includes, t)
			}
			last = t
		}
	}
	return set, includes
}

func (ta *TypeArena) addTypeToUnion(set []TypeIndex, includes checker.TypeFlags, t TypeIndex) ([]TypeIndex, checker.TypeFlags) {
	flags := ta.Types[t].Flags
	if flags&checker.TypeFlagsNever != 0 {
		return set, includes
	}
	includes |= flags & checker.TypeFlagsIncludesMask
	if t == ta.ErrorType {
		includes |= checker.TypeFlagsIncludesError
	}
	// Outside strict mode nullable members are recorded in includes only
	// (the checker drops them from the set; the arena has no widening
	// variants, so every nullable is non-widening).
	if !ta.strictNullChecks && flags&checker.TypeFlagsNullable != 0 {
		includes |= checker.TypeFlagsIncludesNonWideningType
		return set, includes
	}
	// Sorted insert by TypeIndex (creation order) — the arena analogue of
	// the checker's CompareTypes(id) ordering; lockstep compares as sets.
	lo, hi := 0, len(set)
	for lo < hi {
		mid := (lo + hi) / 2
		if set[mid] < t {
			lo = mid + 1
		} else {
			hi = mid
		}
	}
	if lo < len(set) && set[lo] == t {
		return set, includes
	}
	set = append(set, 0)
	copy(set[lo+1:], set[lo:])
	set[lo] = t
	return set, includes
}

func (ta *TypeArena) removeRedundantLiteralTypes(set []TypeIndex, includes checker.TypeFlags) []TypeIndex {
	i := len(set)
	for i > 0 {
		i--
		t := set[i]
		flags := ta.Types[t].Flags
		// The undefined-under-void reduction is subtype-reduction only
		// (reduceVoidUndefined); UnionReductionLiteral never applies it.
		remove := flags&checker.TypeFlagsStringLiteral != 0 && includes&checker.TypeFlagsString != 0 ||
			flags&checker.TypeFlagsNumberLiteral != 0 && includes&checker.TypeFlagsNumber != 0 ||
			flags&checker.TypeFlagsBigIntLiteral != 0 && includes&checker.TypeFlagsBigInt != 0 ||
			ta.isFresh(t) && containsTypeIndex(set, ta.pLiteral[ta.Types[t].Payload].Regular)
		if remove {
			copy(set[i:], set[i+1:])
			set = set[:len(set)-1]
		}
	}
	return set
}

func containsTypeIndex(set []TypeIndex, t TypeIndex) bool {
	for _, s := range set {
		if s == t {
			return true
		}
	}
	return false
}

func slicesEqual(a, b []TypeIndex) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i] != b[i] {
			return false
		}
	}
	return true
}
