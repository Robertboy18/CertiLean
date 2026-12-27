/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Inline.Nat.CompareDefinitions

/-!
# The Clight bodies of `lean_uintN_of_nat` and `lean_intN_of_nat`

The CompCert 3.18 Clight of the Lean 4.37.0 runtime-header functions behind the externs
`UInt8.ofNat`, `UInt16.ofNat`, `UInt32.ofNat`, `UInt64.ofNat` and `USize.ofNat`:
`lean_uint8_of_nat` (lean.h:2252), `lean_uint16_of_nat` (:2290), `lean_uint32_of_nat` (:2327),
`lean_uint64_of_nat` (:2365) and `lean_usize_of_nat` (:2443), each of the form

    static inline uintN_t lean_uintN_of_nat(b_lean_obj_arg a) {
      return lean_is_scalar(a) ? (uintN_t)(lean_unbox(a)) : lean_uintN_of_big_nat(a);
    }

where `lean_usize_of_nat` does not cast. The big
branch calls the external `lean_uintN_of_big_nat` (lean.h:2251, :2289, :2326, :2364, :2442),
which the model does not have. This module holds definitions only; `Runtime.Header.OfNat`
states the executions of their scalar branch.

`SimplExpr` translates the condition of the conditional `?:` first and its two branches into
the two branches of an `if` that assign the temporary of the conditional, so `_t'1`
(`isScalarTemporary`) holds `lean_is_scalar(a)`, `_t'2` (`resultTemporary`) the value of the
conditional, at its type after the usual arithmetic conversions (`int` for `uint8_t` and
`uint16_t`, C11 6.5.15p5 and 6.3.1.8), `_t'3` (`unboxTemporary`) the result of `lean_unbox(a)`
and `_t'4` (`bigTemporary`) that of `lean_uintN_of_big_nat(a)`. The `skip`s of `SimplExpr`'s
`makeseq`, which the exporters do not print, are kept (`Clight.Statement.makeSeq`). The functions
call the adapted `lean_is_scalar` (`AdaptedHeader.isScalarFundef`) and the header's `lean_unbox`
at the types of `NatCompareClight.isScalarType` and `NatCompareClight.unboxType`.

* `Kind`: the five functions, with their C types (`Kind.width`), the cast of the scalar branch
  (`Kind.narrow`) and their C symbols;
* `ofNatStatement kind pointer ids argument`: the body over the read `argument` of `a`;
* `clight1OfNatFunction`: the function before `SimplLocals`;
* `definition kind`: the table definition of `kind` over a naming of its C names
  (`names kind`).

The section `lean_intN_of_nat` holds the same for the externs `Int8.ofNat`, `Int16.ofNat`,
`Int32.ofNat`, `Int64.ofNat` and `ISize.ofNat`: `lean_int8_of_nat` (lean.h:2512),
`lean_int16_of_nat` (:2653), `lean_int32_of_nat` (:2793), `lean_int64_of_nat` (:2933) and
`lean_isize_of_nat` (:3075), each of the form

    static inline uintN_t lean_intN_of_nat(b_lean_obj_arg a) {
        intN_t res;
        if (lean_is_scalar(a)) { res = (intN_t)lean_unbox(a); }
        else { res = lean_intN_of_big_int(a); }
        return (uintN_t)res;
    }

where `lean_isize_of_nat` has `ptrdiff_t` for `intN_t` and `size_t` for `uintN_t`, and the big
branch calls the external `lean_intN_of_big_int` (lean.h:2499, :2640, :2780, :2920, :3062):

* `Kind.signedType`, `Kind.intSymbol`, `Kind.intBigSymbol`: the type of `res` and the C symbols;
* `intOfNatStatement kind pointer ids argument`: the body over the read `argument` of `a`;
* `clight1IntOfNatFunction`: the function before `SimplLocals`, with the variable `res`;
* `intDefinition kind`: the table definition of `kind` over a naming of its C names
  (`intNames kind`).

The section `lean_intN_of_int` holds the same for the externs `Int8.ofInt`, …, `ISize.ofInt`
(`lean_int8_of_int`, …, `lean_isize_of_int`, lean.h:2500-3073), whose scalar branch calls
`lean_scalar_to_int64` (lean.h:1961) instead of `lean_unbox` (`Inner`, `ofIntInner`): their table
definitions `ofIntDefinition kind`, that of `lean_scalar_to_int64` (`scalarToInt64Definition`).

The section `lean_uintN_of_nat_mk` holds the bodies behind the externs `UInt8.ofBitVec`, …,
`USize.ofBitVec` (`lean_uint8_of_nat_mk`, lean.h:2254, :2292, :2329, :2367, :2445), which call
`lean_uintN_of_nat` and then `lean_dec` on their owned argument: their table definitions
`ofBitVecDefinition kind`.
-/

@[expose] public section

namespace CertiLean.EmitC.OfNatClight

open CertiLean.CompCert.V318
open CertiLean.EmitC

export CertiLean.EmitC.ScalarClight (uint8Type uint64Type)

/-- The five `lean_uintN_of_nat` of `lean.h`. -/
inductive Kind
  | uint8
  | uint16
  | uint32
  | uint64
  | usize
  deriving DecidableEq, Repr

/-- All five kinds, in the order of `lean.h`. -/
def Kind.all : List Kind := [.uint8, .uint16, .uint32, .uint64, .usize]

/-- The C types of the result of `kind` (`UIntHeaderClight.Width`): `uintN_t` and its promoted
type, the type of the conditional. -/
def Kind.width : Kind → UIntHeaderClight.Width
  | .uint8 => .uint8
  | .uint16 => .uint16
  | .uint32 => .uint32
  | .uint64 => .uint64
  | .usize => .usize

/-- The cast of `lean_unbox(a)` in the scalar branch: `(uint8_t)`, `(uint16_t)`, `(uint32_t)`,
`(uint64_t)`, and none for `lean_usize_of_nat`. -/
def Kind.narrow : Kind → Option Clight.CType
  | .uint8 => some uint8Type
  | .uint16 => some ScalarClight.uint16Type
  | .uint32 => some ScalarClight.uint32Type
  | .uint64 => some uint64Type
  | .usize => none

/-- The C symbol of `kind`: `lean_uint8_of_nat`, …, `lean_usize_of_nat`. -/
def Kind.symbol : Kind → String
  | .uint8 => "lean_uint8_of_nat"
  | .uint16 => "lean_uint16_of_nat"
  | .uint32 => "lean_uint32_of_nat"
  | .uint64 => "lean_uint64_of_nat"
  | .usize => "lean_usize_of_nat"

/-- The C symbol of the big branch of `kind`: `lean_uint8_of_big_nat`, …,
`lean_usize_of_big_nat`. -/
def Kind.bigSymbol : Kind → String
  | .uint8 => "lean_uint8_of_big_nat"
  | .uint16 => "lean_uint16_of_big_nat"
  | .uint32 => "lean_uint32_of_big_nat"
  | .uint64 => "lean_uint64_of_big_nat"
  | .usize => "lean_usize_of_big_nat"

/-- Whether the words of `kind` have 64 bits. Only these hold numbers that are not tagged, so only at
these kinds does a conversion of a number that fits in the word reach the big branch. -/
def Kind.wide : Kind → Bool
  | .uint64 | .usize => true
  | _ => false

/-- The C symbol of the signed function of `kind`: `lean_int8_of_nat`, …,
`lean_isize_of_nat`. -/
def Kind.intSymbol : Kind → String
  | .uint8 => "lean_int8_of_nat"
  | .uint16 => "lean_int16_of_nat"
  | .uint32 => "lean_int32_of_nat"
  | .uint64 => "lean_int64_of_nat"
  | .usize => "lean_isize_of_nat"

/-- The C symbol of the big branch of the signed function of `kind`: `lean_int8_of_big_int`, …,
`lean_isize_of_big_int`. -/
def Kind.intBigSymbol : Kind → String
  | .uint8 => "lean_int8_of_big_int"
  | .uint16 => "lean_int16_of_big_int"
  | .uint32 => "lean_int32_of_big_int"
  | .uint64 => "lean_int64_of_big_int"
  | .usize => "lean_isize_of_big_int"

/-- The identifiers of `lean_uintN_of_nat` and `lean_intN_of_nat` and of the functions they
call. -/
structure Identifiers where
  /-- `lean_is_scalar`. -/
  isScalar : Clight.Ident
  /-- `lean_unbox`, which the header defines or declares. -/
  unbox : Clight.Ident
  /-- `lean_uintN_of_big_nat`. -/
  big : Clight.Ident
  /-- The parameter `a`. -/
  argument : Clight.Ident
  /-- `_t'1`: the result of `lean_is_scalar(a)`. -/
  isScalarTemporary : Clight.Ident
  /-- `_t'2`: the value of the conditional. -/
  resultTemporary : Clight.Ident
  /-- `_t'3`: the result of `lean_unbox(a)`. -/
  unboxTemporary : Clight.Ident
  /-- `_t'4`: the result of `lean_uintN_of_big_nat(a)`; in `lean_intN_of_nat`, of
  `lean_intN_of_big_int(a)`. -/
  bigTemporary : Clight.Ident
  /-- `lean_intN_of_big_int`, the big branch of `lean_intN_of_nat`. -/
  intBig : Clight.Ident
  /-- The variable `res` of `lean_intN_of_nat`. -/
  intResult : Clight.Ident

/-- `uintN_t (lean_object *)`, the type of `lean_uintN_of_big_nat`. -/
def bigType (kind : Kind) (pointer : Clight.CType) : Clight.CType :=
  .function [pointer] kind.width.type Clight.defaultCallingConvention

/-- The value of the scalar branch over the read `unboxed` of `_t'3`: the cast `kind.narrow`,
then the conversion to the type of the conditional. -/
def scalarValue (kind : Kind) (unboxed : Clight.Expr) : Clight.Expr :=
  match kind.narrow with
  | some narrow => .cast (.cast unboxed narrow) kind.width.operationType
  | none => .cast unboxed kind.width.operationType

/-- The body of `lean_uintN_of_nat` over the read `argument` of its parameter. -/
def ofNatStatement (kind : Kind) (pointer : Clight.CType) (ids : Identifiers)
    (argument : Clight.Expr) : Clight.Statement :=
  .sequence
    (Clight.Statement.makeSeq [
      .call (some ids.isScalarTemporary)
        (.variable ids.isScalar (NatCompareClight.isScalarType pointer)) [argument],
      .ifThenElse (.tempVariable ids.isScalarTemporary uint8Type)
        (Clight.Statement.makeSeq [
          .call (some ids.unboxTemporary)
            (.variable ids.unbox (NatCompareClight.unboxType pointer)) [argument],
          .setTemp ids.resultTemporary
            (scalarValue kind (.tempVariable ids.unboxTemporary uint64Type))])
        (Clight.Statement.makeSeq [
          .call (some ids.bigTemporary) (.variable ids.big (bigType kind pointer)) [argument],
          .setTemp ids.resultTemporary
            (.cast (.tempVariable ids.bigTemporary kind.width.type)
              kind.width.operationType)])])
    (.return (some (.tempVariable ids.resultTemporary kind.width.operationType)))

/-- The temporaries of `lean_uintN_of_nat`, newest first, as in `fn_temps`. -/
def temporaries (kind : Kind) (ids : Identifiers) : List (Clight.Ident × Clight.CType) :=
  [(ids.bigTemporary, kind.width.type), (ids.unboxTemporary, uint64Type),
    (ids.resultTemporary, kind.width.operationType), (ids.isScalarTemporary, uint8Type)]

/-- `uintN_t lean_uintN_of_nat(b_lean_obj_arg a)` before `SimplLocals`: no source local is
lifted, so the temporaries are `temporaries kind ids`, and the body reads the parameter from
memory. -/
def clight1OfNatFunction (kind : Kind) (pointer : Clight.CType) (ids : Identifiers) :
    Clight.Function where
  returnType := kind.width.type
  callingConvention := Clight.defaultCallingConvention
  parameters := [(ids.argument, pointer)]
  variables := []
  temporaries := temporaries kind ids
  body := ofNatStatement kind pointer ids (.variable ids.argument pointer)

/-! ## The table definitions -/

/-- The C name of `isScalarTemporary`. -/
def isScalarTemporaryName : String := "lean_header_temporary_scalar"

/-- The C name of `unboxTemporary`. -/
def unboxTemporaryName : String := "lean_header_temporary_unbox"

/-- The C name of `bigTemporary`. -/
def bigTemporaryName : String := UIntHeaderClight.bigTemporaryName

/-- The C name of the variable `res` of `lean_intN_of_nat`. -/
def resultName : String := "res"

/-- The C names of `lean_uintN_of_nat`: its parameter `a`, its four temporaries, the functions
`lean_is_scalar`, `lean_unbox` and `lean_uintN_of_big_nat` it calls and the structure
`lean_object` of its parameter type. -/
def names (kind : Kind) : List String :=
  ["a", isScalarTemporaryName, UIntHeaderClight.temporaryName, unboxTemporaryName,
    bigTemporaryName, NatCompareClight.isScalarName, NatCompareClight.unboxName, kind.bigSymbol,
    "lean_object"]

/-- The identifiers of `lean_uintN_of_nat` and `lean_intN_of_nat` over the naming `ident` of
their C names (`names kind`, `intNames kind`). -/
def identifiersOf (kind : Kind) (ident : String → Clight.Ident) : Identifiers :=
  ⟨ident NatCompareClight.isScalarName, ident NatCompareClight.unboxName, ident kind.bigSymbol,
    ident "a", ident isScalarTemporaryName, ident UIntHeaderClight.temporaryName,
    ident unboxTemporaryName, ident bigTemporaryName, ident kind.intBigSymbol, ident resultName⟩

/-- The table definition of `lean_uintN_of_nat`: the body `clight1OfNatFunction` over the
naming `ident` of `names kind`, at the parameter type `lean_object *` of the structure
`ident "lean_object"`. -/
def definition (kind : Kind) : UIntHeaderClight.Definition :=
  ⟨kind.symbol, names kind, fun ident =>
    clight1OfNatFunction kind (UIntHeaderClight.objectPointer (ident "lean_object"))
      (identifiersOf kind ident)⟩

/-- The table definitions of the five functions, in the order of `Kind.all`. -/
def definitions : List UIntHeaderClight.Definition :=
  Kind.all.map definition

/-! ## `lean_intN_of_nat`

`SimplExpr` translates the `if` into the call of `lean_is_scalar(a)` (`makeseq`, the temporary
`isScalarTemporary`) before the conditional, each branch `res = e;` into the call of the branch
(the temporaries `unboxTemporary` and `bigTemporary`) and the assignment of the variable `res`
(`intResult`), and `return (uintN_t)res;` into `Ssequence Sskip (Sreturn ...)`. The
declaration `intN_t res;` has no initializer, so it adds no statement. -/

/-- The C type of the variable `res` of `lean_intN_of_nat`: `int8_t`, `int16_t`, `int32_t`,
`int64_t` and `ptrdiff_t`. -/
def Kind.signedType : Kind → Clight.CType
  | .uint8 => .int .i8 .signed Clight.noAttr
  | .uint16 => BoolHeaderClight.int16Type
  | .uint32 => ScalarClight.signedIntType
  | .uint64 => .long .signed Clight.noAttr
  | .usize => .long .signed Clight.noAttr

/-- `intN_t (lean_object *)`, the type of `lean_intN_of_big_int`. -/
def intBigType (kind : Kind) (pointer : Clight.CType) : Clight.CType :=
  .function [pointer] kind.signedType Clight.defaultCallingConvention

/-- The external `lean_intN_of_big_int` of `kind` at `intN_t (lean_object *)` in `context`
(`lean.h` lines 2499, 2640, 2780, 2920 and 3062), as `ToClight.lowerFunctionDeclaration` lowers its
prototype. -/
def intBigExternal (context : ToClight.Context) (kind : Kind) : Clight.ExternalFunction :=
  ToClight.externalFunction context kind.intBigSymbol
    (ToClight.externalSignature [ToClight.pointerType context.leanObjectType] kind.signedType
      Clight.defaultCallingConvention)

/-- The declaration of `lean_intN_of_big_int` of `kind` as the external `big`, at the type
`intBigType kind pointer`. -/
def intBigFundef (kind : Kind) (pointer : Clight.CType) (big : Clight.ExternalFunction) :
    Clight.Fundef :=
  .external big [pointer] kind.signedType Clight.defaultCallingConvention

/-- The inner call of the scalar branch of `lean_intN_of_nat` and `lean_intN_of_int`: the function
`function` (`lean_unbox` or `lean_scalar_to_int64`) at the result type `result`, and whether the
branch casts its result to `intN_t` (`cast`). -/
structure Inner where
  /-- The function the scalar branch calls. -/
  function : Clight.Ident
  /-- Its result type: `size_t` or `int64_t`. -/
  result : Clight.CType
  /-- Whether the branch casts the result to `intN_t`. -/
  cast : Bool

/-- `result (lean_object *)`, the type of the inner function. -/
def Inner.type (inner : Inner) (pointer : Clight.CType) : Clight.CType :=
  .function [pointer] inner.result Clight.defaultCallingConvention

/-- The value the scalar branch stores in `res`, over the read `read` of the inner result: its
cast to `intN_t` when `inner.cast`, `read` itself otherwise. -/
def Inner.value (inner : Inner) (kind : Kind) (read : Clight.Expr) : Clight.Expr :=
  cond inner.cast (.cast read kind.signedType) read

/-- The inner call of `lean_intN_of_nat`: `lean_unbox` (`ids.unbox`) at `size_t`, cast to
`intN_t`. -/
def unboxInner (ids : Identifiers) : Inner := ⟨ids.unbox, uint64Type, true⟩

/-- The body of `lean_intN_of_nat` over the read `argument` of its parameter; at the inner call
`inner`, the body of `lean_intN_of_int` (`ofIntInner`). -/
def intOfNatStatement (kind : Kind) (pointer : Clight.CType) (ids : Identifiers)
    (argument : Clight.Expr) (inner : Inner := unboxInner ids) : Clight.Statement :=
  .sequence
    (.sequence
      (Clight.Statement.makeSeq [
        .call (some ids.isScalarTemporary)
          (.variable ids.isScalar (NatCompareClight.isScalarType pointer)) [argument]])
      (.ifThenElse (.tempVariable ids.isScalarTemporary uint8Type)
        (Clight.Statement.makeSeq [
          .call (some ids.unboxTemporary)
            (.variable inner.function (inner.type pointer)) [argument],
          .assign (.variable ids.intResult kind.signedType)
            (inner.value kind (.tempVariable ids.unboxTemporary inner.result))])
        (Clight.Statement.makeSeq [
          .call (some ids.bigTemporary)
            (.variable ids.intBig (intBigType kind pointer)) [argument],
          .assign (.variable ids.intResult kind.signedType)
            (.tempVariable ids.bigTemporary kind.signedType)])))
    (.sequence .skip
      (.return (some (.cast (.variable ids.intResult kind.signedType) kind.width.type))))

/-- The temporaries of `lean_intN_of_nat`, newest first, as in `fn_temps`: `SimplExpr`
translates the two branches before the condition. -/
def intTemporaries (kind : Kind) (ids : Identifiers) (inner : Inner := unboxInner ids) :
    List (Clight.Ident × Clight.CType) :=
  [(ids.isScalarTemporary, uint8Type), (ids.bigTemporary, kind.signedType),
    (ids.unboxTemporary, inner.result)]

/-- `uintN_t lean_intN_of_nat(b_lean_obj_arg a)` before `SimplLocals`: the variable `res` lives
in memory, and the body reads the parameter from memory. At the inner call `ofIntInner`, it is
`uintN_t lean_intN_of_int(b_lean_obj_arg a)`. -/
def clight1IntOfNatFunction (kind : Kind) (pointer : Clight.CType) (ids : Identifiers)
    (inner : Inner := unboxInner ids) : Clight.Function where
  returnType := kind.width.type
  callingConvention := Clight.defaultCallingConvention
  parameters := [(ids.argument, pointer)]
  variables := [(ids.intResult, kind.signedType)]
  temporaries := intTemporaries kind ids inner
  body := intOfNatStatement kind pointer ids (.variable ids.argument pointer) inner

/-- The C names of `lean_intN_of_nat`: its parameter `a`, its variable `res`, its three
temporaries, the functions `lean_is_scalar`, `lean_unbox` and `lean_intN_of_big_int` it calls and
the structure `lean_object` of its parameter type. -/
def intNames (kind : Kind) : List String :=
  ["a", resultName, isScalarTemporaryName, unboxTemporaryName, bigTemporaryName,
    NatCompareClight.isScalarName, NatCompareClight.unboxName, kind.intBigSymbol, "lean_object"]

/-- The table definition of `lean_intN_of_nat`: the body `clight1IntOfNatFunction` over the
naming `ident` of `intNames kind`, at the parameter type `lean_object *` of the structure
`ident "lean_object"`. -/
def intDefinition (kind : Kind) : UIntHeaderClight.Definition :=
  ⟨kind.intSymbol, intNames kind, fun ident =>
    clight1IntOfNatFunction kind (UIntHeaderClight.objectPointer (ident "lean_object"))
      (identifiersOf kind ident)⟩

/-- The table definitions of the five signed functions, in the order of `Kind.all`. -/
def intDefinitions : List UIntHeaderClight.Definition :=
  Kind.all.map intDefinition

/-! ## `lean_intN_of_int`

The functions behind the externs `Int8.ofInt`, `Int16.ofInt`, `Int32.ofInt`, `Int64.ofInt` and
`ISize.ofInt`, `lean_int8_of_int` (lean.h:2500), `lean_int16_of_int` (:2641), `lean_int32_of_int`
(:2781), `lean_int64_of_int` (:2921) and `lean_isize_of_int` (:3063), are those of
`lean_intN_of_nat` with `lean_scalar_to_int64(a)` (lean.h:1961) in place of `lean_unbox(a)`:

    static inline uintN_t lean_intN_of_int(b_lean_obj_arg a) {
        intN_t res;
        if (lean_is_scalar(a)) { res = (intN_t)lean_scalar_to_int64(a); }
        else { res = lean_intN_of_big_int(a); }
        return (uintN_t)res;
    }

where `lean_int64_of_int` does not cast. `lean_scalar_to_int64` is the Clight1 body of
`lean_scalar_to_int` at the return type `int64_t`
(`NatCompareClight.clight1ScalarToIntFunction`); the `assert` of both is empty, as `lean.h`
defines it under `NDEBUG` (lean.h:88-95). -/

/-- The inner call of `lean_intN_of_int`: `lean_scalar_to_int64` at `scalarToInt64`, at
`int64_t`, cast to `intN_t` except for `lean_int64_of_int`. -/
def ofIntInner (kind : Kind) (scalarToInt64 : Clight.Ident) : Inner where
  function := scalarToInt64
  result := .long .signed Clight.noAttr
  cast := match kind with
    | .uint64 => false
    | _ => true

/-- The C symbol of the `ofInt` function of `kind`: `lean_int8_of_int`, …, `lean_isize_of_int`. -/
def Kind.ofIntSymbol : Kind → String
  | .uint8 => "lean_int8_of_int"
  | .uint16 => "lean_int16_of_int"
  | .uint32 => "lean_int32_of_int"
  | .uint64 => "lean_int64_of_int"
  | .usize => "lean_isize_of_int"

/-- The C names of `lean_intN_of_int`: those of `lean_intN_of_nat` (`intNames`) with
`lean_scalar_to_int64` in place of `lean_unbox`. -/
def ofIntNames (kind : Kind) : List String :=
  ["a", resultName, isScalarTemporaryName, unboxTemporaryName, bigTemporaryName,
    NatCompareClight.isScalarName, NatCompareClight.scalarToInt64Name, kind.intBigSymbol,
    "lean_object"]

/-- The table definition of `lean_intN_of_int`: the body `clight1IntOfNatFunction` at the inner
call `ofIntInner` of the identifier of `lean_scalar_to_int64`, over the naming `ident` of
`ofIntNames kind`. -/
def ofIntDefinition (kind : Kind) : UIntHeaderClight.Definition :=
  ⟨kind.ofIntSymbol, ofIntNames kind, fun ident =>
    clight1IntOfNatFunction kind (UIntHeaderClight.objectPointer (ident "lean_object"))
      (identifiersOf kind ident) (ofIntInner kind (ident NatCompareClight.scalarToInt64Name))⟩

/-- The table definitions of the five `ofInt` functions, in the order of `Kind.all`. -/
def ofIntDefinitions : List UIntHeaderClight.Definition :=
  Kind.all.map ofIntDefinition

/-- The C names of `lean_scalar_to_int64`: its parameter `a`, its temporary, the function
`lean_unbox` it calls and the structure `lean_object` of its parameter type. -/
def scalarToInt64Names : List String :=
  ["a", UIntHeaderClight.temporaryName, NatCompareClight.unboxName, "lean_object"]

/-- The table definition of `lean_scalar_to_int64`: `NatCompareClight.clight1ScalarToIntFunction`
at the return type `int64_t`, over the naming `ident` of `scalarToInt64Names`. -/
def scalarToInt64Definition : UIntHeaderClight.Definition :=
  ⟨NatCompareClight.scalarToInt64Name, scalarToInt64Names, fun ident =>
    NatCompareClight.clight1ScalarToIntFunction
      (UIntHeaderClight.objectPointer (ident "lean_object")) (ident NatCompareClight.unboxName)
      (ident "a") (ident UIntHeaderClight.temporaryName) (.long .signed Clight.noAttr)⟩

/-! ## `lean_uintN_of_nat_mk`

The functions behind the externs `UInt8.ofBitVec`, `UInt16.ofBitVec`, `UInt32.ofBitVec`,
`UInt64.ofBitVec` and `USize.ofBitVec` (the constructors `UInt8.mk`, …, `USize.mk` of lean.h's
remarks), `lean_uint8_of_nat_mk` (lean.h:2254), `lean_uint16_of_nat_mk` (:2292),
`lean_uint32_of_nat_mk` (:2329), `lean_uint64_of_nat_mk` (:2367) and `lean_usize_of_nat_mk`
(:2445), each of the form

    static inline uintN_t lean_uintN_of_nat_mk(lean_obj_arg a) {
      uintN_t r = lean_uintN_of_nat(a); lean_dec(a); return r;
    }

`SimplExpr` translates the declaration `uintN_t r = lean_uintN_of_nat(a);` into the call of
`lean_uintN_of_nat(a)` into the temporary `_t'1` and the assignment of the variable `r`
(`makeseq`), the statement `lean_dec(a);` into the call without a result (`makeseq`) and
`return r;` into `Ssequence Sskip (Sreturn ...)`; the block nests the three to the right. The
argument is owned, so `lean_dec` (lean.h:750) releases it: on a scalar `a` it only tests
`lean_is_scalar`, on a heap `a` (for `lean_uint64_of_nat_mk` and `lean_usize_of_nat_mk`, a
natural number at least 2^63) it calls `lean_dec_ref`. -/

/-- The C symbol of the `ofBitVec` function of `kind`: `lean_uint8_of_nat_mk`, …,
`lean_usize_of_nat_mk`. -/
def Kind.mkSymbol : Kind → String
  | .uint8 => "lean_uint8_of_nat_mk"
  | .uint16 => "lean_uint16_of_nat_mk"
  | .uint32 => "lean_uint32_of_nat_mk"
  | .uint64 => "lean_uint64_of_nat_mk"
  | .usize => "lean_usize_of_nat_mk"

/-- The identifiers of `lean_uintN_of_nat_mk` besides its parameter `a`. -/
structure MkIdentifiers where
  /-- `lean_uintN_of_nat`, which the body calls. -/
  ofNat : Clight.Ident
  /-- `lean_dec`, which the body calls on `a`. -/
  dec : Clight.Ident
  /-- The variable `r`. -/
  result : Clight.Ident
  /-- `_t'1`: the result of `lean_uintN_of_nat(a)`. -/
  temporary : Clight.Ident

/-- `void (lean_object *)`, the type of `lean_dec`. -/
def decType (pointer : Clight.CType) : Clight.CType :=
  .function [pointer] .void Clight.defaultCallingConvention

/-- The body of `lean_uintN_of_nat_mk` over the read `argument` of its parameter: the call of
`lean_uintN_of_nat` (at `bigType`, its type) into `_t'1`, the assignment of `r`, the call of
`lean_dec` and the return of `r`. -/
def ofNatMkStatement (kind : Kind) (pointer : Clight.CType) (mk : MkIdentifiers)
    (argument : Clight.Expr) : Clight.Statement :=
  .sequence
    (Clight.Statement.makeSeq [
      .call (some mk.temporary) (.variable mk.ofNat (bigType kind pointer)) [argument],
      .assign (.variable mk.result kind.width.type) (.tempVariable mk.temporary kind.width.type)])
    (.sequence
      (Clight.Statement.makeSeq [.call none (.variable mk.dec (decType pointer)) [argument]])
      (.sequence .skip (.return (some (.variable mk.result kind.width.type)))))

/-- `uintN_t lean_uintN_of_nat_mk(lean_obj_arg a)` before `SimplLocals`, with the parameter
`argument`: the variable `r` lives in memory, and the body reads the parameter from memory. -/
def clight1OfNatMkFunction (kind : Kind) (pointer : Clight.CType) (argument : Clight.Ident)
    (mk : MkIdentifiers) : Clight.Function where
  returnType := kind.width.type
  callingConvention := Clight.defaultCallingConvention
  parameters := [(argument, pointer)]
  variables := [(mk.result, kind.width.type)]
  temporaries := [(mk.temporary, kind.width.type)]
  body := ofNatMkStatement kind pointer mk (.variable argument pointer)

/-- The C name of the variable `r` of `lean_uintN_of_nat_mk`. -/
def mkResultName : String := "r"

/-- The C names of `lean_uintN_of_nat_mk`: its parameter `a`, its variable `r`, its temporary,
the functions `lean_uintN_of_nat` and `lean_dec` it calls and the structure `lean_object` of its
parameter type. -/
def ofBitVecNames (kind : Kind) : List String :=
  ["a", mkResultName, UIntHeaderClight.temporaryName, kind.symbol, "lean_dec", "lean_object"]

/-- The identifiers of `lean_uintN_of_nat_mk` over the naming `ident` of its C names
(`ofBitVecNames kind`). -/
def mkIdentifiersOf (kind : Kind) (ident : String → Clight.Ident) : MkIdentifiers :=
  ⟨ident kind.symbol, ident "lean_dec", ident mkResultName, ident UIntHeaderClight.temporaryName⟩

/-- The table definition of `lean_uintN_of_nat_mk`: the body `clight1OfNatMkFunction` over the
naming `ident` of `ofBitVecNames kind`, at the parameter type `lean_object *` of the structure
`ident "lean_object"`. -/
def ofBitVecDefinition (kind : Kind) : UIntHeaderClight.Definition :=
  ⟨kind.mkSymbol, ofBitVecNames kind, fun ident =>
    clight1OfNatMkFunction kind (UIntHeaderClight.objectPointer (ident "lean_object")) (ident "a")
      (mkIdentifiersOf kind ident)⟩

/-- The table definitions of the five `ofBitVec` functions, in the order of `Kind.all`. -/
def ofBitVecDefinitions : List UIntHeaderClight.Definition :=
  Kind.all.map ofBitVecDefinition

end CertiLean.EmitC.OfNatClight
