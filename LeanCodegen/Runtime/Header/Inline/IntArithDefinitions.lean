/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Runtime.Header.Inline.NatToIntDefinitions
import LeanCodegen.Runtime.Header.Inline.OfNatDefinitions

/-!
# The Clight bodies of `lean_int64_to_int`, `lean_int_neg`, `lean_int_add`, `lean_int_sub`,
`lean_int_mul` and `lean_int8_to_int` to `lean_int32_to_int`

The CompCert 3.18 Clight of eight Lean 4.35.0 runtime-header functions (lean.h defines them
`static inline`; their bodies are the same in Lean 4.36.0, 55 lines later), with
`LEAN_MIN_SMALL_INT` and `LEAN_MAX_SMALL_INT` (lean.h:1826-1827) expanded as CompCert
preprocesses them:

* `lean_int64_to_int(n)` (lean.h:1856-1861) returns `lean_box((unsigned)((int)n))` when
  `LEAN_MIN_SMALL_INT <= n && n <= LEAN_MAX_SMALL_INT`, otherwise the result of the external
  `lean_big_int64_to_int(n)`;
* `lean_int_neg(a)` (lean.h:1891-1897), behind the extern `Int.neg`, returns
  `lean_int64_to_int(-lean_scalar_to_int64(a))` when `lean_is_scalar(a)`, otherwise the result of
  the external `lean_int_big_neg(a)`;
* `lean_int_add`, `lean_int_sub` and `lean_int_mul` (lean.h:1906-1928), behind the externs
  `Int.add`, `Int.sub` and `Int.mul`, return
  `lean_int64_to_int(lean_scalar_to_int64(a1) op lean_scalar_to_int64(a2))` when
  `lean_is_scalar(a1) && lean_is_scalar(a2)`, otherwise the result of the external
  `lean_int_big_add`, `lean_int_big_sub` or `lean_int_big_mul` (`Operation`);
* `lean_int8_to_int(a)`, `lean_int16_to_int(a)` and `lean_int32_to_int(a)` (lean.h:2394-2397,
  2535-2538, 2675-2678), behind the externs `Int8.toInt`, `Int16.toInt` and `Int32.toInt`, store
  `(intN_t)a` in the local `arg` and return `lean_int64_to_int((int64_t)arg)` (`Signed`).

This module holds definitions only; `Tactic.Header.IntArith` states their executions on small tagged
words. The functions are in the form before `SimplLocals` (Clight1): the parameters live in memory
(`.variable`). `SimplExpr` translates the branches of an `if` before its condition, so the
temporaries are numbered as CompCert 3.18's `clightgen` numbers them for this C text: in
`lean_int64_to_int`, `_t'1` (`boxTemporary`) holds the result of `lean_box`, `_t'2` (`bigTemporary`)
that of `lean_big_int64_to_int`, `_t'3` (`minimumTemporary`) the `int` value of
`LEAN_MIN_SMALL_INT`, `_t'4` (`bothTemporary`) the value of the `&&` and `_t'5` (`maximumTemporary`)
the `int` value of `LEAN_MAX_SMALL_INT`; in the three binary functions `lean_int_add`,
`lean_int_sub` and `lean_int_mul`, `_t'1` and `_t'2` (`firstLongTemporary`, `secondLongTemporary`)
hold the results of `lean_scalar_to_int64(a1)` and `lean_scalar_to_int64(a2)`, `_t'3`
(`resultTemporary`) that of `lean_int64_to_int`, `_t'4` (`callTemporary`) that of the big slow path,
and `_t'5`, `_t'6` and `_t'7` the results of `lean_is_scalar(a1)`, of the `&&` and of
`lean_is_scalar(a2)`, as in `NatCompareClight.compareStatement`; in `lean_int_neg` (`negStatement`),
`_t'1` holds the result of `lean_scalar_to_int64(a)`, `_t'2` that of `lean_int64_to_int`, `_t'3`
that of `lean_int_big_neg` and `_t'4` (`firstScalarTemporary`) that of `lean_is_scalar(a)`. The
`skip`s of `SimplExpr`'s `makeseq`, which the exporters do not print, are kept
(`Clight.Statement.makeSeq`). In `lean_int8_to_int` to `lean_int32_to_int`, the local `arg` is a
variable in memory before `SimplLocals`
and `_t'1` (`resultTemporary`) holds the result of `lean_int64_to_int`.

`Kind` names the four functions of a Lean `Int` operation. For the kinds that a lowered unit
calls and does not define, `definitionsIn` gives the definitions that
`ToClight.headerDefinitions` adds to it (`ToClight.intArithDefinitions`): each function with the
external declaration of its big slow path (`kindDefinitions`), `lean_int64_to_int` with
`lean_big_int64_to_int`, and `lean_is_scalar` and `lean_scalar_to_int64` when no other part of
the unit defines them; `symbolsOf` gives their C names. `Signed` names the three conversions
`lean_intN_to_int`, which call neither `lean_is_scalar` nor `lean_scalar_to_int64` and have no
slow path. For those of `Signed.all` that a lowered unit calls and does not define,
`toIntDefinitionsIn` gives the definitions that `ToClight.headerDefinitions` adds to it
(`ToClight.signedDefinitions`): `lean_int64_to_int` with `lean_big_int64_to_int` when no other
part of the unit defines them, then each conversion (`toIntDefinition`); `toIntSymbolsOf` gives
their C names.
-/

namespace LeanCodegen.EmitC.IntArithClight

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC

export LeanCodegen.EmitC.ScalarClight (boolType signedIntType signedLongType uint8Type uint32Type
  uint64Type)

/-- The identifiers of the eight functions, of the functions they call, of their parameters and of
their temporaries. -/
structure Identifiers where
  /-- `lean_is_scalar`. -/
  isScalar : Clight.Ident
  /-- `lean_scalar_to_int64`. -/
  scalarToInt64 : Clight.Ident
  /-- `lean_int64_to_int`. -/
  int64ToInt : Clight.Ident
  /-- `lean_box`, which the header defines. -/
  box : Clight.Ident
  /-- `lean_big_int64_to_int`. -/
  bigInt64ToInt : Clight.Ident
  /-- The parameter `n` of `lean_int64_to_int`. -/
  value : Clight.Ident
  /-- The parameter `a` of `lean_int_neg` and of `lean_int8_to_int` to `lean_int32_to_int`. -/
  argument : Clight.Ident
  /-- The parameter `a1` of the binary functions. -/
  first : Clight.Ident
  /-- The parameter `a2` of the binary functions. -/
  second : Clight.Ident
  /-- `_t'1` of `lean_int64_to_int`: the result of `lean_box`. -/
  boxTemporary : Clight.Ident
  /-- `_t'2` of `lean_int64_to_int`: the result of `lean_big_int64_to_int`. -/
  bigTemporary : Clight.Ident
  /-- `_t'3` of `lean_int64_to_int`: the `int` value of `LEAN_MIN_SMALL_INT`. -/
  minimumTemporary : Clight.Ident
  /-- `_t'4` of `lean_int64_to_int`: the value of the `&&`. -/
  bothTemporary : Clight.Ident
  /-- `_t'5` of `lean_int64_to_int`: the `int` value of `LEAN_MAX_SMALL_INT`. -/
  maximumTemporary : Clight.Ident
  /-- `_t'1`: the result of `lean_scalar_to_int64(a)` or of `lean_scalar_to_int64(a1)`. -/
  firstLongTemporary : Clight.Ident
  /-- `_t'2` of the binary functions: the result of `lean_scalar_to_int64(a2)`. -/
  secondLongTemporary : Clight.Ident
  /-- The result of `lean_int64_to_int`: `_t'2` of `lean_int_neg`, `_t'3` of the binary
  functions, `_t'1` of `lean_int8_to_int` to `lean_int32_to_int`. -/
  resultTemporary : Clight.Ident
  /-- The result of the big slow path: `_t'3` of `lean_int_neg`, `_t'4` of the binary
  functions. -/
  callTemporary : Clight.Ident
  /-- The result of `lean_is_scalar(a)` (`_t'4` of `lean_int_neg`) or of `lean_is_scalar(a1)`
  (`_t'5` of the binary functions). -/
  firstScalarTemporary : Clight.Ident
  /-- `_t'6` of the binary functions: the value of the `&&`. -/
  scalarsTemporary : Clight.Ident
  /-- `_t'7` of the binary functions: the result of `lean_is_scalar(a2)`. -/
  secondScalarTemporary : Clight.Ident

/-- The binary `Int` operations of `lean.h` with a fast path on two tagged words. -/
inductive Operation
  | add
  | sub
  | mul
  deriving DecidableEq, Repr

/-- The operation of `int64_t` of the fast path. -/
def Operation.binary : Operation → Clight.BinaryOperation
  | .add => .add
  | .sub => .sub
  | .mul => .mul

/-- The Lean operation on `Int`. -/
def Operation.apply : Operation → Int → Int → Int
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)

/-- The operation on the `int64_t` words of the fast path (wrapping, as CompCert's `Int64.add`,
`Int64.sub` and `Int64.mul`). -/
def Operation.word : Operation → UInt64 → UInt64 → UInt64
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)

/-- The C symbol: `lean_int_add`, `lean_int_sub` or `lean_int_mul`. -/
def Operation.symbol : Operation → String
  | .add => "lean_int_add"
  | .sub => "lean_int_sub"
  | .mul => "lean_int_mul"

/-- The C symbol of the big slow path: `lean_int_big_add`, `lean_int_big_sub` or
`lean_int_big_mul`. -/
def Operation.bigName : Operation → String
  | .add => "lean_int_big_add"
  | .sub => "lean_int_big_sub"
  | .mul => "lean_int_big_mul"

/-- `int64_t (lean_object *)`, the type of `lean_scalar_to_int64`. -/
def scalarToInt64Type (pointer : Clight.CType) : Clight.CType :=
  .function [pointer] signedLongType Clight.defaultCallingConvention

/-- `lean_object * (int64_t)`, the type of `lean_int64_to_int` and of `lean_big_int64_to_int`. -/
def int64ToIntType (pointer : Clight.CType) : Clight.CType :=
  .function [signedLongType] pointer Clight.defaultCallingConvention

/-- `lean_object * (lean_object *)`, the type of `lean_int_big_neg`. -/
def unaryType (pointer : Clight.CType) : Clight.CType :=
  .function [pointer] pointer Clight.defaultCallingConvention

/-- `INT_MIN`, the `int` expression `-2147483647 - 1`. -/
def intMinimum : Clight.Expr :=
  .binary .sub (.unary .neg NatToIntClight.intMaximum signedIntType)
    (.constInt (UInt32.ofNat 1) signedIntType) signedIntType

/-- `temporary = bound`, at `LEAN_MIN_SMALL_INT` or `LEAN_MAX_SMALL_INT`: `(int)bound` when
`sizeof(void *) == 8`, otherwise `(int)(bound >> 1)`. -/
def boundStatement (temporary : Clight.Ident) (bound : Clight.Expr) : Clight.Statement :=
  .ifThenElse NatCompareClight.wordSizeTest
    (Clight.Statement.makeSeq [.setTemp temporary (.cast bound signedIntType)])
    (Clight.Statement.makeSeq [.setTemp temporary
      (.cast (.binary .shiftRight bound (.constInt (UInt32.ofNat 1) signedIntType) signedIntType)
        signedIntType)])

/-- `return result;` after the call `call`, which stores its result in `result`: a `makeseq` of
the call before the `return`. -/
def returnCall (pointer : Clight.CType) (result : Clight.Ident) (callee : Clight.Expr)
    (arguments : List Clight.Expr) : Clight.Statement :=
  .sequence (Clight.Statement.makeSeq [.call (some result) callee arguments])
    (.return (some (.tempVariable result pointer)))

/-- The body of `lean_int64_to_int` over the read `n` of its parameter. -/
def int64ToIntStatement (pointer : Clight.CType) (ids : Identifiers) (n : Clight.Expr) :
    Clight.Statement :=
  .sequence
    (Clight.Statement.makeSeq [
      boundStatement ids.minimumTemporary intMinimum,
      .ifThenElse
        (.binary .lessEqual (.tempVariable ids.minimumTemporary signedIntType) n signedIntType)
        (Clight.Statement.makeSeq [
          boundStatement ids.maximumTemporary NatToIntClight.intMaximum,
          .setTemp ids.bothTemporary
            (.cast (.binary .lessEqual n (.tempVariable ids.maximumTemporary signedIntType)
              signedIntType) boolType)])
        (.setTemp ids.bothTemporary ScalarClight.zero)])
    (.ifThenElse (.tempVariable ids.bothTemporary signedIntType)
      (returnCall pointer ids.boxTemporary (.variable ids.box (NatToIntClight.bigType pointer))
        [.cast (.cast n signedIntType) uint32Type])
      (returnCall pointer ids.bigTemporary
        (.variable ids.bigInt64ToInt (int64ToIntType pointer)) [n]))

/-- `lean_obj_res lean_int64_to_int(int64_t n)` before `SimplLocals`: `n` lives in memory. -/
def clight1Int64ToIntFunction (pointer : Clight.CType) (ids : Identifiers) :
    Clight.Function where
  returnType := pointer
  callingConvention := Clight.defaultCallingConvention
  parameters := [(ids.value, signedLongType)]
  variables := []
  temporaries := [(ids.maximumTemporary, signedIntType), (ids.bothTemporary, signedIntType),
    (ids.minimumTemporary, signedIntType), (ids.bigTemporary, pointer),
    (ids.boxTemporary, pointer)]
  body := int64ToIntStatement pointer ids (.variable ids.value signedLongType)

/-- `lean_scalar_to_int64(argument)` into `temporary`. -/
def scalarToInt64Call (pointer : Clight.CType) (ids : Identifiers) (temporary : Clight.Ident)
    (argument : Clight.Expr) : Clight.Statement :=
  .call (some temporary) (.variable ids.scalarToInt64 (scalarToInt64Type pointer)) [argument]

/-- `lean_int64_to_int(value)` into the result temporary. -/
def int64ToIntCall (pointer : Clight.CType) (ids : Identifiers) (value : Clight.Expr) :
    Clight.Statement :=
  .call (some ids.resultTemporary) (.variable ids.int64ToInt (int64ToIntType pointer)) [value]

/-- The body of `lean_int_neg` over the read `a` of its parameter, with the slow path `big`
(`lean_int_big_neg`). -/
def negStatement (pointer : Clight.CType) (ids : Identifiers) (big : Clight.Ident)
    (a : Clight.Expr) : Clight.Statement :=
  .sequence
    (Clight.Statement.makeSeq
      [NatCompareClight.isScalarCall pointer ids.isScalar ids.firstScalarTemporary a])
    (.ifThenElse (.tempVariable ids.firstScalarTemporary uint8Type)
      (.sequence
        (Clight.Statement.makeSeq [
          scalarToInt64Call pointer ids ids.firstLongTemporary a,
          int64ToIntCall pointer ids
            (.unary .neg (.tempVariable ids.firstLongTemporary signedLongType) signedLongType)])
        (.return (some (.tempVariable ids.resultTemporary pointer))))
      (returnCall pointer ids.callTemporary (.variable big (unaryType pointer)) [a]))

/-- `lean_obj_res lean_int_neg(b_lean_obj_arg a)` before `SimplLocals`, with the slow path
`big`. -/
def clight1IntNegFunction (pointer : Clight.CType) (ids : Identifiers) (big : Clight.Ident) :
    Clight.Function where
  returnType := pointer
  callingConvention := Clight.defaultCallingConvention
  parameters := [(ids.argument, pointer)]
  variables := []
  temporaries := [(ids.firstScalarTemporary, uint8Type), (ids.callTemporary, pointer),
    (ids.resultTemporary, pointer), (ids.firstLongTemporary, signedLongType)]
  body := negStatement pointer ids big (.variable ids.argument pointer)

/-- The body of `lean_int_add`, `lean_int_sub` or `lean_int_mul` (`operation`) over the reads
`a1` and `a2` of its parameters, with the slow path `big`. -/
def binaryStatement (operation : Operation) (pointer : Clight.CType) (ids : Identifiers)
    (big : Clight.Ident) (a1 a2 : Clight.Expr) : Clight.Statement :=
  .sequence
    (Clight.Statement.makeSeq [
      NatCompareClight.isScalarCall pointer ids.isScalar ids.firstScalarTemporary a1,
      .ifThenElse (.tempVariable ids.firstScalarTemporary uint8Type)
        (Clight.Statement.makeSeq [
          NatCompareClight.isScalarCall pointer ids.isScalar ids.secondScalarTemporary a2,
          .setTemp ids.scalarsTemporary
            (.cast (.tempVariable ids.secondScalarTemporary uint8Type) boolType)])
        (.setTemp ids.scalarsTemporary ScalarClight.zero)])
    (.ifThenElse (.tempVariable ids.scalarsTemporary signedIntType)
      (.sequence
        (Clight.Statement.makeSeq [
          scalarToInt64Call pointer ids ids.firstLongTemporary a1,
          scalarToInt64Call pointer ids ids.secondLongTemporary a2,
          int64ToIntCall pointer ids
            (.binary operation.binary (.tempVariable ids.firstLongTemporary signedLongType)
              (.tempVariable ids.secondLongTemporary signedLongType) signedLongType)])
        (.return (some (.tempVariable ids.resultTemporary pointer))))
      (returnCall pointer ids.callTemporary
        (.variable big (NatCompareClight.binaryType pointer pointer)) [a1, a2]))

/-- `lean_obj_res lean_int_add(b_lean_obj_arg a1, b_lean_obj_arg a2)`, `lean_int_sub` or
`lean_int_mul` (`operation`) before `SimplLocals`, with the slow path `big`. -/
def clight1IntBinaryFunction (operation : Operation) (pointer : Clight.CType) (ids : Identifiers)
    (big : Clight.Ident) : Clight.Function where
  returnType := pointer
  callingConvention := Clight.defaultCallingConvention
  parameters := [(ids.first, pointer), (ids.second, pointer)]
  variables := []
  temporaries := [(ids.secondScalarTemporary, uint8Type), (ids.scalarsTemporary, signedIntType),
    (ids.firstScalarTemporary, uint8Type), (ids.callTemporary, pointer),
    (ids.resultTemporary, pointer), (ids.secondLongTemporary, signedLongType),
    (ids.firstLongTemporary, signedLongType)]
  body := binaryStatement operation pointer ids big (.variable ids.first pointer)
    (.variable ids.second pointer)

/-- The signed integer types whose `lean_intN_to_int` (lean.h:2394, 2535, 2675) converts through
`lean_int64_to_int`: `int8_t`, `int16_t` and `int32_t`, whose values are small `Int`s. -/
inductive Signed
  | int8
  | int16
  | int32
  deriving Repr

/-- The `OfNatClight.Kind` of a signed type: the unsigned type of the same width, whose
`OfNatClight.Kind.signedType` is the signed one. -/
def Signed.kind : Signed → OfNatClight.Kind
  | .int8 => .uint8
  | .int16 => .uint16
  | .int32 => .uint32

/-- The C symbol of the conversion of a signed type to `Int`. -/
def Signed.symbol : Signed → String
  | .int8 => "lean_int8_to_int"
  | .int16 => "lean_int16_to_int"
  | .int32 => "lean_int32_to_int"

/-- The three signed types, `int8_t` first. -/
def Signed.all : List Signed := [.int8, .int16, .int32]

/-- The C name of the local `arg` of `lean_int8_to_int` to `lean_int32_to_int`. -/
def toIntVariableName : String := "arg"

/-- The Clight1 function `lean_intN_to_int` of `signed` (lean.h:2394-2397, 2535-2538, 2675-2678)
at the object pointer `pointer`, `ids` and the local `arg`: the parameter `a`
(`ids.argument`) of the unsigned type of the width, the local `arg` of the signed type, which
gets `(intN_t)a`, and the result `_t'1` (`resultTemporary`) of `lean_int64_to_int((int64_t)arg)`,
returned (`returnCall`). -/
def clight1IntToIntFunction (signed : Signed) (pointer : Clight.CType) (ids : Identifiers)
    (arg : Clight.Ident) : Clight.Function where
  returnType := pointer
  callingConvention := Clight.defaultCallingConvention
  parameters := [(ids.argument, signed.kind.width.type)]
  variables := [(arg, signed.kind.signedType)]
  temporaries := [(ids.resultTemporary, pointer)]
  body := .sequence
    (Clight.Statement.makeSeq [.assign (.variable arg signed.kind.signedType)
      (.cast (.variable ids.argument signed.kind.width.type) signed.kind.signedType)])
    (returnCall pointer ids.resultTemporary (.variable ids.int64ToInt (int64ToIntType pointer))
      [.cast (.variable arg signed.kind.signedType) signedLongType])

/-- The C symbol of `lean_int64_to_int`. -/
def int64ToIntName : String := "lean_int64_to_int"

/-- The C symbol of `lean_int_neg`. -/
def negName : String := "lean_int_neg"

/-- The C symbol of `lean_int_big_neg`. -/
def bigNegName : String := "lean_int_big_neg"

/-- The C symbol of `lean_big_int64_to_int` (lean.h:1845). -/
def bigInt64ToIntName : String := "lean_big_int64_to_int"

/-- The identifiers of the eight functions in `context`: those of `NatCompareClight.isScalarName`,
`NatCompareClight.scalarToInt64Name`, `int64ToIntName`, `lean_box` and `bigInt64ToIntName`, of
the parameters `n`, `a`, `a1` and `a2` and of the temporaries `lean_header_temporary_box`,
`lean_header_temporary_big`, `lean_header_temporary_minimum`, `lean_header_temporary_both`,
`lean_header_temporary_maximum`, `lean_header_temporary_first_long`,
`lean_header_temporary_second_long`, `lean_header_temporary_result`,
`lean_header_temporary_call`, `lean_header_temporary_first_scalar`,
`lean_header_temporary_scalars` and `lean_header_temporary_second_scalar`, in the order of the
fields. It fails with `missingIdentifier` when `context` has no identifier for one of these
names. -/
def identifiersIn (context : ToClight.Context) : ToClight.Result Identifiers := do
  let ident := UIntHeaderClight.identifierIn context
  pure ⟨← ident NatCompareClight.isScalarName, ← ident NatCompareClight.scalarToInt64Name,
    ← ident int64ToIntName, ← ident "lean_box", ← ident bigInt64ToIntName, ← ident "n",
    ← ident "a", ← ident "a1", ← ident "a2", ← ident "lean_header_temporary_box",
    ← ident "lean_header_temporary_big", ← ident "lean_header_temporary_minimum",
    ← ident "lean_header_temporary_both", ← ident "lean_header_temporary_maximum",
    ← ident "lean_header_temporary_first_long", ← ident "lean_header_temporary_second_long",
    ← ident "lean_header_temporary_result", ← ident "lean_header_temporary_call",
    ← ident "lean_header_temporary_first_scalar", ← ident "lean_header_temporary_scalars",
    ← ident "lean_header_temporary_second_scalar"⟩

/-- The external function `name` at the parameter types `parameters` and the result
`lean_object *` in `context`, as `ToClight.lowerFunctionDeclaration` lowers its prototype: the
big slow paths `lean_big_int64_to_int`, `lean_int_big_neg`, `lean_int_big_add`,
`lean_int_big_sub` and `lean_int_big_mul`. -/
def bigExternal (context : ToClight.Context) (name : String) (parameters : List Clight.CType) :
    Clight.ExternalFunction :=
  ToClight.externalFunction context name
    (ToClight.externalSignature parameters (ToClight.pointerType context.leanObjectType)
      Clight.defaultCallingConvention)

/-- The four `Int` functions of `lean.h` with a fast path on tagged words: `lean_int_neg` and the
binary operations `lean_int_add`, `lean_int_sub` and `lean_int_mul`. -/
inductive Kind
  | neg
  | binary (operation : Operation)
  deriving DecidableEq, Repr

/-- The four kinds, `lean_int_neg` first. -/
def Kind.all : List Kind := [.neg, .binary .add, .binary .sub, .binary .mul]

/-- The C symbol of a kind. -/
def Kind.symbol : Kind → String
  | .neg => negName
  | .binary operation => operation.symbol

/-- The C symbol of the big slow path of a kind. -/
def Kind.bigName : Kind → String
  | .neg => bigNegName
  | .binary operation => operation.bigName

/-- The parameter types of a kind and of its slow path at the object pointer `pointer`. -/
def Kind.parameters (pointer : Clight.CType) : Kind → List Clight.CType
  | .neg => [pointer]
  | .binary _ => [pointer, pointer]

/-- The Clight1 function of a kind at `pointer`, `ids` and the slow path `big`. -/
def Kind.function (pointer : Clight.CType) (ids : Identifiers) (big : Clight.Ident) :
    Kind → Clight.Function
  | .neg => clight1IntNegFunction pointer ids big
  | .binary operation => clight1IntBinaryFunction operation pointer ids big

/-- The definitions of `kind` in `context`: the external slow path (`bigExternal`) and the Clight1
function `kind.function` over `ids` and `ToClight.pointerType context.leanObjectType`. -/
def kindDefinitions (context : ToClight.Context) (ids : Identifiers) (kind : Kind) :
    ToClight.Result (List (Clight.Ident × Clight.GlobDef)) := do
  let pointer := ToClight.pointerType context.leanObjectType
  let symbol ← UIntHeaderClight.identifierIn context kind.symbol
  let big ← UIntHeaderClight.identifierIn context kind.bigName
  pure [(big, .function (.external (bigExternal context kind.bigName (kind.parameters pointer))
      (kind.parameters pointer) pointer Clight.defaultCallingConvention)),
    (symbol, .function (.internal (kind.function pointer ids big)))]

/-- The table body of `lean_scalar_to_int64` (`OfNatClight.scalarToInt64Definition`) in
`context` when `scalarToInt64`, none otherwise. -/
def scalarToInt64Definitions (context : ToClight.Context) (scalarToInt64 : Bool) :
    ToClight.Result (List (Clight.Ident × Clight.GlobDef)) :=
  if scalarToInt64 then
    (fun body => [body]) <$>
      UIntHeaderClight.headerDefinition context OfNatClight.scalarToInt64Definition
  else pure []

/-- The definitions of the kinds `selected` in `context`: none when `selected` is empty;
otherwise the adapted external `lean_is_scalar` (`AdaptedHeader.isScalarFundef`) when
`isScalar`, `scalarToInt64Definitions`, the external `lean_big_int64_to_int` and the Clight1
`lean_int64_to_int` (`clight1Int64ToIntFunction`) when `int64ToInt`, then `kindDefinitions` of
each kind in order, over `identifiersIn context`. -/
def definitionsIn (context : ToClight.Context) :
    List Kind → Bool → Bool → Bool → ToClight.Result (List (Clight.Ident × Clight.GlobDef))
  | [], _, _, _ => pure []
  | selected@(_ :: _), isScalar, scalarToInt64, int64ToInt => do
    let ids ← identifiersIn context
    let scalarToInt64Body ← scalarToInt64Definitions context scalarToInt64
    let definitions ← selected.mapM (kindDefinitions context ids)
    let pointer := ToClight.pointerType context.leanObjectType
    pure ((if isScalar then [(ids.isScalar, .function (AdaptedHeader.isScalarFundef pointer))]
        else []) ++ scalarToInt64Body ++
      (if int64ToInt then
        [(ids.bigInt64ToInt, .function (.external
            (bigExternal context bigInt64ToIntName [signedLongType]) [signedLongType] pointer
            Clight.defaultCallingConvention)),
          (ids.int64ToInt, .function (.internal (clight1Int64ToIntFunction pointer ids)))]
        else []) ++ definitions.flatten)

/-- The C symbols that `definitionsIn` defines for `selected` and the flags: none when
`selected` is empty; otherwise `lean_is_scalar` when `isScalar`, `lean_scalar_to_int64` when
`scalarToInt64`, `lean_big_int64_to_int` and `lean_int64_to_int` when `int64ToInt`, then the slow
path and the symbol of each kind. -/
def symbolsOf : List Kind → Bool → Bool → Bool → List String
  | [], _, _, _ => []
  | selected@(_ :: _), isScalar, scalarToInt64, int64ToInt =>
    (if isScalar then [NatCompareClight.isScalarName] else []) ++
      (if scalarToInt64 then [NatCompareClight.scalarToInt64Name] else []) ++
      (if int64ToInt then [bigInt64ToIntName, int64ToIntName] else []) ++
      selected.flatMap fun kind => [kind.bigName, kind.symbol]

/-- The definition of the conversion `lean_intN_to_int` of `signed` in `context`: the Clight1
function `clight1IntToIntFunction` over `ToClight.pointerType context.leanObjectType`, `ids` and the
local `arg` (`toIntVariableName`). -/
def toIntDefinition (context : ToClight.Context) (ids : Identifiers) (signed : Signed) :
    ToClight.Result (Clight.Ident × Clight.GlobDef) := do
  let symbol ← UIntHeaderClight.identifierIn context signed.symbol
  let arg ← UIntHeaderClight.identifierIn context toIntVariableName
  pure (symbol, .function (.internal
    (clight1IntToIntFunction signed (ToClight.pointerType context.leanObjectType) ids arg)))

/-- The definitions of the conversions `selected` in `context`: none when `selected` is empty;
otherwise the external `lean_big_int64_to_int` and the Clight1 `lean_int64_to_int`
(`clight1Int64ToIntFunction`) when `int64ToInt`, then `toIntDefinition` of each conversion in
order, over `identifiersIn context`. -/
def toIntDefinitionsIn (context : ToClight.Context) :
    List Signed → Bool → ToClight.Result (List (Clight.Ident × Clight.GlobDef))
  | [], _ => pure []
  | selected@(_ :: _), int64ToInt => do
    let ids ← identifiersIn context
    let definitions ← selected.mapM (toIntDefinition context ids)
    let pointer := ToClight.pointerType context.leanObjectType
    pure ((if int64ToInt then
        [(ids.bigInt64ToInt, .function (.external
            (bigExternal context bigInt64ToIntName [signedLongType]) [signedLongType] pointer
            Clight.defaultCallingConvention)),
          (ids.int64ToInt, .function (.internal (clight1Int64ToIntFunction pointer ids)))]
        else []) ++ definitions)

/-- The C symbols that `toIntDefinitionsIn` defines for `selected` and the flag: none when
`selected` is empty; otherwise `lean_big_int64_to_int` and `lean_int64_to_int` when
`int64ToInt`, then the symbol of each conversion. -/
def toIntSymbolsOf : List Signed → Bool → List String
  | [], _ => []
  | selected@(_ :: _), int64ToInt =>
    (if int64ToInt then [bigInt64ToIntName, int64ToIntName] else []) ++
      selected.map (·.symbol)

end LeanCodegen.EmitC.IntArithClight
