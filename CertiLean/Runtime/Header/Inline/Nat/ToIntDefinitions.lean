/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Inline.Nat.CompareDefinitions

/-!
# The Clight body of `lean_nat_to_int`

The CompCert 3.18 Clight of the Lean 4.37.0 runtime-header function `lean_nat_to_int`
(lean.h:1977-1987), behind the extern `Int.ofNat`, with `LEAN_MAX_SMALL_INT`
(lean.h:1923) expanded as CompCert preprocesses it. `lean_nat_to_int(a)` consumes `a`: if
`lean_is_scalar(a)`, it reads `v = lean_unbox(a)` and returns `a` when `v <= LEAN_MAX_SMALL_INT`,
otherwise the result of the external `lean_big_size_t_to_int(v)`; if `a` is not a scalar, it
returns `a`. This module holds definitions only; `Runtime.Header.NatToInt` states their
executions.

* `natToIntStatement`: the body over the reads of the parameter `a` and of the local `v` and
  over the statement that stores `lean_unbox(a)` into `v`;
* `clight1NatToIntFunction`: the function before `SimplLocals`, where `a` and `v` live in
  memory (`.variable`) and the store is an assignment;
* `bigFundef`: the external `lean_big_size_t_to_int` at `lean_object * (size_t)`, and
  `bigExternal context` its external function as `ToClight` lowers its prototype;
* `identifiersIn context`: the identifiers of the C names of `lean_nat_to_int` in a lowering
  context, at which `ToClight.ofNatDefinitions` defines the function.

`SimplExpr` translates the two branches of an `if` before its condition, so `_t'1`
(`unboxTemporary`) holds `lean_unbox(a)`, `_t'2` (`bigTemporary`) the result of
`lean_big_size_t_to_int`, `_t'3` (`boundTemporary`) the `int` value of the conditional
`LEAN_MAX_SMALL_INT` and `_t'4` (`isScalarTemporary`) the result of `lean_is_scalar(a)`. The
test `v <= _t'3` compares a `size_t` with an `int`, so CompCert converts the bound to `size_t`.
The `skip`s of `SimplExpr`'s `makeseq`, which the exporters do not print, are kept
(`Clight.Statement.makeSeq`). The function calls the header's `lean_unbox` and the adapted
`lean_is_scalar` (`AdaptedHeader.isScalarFundef`) at the types of
`NatCompareClight.unboxType` and `NatCompareClight.isScalarType`.
-/

@[expose] public section

namespace CertiLean.EmitC.NatToIntClight

open CertiLean.CompCert.V318
open CertiLean.EmitC

export CertiLean.EmitC.ScalarClight (signedIntType uint8Type uint64Type)

/-- The identifiers of `lean_nat_to_int` and of the functions it calls. -/
structure Identifiers where
  /-- `lean_is_scalar`. -/
  isScalar : Clight.Ident
  /-- `lean_unbox`, which the header defines or declares. -/
  unbox : Clight.Ident
  /-- `lean_big_size_t_to_int`. -/
  big : Clight.Ident
  /-- The parameter `a`. -/
  argument : Clight.Ident
  /-- The local `v`. -/
  value : Clight.Ident
  /-- `_t'1`: the result of `lean_unbox(a)`. -/
  unboxTemporary : Clight.Ident
  /-- `_t'2`: the result of `lean_big_size_t_to_int(v)`. -/
  bigTemporary : Clight.Ident
  /-- `_t'3`: the `int` value of `LEAN_MAX_SMALL_INT`. -/
  boundTemporary : Clight.Ident
  /-- `_t'4`: the result of `lean_is_scalar(a)`. -/
  isScalarTemporary : Clight.Ident

/-- Neither the parameter nor the local is a temporary, and they differ. -/
structure Identifiers.Separated (ids : Identifiers) : Prop where
  argument_ne_value : ids.argument ≠ ids.value
  argument_ne_unboxTemporary : ids.argument ≠ ids.unboxTemporary
  argument_ne_bigTemporary : ids.argument ≠ ids.bigTemporary
  argument_ne_boundTemporary : ids.argument ≠ ids.boundTemporary
  argument_ne_isScalarTemporary : ids.argument ≠ ids.isScalarTemporary
  value_ne_unboxTemporary : ids.value ≠ ids.unboxTemporary
  value_ne_bigTemporary : ids.value ≠ ids.bigTemporary
  value_ne_boundTemporary : ids.value ≠ ids.boundTemporary
  value_ne_isScalarTemporary : ids.value ≠ ids.isScalarTemporary

/-- `lean_object * (size_t)`, the type of `lean_big_size_t_to_int` and of `lean_box`. -/
def bigType (pointer : Clight.CType) : Clight.CType :=
  .function [uint64Type] pointer Clight.defaultCallingConvention

/-- The external `lean_big_size_t_to_int` at `lean_object * (size_t)`. -/
def bigFundef (pointer : Clight.CType) (big : Clight.ExternalFunction) : Clight.Fundef :=
  .external big [uint64Type] pointer Clight.defaultCallingConvention

/-- `INT_MAX`, the `int` constant `2147483647`. -/
def intMaximum : Clight.Expr :=
  .constInt (UInt32.ofNat 2147483647) signedIntType

/-- `_t'3 = LEAN_MAX_SMALL_INT`: `(int)2147483647` when `sizeof(void *) == 8`, otherwise
`(int)(2147483647 >> 1)`, a `makeseq` of the conditional. -/
def boundStatement (ids : Identifiers) : Clight.Statement :=
  Clight.Statement.makeSeq [
    .ifThenElse NatCompareClight.wordSizeTest
      (Clight.Statement.makeSeq [.setTemp ids.boundTemporary (.cast intMaximum signedIntType)])
      (Clight.Statement.makeSeq [.setTemp ids.boundTemporary
        (.cast (.binary .shiftRight intMaximum (.constInt (UInt32.ofNat 1) signedIntType)
          signedIntType) signedIntType)])]

/-- `return argument;`, a `makeseq` of no statement before the `return`. -/
def returnArgument (argument : Clight.Expr) : Clight.Statement :=
  .sequence (Clight.Statement.makeSeq []) (.return (some argument))

/-- The body of `lean_nat_to_int` over the read `argument` of `a`, the read `value` of `v` and
the statement `store` of `v = _t'1`. -/
def natToIntStatement (pointer : Clight.CType) (ids : Identifiers)
    (argument value : Clight.Expr) (store : Clight.Statement) : Clight.Statement :=
  .sequence
    (Clight.Statement.makeSeq [
      .call (some ids.isScalarTemporary)
        (.variable ids.isScalar (NatCompareClight.isScalarType pointer)) [argument]])
    (.ifThenElse (.tempVariable ids.isScalarTemporary uint8Type)
      (.sequence
        (Clight.Statement.makeSeq [
          .call (some ids.unboxTemporary)
            (.variable ids.unbox (NatCompareClight.unboxType pointer)) [argument],
          store])
        (.sequence (boundStatement ids)
          (.ifThenElse
            (.binary .lessEqual value (.tempVariable ids.boundTemporary signedIntType)
              signedIntType)
            (returnArgument argument)
            (.sequence
              (Clight.Statement.makeSeq [
                .call (some ids.bigTemporary) (.variable ids.big (bigType pointer)) [value]])
              (.return (some (.tempVariable ids.bigTemporary pointer)))))))
      (returnArgument argument))

/-- The temporaries of `lean_nat_to_int` after `SimplLocals`, newest first, as in `fn_temps`,
after the lifted local `v`. -/
def temporaries (pointer : Clight.CType) (ids : Identifiers) :
    List (Clight.Ident × Clight.CType) :=
  [(ids.isScalarTemporary, uint8Type), (ids.boundTemporary, signedIntType),
    (ids.bigTemporary, pointer), (ids.unboxTemporary, uint64Type)]

/-- `lean_obj_res lean_nat_to_int(lean_obj_arg a)` before `SimplLocals`: `v` is a local variable,
the body reads `a` and `v` from memory and assigns `v`. -/
def clight1NatToIntFunction (pointer : Clight.CType) (ids : Identifiers) :
    Clight.Function where
  returnType := pointer
  callingConvention := Clight.defaultCallingConvention
  parameters := [(ids.argument, pointer)]
  variables := [(ids.value, uint64Type)]
  temporaries := temporaries pointer ids
  body := natToIntStatement pointer ids (.variable ids.argument pointer)
    (.variable ids.value uint64Type)
    (.assign (.variable ids.value uint64Type) (.tempVariable ids.unboxTemporary uint64Type))

/-- Before `SimplLocals`, the body reads `a` and `v` from memory and assigns `v`. -/
theorem clight1NatToIntFunction_body (pointer : Clight.CType) (ids : Identifiers) :
    (clight1NatToIntFunction pointer ids).body =
      natToIntStatement pointer ids (.variable ids.argument pointer)
        (.variable ids.value uint64Type)
        (.assign (.variable ids.value uint64Type)
          (.tempVariable ids.unboxTemporary uint64Type)) :=
  rfl

/-- The C symbol of `lean_nat_to_int`. -/
def symbol : String := "lean_nat_to_int"

/-- The C symbol of `lean_big_size_t_to_int` (lean.h:1942). -/
def bigName : String := "lean_big_size_t_to_int"

/-- The identifiers of `lean_nat_to_int` in `context`: those of `NatCompareClight.isScalarName`,
`NatCompareClight.unboxName` and `bigName`, of the parameter `a`, of the local `v` and of the
temporaries `_t'1` to `_t'4` (`lean_header_temporary_unbox`, `lean_header_temporary_big`,
`lean_header_temporary_bound` and `lean_header_temporary_is_scalar`), in the order of the fields.
It fails with `missingIdentifier` when `context` has no identifier for one of these names. -/
def identifiersIn (context : ToClight.Context) : ToClight.Result Identifiers := do
  let ident := UIntHeaderClight.identifierIn context
  pure ⟨← ident NatCompareClight.isScalarName, ← ident NatCompareClight.unboxName, ← ident bigName,
    ← ident "a", ← ident "v", ← ident "lean_header_temporary_unbox",
    ← ident "lean_header_temporary_big", ← ident "lean_header_temporary_bound",
    ← ident "lean_header_temporary_is_scalar"⟩

/-- The external `lean_big_size_t_to_int` at `lean_object * (size_t)` in `context`, as
`ToClight.lowerFunctionDeclaration` lowers its prototype. -/
def bigExternal (context : ToClight.Context) : Clight.ExternalFunction :=
  ToClight.externalFunction context bigName
    (ToClight.externalSignature [uint64Type] (ToClight.pointerType context.leanObjectType)
      Clight.defaultCallingConvention)

end CertiLean.EmitC.NatToIntClight
