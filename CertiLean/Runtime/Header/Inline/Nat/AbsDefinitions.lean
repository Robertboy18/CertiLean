/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Inline.IntArithDefinitions

/-!
# The Clight bodies of `lean_int_to_nat` and `lean_nat_abs`

`lean_nat_abs` (lean.h:2213-2220, Lean 4.37.0) is the function behind the extern `Int.natAbs`;
it calls `lean_int_to_nat` (lean.h:2204-2211):

    static inline lean_obj_res lean_int_to_nat(lean_obj_arg a) {
        assert(!lean_int_lt(a, lean_box(0)));
        if (lean_is_scalar(a)) {
            return a;
        } else {
            return lean_big_int_to_nat(a);
        }
    }

    static inline lean_obj_res lean_nat_abs(b_lean_obj_arg i) {
        if (lean_int_lt(i, lean_box(0))) {
            return lean_int_to_nat(lean_int_neg(i));
        } else {
            lean_inc(i);
            return lean_int_to_nat(i);
        }
    }

The `assert` is empty, as `lean.h` defines it under `NDEBUG` (lean.h:88-95). This module holds
definitions only:

* `toNatFunction`: `lean_int_to_nat` before `SimplLocals` (the parameter `a` lives in memory),
  which returns a scalar `a` itself and calls the external `lean_big_int_to_nat` (lean.h:2203) on
  every other argument;
* `function`: `lean_nat_abs` before `SimplLocals`, which calls `lean_int_lt` at `lean_box(0)`,
  then `lean_int_to_nat` of `lean_int_neg(i)` on a negative `i`, and otherwise `lean_inc(i)` and
  `lean_int_to_nat(i)`: on a nonnegative `i` the call consumes the reference that `lean_inc` adds;
* `definitionsIn`: the global definitions of the two functions with the external
  `lean_big_int_to_nat`.

`SimplExpr` translates the two branches of an `if` before its condition, so in `lean_int_to_nat`
`_t'1` (`bigTemporary`) holds the result of `lean_big_int_to_nat` and `_t'2`
(`isScalarTemporary`) that of `lean_is_scalar(a)`, and in `lean_nat_abs` `_t'1`
(`negTemporary`) holds `lean_int_neg(i)`, `_t'2` (`negatedTemporary`) and `_t'3`
(`keptTemporary`) the results of the two calls of `lean_int_to_nat`, `_t'4` (`zeroTemporary`)
`lean_box(0)` and `_t'5` (`lessTemporary`) the result of `lean_int_lt`. The `skip`s of
`SimplExpr`'s `makeseq` are kept (`Clight.Statement.makeSeq`).
-/

@[expose] public section

namespace CertiLean.EmitC.NatAbsClight

open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EmitC.IntArithClight (unaryType)
open CertiLean.EmitC.OfNatClight (decType)

export CertiLean.EmitC.ScalarClight (boolType signedIntType uint8Type uint64Type)

/-- The identifiers of `lean_int_to_nat` and `lean_nat_abs`, of the functions they call, of their
parameters and of their temporaries. -/
structure Identifiers where
  /-- `lean_is_scalar`. -/
  isScalar : Clight.Ident
  /-- `lean_box`. -/
  box : Clight.Ident
  /-- `lean_inc`. -/
  inc : Clight.Ident
  /-- `lean_int_lt`. -/
  intLt : Clight.Ident
  /-- `lean_int_neg`. -/
  intNeg : Clight.Ident
  /-- `lean_int_to_nat`. -/
  toNat : Clight.Ident
  /-- `lean_big_int_to_nat`. -/
  big : Clight.Ident
  /-- The parameter `a` of `lean_int_to_nat`. -/
  toNatArgument : Clight.Ident
  /-- The parameter `i` of `lean_nat_abs`. -/
  argument : Clight.Ident
  /-- `_t'1` of `lean_int_to_nat`: the result of `lean_big_int_to_nat(a)`. -/
  bigTemporary : Clight.Ident
  /-- `_t'2` of `lean_int_to_nat`: the result of `lean_is_scalar(a)`. -/
  isScalarTemporary : Clight.Ident
  /-- `_t'1` of `lean_nat_abs`: the result of `lean_int_neg(i)`. -/
  negTemporary : Clight.Ident
  /-- `_t'2` of `lean_nat_abs`: the result of `lean_int_to_nat(_t'1)`. -/
  negatedTemporary : Clight.Ident
  /-- `_t'3` of `lean_nat_abs`: the result of `lean_int_to_nat(i)`. -/
  keptTemporary : Clight.Ident
  /-- `_t'4` of `lean_nat_abs`: the result of `lean_box(0)`. -/
  zeroTemporary : Clight.Ident
  /-- `_t'5` of `lean_nat_abs`: the result of `lean_int_lt(i, _t'4)`. -/
  lessTemporary : Clight.Ident

/-- The external `lean_big_int_to_nat` at `lean_object * (lean_object *)`. -/
def bigFundef (pointer : Clight.CType) (big : Clight.ExternalFunction) : Clight.Fundef :=
  .external big [pointer] pointer Clight.defaultCallingConvention

/-- The body of `lean_int_to_nat` over the read `a` of its parameter. -/
def toNatStatement (pointer : Clight.CType) (ids : Identifiers) (a : Clight.Expr) :
    Clight.Statement :=
  .sequence
    (Clight.Statement.makeSeq [
      NatCompareClight.isScalarCall pointer ids.isScalar ids.isScalarTemporary a])
    (.ifThenElse (.tempVariable ids.isScalarTemporary uint8Type)
      (NatToIntClight.returnArgument a)
      (IntArithClight.returnCall pointer ids.bigTemporary
        (.variable ids.big (unaryType pointer)) [a]))

/-- `lean_obj_res lean_int_to_nat(lean_obj_arg a)` before `SimplLocals`: the body reads `a` from
memory. -/
def toNatFunction (pointer : Clight.CType) (ids : Identifiers) : Clight.Function where
  returnType := pointer
  callingConvention := Clight.defaultCallingConvention
  parameters := [(ids.toNatArgument, pointer)]
  variables := []
  temporaries := [(ids.isScalarTemporary, uint8Type), (ids.bigTemporary, pointer)]
  body := toNatStatement pointer ids (.variable ids.toNatArgument pointer)

/-- The body of `lean_nat_abs` over the read `i` of its parameter: `_t'4 = lean_box(0)` and
`_t'5 = lean_int_lt(i, _t'4)`, then `return lean_int_to_nat(lean_int_neg(i));` when `_t'5` holds
and `lean_inc(i); return lean_int_to_nat(i);` otherwise. -/
def statement (pointer : Clight.CType) (ids : Identifiers) (i : Clight.Expr) :
    Clight.Statement :=
  .sequence
    (Clight.Statement.makeSeq [
      .call (some ids.zeroTemporary) (.variable ids.box (NatToIntClight.bigType pointer))
        [ScalarClight.zero],
      .call (some ids.lessTemporary)
        (.variable ids.intLt (NatCompareClight.binaryType pointer boolType))
        [i, .tempVariable ids.zeroTemporary pointer]])
    (.ifThenElse (.tempVariable ids.lessTemporary boolType)
      (.sequence
        (Clight.Statement.makeSeq [
          .call (some ids.negTemporary) (.variable ids.intNeg (unaryType pointer)) [i]])
        (IntArithClight.returnCall pointer ids.negatedTemporary
          (.variable ids.toNat (unaryType pointer)) [.tempVariable ids.negTemporary pointer]))
      (.sequence
        (Clight.Statement.makeSeq [.call none (.variable ids.inc (decType pointer)) [i]])
        (IntArithClight.returnCall pointer ids.keptTemporary
          (.variable ids.toNat (unaryType pointer)) [i])))

/-- `lean_obj_res lean_nat_abs(b_lean_obj_arg i)` before `SimplLocals`: the body reads `i` from
memory. The temporaries are listed newest first. -/
def function (pointer : Clight.CType) (ids : Identifiers) : Clight.Function where
  returnType := pointer
  callingConvention := Clight.defaultCallingConvention
  parameters := [(ids.argument, pointer)]
  variables := []
  temporaries := [(ids.lessTemporary, boolType), (ids.zeroTemporary, pointer),
    (ids.keptTemporary, pointer), (ids.negatedTemporary, pointer), (ids.negTemporary, pointer)]
  body := statement pointer ids (.variable ids.argument pointer)

/-- Before `SimplLocals`, the body of `lean_nat_abs` reads `i` from memory and calls
`lean_int_to_nat` on both branches. -/
theorem function_body (pointer : Clight.CType) (ids : Identifiers) :
    (function pointer ids).body = statement pointer ids (.variable ids.argument pointer) :=
  rfl

/-- Before `SimplLocals`, the body of `lean_int_to_nat` reads `a` from memory. -/
theorem toNatFunction_body (pointer : Clight.CType) (ids : Identifiers) :
    (toNatFunction pointer ids).body =
      toNatStatement pointer ids (.variable ids.toNatArgument pointer) :=
  rfl

/-- The C symbol of `lean_nat_abs`. -/
def symbol : String := "lean_nat_abs"

/-- The C symbol of `lean_int_to_nat`. -/
def toNatName : String := "lean_int_to_nat"

/-- The C symbol of `lean_big_int_to_nat` (lean.h:2203). -/
def bigName : String := "lean_big_int_to_nat"

/-- The names by which the lowering selects the bodies of the functions that `lean_nat_abs` calls
and whose definitions other tables give: the `dec` wrapper `lean_int_dec_lt` of the comparison
`lean_int_lt` (`NatCompareClight.comparisons`, selected by its `dec` wrapper), then
`lean_int_neg` (`IntArithClight.negName`). -/
def calleeNames : List String := ["lean_int_dec_lt", IntArithClight.negName]

/-- The identifiers of `lean_int_to_nat` and `lean_nat_abs` in `context`: those of
`NatCompareClight.isScalarName`, `lean_box`, `lean_inc`, `lean_int_lt`, `IntArithClight.negName`,
`toNatName` and `bigName`, of the parameters `a` and `i` and of the temporaries
`lean_header_temporary_big`, `lean_header_temporary_is_scalar`, `lean_header_temporary_neg`,
`lean_header_temporary_negated`, `lean_header_temporary_kept`, `lean_header_temporary_zero` and
`lean_header_temporary_less`, in the order of the fields. It fails with `missingIdentifier` when
`context` has no identifier for one of these names. -/
def identifiersIn (context : ToClight.Context) : ToClight.Result Identifiers := do
  let ident := UIntHeaderClight.identifierIn context
  pure ⟨← ident NatCompareClight.isScalarName, ← ident "lean_box", ← ident "lean_inc",
    ← ident "lean_int_lt", ← ident IntArithClight.negName, ← ident toNatName, ← ident bigName,
    ← ident "a", ← ident "i", ← ident "lean_header_temporary_big",
    ← ident "lean_header_temporary_is_scalar", ← ident "lean_header_temporary_neg",
    ← ident "lean_header_temporary_negated", ← ident "lean_header_temporary_kept",
    ← ident "lean_header_temporary_zero", ← ident "lean_header_temporary_less"⟩

/-- The external `lean_big_int_to_nat` at `lean_object * (lean_object *)` in `context`, as
`ToClight.lowerFunctionDeclaration` lowers its prototype. -/
def bigExternal (context : ToClight.Context) : Clight.ExternalFunction :=
  ToClight.externalFunction context bigName
    (ToClight.externalSignature [ToClight.pointerType context.leanObjectType]
      (ToClight.pointerType context.leanObjectType) Clight.defaultCallingConvention)

/-- The definitions of `lean_nat_abs` in `context`: the external `lean_big_int_to_nat`
(`bigExternal`), the Clight1 `lean_int_to_nat` (`toNatFunction`), then the Clight1
`lean_nat_abs` (`function`), at the identifiers of `identifiersIn context`. -/
def definitionsIn (context : ToClight.Context) :
    ToClight.Result (List (Clight.Ident × Clight.GlobDef)) := do
  let pointer := ToClight.pointerType context.leanObjectType
  let ids ← identifiersIn context
  let natAbs ← UIntHeaderClight.identifierIn context symbol
  pure [(ids.big, .function (.external (bigExternal context) [pointer] pointer
      Clight.defaultCallingConvention)),
    (ids.toNat, .function (.internal (toNatFunction pointer ids))),
    (natAbs, .function (.internal (function pointer ids)))]

end CertiLean.EmitC.NatAbsClight
