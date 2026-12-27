/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Inline.IntArithDefinitions

/-!
# The Clight body of `lean_nat_sub`

`lean_nat_sub` (lean.h:1738-1749, Lean 4.37.0) is the function behind the extern `Nat.sub`:

    static inline lean_obj_res lean_nat_sub(b_lean_obj_arg a1, b_lean_obj_arg a2) {
        if (LEAN_LIKELY(lean_is_scalar(a1) && lean_is_scalar(a2))) {
            size_t n1 = lean_unbox(a1);
            size_t n2 = lean_unbox(a2);
            if (n1 < n2)
                return lean_box(0);
            else
                return lean_box(n1 - n2);
        } else {
            return lean_nat_big_sub(a1, a2);
        }
    }

`clight1NatSubFunction` is its Clight body before `SimplLocals` (the locals `n1` and `n2` live in
memory), with both paths: the small path on two tagged words and the call of the runtime's
`lean_nat_big_sub` (lean.h:1692) on every other pair. The statement is the one CompCert 3.18's
`clightgen` gives for this C text (the temporaries `_t'1` to `_t'8` in its order), with the locals
kept as variables. `Tactic.Header.NatSub.computes_natSub_small` runs the small path.
-/

@[expose] public section

namespace CertiLean.EmitC.NatSubClight

open CertiLean.CompCert.V318
open CertiLean.EmitC

export CertiLean.EmitC.ScalarClight (boolType signedIntType uint8Type uint64Type)

/-- The identifiers of `lean_nat_sub`, of the functions it calls, of its parameters, locals and
temporaries. -/
structure Identifiers where
  /-- `lean_is_scalar`. -/
  isScalar : Clight.Ident
  /-- `lean_unbox`. -/
  unbox : Clight.Ident
  /-- `lean_box`. -/
  box : Clight.Ident
  /-- `lean_nat_big_sub`. -/
  big : Clight.Ident
  /-- The parameter `a1`. -/
  first : Clight.Ident
  /-- The parameter `a2`. -/
  second : Clight.Ident
  /-- The local `n1`. -/
  firstValue : Clight.Ident
  /-- The local `n2`. -/
  secondValue : Clight.Ident
  /-- `_t'1`: the result of `lean_unbox(a1)`. -/
  firstUnboxTemporary : Clight.Ident
  /-- `_t'2`: the result of `lean_unbox(a2)`. -/
  secondUnboxTemporary : Clight.Ident
  /-- `_t'3`: the result of `lean_box(0)`. -/
  zeroTemporary : Clight.Ident
  /-- `_t'4`: the result of `lean_box(n1 - n2)`. -/
  differenceTemporary : Clight.Ident
  /-- `_t'5`: the result of `lean_nat_big_sub(a1, a2)`. -/
  callTemporary : Clight.Ident
  /-- `_t'6`: the result of `lean_is_scalar(a1)`. -/
  firstScalarTemporary : Clight.Ident
  /-- `_t'7`: the value of the `&&`. -/
  scalarsTemporary : Clight.Ident
  /-- `_t'8`: the result of `lean_is_scalar(a2)`. -/
  secondScalarTemporary : Clight.Ident

/-- `slot = lean_unbox(argument)` through `temporary`. -/
def unboxInto (pointer : Clight.CType) (ids : Identifiers) (temporary slot : Clight.Ident)
    (argument : Clight.Expr) : Clight.Statement :=
  Clight.Statement.makeSeq [
    .call (some temporary) (.variable ids.unbox (NatCompareClight.unboxType pointer)) [argument],
    .assign (.variable slot uint64Type) (.tempVariable temporary uint64Type)]

/-- The body of `lean_nat_sub` over the reads `a1` and `a2` of its parameters. -/
def subStatement (pointer : Clight.CType) (ids : Identifiers) (a1 a2 : Clight.Expr) :
    Clight.Statement :=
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
      (.sequence (unboxInto pointer ids ids.firstUnboxTemporary ids.firstValue a1)
        (.sequence (unboxInto pointer ids ids.secondUnboxTemporary ids.secondValue a2)
          (.sequence (Clight.Statement.makeSeq [])
            (.ifThenElse
              (.binary .less (.variable ids.firstValue uint64Type)
                (.variable ids.secondValue uint64Type) signedIntType)
              (IntArithClight.returnCall pointer ids.zeroTemporary
                (.variable ids.box (NatToIntClight.bigType pointer)) [ScalarClight.zero])
              (IntArithClight.returnCall pointer ids.differenceTemporary
                (.variable ids.box (NatToIntClight.bigType pointer))
                [.binary .sub (.variable ids.firstValue uint64Type)
                  (.variable ids.secondValue uint64Type) uint64Type])))))
      (IntArithClight.returnCall pointer ids.callTemporary
        (.variable ids.big (NatCompareClight.binaryType pointer pointer)) [a1, a2]))

/-- `lean_obj_res lean_nat_sub(b_lean_obj_arg a1, b_lean_obj_arg a2)` before `SimplLocals`: `a1`,
`a2`, `n1` and `n2` live in memory. -/
def clight1NatSubFunction (pointer : Clight.CType) (ids : Identifiers) : Clight.Function where
  returnType := pointer
  callingConvention := Clight.defaultCallingConvention
  parameters := [(ids.first, pointer), (ids.second, pointer)]
  variables := [(ids.firstValue, uint64Type), (ids.secondValue, uint64Type)]
  temporaries := [(ids.secondScalarTemporary, uint8Type), (ids.scalarsTemporary, signedIntType),
    (ids.firstScalarTemporary, uint8Type), (ids.callTemporary, pointer),
    (ids.differenceTemporary, pointer), (ids.zeroTemporary, pointer),
    (ids.secondUnboxTemporary, uint64Type), (ids.firstUnboxTemporary, uint64Type)]
  body := subStatement pointer ids (.variable ids.first pointer) (.variable ids.second pointer)

end CertiLean.EmitC.NatSubClight
