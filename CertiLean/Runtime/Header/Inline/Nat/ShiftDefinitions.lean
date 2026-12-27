/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Inline.Nat.SubDefinitions
public import CertiLean.Runtime.Header.Inline.SizeShift

/-!
# The Clight body of `lean_nat_shiftr`

`lean_nat_shiftr` (lean.h:1910-1919, Lean 4.37.0) is the function behind the extern
`Nat.shiftRight`:

    static inline lean_obj_res lean_nat_shiftr(b_lean_obj_arg a1, b_lean_obj_arg a2) {
        if (LEAN_LIKELY(lean_is_scalar(a1) && lean_is_scalar(a2))) {
            size_t s1 = lean_unbox(a1);
            size_t s2 = lean_unbox(a2);
            size_t r = (s2 < sizeof(size_t)*8) ? s1 >> s2 : 0;
            return lean_box(r);
        } else {
            return lean_nat_big_shiftr(a1, a2);
        }
    }

`shiftRightFunction` is its Clight body before `SimplLocals` (the locals `s1`, `s2` and `r` live
in memory), with both paths: the small path on two tagged words and the call of the runtime's
`lean_nat_big_shiftr` on every other pair. Clight has no conditional expression: CompCert 3.18's
`SimplExpr` writes `r = c ? e1 : e2` as an `if` on `c` that sets a new temporary to `e1` or `e2`,
each cast to the type of the conditional (`size_t`), followed by the assignment of that temporary
to `r`. The statement is written in that form for this C text, with the temporaries in the order
in which `SimplExpr` creates them: the unboxed words, the value of the conditional, the result of
`lean_box`, the result of the slow path and the scalar tests (`_t'1` to `_t'8`). It uses the
identifiers of `lean_nat_sub` (`NatSubClight.Identifiers`, whose `firstValue` and `secondValue`
are here `s1` and `s2`, `zeroTemporary` the value of the conditional and `differenceTemporary` the
result of `lean_box`) and the local `r` (`ShiftIdentifiers.shifted`).
-/

@[expose] public section

namespace CertiLean.EmitC.NatArithClight

open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EmitC.ScalarClight (boolType signedIntType uint8Type uint64Type)
open CertiLean.EmitC.NatSubClight (Identifiers unboxInto)

/-- The identifiers of `lean_nat_shiftr`: those of `lean_nat_sub` and the local `r`. -/
structure ShiftIdentifiers extends Identifiers where
  /-- The local `r`. -/
  shifted : Clight.Ident

/-- `r = (s2 < sizeof(size_t)*8) ? s1 >> s2 : 0;` through the temporary `zeroTemporary`. -/
def shiftRightAssign (ids : ShiftIdentifiers) : Clight.Statement :=
  Clight.Statement.makeSeq [
    .ifThenElse
      (.binary .less (.variable ids.secondValue uint64Type)
        (UIntHeaderClight.sizeBits uint64Type) signedIntType)
      (Clight.Statement.makeSeq [.setTemp ids.zeroTemporary
        (.cast (.binary .shiftRight (.variable ids.firstValue uint64Type)
          (.variable ids.secondValue uint64Type) uint64Type) uint64Type)])
      (Clight.Statement.makeSeq [.setTemp ids.zeroTemporary (.cast ScalarClight.zero uint64Type)]),
    .assign (.variable ids.shifted uint64Type) (.tempVariable ids.zeroTemporary uint64Type)]

/-- The small path of `lean_nat_shiftr` over the reads `a1` and `a2` of its parameters: the
unboxed words in `s1` and `s2`, `shiftRightAssign`, then `return lean_box(r);`. -/
def shiftRightSmallStatement (pointer : Clight.CType) (ids : ShiftIdentifiers)
    (a1 a2 : Clight.Expr) : Clight.Statement :=
  .sequence (unboxInto pointer ids.toIdentifiers ids.firstUnboxTemporary ids.firstValue a1)
    (.sequence (unboxInto pointer ids.toIdentifiers ids.secondUnboxTemporary ids.secondValue a2)
      (.sequence (shiftRightAssign ids)
        (IntArithClight.returnCall pointer ids.differenceTemporary
          (.variable ids.box (NatToIntClight.bigType pointer))
          [.variable ids.shifted uint64Type])))

/-- The body of `lean_nat_shiftr` over the reads `a1` and `a2` of its parameters: the scalar tests,
then on two scalars `shiftRightSmallStatement`, and on every other pair
`return lean_nat_big_shiftr(a1, a2);`. -/
def shiftRightStatement (pointer : Clight.CType) (ids : ShiftIdentifiers) (a1 a2 : Clight.Expr) :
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
      (shiftRightSmallStatement pointer ids a1 a2)
      (IntArithClight.returnCall pointer ids.callTemporary
        (.variable ids.big (NatCompareClight.binaryType pointer pointer)) [a1, a2]))

/-- `lean_obj_res lean_nat_shiftr(b_lean_obj_arg a1, b_lean_obj_arg a2)` before `SimplLocals`:
`a1`, `a2`, `s1`, `s2` and `r` live in memory. The temporaries are those of `lean_nat_sub`, newest
first, with the value of the conditional (`zeroTemporary`) a `size_t`. -/
def shiftRightFunction (pointer : Clight.CType) (ids : ShiftIdentifiers) : Clight.Function where
  returnType := pointer
  callingConvention := Clight.defaultCallingConvention
  parameters := [(ids.first, pointer), (ids.second, pointer)]
  variables := [(ids.firstValue, uint64Type), (ids.secondValue, uint64Type),
    (ids.shifted, uint64Type)]
  temporaries := [(ids.secondScalarTemporary, uint8Type), (ids.scalarsTemporary, signedIntType),
    (ids.firstScalarTemporary, uint8Type), (ids.callTemporary, pointer),
    (ids.differenceTemporary, pointer), (ids.zeroTemporary, uint64Type),
    (ids.secondUnboxTemporary, uint64Type), (ids.firstUnboxTemporary, uint64Type)]
  body := shiftRightStatement pointer ids (.variable ids.first pointer)
    (.variable ids.second pointer)

end CertiLean.EmitC.NatArithClight
