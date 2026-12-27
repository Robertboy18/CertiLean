/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Inline.Nat.SubDefinitions

/-!
# The Clight body of `lean_nat_lxor`

`lean_nat_lxor` (lean.h:1869-1875, Lean 4.37.0) is the function behind the extern `Nat.xor`:

    static inline lean_obj_res lean_nat_lxor(b_lean_obj_arg a1, b_lean_obj_arg a2) {
        if (LEAN_LIKELY(lean_is_scalar(a1) && lean_is_scalar(a2))) {
            return lean_box(lean_unbox(a1) ^ lean_unbox(a2));
        } else {
            return lean_nat_big_xor(a1, a2);
        }
    }

Unlike `lean_nat_land` and `lean_nat_lor` (`TaggedBitwise`) it does not act on the tagged words:
the exclusive or of two odd words is even, so the small path unboxes both words, combines them and
boxes the result. That is the shape of the small path of `lean_nat_add`
(`NatAddClight.smallStatement`) with `lean_box` in place of `lean_usize_to_nat`: the exclusive or
of two words below `2 ^ 63` is below `2 ^ 63`, so `lean_box` always gives a tagged word.
`xorFunction` is the Clight body before `SimplLocals` (the parameters `a1` and `a2` live in
memory), with both paths: the small path on two tagged words and the call of the runtime's
`lean_nat_big_xor` (lean.h:1703) on every other pair. The statement is the one CompCert 3.18's
`clightgen` gives for this C text, with the parameters kept as variables. It uses the identifiers
of `lean_nat_sub` (`NatSubClight.Identifiers`): the scalar tests and the slow path are those of
`lean_nat_sub`, the unboxed words are in its temporaries of `lean_unbox`, and the result of
`lean_box` is in `differenceTemporary`.
-/

@[expose] public section

namespace CertiLean.EmitC.NatArithClight

open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EmitC.ScalarClight (boolType signedIntType uint8Type uint64Type)
open CertiLean.EmitC.NatSubClight (Identifiers)

/-- The small path of `lean_nat_lxor` over the reads `a1` and `a2` of its parameters:
`return lean_box(lean_unbox(a1) ^ lean_unbox(a2));`. -/
def xorSmallStatement (pointer : Clight.CType) (ids : Identifiers) (a1 a2 : Clight.Expr) :
    Clight.Statement :=
  .sequence
    (Clight.Statement.makeSeq [
      .call (some ids.firstUnboxTemporary)
        (.variable ids.unbox (NatCompareClight.unboxType pointer)) [a1],
      .call (some ids.secondUnboxTemporary)
        (.variable ids.unbox (NatCompareClight.unboxType pointer)) [a2],
      .call (some ids.differenceTemporary) (.variable ids.box (NatToIntClight.bigType pointer))
        [.binary .xor (.tempVariable ids.firstUnboxTemporary uint64Type)
          (.tempVariable ids.secondUnboxTemporary uint64Type) uint64Type]])
    (.return (some (.tempVariable ids.differenceTemporary pointer)))

/-- The body of `lean_nat_lxor` over the reads `a1` and `a2` of its parameters: the scalar tests,
then on two scalars `xorSmallStatement`, and on every other pair `return lean_nat_big_xor(a1, a2);`.
-/
def xorStatement (pointer : Clight.CType) (ids : Identifiers) (a1 a2 : Clight.Expr) :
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
      (xorSmallStatement pointer ids a1 a2)
      (IntArithClight.returnCall pointer ids.callTemporary
        (.variable ids.big (NatCompareClight.binaryType pointer pointer)) [a1, a2]))

/-- `lean_obj_res lean_nat_lxor(b_lean_obj_arg a1, b_lean_obj_arg a2)` before `SimplLocals`: `a1`
and `a2` live in memory. The temporaries are the slow path's result, the result of `lean_box`, the
unboxed words and the scalar tests of `lean_nat_sub`, newest first. -/
def xorFunction (pointer : Clight.CType) (ids : Identifiers) : Clight.Function where
  returnType := pointer
  callingConvention := Clight.defaultCallingConvention
  parameters := [(ids.first, pointer), (ids.second, pointer)]
  variables := []
  temporaries := [(ids.secondScalarTemporary, uint8Type), (ids.scalarsTemporary, signedIntType),
    (ids.firstScalarTemporary, uint8Type), (ids.callTemporary, pointer),
    (ids.differenceTemporary, pointer), (ids.secondUnboxTemporary, uint64Type),
    (ids.firstUnboxTemporary, uint64Type)]
  body := xorStatement pointer ids (.variable ids.first pointer) (.variable ids.second pointer)

end CertiLean.EmitC.NatArithClight
