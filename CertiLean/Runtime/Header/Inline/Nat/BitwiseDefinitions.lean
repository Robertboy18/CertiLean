/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Inline.Nat.SubDefinitions

/-!
# The Clight bodies of `lean_nat_land` and `lean_nat_lor`

`lean_nat_land` (lean.h:1853-1859, Lean 4.37.0) and `lean_nat_lor` (lean.h:1861-1867) are the
functions behind the externs `Nat.land` and `Nat.lor`:

    static inline lean_obj_res lean_nat_land(b_lean_obj_arg a1, b_lean_obj_arg a2) {
        if (LEAN_LIKELY(lean_is_scalar(a1) && lean_is_scalar(a2))) {
            return (lean_object*)((size_t)(a1) & (size_t)(a2));
        } else {
            return lean_nat_big_land(a1, a2);
        }
    }

`lean_nat_lor` is the same text with `|` and the slow path `lean_nat_big_lor`. On two scalars
both act on the tagged words themselves, without `lean_unbox` and `lean_box`: the `and` and the
`or` of two odd words `2 a + 1` and `2 b + 1` are the odd words of `a &&& b` and `a ||| b`.
`TaggedBitwise.function` is the Clight body of either before `SimplLocals` (the parameters `a1`
and `a2` live in memory), with both paths: the small path on two tagged words and the call of
the runtime's `lean_nat_big_land` or `lean_nat_big_lor` (lean.h:1701, :1702) on every other pair.
The statement is the one CompCert 3.18's `clightgen` gives for this C text, with the parameters
kept as variables. It uses the identifiers of `lean_nat_sub` (`NatSubClight.Identifiers`): the
scalar tests and the slow path are those of `lean_nat_sub`, and the small path calls nothing.
`Tactic.Header.NatBitwise.computes_natBitwise_small` runs the small path.
-/

@[expose] public section

namespace CertiLean.EmitC.NatArithClight

open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EmitC.ScalarClight (boolType signedIntType uint8Type uint64Type)
open CertiLean.EmitC.NatSubClight (Identifiers)

/-- The two bitwise operations on `Nat` of `lean.h` that act on the tagged words themselves:
`lean_nat_land` (`Nat.land`) and `lean_nat_lor` (`Nat.lor`). -/
inductive TaggedBitwise
  | land
  | lor
  deriving DecidableEq, Repr

/-- The C operator of the operation on two `size_t` words: `&` or `|`. -/
def TaggedBitwise.operation : TaggedBitwise → Clight.BinaryOperation
  | .land => .and
  | .lor => .or

/-- The body of `lean_nat_land` or `lean_nat_lor` (`op`) over the reads `a1` and `a2` of its
parameters: the scalar tests, then on two scalars
`return (lean_object*)((size_t)(a1) op (size_t)(a2));`, and on every other pair
`return big(a1, a2);`. -/
def TaggedBitwise.statement (op : TaggedBitwise) (pointer : Clight.CType) (ids : Identifiers)
    (a1 a2 : Clight.Expr) : Clight.Statement :=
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
      (.sequence (Clight.Statement.makeSeq [])
        (.return (some (.cast
          (.binary op.operation (.cast a1 uint64Type) (.cast a2 uint64Type) uint64Type)
          pointer))))
      (IntArithClight.returnCall pointer ids.callTemporary
        (.variable ids.big (NatCompareClight.binaryType pointer pointer)) [a1, a2]))

/-- `lean_obj_res lean_nat_land(b_lean_obj_arg a1, b_lean_obj_arg a2)` or `lean_nat_lor` (`op`)
before `SimplLocals`: `a1` and `a2` live in memory. The temporaries are the slow path's result
and the scalar tests of `lean_nat_sub`, newest first. -/
def TaggedBitwise.function (op : TaggedBitwise) (pointer : Clight.CType) (ids : Identifiers) :
    Clight.Function where
  returnType := pointer
  callingConvention := Clight.defaultCallingConvention
  parameters := [(ids.first, pointer), (ids.second, pointer)]
  variables := []
  temporaries := [(ids.secondScalarTemporary, uint8Type), (ids.scalarsTemporary, signedIntType),
    (ids.firstScalarTemporary, uint8Type), (ids.callTemporary, pointer)]
  body := op.statement pointer ids (.variable ids.first pointer) (.variable ids.second pointer)

end CertiLean.EmitC.NatArithClight
