/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Inline.IntDivDefinitions
public import CertiLean.Runtime.Header.Inline.Nat.SubDefinitions

/-!
# The Clight bodies of `lean_nat_div` and `lean_nat_mod`

`lean_nat_div` (lean.h:1767-1778, Lean 4.37.0) and `lean_nat_mod` (lean.h:1794-1805) are the
functions behind the externs `Nat.div` and `Nat.mod`:

    static inline lean_obj_res lean_nat_div(b_lean_obj_arg a1, b_lean_obj_arg a2) {
        if (LEAN_LIKELY(lean_is_scalar(a1) && lean_is_scalar(a2))) {
            size_t n1 = lean_unbox(a1);
            size_t n2 = lean_unbox(a2);
            if (n2 == 0)
                return lean_box(0);
            else
                return lean_box(n1 / n2);
        } else {
            return lean_nat_big_div(a1, a2);
        }
    }

`lean_nat_mod` is the same text with `lean_box(n1)` on a zero divisor, `lean_box(n1 % n2)`
otherwise and the slow path `lean_nat_big_mod`. `Division.function` is the Clight body of either
before `SimplLocals` (the locals `n1` and `n2` live in memory), with both paths: the small path on
two tagged words and the call of the runtime's `lean_nat_big_div` or `lean_nat_big_mod`
(lean.h:1695, :1697) on every other pair. The statement is the one CompCert 3.18's `clightgen`
gives for this C text, with the locals kept as variables. It has the shape of `lean_nat_sub`
(`NatSubClight.clight1NatSubFunction`), whose identifiers it uses: `zeroTemporary` (`_t'3`) holds
the result of the call on a zero divisor and `differenceTemporary` (`_t'4`) that of the other.
The unboxing and the test of `n2` are `IntArithClight.divisionBranch` at `size_t`.
`Tactic.Header.NatDivision.computes_natDivision_small` runs the small path.
-/

@[expose] public section

namespace CertiLean.EmitC.NatArithClight

open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EmitC.ScalarClight (boolType signedIntType uint8Type uint64Type)
open CertiLean.EmitC.NatSubClight (Identifiers)

/-- The two division operations on `Nat` of `lean.h`: `lean_nat_div` (`Nat.div`) and
`lean_nat_mod` (`Nat.mod`). -/
inductive Division
  | div
  | mod
  deriving DecidableEq, Repr

/-- The argument of `lean_box` on a zero divisor: `0` for `lean_nat_div`, `n1` for
`lean_nat_mod`. -/
def Division.zeroArgument (ids : Identifiers) : Division → Clight.Expr
  | .div => ScalarClight.zero
  | .mod => .variable ids.firstValue uint64Type

/-- The C operator of an operation on a nonzero divisor: `/` or `%`. -/
def Division.operation : Division → Clight.BinaryOperation
  | .div => .div
  | .mod => .mod

/-- The body of `lean_nat_div` or `lean_nat_mod` (`op`) over the reads `a1` and `a2` of its
parameters: the scalar tests, then on two scalars `n1 = lean_unbox(a1); n2 = lean_unbox(a2);`
and `return lean_box(op.zeroArgument);` when `n2 == 0`, `return lean_box(n1 op n2);` otherwise
(`IntArithClight.divisionBranch`), and on every other pair `return big(a1, a2);`. -/
def Division.statement (op : Division) (pointer : Clight.CType) (ids : Identifiers)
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
      (IntArithClight.divisionBranch uint64Type uint64Type
        (.variable ids.unbox (NatCompareClight.unboxType pointer)) ids.firstValue ids.secondValue
        ids.firstUnboxTemporary ids.secondUnboxTemporary a1 a2
        (IntArithClight.returnCall pointer ids.zeroTemporary
          (.variable ids.box (NatToIntClight.bigType pointer)) [op.zeroArgument ids])
        (IntArithClight.returnCall pointer ids.differenceTemporary
          (.variable ids.box (NatToIntClight.bigType pointer))
          [.binary op.operation (.variable ids.firstValue uint64Type)
            (.variable ids.secondValue uint64Type) uint64Type]))
      (IntArithClight.returnCall pointer ids.callTemporary
        (.variable ids.big (NatCompareClight.binaryType pointer pointer)) [a1, a2]))

/-- `lean_obj_res lean_nat_div(b_lean_obj_arg a1, b_lean_obj_arg a2)` or `lean_nat_mod` (`op`)
before `SimplLocals`: `a1`, `a2`, `n1` and `n2` live in memory. The temporaries are those of
`lean_nat_sub`, newest first. -/
def Division.function (op : Division) (pointer : Clight.CType) (ids : Identifiers) :
    Clight.Function where
  returnType := pointer
  callingConvention := Clight.defaultCallingConvention
  parameters := [(ids.first, pointer), (ids.second, pointer)]
  variables := [(ids.firstValue, uint64Type), (ids.secondValue, uint64Type)]
  temporaries := [(ids.secondScalarTemporary, uint8Type), (ids.scalarsTemporary, signedIntType),
    (ids.firstScalarTemporary, uint8Type), (ids.callTemporary, pointer),
    (ids.differenceTemporary, pointer), (ids.zeroTemporary, pointer),
    (ids.secondUnboxTemporary, uint64Type), (ids.firstUnboxTemporary, uint64Type)]
  body := op.statement pointer ids (.variable ids.first pointer) (.variable ids.second pointer)

end CertiLean.EmitC.NatArithClight
