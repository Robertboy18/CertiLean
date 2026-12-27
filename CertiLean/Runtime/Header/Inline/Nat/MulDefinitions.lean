/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Inline.Nat.SubDefinitions

/-!
# The Clight body of `lean_nat_mul`

`lean_nat_mul` (lean.h:1751-1765, Lean 4.37.0) is the function behind the extern `Nat.mul`:

    static inline lean_obj_res lean_nat_mul(b_lean_obj_arg a1, b_lean_obj_arg a2) {
        if (LEAN_LIKELY(lean_is_scalar(a1) && lean_is_scalar(a2))) {
            size_t n1 = lean_unbox(a1);
            if (n1 == 0)
                return a1;
            size_t n2 = lean_unbox(a2);
            size_t r  = n1*n2;
            if (r <= LEAN_MAX_SMALL_NAT && r / n1 == n2)
                return lean_box(r);
            else
                return lean_nat_overflow_mul(n1, n2);
        } else {
            return lean_nat_big_mul(a1, a2);
        }
    }

`function` is its Clight body before `SimplLocals` (the locals `n1`, `n2` and `r` live in
memory), with its three exits on two tagged words (`a1` itself on `n1 == 0`, the tagged product
when it fits, the call of the runtime's `lean_nat_overflow_mul(size_t, size_t)` otherwise,
lean.h:1694) and the call of `lean_nat_big_mul` (lean.h:1693) on every other pair. The statement
is written in the form that CompCert 3.18's `SimplExpr` gives for this C text, as for
`lean_nat_sub` (`NatSubClight.clight1NatSubFunction`): the declarations with initializers are
assignments, each `if` is preceded by the statements of its condition, and each `&&` sets a
temporary in both branches. Its temporaries `_t'1` to `_t'9` are numbered in the order in which
`SimplExpr` creates them (the branches of an `if` before its condition).
-/

@[expose] public section

namespace CertiLean.EmitC.NatMulClight

open CertiLean.CompCert.V318
open CertiLean.EmitC

export CertiLean.EmitC.ScalarClight (boolType signedIntType uint8Type uint64Type)

/-- The identifiers of `lean_nat_mul`, of the functions it calls, of its parameters, locals and
temporaries. -/
structure Identifiers where
  /-- `lean_is_scalar`. -/
  isScalar : Clight.Ident
  /-- `lean_unbox`. -/
  unbox : Clight.Ident
  /-- `lean_box`. -/
  box : Clight.Ident
  /-- `lean_nat_big_mul`. -/
  big : Clight.Ident
  /-- `lean_nat_overflow_mul`. -/
  overflow : Clight.Ident
  /-- The parameter `a1`. -/
  first : Clight.Ident
  /-- The parameter `a2`. -/
  second : Clight.Ident
  /-- The local `n1`. -/
  firstValue : Clight.Ident
  /-- The local `n2`. -/
  secondValue : Clight.Ident
  /-- The local `r`. -/
  product : Clight.Ident
  /-- `_t'1`: the result of `lean_unbox(a1)`. -/
  firstUnboxTemporary : Clight.Ident
  /-- `_t'2`: the result of `lean_unbox(a2)`. -/
  secondUnboxTemporary : Clight.Ident
  /-- `_t'3`: the result of `lean_box(r)`. -/
  boxTemporary : Clight.Ident
  /-- `_t'4`: the result of `lean_nat_overflow_mul(n1, n2)`. -/
  overflowTemporary : Clight.Ident
  /-- `_t'5`: the value of `r <= LEAN_MAX_SMALL_NAT && r / n1 == n2`. -/
  fitsTemporary : Clight.Ident
  /-- `_t'6`: the result of `lean_nat_big_mul(a1, a2)`. -/
  callTemporary : Clight.Ident
  /-- `_t'7`: the result of `lean_is_scalar(a1)`. -/
  firstScalarTemporary : Clight.Ident
  /-- `_t'8`: the value of `lean_is_scalar(a1) && lean_is_scalar(a2)`. -/
  scalarsTemporary : Clight.Ident
  /-- `_t'9`: the result of `lean_is_scalar(a2)`. -/
  secondScalarTemporary : Clight.Ident

/-- The C symbol of the runtime function of an overflowing product (lean.h:1694). -/
def overflowName : String := "lean_nat_overflow_mul"

/-- `LEAN_MAX_SMALL_NAT` of LP64, `SIZE_MAX >> 1`, as `SimplExpr` writes it for `size_t`
`unsigned long`. -/
def limit : Clight.Expr :=
  .binary .shiftRight (.constLong (UInt64.ofNat 18446744073709551615) uint64Type) ScalarClight.one
    uint64Type

/-- The type of `lean_nat_overflow_mul`: `lean_object * (size_t, size_t)`. -/
def overflowType (pointer : Clight.CType) : Clight.CType :=
  .function [uint64Type, uint64Type] pointer Clight.defaultCallingConvention

/-- `slot = lean_unbox(argument)` through `temporary`, with `lean_unbox` at `unbox`. -/
def unboxInto (pointer : Clight.CType) (unbox temporary slot : Clight.Ident)
    (argument : Clight.Expr) : Clight.Statement :=
  Clight.Statement.makeSeq [
    .call (some temporary) (.variable unbox (NatCompareClight.unboxType pointer)) [argument],
    .assign (.variable slot uint64Type) (.tempVariable temporary uint64Type)]

/-- The branch of `lean_nat_mul` on two scalars over the reads `a1` and `a2` of its parameters and
the expression `limit` of `LEAN_MAX_SMALL_NAT`: `n1 = lean_unbox(a1)`, `return a1;` when
`n1 == 0`, then `n2 = lean_unbox(a2)`, `r = n1 * n2`, and `return lean_box(r);` when
`r <= limit && r / n1 == n2`, `return lean_nat_overflow_mul(n1, n2);` otherwise. -/
def scalarStatement (pointer : Clight.CType) (limit : Clight.Expr) (ids : Identifiers)
    (a1 a2 : Clight.Expr) : Clight.Statement :=
  let n1 := Clight.Expr.variable ids.firstValue uint64Type
  let n2 := Clight.Expr.variable ids.secondValue uint64Type
  let r := Clight.Expr.variable ids.product uint64Type
  .sequence (unboxInto pointer ids.unbox ids.firstUnboxTemporary ids.firstValue a1)
    (.sequence
      (.sequence (Clight.Statement.makeSeq [])
        (.ifThenElse (.binary .equal n1 ScalarClight.zero signedIntType)
          (.sequence (Clight.Statement.makeSeq []) (.return (some a1))) .skip))
      (.sequence (unboxInto pointer ids.unbox ids.secondUnboxTemporary ids.secondValue a2)
        (.sequence
          (Clight.Statement.makeSeq [.assign r (.binary .mul n1 n2 uint64Type)])
          (.sequence
            (Clight.Statement.makeSeq [
              .ifThenElse (.binary .lessEqual r limit signedIntType)
                (Clight.Statement.makeSeq [
                  .setTemp ids.fitsTemporary
                    (.cast (.binary .equal (.binary .div r n1 uint64Type) n2 signedIntType)
                      boolType)])
                (.setTemp ids.fitsTemporary ScalarClight.zero)])
            (.ifThenElse (.tempVariable ids.fitsTemporary signedIntType)
              (IntArithClight.returnCall pointer ids.boxTemporary
                (.variable ids.box (NatToIntClight.bigType pointer)) [r])
              (IntArithClight.returnCall pointer ids.overflowTemporary
                (.variable ids.overflow (overflowType pointer)) [n1, n2]))))))

/-- The body of `lean_nat_mul` over the reads `a1` and `a2` of its parameters: the scalar tests,
then `scalarStatement` on two scalars and `return lean_nat_big_mul(a1, a2);` on every other
pair. -/
def statement (pointer : Clight.CType) (limit : Clight.Expr) (ids : Identifiers)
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
      (scalarStatement pointer limit ids a1 a2)
      (IntArithClight.returnCall pointer ids.callTemporary
        (.variable ids.big (NatCompareClight.binaryType pointer pointer)) [a1, a2]))

/-- `lean_obj_res lean_nat_mul(b_lean_obj_arg a1, b_lean_obj_arg a2)` before `SimplLocals`, with
the expression `limit` of `LEAN_MAX_SMALL_NAT`: `a1`, `a2`, `n1`, `n2` and `r` live in memory. The
temporaries are listed newest first. -/
def function (pointer : Clight.CType) (limit : Clight.Expr) (ids : Identifiers) :
    Clight.Function where
  returnType := pointer
  callingConvention := Clight.defaultCallingConvention
  parameters := [(ids.first, pointer), (ids.second, pointer)]
  variables := [(ids.firstValue, uint64Type), (ids.secondValue, uint64Type),
    (ids.product, uint64Type)]
  temporaries := [(ids.secondScalarTemporary, uint8Type), (ids.scalarsTemporary, signedIntType),
    (ids.firstScalarTemporary, uint8Type), (ids.callTemporary, pointer),
    (ids.fitsTemporary, signedIntType), (ids.overflowTemporary, pointer),
    (ids.boxTemporary, pointer), (ids.secondUnboxTemporary, uint64Type),
    (ids.firstUnboxTemporary, uint64Type)]
  body := statement pointer limit ids (.variable ids.first pointer) (.variable ids.second pointer)

end CertiLean.EmitC.NatMulClight
