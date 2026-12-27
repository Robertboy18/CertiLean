/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Inline.IntArithDefinitions

/-!
# The Clight body of `lean_nat_add`

`lean_nat_add` (lean.h:1731-1736, Lean 4.37.0) is the function behind the extern `Nat.add`:

    static inline LEAN_ALWAYS_INLINE lean_obj_res lean_nat_add(b_lean_obj_arg a1,
            b_lean_obj_arg a2) {
        if (LEAN_LIKELY(lean_is_scalar(a1) && lean_is_scalar(a2)))
            return lean_usize_to_nat(lean_unbox(a1) + lean_unbox(a2));
        else
            return lean_nat_big_add(a1, a2);
    }

`clight1NatAddFunction` is its Clight body before `SimplLocals` (the parameters `a1` and `a2` live
in memory), with both paths: the small path, which calls `lean_usize_to_nat` on the sum of the two
unboxed words, and the call of the runtime's `lean_nat_big_add` (lean.h:1691) on every other pair.
The statement is the one CompCert 3.18's `clightgen` gives for this C text (the temporaries
`_t'1` to `_t'7` in its order), with the parameters kept as variables.
`Tactic.Header.NatAdd.computes_natAdd_small` runs the small path.
-/

@[expose] public section

namespace CertiLean.EmitC.NatAddClight

open CertiLean.CompCert.V318
open CertiLean.EmitC

export CertiLean.EmitC.ScalarClight (boolType signedIntType uint8Type uint64Type)

/-- The identifiers of `lean_nat_add`, of the functions it calls, of its parameters and
temporaries. -/
structure Identifiers where
  /-- `lean_is_scalar`. -/
  isScalar : Clight.Ident
  /-- `lean_unbox`. -/
  unbox : Clight.Ident
  /-- `lean_usize_to_nat`. -/
  usizeToNat : Clight.Ident
  /-- `lean_nat_big_add`. -/
  big : Clight.Ident
  /-- The parameter `a1`. -/
  first : Clight.Ident
  /-- The parameter `a2`. -/
  second : Clight.Ident
  /-- `_t'1`: the result of `lean_unbox(a1)`. -/
  firstUnboxTemporary : Clight.Ident
  /-- `_t'2`: the result of `lean_unbox(a2)`. -/
  secondUnboxTemporary : Clight.Ident
  /-- `_t'3`: the result of `lean_usize_to_nat(lean_unbox(a1) + lean_unbox(a2))`. -/
  sumTemporary : Clight.Ident
  /-- `_t'4`: the result of `lean_nat_big_add(a1, a2)`. -/
  callTemporary : Clight.Ident
  /-- `_t'5`: the result of `lean_is_scalar(a1)`. -/
  firstScalarTemporary : Clight.Ident
  /-- `_t'6`: the value of the `&&`. -/
  scalarsTemporary : Clight.Ident
  /-- `_t'7`: the result of `lean_is_scalar(a2)`. -/
  secondScalarTemporary : Clight.Ident

/-- The small path of `lean_nat_add` over the reads `a1` and `a2` of its parameters:
`return lean_usize_to_nat(lean_unbox(a1) + lean_unbox(a2));`. -/
def smallStatement (pointer : Clight.CType) (ids : Identifiers) (a1 a2 : Clight.Expr) :
    Clight.Statement :=
  .sequence
    (Clight.Statement.makeSeq [
      .call (some ids.firstUnboxTemporary)
        (.variable ids.unbox (NatCompareClight.unboxType pointer)) [a1],
      .call (some ids.secondUnboxTemporary)
        (.variable ids.unbox (NatCompareClight.unboxType pointer)) [a2],
      .call (some ids.sumTemporary) (.variable ids.usizeToNat (NatToIntClight.bigType pointer))
        [.binary .add (.tempVariable ids.firstUnboxTemporary uint64Type)
          (.tempVariable ids.secondUnboxTemporary uint64Type) uint64Type]])
    (.return (some (.tempVariable ids.sumTemporary pointer)))

/-- The body of `lean_nat_add` over the reads `a1` and `a2` of its parameters. -/
def addStatement (pointer : Clight.CType) (ids : Identifiers) (a1 a2 : Clight.Expr) :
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
      (smallStatement pointer ids a1 a2)
      (IntArithClight.returnCall pointer ids.callTemporary
        (.variable ids.big (NatCompareClight.binaryType pointer pointer)) [a1, a2]))

/-- `lean_obj_res lean_nat_add(b_lean_obj_arg a1, b_lean_obj_arg a2)` before `SimplLocals`: `a1`
and `a2` live in memory. -/
def clight1NatAddFunction (pointer : Clight.CType) (ids : Identifiers) : Clight.Function where
  returnType := pointer
  callingConvention := Clight.defaultCallingConvention
  parameters := [(ids.first, pointer), (ids.second, pointer)]
  variables := []
  temporaries := [(ids.secondScalarTemporary, uint8Type), (ids.scalarsTemporary, signedIntType),
    (ids.firstScalarTemporary, uint8Type), (ids.callTemporary, pointer),
    (ids.sumTemporary, pointer), (ids.secondUnboxTemporary, uint64Type),
    (ids.firstUnboxTemporary, uint64Type)]
  body := addStatement pointer ids (.variable ids.first pointer) (.variable ids.second pointer)

end CertiLean.EmitC.NatAddClight
