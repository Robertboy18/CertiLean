/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Runtime.Header.Inline.NatSubDefinitions
import LeanCodegen.Tactic.Header.IntArith

/-!
# The execution of `lean_nat_sub` on two small `Nat`s

`computes_natSub_small` states that the Clight1 `lean_nat_sub`
(`NatSubClight.clight1NatSubFunction`, lean.h:1665-1676, behind the extern `Nat.sub`), run by the
concrete model on the tagged words `taggedWord a` and `taggedWord b` of every `a < 2 ^ 63` and
`b < 2 ^ 63` (the scalar objects of `a` and `b`), has an execution returning `taggedWord (a - b)`,
the scalar object of the truncated difference, in both branches of `n1 < n2`: `lean_box(0)` when
`a < b`, and `lean_box(n1 - n2)` otherwise. It holds at every runtime that includes the adapted
`lean_is_scalar` (`IsScalarRuntimeLayer.Includes`) and in every program in which `lean_is_scalar` is
that adapted external, `lean_unbox` is the inline header's body (`Clight1Header.unboxFunction`) and
`lean_box` is the Clight1 `lean_box` of LP64 (`Clight1.InitializationHeader.boxFunction`), over the
same `lean_object *` (`boxPointer`): it covers all programs with these call targets, not one
example. No contract of `lean_unbox` or `lean_box` is assumed (`Unbox.computes_unbox`,
`Bool.computes_box`), and the slow path `lean_nat_big_sub` is not called, as both arguments are
tagged words. On a heap argument the theorem says nothing: that is the runtime's `lean_nat_big_sub`.

Here a call *has an execution returning* a value when it `Computes` that value: for every initial
memory there exists a final memory preserving its existing blocks such that, for every continuation,
some finite execution returns the stated value to `continuation.callContinuation` in that final
memory. Nothing is said about the other executions.
-/

namespace LeanCodegen.Tactic.Header.NatSub

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.ClightSemantics
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.Runtime.Header.Inline
open LeanCodegen.EmitC
open LeanCodegen.EmitC.GeneratedMain
open LeanCodegen.EmitC.NatSubClight (Identifiers clight1NatSubFunction)

/-- `objectPointer headerIds` is the `lean_object *` of the inline header (`headerIds`). -/
local notation "objectPointer" => InlineHeaderClight.objectPointerType

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}

/-- **`lean_nat_sub` on two small `Nat`s.** In every program whose `lean_is_scalar` at
`ids.isScalar` is the adapted external (`ExternalTarget`), whose `lean_unbox` at `ids.unbox` is the
inline header's body `Clight1Header.unboxFunction headerIds` and whose `lean_box` at `ids.box` is
the Clight1 `lean_box` of LP64 (`CallTarget`s), over the `lean_object *` of `headerIds` and of LP64
(`boxPointer`), at every runtime that includes the adapted `lean_is_scalar`, the Clight1
`lean_nat_sub` (`NatSubClight.clight1NatSubFunction`, lean.h:1665-1676) has an execution returning,
on the tagged words of every `a < 2 ^ 63` and `b < 2 ^ 63`, the tagged word of `a - b`, when its
parameters `a1` and `a2` and its locals `n1` and `n2` differ. Its slow path `lean_nat_big_sub` is
not called. The statement is `Computes`: for every initial memory there exists a final memory
preserving its existing blocks such that, for every continuation, some finite execution returns the
stated value to `continuation.callContinuation` in that final memory. -/
theorem computes_natSub_small {ids : Identifiers} {headerIds : InlineHeaderClight.Identifiers}
    (boxIds : InitializationHeaderClight.Identifiers)
    (distinct : [ids.first, ids.second, ids.firstValue, ids.secondValue].Nodup)
    (isScalarTarget : ExternalTarget program (clight1NatSubFunction (objectPointer headerIds) ids)
      ids.isScalar AdaptedHeader.isScalar [objectPointer headerIds] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention)
    (unboxTarget : CallTarget program (clight1NatSubFunction (objectPointer headerIds) ids)
      ids.unbox (Clight1Header.unboxFunction headerIds))
    (boxTarget : CallTarget program (clight1NatSubFunction (objectPointer headerIds) ids) ids.box
      (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))
    (boxPointer : InitializationHeaderClight.objectPointerType LP64ClightContext.context =
      objectPointer headerIds)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {a b : Nat} (firstSmall : a < 2 ^ 63)
    (secondSmall : b < 2 ^ 63) :
    Computes program runtime (clight1NatSubFunction (objectPointer headerIds) ids)
      [.long (taggedWord a), .long (taggedWord b)] (.long (taggedWord (a - b))) := by
  have names := distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
    and_true, not_or] at names
  obtain ⟨⟨first_ne_second, -, -⟩, ⟨second_ne_firstValue, -⟩, firstValue_ne_secondValue, -⟩ := names
  have firstUnboxed : taggedWord a >>> 1 = UInt64.ofNat a :=
    Contract.OfNat.taggedWord_shiftRight firstSmall
  have secondUnboxed : taggedWord b >>> 1 = UInt64.ofNat b :=
    Contract.OfNat.taggedWord_shiftRight secondSmall
  have firstRead : declaredParameterValue? (V := (clightModel program runtime).Value)
      [(ids.first, objectPointer headerIds), (ids.second, objectPointer headerIds)]
      [.long (taggedWord a), .long (taggedWord b)]
      ids.first (objectPointer headerIds) = some (.long (taggedWord a)) :=
    declaredParameterValue?_cons_self _ _
      (NatCompare.objectPointerType_declarationTypeBEq headerIds)
  have secondRead : declaredParameterValue? (V := (clightModel program runtime).Value)
      [(ids.first, objectPointer headerIds), (ids.second, objectPointer headerIds)]
      [.long (taggedWord a), .long (taggedWord b)]
      ids.second (objectPointer headerIds) = some (.long (taggedWord b)) := by
    have reads : ∀ {V : Type} (u v : V), declaredParameterValue?
        [(ids.first, objectPointer headerIds), (ids.second, objectPointer headerIds)] [u, v]
        ids.second (objectPointer headerIds) = some v := by
      intro V u v
      have different : decide (ids.first = ids.second) = false :=
        decide_eq_false first_ne_second
      simp only [declaredParameterValue?, List.zip_cons_cons, List.zip_nil_left,
        List.find?_cons, different, Bool.false_and, decide_true, Bool.true_and,
        NatCompare.objectPointerType_declarationTypeBEq, Option.map_some]
    exact reads _ _
  have byValue : scalarTypeBEq ScalarClight.uint64Type ScalarClight.uint64Type = true := rfl
  have boxType : NatToIntClight.bigType (objectPointer headerIds) =
      functionType (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds) := by
    rw [← boxPointer]
    rfl
  refine computes_of_callsReturn_reader
    (var := declaredParameterValue?
      [(ids.first, objectPointer headerIds), (ids.second, objectPointer headerIds)]
      [.long (taggedWord a), .long (taggedWord b)])
    (by simpa [clight1NatSubFunction] using distinct)
    (fun _ member => by
      simp only [clight1NatSubFunction, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> exact .pointer _ _) rfl
    ⟨fun _ => rfl, fun _ => rfl, trivial⟩ member_of_declaredParameterValue? fun temps => ?_
  refine .sequence (.sequence (.sequence (.next (.external isScalarTarget
    (fun memory => by simp only [evalArgs?, evalExpr?, firstRead]; rfl)
    (fun memory => ⟨_, memory, .refl memory,
      isScalar.call (.tagged (IsScalarRuntimeLayer.taggedWord_odd _))⟩) (.next ?_)))))
  refine .ifThenElse (u := .int (UInt32.ofNat 1)) (decision := true)
    (fun _ => by simp [evalExpr?, setOptionalTemp, TempEnvironment.set]) (fun _ => rfl) ?_
  refine .sequence (.sequence (.next (.external isScalarTarget
    (fun memory => by simp only [evalArgs?, evalExpr?, secondRead]; rfl)
    (fun memory => ⟨_, memory, .refl memory,
      isScalar.call (.tagged (IsScalarRuntimeLayer.taggedWord_odd _))⟩) (.next ?_))))
  refine .setTemp (u := .int (UInt32.ofNat 1))
    (fun _ => by simp [evalExpr?, setOptionalTemp, TempEnvironment.set]; rfl) (.next ?_)
  refine .ifThenElse (u := .int (UInt32.ofNat 1)) (decision := true)
    (fun _ => by simp [evalExpr?, TempEnvironment.set]) (fun _ => rfl) ?_
  refine .sequence (.sequence (.sequence (.next (.call unboxTarget
    (fun memory => by
      show evalArgs? _ _ _ _ [.variable ids.first (objectPointer headerIds)]
        [objectPointer headerIds] = _
      simp only [evalArgs?, evalExpr?, firstRead]; rfl)
    (Unbox.computes_unbox headerIds (taggedWord a)) (.next ?_)))))
  refine .assign (u := .long (UInt64.ofNat a)) (v := .long (UInt64.ofNat a))
    (by simp [clight1NatSubFunction]) byValue
    (fun _ => by simp [evalExpr?, TempEnvironment.set, firstUnboxed]) (fun _ => rfl) (.next ?_)
  refine .sequence (.sequence (.sequence (.next (.call unboxTarget
    (fun memory => by
      show evalArgs? _ _ _ _ [.variable ids.second (objectPointer headerIds)]
        [objectPointer headerIds] = _
      simp only [evalArgs?, evalExpr?, setVariable, second_ne_firstValue, ↓reduceIte,
        secondRead]
      rfl)
    (Unbox.computes_unbox headerIds (taggedWord b)) (.next ?_)))))
  refine .assign (u := .long (UInt64.ofNat b)) (v := .long (UInt64.ofNat b))
    (by simp [clight1NatSubFunction]) byValue
    (fun _ => by simp [evalExpr?, TempEnvironment.set, secondUnboxed]) (fun _ => rfl) (.next ?_)
  refine .sequence (.next ?_)
  have firstValueRead : setVariable (V := (clightModel program runtime).Value) (setVariable
      (declaredParameterValue?
      [(ids.first, objectPointer headerIds), (ids.second, objectPointer headerIds)]
      [Value.long (taggedWord a), Value.long (taggedWord b)]) ids.firstValue ScalarClight.uint64Type
        (Value.long (UInt64.ofNat a))) ids.secondValue ScalarClight.uint64Type
        (Value.long (UInt64.ofNat b)) ids.firstValue ScalarClight.uint64Type =
          some (Value.long (UInt64.ofNat a)) := by
    simp only [setVariable, firstValue_ne_secondValue, byValue, ↓reduceIte]
    rfl
  have secondValueRead : setVariable (V := (clightModel program runtime).Value) (setVariable
      (declaredParameterValue?
      [(ids.first, objectPointer headerIds), (ids.second, objectPointer headerIds)]
      [Value.long (taggedWord a), Value.long (taggedWord b)]) ids.firstValue ScalarClight.uint64Type
        (Value.long (UInt64.ofNat a))) ids.secondValue ScalarClight.uint64Type
        (Value.long (UInt64.ofNat b)) ids.secondValue ScalarClight.uint64Type =
          some (Value.long (UInt64.ofNat b)) := by
    simp only [setVariable, byValue, ↓reduceIte]
    rfl
  have firstWord : (UInt64.ofNat a).toNat = a := UInt64.toNat_ofNat_of_lt' (by
    simp only [UInt64.size]; omega)
  have secondWord : (UInt64.ofNat b).toNat = b := UInt64.toNat_ofNat_of_lt' (by
    simp only [UInt64.size]; omega)
  have less : Word64.unsignedLess (UInt64.ofNat a) (UInt64.ofNat b) = decide (a < b) := by
    simp only [Word64.unsignedLess, FixedWidth.unsignedLess, BitVec.ult, UInt64.toNat_toBitVec,
      firstWord, secondWord]
  have compare : ∀ memory, (clightModel program runtime).binary .less (.long (UInt64.ofNat a))
      ScalarClight.uint64Type (.long (UInt64.ofNat b)) ScalarClight.uint64Type memory =
        some (Scalar.valueOfBool (decide (a < b))) := fun _ => by
    rw [← less]
    rfl
  refine .ifThenElse (u := Scalar.valueOfBool (decide (a < b))) (decision := decide (a < b))
    (fun memory => by
      simp only [evalExpr?, firstValueRead, secondValueRead, Clight.Expr.typeOf,
        compare memory]
      rfl)
    (fun _ => by cases decide (a < b) <;> rfl) ?_
  rw [boxType]
  rcases Nat.lt_or_ge a b with below | above
  · rw [decide_eq_true below]
    refine .sequence (.sequence (.next (.call boxTarget (vs := [.long 0])
      (v := .long (taggedWord (a - b)))
      (fun memory => by
        show evalArgs? _ _ _ _ [ScalarClight.zero] [ScalarClight.uint64Type] = _
        simp only [evalArgs?, evalExpr?, ScalarClight.zero]; rfl)
      (by rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt below)]; exact Bool.computes_box boxIds 0) (.next ?_))))
    refine .tail fun memory => ?_
    simp [execStmt?, evalExpr?, TempEnvironment.set]
    rfl
  · rw [decide_eq_false (Nat.not_lt.mpr above)]
    have difference : (UInt64.ofNat a - UInt64.ofNat b).toNat = a - b := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), firstWord,
        secondWord]
    refine .sequence (.sequence (.next (.call boxTarget
      (vs := [.long (UInt64.ofNat a - UInt64.ofNat b)]) (v := .long (taggedWord (a - b)))
      (fun memory => by
        show evalArgs? _ _ _ _ [.binary .sub (.variable ids.firstValue ScalarClight.uint64Type)
          (.variable ids.secondValue ScalarClight.uint64Type) ScalarClight.uint64Type]
          [ScalarClight.uint64Type] = _
        simp only [evalArgs?, evalExpr?, firstValueRead, secondValueRead, Clight.Expr.typeOf,
          Option.bind]
        rfl)
      (by rw [← difference]; exact Bool.computes_box boxIds _) (.next ?_))))
    refine .tail fun memory => ?_
    simp [execStmt?, evalExpr?, TempEnvironment.set]
    rfl

end LeanCodegen.Tactic.Header.NatSub
