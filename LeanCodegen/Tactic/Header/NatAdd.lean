/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Runtime.Header.Inline.NatAddDefinitions
import LeanCodegen.Tactic.Header.IntArith

/-!
# The execution of `lean_usize_to_nat` and `lean_nat_add` on small `Nat`s

* `computes_usizeToNat_small`: the Clight1 `lean_usize_to_nat`
  (`Clight1.LiteralHeader.usizeToNatFunction`, lean.h:1635-1640) of LP64, run by the concrete model
  on every `size_t` word `n` with `n.toNat < 2 ^ 63` (`n <= LEAN_MAX_SMALL_NAT`), has an execution
  returning `taggedWord n.toNat` (`lean_box(n)`), in every program whose `lean_box` is the Clight1
  `lean_box` of LP64 (a `CallTarget`) and at every runtime. `Clight1Literal.usizeToNat_computes`
  states the same for the program of a certificate; this form takes the call target instead, so a
  body that calls `lean_usize_to_nat` (`lean_nat_add`) can use it in `CallsReturn.call`. Its large
  branch `lean_big_usize_to_nat` is not reached.
* `computes_natAdd_small`: the Clight1 `lean_nat_add` (`NatAddClight.clight1NatAddFunction`,
  lean.h:1658-1663, behind the extern `Nat.add`), run on the tagged words `taggedWord a` and
  `taggedWord b` of every `a` and `b` with `a + b < 2 ^ 63`, has an execution returning
  `taggedWord (a + b)`, the scalar object of the sum. It holds at every runtime that includes the
  adapted `lean_is_scalar` (`IsScalarRuntimeLayer.Includes`) and in every program in which
  `lean_is_scalar` is that adapted external, `lean_unbox` is the inline header's body
  (`Clight1Header.unboxFunction`), `lean_usize_to_nat` is the Clight1 body of LP64 and its
  `lean_box` the Clight1 `lean_box` of LP64, over the same `lean_object *` (`boxPointer`): it covers
  all programs with these call targets, not one example. No contract of `lean_unbox`,
  `lean_usize_to_nat` or `lean_box` is assumed (`Unbox.computes_unbox`, `computes_usizeToNat_small`,
  `Bool.computes_box`), and neither `lean_nat_big_add` nor `lean_big_usize_to_nat` is called. On a
  heap argument, or on a sum of `2 ^ 63` or more, the theorem says nothing: that is the runtime's
  `lean_nat_big_add` or `lean_big_usize_to_nat`.

Here a call *has an execution returning* a value when it `Computes` that value: for every initial
memory there exists a final memory preserving its existing blocks such that, for every continuation,
some finite execution returns the stated value to `continuation.callContinuation` in that final
memory. Nothing is said about the other executions.
-/

namespace LeanCodegen.Tactic.Header.NatAdd

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.ClightSemantics
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.Runtime.Header.Inline
open LeanCodegen.EmitC
open LeanCodegen.EmitC.GeneratedMain
open LeanCodegen.EmitC.NatAddClight (Identifiers clight1NatAddFunction)

/-- `objectPointer headerIds` is the `lean_object *` of the inline header (`headerIds`). -/
local notation "objectPointer" => InlineHeaderClight.objectPointerType

/-- `usizeToNat initIds literalIds` is the Clight1 `lean_usize_to_nat` of LP64. -/
local notation "usizeToNat" => Clight1.LiteralHeader.usizeToNatFunction LP64ClightContext.context

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}

/-- **`lean_usize_to_nat` on a small word, at a call target.** In every program whose `lean_box` at
`initIds.box` is the Clight1 `lean_box` of LP64 (`CallTarget`), at every runtime, the Clight1
`lean_usize_to_nat` of LP64 over the identifiers `initIds` and `literalIds`, whose parameter `n`
differs from its two temporaries, has an execution returning, on every `size_t` word `n` with
`n.toNat < smallNatBound lean64` (`2 ^ 63`), the tagged word `taggedWord n.toNat`. Its large branch
`lean_big_usize_to_nat` is not reached. The statement is `Computes`: for every initial memory there
exists a final memory preserving its existing blocks such that, for every continuation, some finite
execution returns the stated value to `continuation.callContinuation` in that final memory. -/
theorem computes_usizeToNat_small (initIds : InitializationHeaderClight.Identifiers)
    {literalIds : LiteralInlineClight.Identifiers}
    (parameter_ne_first : literalIds.parameter ≠ literalIds.firstCallTemporary)
    (parameter_ne_second : literalIds.parameter ≠ literalIds.secondCallTemporary)
    (boxTarget : CallTarget program (usizeToNat initIds literalIds) initIds.box
      (Clight1.InitializationHeader.boxFunction LP64ClightContext.context initIds))
    {n : UInt64}
    (small : n.toNat < LeanCodegen.Runtime.smallNatBound LeanCodegen.RuntimeLimits.lean64) :
    Computes program runtime (usizeToNat initIds literalIds) [.long n]
      (.long (taggedWord n.toNat)) := by
  have byValue : scalarTypeBEq (LiteralInlineClight.sizeType LP64ClightContext.context)
      (LiteralInlineClight.sizeType LP64ClightContext.context) = true := rfl
  have read : parameterValue? (V := (clightModel program runtime).Value)
      [(literalIds.parameter, LiteralInlineClight.sizeType LP64ClightContext.context)] [.long n]
      literalIds.parameter (LiteralInlineClight.sizeType LP64ClightContext.context) =
        some (.long n) := by
    simp only [parameterValue?, byValue, ↓reduceIte]
  have limit : ∀ (temps : TempEnvironment (clightModel program runtime)) memory,
      evalExpr? (clightModel program runtime)
        (parameterValue? [(literalIds.parameter,
          LiteralInlineClight.sizeType LP64ClightContext.context)] [.long n]) temps memory
        (LiteralInlineClight.smallNatLimitExpression LP64ClightContext.context) =
        some (.long Clight1Literal.smallNatLimitWord) := fun _ memory =>
    Clight1Literal.sizeMaximum_shiftRight program runtime memory
  have boxType : InitializationHeaderClight.boxFunctionType LP64ClightContext.context =
      functionType (Clight1.InitializationHeader.boxFunction LP64ClightContext.context initIds) :=
    rfl
  refine computes_of_callsReturn (by simp) (byValueType_of_all rfl) rfl ⟨fun _ => rfl, trivial⟩
    fun temps => ?_
  rw [Clight1.LiteralHeader.usizeToNatFunction_body _ _ _ parameter_ne_first parameter_ne_second]
  refine .ifThenElse (u := .int Word32.one) (decision := true)
    (fun memory => by
      simp only [Clight1.LiteralHeader.smallNatCondition, evalExpr?,
        Clight1.LiteralHeader.usizeToNatFunction_parameters, read, limit temps memory]
      exact Clight1Literal.smallNat_compare_of_lt program runtime memory small)
    (fun memory => Clight1Literal.smallNat_boolValue program runtime memory) ?_
  rw [ite_eq_left rfl, Clight1.LiteralHeader.usizeToNatSmallBranch,
    LiteralInlineClight.boxFunctionExpression, boxType]
  refine .sequence (.call boxTarget
    (fun memory => by
      show evalArgs? _ _ _ _
        [.variable literalIds.parameter (LiteralInlineClight.sizeType LP64ClightContext.context)]
        [LiteralInlineClight.sizeType LP64ClightContext.context] = _
      simp only [evalArgs?, evalExpr?, Clight1.LiteralHeader.usizeToNatFunction_parameters, read]
      rfl)
    (Bool.computes_box initIds n) (.next (.tail fun memory => ?_)))
  simp [execStmt?, evalExpr?, TempEnvironment.set]
  rfl

/-- **`lean_nat_add` on two small `Nat`s.** In every program whose `lean_is_scalar` at
`ids.isScalar` is the adapted external (`ExternalTarget`), whose `lean_unbox` at `ids.unbox` is the
inline header's body `Clight1Header.unboxFunction headerIds`, whose `lean_usize_to_nat` at
`ids.usizeToNat` is the Clight1 body of LP64 over `initIds` and `literalIds`, and whose `lean_box`
at `initIds.box` is the Clight1 `lean_box` of LP64 (`CallTarget`s), over the `lean_object *` of
`headerIds` and of LP64 (`boxPointer`), at every runtime that includes the adapted `lean_is_scalar`,
the Clight1 `lean_nat_add` (`NatAddClight.clight1NatAddFunction`, lean.h:1658-1663) has an execution
returning, on the tagged words of every `a` and `b` with `a + b < 2 ^ 63`, the tagged word of
`a + b`, when its parameters `a1` and `a2` differ, its two unbox temporaries differ, and the
parameter of `lean_usize_to_nat` differs from its temporaries. Neither `lean_nat_big_add` nor
`lean_big_usize_to_nat` is called. The statement is `Computes`: for every initial memory there
exists a final memory preserving its existing blocks such that, for every continuation, some finite
execution returns the stated value to `continuation.callContinuation` in that final memory. -/
theorem computes_natAdd_small {ids : Identifiers} {headerIds : InlineHeaderClight.Identifiers}
    (initIds : InitializationHeaderClight.Identifiers)
    {literalIds : LiteralInlineClight.Identifiers}
    (first_ne_second : ids.first ≠ ids.second)
    (unbox_ne : ids.firstUnboxTemporary ≠ ids.secondUnboxTemporary)
    (parameter_ne_first : literalIds.parameter ≠ literalIds.firstCallTemporary)
    (parameter_ne_second : literalIds.parameter ≠ literalIds.secondCallTemporary)
    (isScalarTarget : ExternalTarget program (clight1NatAddFunction (objectPointer headerIds) ids)
      ids.isScalar AdaptedHeader.isScalar [objectPointer headerIds] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention)
    (unboxTarget : CallTarget program (clight1NatAddFunction (objectPointer headerIds) ids)
      ids.unbox (Clight1Header.unboxFunction headerIds))
    (usizeTarget : CallTarget program (clight1NatAddFunction (objectPointer headerIds) ids)
      ids.usizeToNat (usizeToNat initIds literalIds))
    (boxTarget : CallTarget program (usizeToNat initIds literalIds) initIds.box
      (Clight1.InitializationHeader.boxFunction LP64ClightContext.context initIds))
    (boxPointer : InitializationHeaderClight.objectPointerType LP64ClightContext.context =
      objectPointer headerIds)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {a b : Nat} (sumSmall : a + b < 2 ^ 63) :
    Computes program runtime (clight1NatAddFunction (objectPointer headerIds) ids)
      [.long (taggedWord a), .long (taggedWord b)] (.long (taggedWord (a + b))) := by
  have firstSmall : a < 2 ^ 63 := by omega
  have secondSmall : b < 2 ^ 63 := by omega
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
  have firstWord : (UInt64.ofNat a).toNat = a := UInt64.toNat_ofNat_of_lt' (by
    simp only [UInt64.size]; omega)
  have secondWord : (UInt64.ofNat b).toNat = b := UInt64.toNat_ofNat_of_lt' (by
    simp only [UInt64.size]; omega)
  have sumWord : (UInt64.ofNat a + UInt64.ofNat b).toNat = a + b := by
    rw [UInt64.toNat_add, firstWord, secondWord]
    exact Nat.mod_eq_of_lt (by omega)
  have usizeType : NatToIntClight.bigType (objectPointer headerIds) =
      functionType (usizeToNat initIds literalIds) := by
    rw [← boxPointer]
    rfl
  refine computes_of_callsReturn_reader
    (var := declaredParameterValue?
      [(ids.first, objectPointer headerIds), (ids.second, objectPointer headerIds)]
      [.long (taggedWord a), .long (taggedWord b)])
    (by simpa [clight1NatAddFunction] using first_ne_second)
    (fun _ member => by
      simp only [clight1NatAddFunction, List.mem_cons, List.not_mem_nil, or_false] at member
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
  rw [ite_eq_left rfl, NatAddClight.smallStatement, usizeType]
  refine .sequence (.sequence (.sequence (.sequence (.next (.call unboxTarget
    (fun memory => by
      show evalArgs? _ _ _ _ [.variable ids.first (objectPointer headerIds)]
        [objectPointer headerIds] = _
      simp only [evalArgs?, evalExpr?, firstRead]; rfl)
    (Unbox.computes_unbox headerIds (taggedWord a)) (.next (.call unboxTarget
    (fun memory => by
      show evalArgs? _ _ _ _ [.variable ids.second (objectPointer headerIds)]
        [objectPointer headerIds] = _
      simp only [evalArgs?, evalExpr?, secondRead]; rfl)
    (Unbox.computes_unbox headerIds (taggedWord b)) (.next ?_))))))))
  refine .call usizeTarget (vs := [.long (UInt64.ofNat a + UInt64.ofNat b)])
    (v := .long (taggedWord (a + b)))
    (fun memory => by
      show evalArgs? _ _ _ _ [.binary .add (.tempVariable ids.firstUnboxTemporary
        ScalarClight.uint64Type) (.tempVariable ids.secondUnboxTemporary ScalarClight.uint64Type)
        ScalarClight.uint64Type] [LiteralInlineClight.sizeType LP64ClightContext.context] = _
      simp only [evalArgs?, evalExpr?, TempEnvironment.set, unbox_ne, ↓reduceIte, firstUnboxed,
        secondUnboxed, Clight.Expr.typeOf, Option.bind]
      rfl)
    (by
      rw [← sumWord]
      exact computes_usizeToNat_small initIds parameter_ne_first parameter_ne_second boxTarget
        (by rw [sumWord, LeanCodegen.Runtime.smallNatBound_lean64]; exact sumSmall))
    (.next (.tail fun memory => ?_))
  simp [execStmt?, evalExpr?, TempEnvironment.set]
  rfl

end LeanCodegen.Tactic.Header.NatAdd
