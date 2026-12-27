/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Of.Nat
public import CertiLean.Contract.Rows.Nat.Compare

/-!
# The execution of `lean_uintN_of_nat` on a small `Nat` at call targets

The header rows of `UInt8.ofNat` to `USize.ofNat` (`lean_uint8_of_nat` to `lean_usize_of_nat`,
lean.h:2252, 2290, 2327, 2365, 2443, Lean 4.37.0) for the Clight1 body
`OfNatClight.clight1OfNatFunction`:

* `computes_uintOfNat_small`: on the tagged scalar of every `n < 2 ^ 63`, the function of every kind
  has an execution returning the word `Contract.OfNat.resultValue kind n` (`n` modulo the width), at
  every program whose `lean_is_scalar` is the adapted external and whose `lean_unbox` is the Clight1
  `lean_unbox` of the inline header (`CallTarget`), and at every runtime that includes the adapted
  `lean_is_scalar`. `lean_uintN_of_big_nat` is not called.

This is the call-route form of the scalar branch: no contract of `lean_unbox` is assumed
(`Unbox.computes_unbox`), unlike `Contract.OfNat.ofNat_callReturn`, whose `lean_unbox` is the
contract's. The `n < 2 ^ 63` premise is the scope of the row: a larger `Nat` is a big object, whose
branch calls the runtime's `lean_uintN_of_big_nat` (`LEAN_EXPORT`), and the row says nothing. The
row holds for every program and runtime with these call targets and every kind, not for one
example. `Tactic.Certify.Calls.intOfNatDispatcherNodes` takes it at the dispatcher for the four
fixed widths, in imported and linked recordings.

Here a call *has an execution returning* a value when it `Computes` that value: for every initial
memory there exists a final memory preserving its existing blocks such that, for every continuation,
some finite execution returns the stated value to `continuation.callContinuation` in that final
memory. Nothing is said about the other executions.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.UIntOfNat

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.OfNatClight (clight1OfNatFunction)

/-- `objectPointer headerIds` is the `lean_object *` of the inline header (`headerIds`). -/
local notation "objectPointer" => InlineHeaderClight.objectPointerType

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}

/-- **`lean_uintN_of_nat` on a small `Nat`.** The Clight1 `lean_uint8_of_nat` to `lean_usize_of_nat`
of `kind` (`OfNatClight.clight1OfNatFunction`) at `ids`, whose `lean_is_scalar` at `ids.isScalar` is
the adapted external and whose `lean_unbox` at `ids.unbox` is the Clight1 `lean_unbox` of the inline
header, has an execution returning, on the tagged scalar of every `n < 2 ^ 63`, the word
`Contract.OfNat.resultValue kind n` (`n` modulo the width), at every program with these call targets
and every runtime that includes the adapted `lean_is_scalar`: the `Computes` form of the scalar
branch, for the call route. The statement is `Computes`: for every initial memory there exists a
final memory preserving its existing blocks such that, for every continuation, some finite execution
returns the stated value to `continuation.callContinuation` in that final memory. -/
theorem computes_uintOfNat_small {ids : OfNatClight.Identifiers}
    {headerIds : InlineHeaderClight.Identifiers} (kind : Source.ScalarKind)
    (isScalarTarget : ExternalTarget program
      (clight1OfNatFunction (Contract.OfNat.clightKind kind) (objectPointer headerIds) ids)
      ids.isScalar AdaptedHeader.isScalar [objectPointer headerIds] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention)
    (unboxTarget : CallTarget program
      (clight1OfNatFunction (Contract.OfNat.clightKind kind) (objectPointer headerIds) ids)
      ids.unbox (Clight1Header.unboxFunction headerIds))
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {n : Nat} (small : n < 2 ^ 63) :
    Computes program runtime
      (clight1OfNatFunction (Contract.OfNat.clightKind kind) (objectPointer headerIds) ids)
      [.long (taggedWord n)] (Contract.OfNat.resultValue kind n) := by
  have unboxed : taggedWord n >>> 1 = UInt64.ofNat n := Contract.OfNat.taggedWord_shiftRight small
  obtain ⟨converted, casts⟩ : ∃ converted, ∀ memory,
      OfNatClight.ScalarCasts (clightModel program runtime) (Contract.OfNat.clightKind kind) memory
        (.long (UInt64.ofNat n)) converted := by
    cases kind
    · exact ⟨_, fun _ => ⟨_, rfl, rfl⟩⟩
    · exact ⟨_, fun _ => ⟨_, rfl, rfl⟩⟩
    · exact ⟨_, fun _ => ⟨_, rfl, rfl⟩⟩
    · exact ⟨_, fun _ => ⟨_, rfl, rfl⟩⟩
    · exact ⟨_, fun _ => rfl⟩
  have returned : ∀ memory, (clightModel program runtime).cast converted
      (Contract.OfNat.clightKind kind).width.operationType
        (Contract.OfNat.clightKind kind).width.type memory =
          some (Contract.OfNat.resultValue kind n) := fun memory => by
    obtain ⟨v, first, later⟩ := Contract.OfNat.ofNat_casts program runtime memory kind n
    have second := casts memory
    unfold OfNatClight.ScalarCasts at first second
    split at first
    · rename_i narrow named
      rw [named] at second
      obtain ⟨a, a₁, a₂⟩ := first
      obtain ⟨b, b₁, b₂⟩ := second
      cases Option.some.inj (a₁.symm.trans b₁)
      cases Option.some.inj (a₂.symm.trans b₂)
      exact later
    · rename_i named
      rw [named] at second
      cases Option.some.inj (first.symm.trans second)
      exact later
  have argumentRead : declaredParameterValue? (V := (clightModel program runtime).Value)
      [(ids.argument, objectPointer headerIds)] [.long (taggedWord n)]
      ids.argument (objectPointer headerIds) = some (.long (taggedWord n)) :=
    declaredParameterValue?_cons_self [] []
      (NatCompare.objectPointerType_declarationTypeBEq headerIds)
  refine computes_of_callsReturn_reader
    (var := declaredParameterValue? [(ids.argument, objectPointer headerIds)]
      [.long (taggedWord n)])
    (by simp [clight1OfNatFunction])
    (fun _ member => by cases List.mem_singleton.mp member; exact .pointer _ _) rfl
    ⟨fun _ => rfl, trivial⟩ member_of_declaredParameterValue? fun temps => ?_
  refine .sequence (.sequence (.sequence (.next (.external isScalarTarget
    (fun memory => by simp only [evalArgs?, evalExpr?, argumentRead]; rfl)
    (fun memory => ⟨_, memory, .refl memory,
      isScalar.call (.tagged (IsScalarRuntimeLayer.taggedWord_odd n))⟩) (.next ?_)))))
  refine .ifThenElse (u := .int (UInt32.ofNat 1)) (decision := true)
    (fun _ => by simp [evalExpr?, setOptionalTemp, TempEnvironment.set]) (fun _ => rfl) ?_
  refine .sequence (.sequence (.next (.call unboxTarget
    (fun memory => by
      show evalArgs? _ _ _ _ [.variable ids.argument (objectPointer headerIds)]
        [objectPointer headerIds] = _
      simp only [evalArgs?, evalExpr?, argumentRead]; rfl)
    (Unbox.computes_unbox headerIds (taggedWord n)) (.next ?_))))
  refine .setTemp (u := converted) (fun memory => ?_) (.next ?_)
  · have cast := casts memory
    unfold OfNatClight.ScalarCasts at cast
    unfold OfNatClight.scalarValue
    split at cast
    · rename_i narrow named
      rw [named]
      obtain ⟨narrowed, first, second⟩ := cast
      simp only [evalExpr?, TempEnvironment.set, ↓reduceIte, Option.bind, unboxed,
        Clight.Expr.typeOf, first, second]
    · rename_i named
      rw [named]
      simp only [evalExpr?, TempEnvironment.set, ↓reduceIte, Option.bind, unboxed,
        Clight.Expr.typeOf, cast]
  refine .tail fun memory => ?_
  simp only [execStmt?, evalExpr?, TempEnvironment.set, ↓reduceIte, Option.bind,
    Clight.Expr.typeOf, clight1OfNatFunction, returned memory]
  rfl

end CertiLean.Tactic.Header.UIntOfNat
