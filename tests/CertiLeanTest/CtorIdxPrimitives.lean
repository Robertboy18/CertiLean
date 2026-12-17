/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Source.ByteTag
import CertiLeanTest.CtorIdxLowering

/-! The concrete source model determines the new enum body's result; the old literal-only
primitive contract does not. Both tests use the declaration from the lowering regression. -/

namespace CertiLeanTest.CtorIdxPrimitives

open Lean Compiler.LCNF CertiLean CertiLean.EmitC
open CertiLean.Runtime
open CtorIdxLowering

theorem concrete_source (globals : GlobalInfo) (byte : UInt8) (state : State)
    (input : state.read toneParameter.fvarId = some (.scalar (.uint8 byte))) (joins : JoinEnv) :
    ∃ final : State, (∀ outcome, Exec (model (Source.Model.prims.withPartialApply globals))
      joins state toneCode outcome ↔ outcome = .returned (.tagged byte.toNat) final) ∧
      final.heap = state.heap ∧ final.next = state.next :=
  ⟨_, fun outcome => Source.Model.exec_byteTag_iff (closurePartialApply globals)
    input rfl rfl joins outcome, rfl, rfl⟩

private def primitives (answer : Nat) : Primitives where
  byteOrder := .little
  literal := LiteralEvaluation RuntimeLimits.lean64
  box := BoxEvaluation .little
  unbox := UnboxEvaluation .little
  decrement := ReferenceDecrement
  call name args state final result := name = ``getObjTagNat ∧ args = [.erased, .tagged 0] ∧
    final = state ∧ result = .tagged answer
  partialApply _ _ _ _ _ := False
  applyClosure _ _ _ _ _ := False
  reset _ _ _ _ _ := False
  reuse _ _ _ _ _ _ _ := False
  delete _ _ _ := False

/-- Even exact concrete literals, boxing and decrement allow every natural as the source answer
at the valid input zero when the tag call itself is unrestricted. -/
theorem literal_only_allows (answer : Nat) :
    toneParameter.type = ImpureType.uint8 ∧
    LiteralRefinement (primitives answer) RuntimeLimits.lean64 ∧
    ∃ final, Exec (model (primitives answer)) .empty
      (State.empty.write toneParameter.fvarId (.scalar (.uint8 0))) toneCode (.returned (.tagged answer) final) := by
  let runtime := model (primitives answer)
  have box (state : State) : runtime.box ImpureType.uint8 (.scalar (.uint8 0)) state state (.tagged 0) :=
    BoxEvaluation.uint8 (value := 0)
  have call (state : State) : runtime.call ``getObjTagNat [.erased, .tagged 0] state state (.tagged answer) :=
    ⟨rfl, rfl, rfl, rfl⟩
  have release (state : State) : runtime.decrement (.tagged 0) 1 true false none state state :=
    ReferenceDecrement.taggedChecked 0 1 rfl state
  exact ⟨rfl, fun _ _ _ _ step => step, _, .letStep (.box rfl (box _))
    (.letStep (.fullApply (.cons .erased (.cons (.fvar rfl) .nil)) (call _))
      (.decrement rfl (release _) (.return rfl)))⟩

end CertiLeanTest.CtorIdxPrimitives
