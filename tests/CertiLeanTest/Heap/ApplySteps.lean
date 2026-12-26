/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Heap.ApplyContract
import CertiLeanTest.Heap.DecrementKind
import CertiLean.Simulation.Concrete.Heap.ApplyExclusive
import CertiLeanTest.Heap.ApplyShared

section

/-!
# Instances of the ownership contract of a closure application

* `returnsClosure` and `returnsClosure_contract`: the application relation that applies a closure
  to no arguments, keeps the state and returns the closure has `ApplyContractWith` at every heap
  condition and the cost 0: the reference of the closure becomes the reference of the result. It is
  the satisfiable instance of the contract.
* `entered_applied`: at the state `entered` (`CertiLeanTest.Runtime.ClosureCascade`), whose
  locals read a closure of count 1, `let y := x` as an application of the owned closure `x` under
  that relation keeps `OwnedLocalsCovered` for `y` with closures in the heap
  (`OwnedLocalsCovered.apply_frameWith` at `State.KindHeap (·.Cascades true)`), and then `y` is
  ready for its final `dec` with closures (`DecrementReady.of_kindHeap`).

Each instance is one relation or one state; the theorems hold for every heap condition, cost,
application relation, frame and state.
-/

namespace CertiLeanTest.Heap.ApplyContract

open Lean
open CertiLean CertiLean.Runtime
open CertiLeanTest.Runtime.ClosureCascade (entered)
open CertiLeanTest.Heap.DecrementKind
open CertiLean.CompCert.V318.Concrete.Runtime (CountsFit DecrementReady)

/-- The application of a closure to no arguments that keeps the state and returns the closure. -/
def returnsClosure (closure : Value) (arguments : List Value) (state state' : State)
    (result : Value) : Prop :=
  arguments = [] ∧ state' = state ∧ result = closure

/-- `returnsClosure` keeps the ownership contract at every heap condition, at the cost 0. -/
theorem returnsClosure_contract (heap : State → Prop) :
    ApplyContractWith heap 0 returnsClosure := by
  intro closure arguments state state' result frame headroom run entry scope fits _ boxed _
  obtain ⟨rfl, rfl, rfl⟩ := run
  exact ⟨fun _ => rfl, entry, scope.1, scope.2, fits,
    boxed _ List.mem_cons_self⟩

/-- The counts of `entered` have room for no increment. -/
theorem entered_countsFit : CountsFit 0 entered := by
  intro address object lookup
  rcases entered_heap lookup with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [RefCount.IncrementFits]

/-- **`OwnedLocalsCovered.apply_frameWith` at `entered`.** The application of the owned closure
`x` (`_uniq.1`) under `returnsClosure`, bound to `y` (`_uniq.2`), owns `y`, keeps the closure
heap, and `y` is then ready for its final `dec` with closures. -/
theorem entered_applied :
    OwnedLocalsCovered [] [uniqFVarId 2] (entered.write (uniqFVarId 2) (.heap 0)) ∧
      DecrementReady (uniqFVarId 2) (entered.write (uniqFVarId 2) (.heap 0)) true := by
  obtain ⟨covered, children, heap, _, _, _⟩ :=
    OwnedLocalsCovered.apply_frameWith (consumed := [uniqFVarId 1]) (kept := [])
      (heap := (·.KindHeap (·.Cascades true))) (headroom := 0) (arguments := [])
      (entered_covered (uniqFVarId 1)) (returnsClosure_contract _)
      (fun _ _ _ heap => heap.write _ _) ⟨entered_children, entered_kindHeap⟩ entered_countsFit
      rfl (fun address member => by
        cases List.mem_singleton.mp member
        rfl)
      (fun value member scalar => by
        cases List.mem_singleton.mp member
        nofun)
      (by decide) ⟨rfl, rfl, rfl⟩ nofun
  exact ⟨covered, DecrementReady.of_kindHeap covered List.mem_cons_self children heap
    fun _ cascades => cascades⟩

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms returnsClosure_contract entered_countsFit entered_applied

end CertiLeanTest.Heap.ApplyContract

end

section

/-!
# Instances of the ownership contract of a saturating closure application

* `identity_frameOut`: the call relation `identity` of the one function `id`
  (`CertiLeanTest.Heap.ApplyShared`) keeps the frame law `CallFrameOut`.
* `identity_saturatingContract`: `ApplyContractWith.saturatingKind` at `identity_contract`, the
  satisfiable instance of its premise.

Each instance is one relation or one state; the theorems hold for every call relation, signature,
heap condition, cost and state.
-/

namespace CertiLeanTest.Heap.ApplyExclusive

open Lean
open CertiLean CertiLean.Runtime
open CertiLeanTest.Heap.ApplyShared

/-- `identity` keeps the frame law: it returns in the state it is called from. -/
theorem identity_frameOut : CallFrameOut identity := by
  intro callee arguments state state' result cell object lookup _ _ _ _ run
  obtain ⟨named, single, same⟩ := run
  exact ⟨State.eraseObject state cell, ⟨named, single, rfl⟩, Heap.erase_self _ _, Nat.le_refl _,
    same.trans (State.eraseObject_restore lookup)⟩

/-- **`ApplyContractWith.saturatingKind` at `identity`.** Every saturating application of a
closure of `id`, exclusive or shared, keeps the ownership contract of a closure application at
every payload kind and cost. -/
theorem identity_saturatingContract (kind : Payload → Prop) (cost : Nat) :
    ApplyContractWith
      (fun state => state.KindHeap kind ∧
        state.AllPayloads (ClosureTyped identitySignature identityObjects cost))
      cost (saturatingApplyClosure identity) :=
  ApplyContractWith.saturatingKind (identity_contract _)

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms identity_frameOut identity_saturatingContract

end CertiLeanTest.Heap.ApplyExclusive

end
