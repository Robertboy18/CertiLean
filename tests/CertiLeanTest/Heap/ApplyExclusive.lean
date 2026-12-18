/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Heap.ApplyExclusive
import CertiLeanTest.Heap.ApplyShared

/-!
# Instances of the ownership contract of a saturating closure application

* `identity_frameOut`: the call relation `identity` of the one function `id`
  (`CertiLeanTest.Heap.ApplyShared`) keeps the frame law `CallFrameOut`. With
  `identity_contract` it is the satisfiable instance of the premises of
  `ApplyContractWith.saturatingKind`, which `identity_saturatingContract` applies.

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
  ApplyContractWith.saturatingKind (identity_contract _) identity_frameOut

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms identity_frameOut identity_saturatingContract

end CertiLeanTest.Heap.ApplyExclusive
