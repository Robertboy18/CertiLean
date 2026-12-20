/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.RefCount.Held
import CertiLean.Runtime.RefCount.LastReference

/-!
# Tests: a held reference keeps its object alive

Two instances of `Increment.heldAlive` on a heap of one constructor with no field at address 0,
named once by the worklist `[.heap 0]`: at count 1, where the increment has room and the release of
the worklist leaves the count at 1, and at count `2 ^ 31 - 1`, where the increment has no room,
the count saturates and the release keeps the object. The theorems are proved for every state,
worklist and count; these are two examples, one for each case of the proof.

Two instances of `RefCount.increment_singleOrStuck` at a multi-threaded count: with room the count
keeps its kind (`RefCount.KeepsKind`) and its shape, and at the bound it saturates to `stuck`.
-/

namespace CertiLeanTest.Runtime.Held

open CertiLean.Runtime

/-- One constructor with no field at address 0, with the single-threaded count `references`. -/
def cell (references : Nat) : State where
  locals := fun _ => none
  heap := fun address => if address = 0 then
    some ⟨⟨.singleThreaded references, 0, 0⟩, .constructor [] [] []⟩ else none
  next := 1

theorem below (references : Nat) : (cell references).HeapBelowNext := by
  intro address object lookup
  by_cases zero : address = 0
  · simp [cell, zero]
  · simp [cell, zero] at lookup

/-- At every positive count the worklist `[.heap 0]` is `ReleaseReady`. -/
theorem ready {references : Nat} (positive : 0 < references) :
    ReleaseReady (cell references) [.heap 0] := by
  apply ReleaseReady.of_allocated
  · intro address member
    obtain rfl := Value.heap.inj (List.mem_singleton.mp member)
    simp [cell]
  · intro holder address object lookup named
    by_cases zero : holder = 0
    · simp only [cell, zero, ↓reduceIte, Option.some.injEq] at lookup
      subst lookup
      simp [Payload.refsTo] at named
    · simp [cell, zero] at lookup
  · intro address object lookup
    by_cases zero : address = 0
    · subst zero
      simp only [cell, ↓reduceIte, Option.some.injEq] at lookup
      subst lookup
      refine .inr (.inr ⟨references, rfl, .inl ⟨[], [], [], rfl⟩, ?_⟩)
      simp [State.heapRefs, cell, Payload.refsTo]
      omega
    · simp [cell, zero] at lookup

/-- With room: after `inc` and the release of `[.heap 0]`, the cell is still allocated. -/
example {rest : List Value} {final : State}
    (release : SynchronousRelease [.heap 0]
      ((cell 1).replaceObject 0 (HeapObject.withReferences
        ⟨⟨.singleThreaded 1, 0, 0⟩, .constructor [] [] []⟩ ((RefCount.singleThreaded 1).increment 1)))
      rest final) :
    ∃ object, final.heap 0 = some object ∧
      (object.header.references = .uncounted ∨ object.header.references = .stuck ∨
        ∃ references, object.header.references = .singleThreaded references ∧ 1 ≤ references) :=
  Increment.heldAlive (ready (by decide)) (below 1) (.root (List.mem_singleton_self _))
    (.heap (check := false) rfl) (by decide) release

/-- Without room: the count `2 ^ 31 - 1` saturates, and the release keeps the cell. -/
example {rest : List Value} {final : State}
    (release : SynchronousRelease [.heap 0]
      ((cell (2 ^ 31 - 1)).replaceObject 0 (HeapObject.withReferences
        ⟨⟨.singleThreaded (2 ^ 31 - 1), 0, 0⟩, .constructor [] [] []⟩
        ((RefCount.singleThreaded (2 ^ 31 - 1)).increment 1)))
      rest final) :
    ∃ object, final.heap 0 = some object ∧
      (object.header.references = .uncounted ∨ object.header.references = .stuck ∨
        ∃ references, object.header.references = .singleThreaded references ∧ 1 ≤ references) :=
  Increment.heldAlive (ready (by decide)) (below _) (.root (List.mem_singleton_self _))
    (.heap (check := false) rfl) (by decide) release

/-- The saturated increment gives `stuck`: the second example is the case without room. -/
example : (RefCount.singleThreaded (2 ^ 31 - 1)).increment 1 = .stuck := by
  simp [RefCount.increment]

/-- A multi-threaded count with room keeps its kind, so the increment keeps its shape. -/
example : ((RefCount.multiThreaded 5).increment 1).SingleOrStuck ↔
    (RefCount.multiThreaded 5).SingleOrStuck :=
  RefCount.increment_singleOrStuck (.inr ⟨5, rfl, by decide⟩)

/-- At the bound a multi-threaded count saturates to `stuck`, so it does not keep its kind. -/
example : (RefCount.multiThreaded (0x60000000 - 1)).increment 1 = .stuck := by
  simp [RefCount.increment]

/-- info: 'CertiLean.Runtime.Increment.heldAlive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Increment.heldAlive

end CertiLeanTest.Runtime.Held
