/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.RefCount.ReleaseReady

/-!
# A held reference keeps its object alive, at every count

An increment before a release (`inc x; …; dec y`) is safe when the references taken by the
increment keep the object of `x` alive across the release of `y`, which may free `y` and cascade
into its fields. This module proves that rule for every count, without a headroom premise:

* `SynchronousReleaseStep.keepsStuck`, `SynchronousRelease.keepsStuck`: a saturated object
  (count `stuck`) is never freed and never changed by a release. A release step on it is the
  non-final decrement `stuck ↦ stuck` (`RefCount.decrementNonfinal`), and `stuck` is not `Final`.
  The C side is the drop band of the `m_rc` word (`Runtime.RefCount.Sticky`): an increment without
  room lands in it, and `lean_dec_ref` leaves its words as they are.
* `Increment.heldAlive`: on a heap below its frontier where the worklist `worklist` is
  `ReleaseReady`, after an increment by `count > 0` of an object `address` that the worklist
  reaches, every synchronous release of `worklist` (the references held before the increment)
  ends in a state where `address` is still allocated with a count that is uncounted, stuck, or a
  single-threaded count of at least `count`: the increment and the release keep `ReleaseReady`
  of the remaining worklist with the `count` new references (`ReleaseReady.increment`, which
  saturates a count without room, and `ReleaseReady.release`).

All results hold for every state, worklist, object and count.
-/

@[expose] public section

namespace CertiLean.Runtime

/-- **A release step never frees or changes a saturated object.** -/
theorem SynchronousReleaseStep.keepsStuck {worklist worklist' : List Value} {state state' : State}
    {address : Address} {object : HeapObject}
    (step : SynchronousReleaseStep worklist state worklist' state')
    (lookup : state.heap address = some object) (stuck : object.header.references = .stuck) :
    state'.heap address = some object := by
  cases step with
  | tagged | uncounted => exact lookup
  | nonfinal targetLookup decrement =>
    simp only [State.replaceObject, Heap.insert]
    split
    · next same =>
      subst same
      obtain rfl := Option.some.inj (lookup.symm.trans targetLookup)
      rw [stuck] at decrement
      obtain rfl := (Option.some.inj decrement).symm
      rw [← stuck]
      rfl
    · exact lookup
  | final targetLookup final =>
    simp only [State.eraseObject, Heap.erase]
    split
    · next same =>
      subst same
      obtain rfl := Option.some.inj (lookup.symm.trans targetLookup)
      rw [stuck] at final
      cases final
    · exact lookup

/-- **A release never frees or changes a saturated object.** -/
theorem SynchronousRelease.keepsStuck {worklist worklist' : List Value} {state state' : State}
    {address : Address} {object : HeapObject}
    (release : SynchronousRelease worklist state worklist' state')
    (lookup : state.heap address = some object) (stuck : object.header.references = .stuck) :
    state'.heap address = some object := by
  induction release with
  | refl => exact lookup
  | tail step _ next => exact next (step.keepsStuck lookup stuck)

/--
**A held reference keeps its object alive across a release, at every count.** On a heap below its
frontier where `worklist` is `ReleaseReady`, let `address` be an object that the worklist reaches,
incremented by `count > 0`. Every synchronous release of `worklist` from the state after the
increment ends in a state where `address` is allocated, with a count that is uncounted, saturated,
or single-threaded and at least `count`: the references that the increment took are still held.
No headroom premise: a count without room saturates and is never released.
-/
theorem Increment.heldAlive {closures bigs scalars : Bool} {state incremented final : State}
    {worklist rest : List Value} {address : Address} {count : Nat} {check : Bool}
    (ready : ReleaseReady state worklist closures bigs scalars)
    (bounded : state.HeapBelowNext)
    (reached : Reaches state worklist address)
    (step : Increment (.heap address) count check false state incremented)
    (positive : 0 < count)
    (release : SynchronousRelease worklist incremented rest final) :
    ∃ object, final.heap address = some object ∧
      (object.header.references = .uncounted ∨ object.header.references = .stuck ∨
        ∃ references, object.header.references = .singleThreaded references ∧
          count ≤ references) := by
  cases step with
  | heap lookup =>
  -- The new references stay in the worklist behind the release.
  have held := ready.increment (count := count) reached lookup
  have heldLast :=
    held.perm (List.perm_append_comm (l₁ := List.replicate count (Value.heap address)))
  have after := heldLast.release
    (State.replaceObject_heapBelowNext _ _ _ _ bounded lookup)
    (release.append (List.replicate count (Value.heap address)))
  have member : Value.heap address ∈ rest ++ List.replicate count (Value.heap address) :=
    List.mem_append_right _ (List.mem_replicate.mpr ⟨Nat.ne_of_gt positive, rfl⟩)
  obtain ⟨kept, keptLookup, keptCounted⟩ := after address (.root member)
  refine ⟨kept, keptLookup, keptCounted.imp id <| Or.imp id fun ⟨references, single, _, bound⟩ =>
    ⟨references, single, ?_⟩⟩
  have copies : count ≤ (rest ++ List.replicate count (Value.heap address)).count
      (.heap address) := by
    rw [List.count_append, List.count_replicate_self]
    exact Nat.le_add_left _ _
  omega

end CertiLean.Runtime
