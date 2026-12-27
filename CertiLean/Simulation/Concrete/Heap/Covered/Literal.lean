/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.Covered.Locals
public import CertiLean.Source.Ownership.Closure
public import CertiLean.Source.Ownership.Final

/-!
# A `Nat` literal on the owned-locals fact

* `OwnedLocalsCovered.natLiteral`: binding the value of a `Nat` literal (`LiteralEvaluation` at
  `RuntimeLimits.lean64`) to a new local keeps `OwnedLocalsCovered` with the new local owned. A
  small literal is a tagged value and keeps the heap; a large one allocates a fresh `mpz` cell of
  count one (`State.CoversExcept.allocate`). For every program and every state.
-/

@[expose] public section

namespace CertiLean.Runtime

open Lean

/-- A `Nat` literal on `OwnedLocalsCovered`: binding the result of `LiteralEvaluation` of a `Nat`
literal to a local `resultId` that no owned local names keeps `OwnedLocalsCovered` for `resultId`
and the owned locals, with the same frame, in a heap whose objects have present synchronous
children. The tagged case keeps the heap; the `mpz` case allocates a cell of count one that no
object or token names (`State.CoversExcept.allocate`). -/
theorem OwnedLocalsCovered.natLiteral {frame : List Value} {owned : List FVarId}
    {state later : State} {resultId : FVarId} {value : Nat} {result : Value}
    (ready : OwnedLocalsCovered frame owned state)
    (children : Source.Ownership.Invariant.ChildrenPresent state)
    (step : LiteralEvaluation RuntimeLimits.lean64 (.nat value) state later result)
    (fresh : ∀ other ∈ owned, other.name ≠ resultId.name) :
    OwnedLocalsCovered frame (resultId :: owned) (later.write resultId result) := by
  have entry : Source.Ownership.Invariant.Entry (owned.filterMap state.read ++ frame) state
      state := ready
  have head : ∀ (s : State) (v : Value), (s.write resultId v).read resultId = some v := by
    intro s v
    rw [State.read_write]
    simp
  cases step with
  | natImmediate _ =>
      have entry' : Source.Ownership.Invariant.Entry
          (.tagged value :: (owned.filterMap state.read ++ frame)) state state :=
        ⟨entry.rel, entry.below,
          fun address object references hlookup hreferences => by
            have h := entry.covers address object references hlookup hreferences
            simpa [ownedAddressCount_cons, Value.ownedAddressCount_tagged] using h,
          fun address hmem => entry.live address (by simpa using hmem)⟩
      show Source.Ownership.Invariant.Entry (_ ++ frame) _ _
      rw [List.filterMap_cons, head, Source.Ownership.Invariant.filterMap_read_write fresh]
      exact entry'.write resultId _
  | natMPZ _ =>
      have hnot : Value.heap state.next ∉ [] ++ [] ++ (owned.filterMap state.read ++ frame) ++ [] :=
        fun hmem => by
          rw [List.append_nil] at hmem
          obtain ⟨object, hobject⟩ := Option.isSome_iff_exists.mp (entry.live _ hmem)
          exact Nat.lt_irrefl _ (entry.below _ object hobject)
      have entry' : Source.Ownership.Invariant.Entry
          (.heap state.next :: (owned.filterMap state.read ++ frame))
          (state.allocate (HeapObject.initialMPZ value)).1
          (state.allocate (HeapObject.initialMPZ value)).1 := by
        refine ⟨Source.Ownership.Invariant.Rel.refl _,
          state.allocate_heapBelowNext _ entry.below,
          (State.CoversExcept.allocate (front := []) (fields := [])
            (hreferences := rfl) (hchildren := rfl) (entry.covers.coversExcept []) (by simp)
            (ownedAddressCount_eq_zero hnot)
            (children.heapOwnedCountExcept_next entry.below [])).covers_of_nil, ?_⟩
        intro address hmem
        rcases List.mem_cons.mp hmem with hsame | hrest
        · cases hsame
          rw [State.allocate_lookup]
          rfl
        · exact state.allocate_isSome _ (entry.live _ hrest)
      show Source.Ownership.Invariant.Entry (_ ++ frame) _ _
      rw [List.filterMap_cons, head, Source.Ownership.Invariant.filterMap_read_write fresh]
      exact entry'.write resultId _

end CertiLean.Runtime
