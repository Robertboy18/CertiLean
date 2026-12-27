/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Runtime.RefCount.Encoding
public import CertiLean.Runtime.RefCount.KeptFields
public import CertiLean.Runtime.RefCount.LastReference

/-!
# Releasing one object without children

A scalar array or an MPZ has no child pointers. One decrement affects
only that object, and a surviving count encodes the machine decrement.
-/

@[expose] public section

namespace CertiLean.Runtime

/-- A generic decrement of an object with no owned children changes only its
count or erases it at the last reference. This also covers persistent counts. -/
theorem ReferenceDecrement.leaf_state {s final : State} {a : Address} {o : HeapObject}
    {check : Bool} (lookup : s.heap a = some o) (leaf : o.payload.synchronousChildren? = some [])
    (drop : ReferenceDecrement (.heap a) 1 check false none s final) :
    final = match o.header.references.decrementNonfinal with
      | none => s.eraseObject a
      | some rc => s.replaceObject a (o.withReferences rc) := by
  by_cases last : o.header.references.Final
  · rw [last.decrementNonfinal_eq_none]
    cases (ReferenceDecrement.last_iff lookup last leaf).mp drop with
    | refl => rfl
    | tail step _ => cases step
  · cases drop with
    | genericHeap _ release =>
      cases SynchronousRelease.decrementNonfinal_of_not_final lookup last release check none with
      | heap found dec =>
        obtain rfl := Option.some.inj (lookup.symm.trans found)
        rw [dec]

variable {s final : State} {a b : Address} {o later : HeapObject} {check : Bool}

/-- Every live count on an object without children has a complete release,
including the last reference. No reachability assumption is needed for this release. -/
theorem ReferenceDecrement.leaf_exists
    (lookup : s.heap a = some o) (leaf : o.payload.synchronousChildren? = some [])
    (live : o.header.references.Live) :
    ∃ kept, ReferenceDecrement (.heap a) 1 check false none s kept := by
  have canDrop (r : RefCount) (ok : r.Live) :
      r.Final ∨ ∃ next, r.decrementNonfinal = some next := by
    match r, ok with
    | .singleThreaded 1, _ => exact .inl .singleThreaded
    | .multiThreaded 1, _ => exact .inl .multiThreaded
    | .singleThreaded (_ + 2), _ | .multiThreaded (_ + 2), _
    | .uncounted, _ | .stuck, _ => exact .inr ⟨_, rfl⟩
  rcases canDrop _ live with last | ⟨_, dec⟩
  · exact ⟨_, (ReferenceDecrement.last_iff lookup last leaf).mpr (.refl _ _)⟩
  · exact ⟨_, .genericHeap rfl (.tail (.nonfinal lookup dec) (.refl _ _))⟩

/-- A drop of a leaf leaves every other heap entry unchanged. -/
theorem ReferenceDecrement.leaf_other
    (drop : ReferenceDecrement (.heap a) 1 check false none s final)
    (lookup : s.heap a = some o) (leaf : o.payload.synchronousChildren? = some [])
    (ne : b ≠ a) : final.heap b = s.heap b := by
  rw [drop.leaf_state lookup leaf]
  split <;> simp [State.eraseObject, Heap.erase, State.replaceObject, Heap.insert, ne]

/-- A surviving leaf keeps its payload and has exactly the new logical count
corresponding to the runtime count word. -/
theorem ReferenceDecrement.leaf_survives {rc : Int32}
    (drop : ReferenceDecrement (.heap a) 1 check false none s final)
    (lookup : s.heap a = some o) (leaf : o.payload.synchronousChildren? = some [])
    (encoding : o.header.references.Encodes rc) (live : final.heap a = some later) :
    ∃ next word, RcModel.decRef rc = some word ∧ RefCount.Encodes next word ∧
      later = o.withReferences next := by
  rw [drop.leaf_state lookup leaf] at live
  rcases encoding.decRef with ⟨_, last⟩ | ⟨next, word, step, dec, encoded⟩
  · rw [last.decrementNonfinal_eq_none] at live
    simp [State.eraseObject] at live
  · rw [dec] at live
    change (s.replaceObject a (o.withReferences next)).heap a = _ at live
    dsimp only [State.replaceObject] at live
    rw [Heap.insert_self] at live
    cases live
    exact ⟨_, _, step, encoded, rfl⟩

end CertiLean.Runtime
