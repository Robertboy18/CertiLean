/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.RefCount.RunKeeps

/-!
# The covering through every decrement

`State.Covers roots worklist` (every counted object has at least as many references as owners
among `roots`, the heap edges and `worklist`) is the ownership invariant of a run whose
references may leak. A generic decrement is a release, which keeps it
(`SynchronousRelease.preserves_covers`) and frees no object of a root
(`SynchronousRelease.heap_isSome_of_covers`). This module proves the same for the decrements of
a known layout (`lean_dec_ref_known`): a shared object is released as a generic decrement; an
exclusive constructor (count 1) releases its first object fields one by one while it stays
allocated (`ConstructorReleaseFields`), and is then erased.

* `State.heapOwnedCount_eraseObject_le`: erasing an object never adds a heap edge.
* `ConstructorReleaseField.heap_isSome_of_ownershipBalanced`: the release of one field of a
  constructor of count 1 that the roots own once, from a balanced state below its frontier,
  frees no object of a root.
* `ConstructorReleaseFields.heap_isSome_of_ownershipBalanced`: the same for the release of a
  prefix of fields, which also keeps the balance.
* `State.Covers.exclusiveBalanced`: the cell of a known exclusive decrement, owned only by the
  decremented value, in the balanced state with the surplus references as roots.
* `ReferenceDecrement.coversRoots`: every non-persistent decrement of `.heap address` (`lean_dec`,
  `lean_dec_ref`, the decrements of a known layout, shared or exclusive), from a state below its
  frontier that covers `roots` and `[.heap address]`, covers `roots` after it and frees no object
  of a root.

The exclusive case counts the references of the constructor's cell: the cell has count 1 and
the decremented value owns it, so no root and no heap edge does; with the surplus references as
roots (`State.Covers.ownershipBalanced_surplus`) the state is balanced, and the field releases
keep the balance and the cell
(`ConstructorReleaseField.preserves_ownershipBalanced_of_heapBelowNext_withRoots`); the final
erasure removes the cell, which no root holds, and only lowers the heap edges. All
statements are for every state, every list of roots and every decrement.
-/

@[expose] public section

namespace CertiLean.Runtime

/-- Erasing an object never adds a heap edge: the edges into every address after
`eraseObject` are at most those before. -/
theorem State.heapOwnedCount_eraseObject_le (state : State) (address target : Address) :
    (state.eraseObject address).heapOwnedCount target ≤ state.heapOwnedCount target := by
  unfold State.heapOwnedCount State.eraseObject
  rcases Nat.lt_or_ge address state.next with below | above
  · rw [Heap.ownedCountUpTo_erase state.heap address state.next target below]
    exact Nat.le_add_left _ _
  · rw [Heap.ownedCountUpTo_erase_above state.heap address state.next target above]
    exact Nat.le_refl _

/-- The release of one object field of a constructor of count 1 that `roots` own once, from a
balanced state below its frontier, frees no object of a root: the field's release runs as on the
state where the slot is already cleared
(`SynchronousRelease.clearConstructorField_of_heapBelowNext_withRoots`), which is balanced
(`State.OwnershipBalanced.transferConstructorField`). -/
theorem ConstructorReleaseField.heap_isSome_of_ownershipBalanced {address index : Nat}
    {state later : State} {roots : List Value} {object : HeapObject} {target : Address}
    (field : ConstructorReleaseField address index state later)
    (below : state.HeapBelowNext) (balanced : state.OwnershipBalanced roots [])
    (owned : ownedAddressCount address roots = 1) (lookup : state.heap address = some object)
    (single : object.header.references = .singleThreaded 1)
    (root : Value.heap target ∈ roots) (live : (state.heap target).isSome) :
    (later.heap target).isSome := by
  cases field with
  | @intro found objectFields _ child _ released _ releasedObject _ _ _ usizeFields scalarBytes
      foundLookup payload fieldAt release releasedLookup _ _ =>
      have same : object = found := Option.some.inj (lookup.symm.trans foundLookup)
      subst same
      have transferred :=
        balanced.transferConstructorField state roots address object objectFields usizeFields
          scalarBytes index child lookup payload fieldAt (below address object lookup)
      obtain ⟨cleared, kept⟩ :=
        release.clearConstructorField_of_heapBelowNext_withRoots roots address object objectFields
          usizeFields scalarBytes index below lookup payload single transferred owned
      have sameReleased : releasedObject = object :=
        Option.some.inj (releasedLookup.symm.trans kept)
      subst sameReleased
      refine cleared.heap_isSome_of_ownershipBalanced
        (State.replaceObject_heapBelowNext state address releasedObject _ below lookup)
        transferred root ?_
      simp only [State.replaceObject, Heap.insert]
      split
      · rfl
      · exact live

/-- The release of a prefix of the object fields of a constructor of count 1 that `roots` own
once, from a balanced state below its frontier, keeps the balance and frees no object of a
root. -/
theorem ConstructorReleaseFields.heap_isSome_of_ownershipBalanced {address start count : Nat}
    {state later : State} {roots : List Value} {object : HeapObject} {target : Address}
    (fields : ConstructorReleaseFields address start count state later)
    (below : state.HeapBelowNext) (balanced : state.OwnershipBalanced roots [])
    (owned : ownedAddressCount address roots = 1) (lookup : state.heap address = some object)
    (single : object.header.references = .singleThreaded 1)
    (root : Value.heap target ∈ roots) (live : (state.heap target).isSome) :
    later.OwnershipBalanced roots [] ∧ (later.heap target).isSome := by
  induction fields generalizing object with
  | zero => exact ⟨balanced, live⟩
  | succ field _ next =>
      obtain ⟨middleBalanced, _, middleLookup, middleSingle⟩ :=
        field.preserves_ownershipBalanced_of_heapBelowNext_withRoots roots object below balanced
          owned lookup single
      exact next (field.preserves_heapBelowNext below) middleBalanced middleLookup middleSingle
        (field.heap_isSome_of_ownershipBalanced below balanced owned lookup single root live)

/-- The cell of a known exclusive decrement in a covering state below its frontier: the
decremented value holds its only reference, so with the surplus references of the cells as roots
(`State.Covers.ownershipBalanced_surplus`) the state is balanced, the cell owned once by the
value and by no other root. -/
theorem State.Covers.exclusiveBalanced {roots : List Value} {state : State} {address : Address}
    {object : HeapObject} (below : state.HeapBelowNext)
    (covers : state.Covers roots [.heap address]) (lookup : state.heap address = some object)
    (single : object.header.references = .singleThreaded 1) :
    state.OwnershipBalanced
        (.heap address :: (roots ++ state.surplusUpTo roots [.heap address] state.next)) [] ∧
      ownedAddressCount address
          (.heap address :: (roots ++ state.surplusUpTo roots [.heap address] state.next)) = 1 ∧
      ownedAddressCount address (roots ++ state.surplusUpTo roots [.heap address] state.next) =
        0 := by
  have surplus := covers.ownershipBalanced_surplus below
  have unowned : ownedAddressCount address
      (roots ++ state.surplusUpTo roots [.heap address] state.next) = 0 := by
    have := surplus address _ 1 lookup (by rw [single]; rfl)
    simp only [ownedAddressCount_cons, ownedAddressCount_nil,
      Value.ownedAddressCount_heap_self] at this
    omega
  refine ⟨fun candidate object references found counted => ?_, ?_, unowned⟩
  · have := surplus candidate object references found counted
    simp only [ownedAddressCount_cons, ownedAddressCount_nil] at this ⊢
    omega
  · rw [ownedAddressCount_cons, Value.ownedAddressCount_heap_self, unowned]

/-- **The covering through every decrement.** Every non-persistent decrement of `.heap address`
(`lean_dec`, `lean_dec_ref`, and the decrements of a known layout, shared or exclusive), from a
state below its frontier that covers `roots` and `[.heap address]`, covers `roots` after it and
frees no object that a root points to. -/
theorem ReferenceDecrement.coversRoots {roots : List Value} {state later : State}
    {address : Address} {check : Bool} {knownObjects : Option Nat}
    (decrement : ReferenceDecrement (.heap address) 1 check false knownObjects state later)
    (below : state.HeapBelowNext) (covers : state.Covers roots [.heap address]) :
    later.Covers roots [] ∧ ∀ target, Value.heap target ∈ roots → (state.heap target).isSome →
      (later.heap target).isSome := by
  cases decrement with
  | genericHeap _ release | knownShared _ _ _ release =>
      exact ⟨release.preserves_covers below covers, fun _ root live =>
        release.heap_isSome_of_covers below covers root live⟩
  | @knownExclusive _ _ _ _ _ released _ _ _ _ _ lookup _ single _ fields =>
      obtain ⟨balanced, owned, unowned⟩ := covers.exclusiveBalanced below lookup single
      have notRoot : ∀ target, Value.heap target ∈ roots → target ≠ address := by
        intro target root same
        have := ownedAddressCount_pos_of_mem (List.mem_append_left
          (state.surplusUpTo roots [.heap address] state.next) root)
        rw [same] at this
        omega
      refine ⟨fun candidate object references found counted => ?_, fun target root live => ?_⟩
      · have other : candidate ≠ address := by
          rintro rfl
          simp [State.eraseObject] at found
        have found' := found
        simp only [State.eraseObject] at found'
        rw [Heap.erase_other _ _ _ other] at found'
        have := (fields.heap_isSome_of_ownershipBalanced below balanced owned lookup single
          (List.mem_cons.mpr (.inl rfl)) (by simp [lookup])).1 candidate object references found'
          counted
        have lower := State.heapOwnedCount_eraseObject_le released address candidate
        rw [ownedAddressCount_cons, ownedAddressCount_append] at this
        rw [ownedAddressCount_nil]
        omega
      · have kept := (fields.heap_isSome_of_ownershipBalanced below balanced owned lookup single
          (List.mem_cons.mpr (.inr (List.mem_append_left _ root))) live).2
        simp only [State.eraseObject]
        rw [Heap.erase_other _ _ _ (notRoot target root)]
        exact kept

end CertiLean.Runtime
