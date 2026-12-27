/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Release

/-!
# Ownership balance

The ownership invariant of the runtime model: counts of owned references, the
`OwnershipBalanced` invariant and its preservation by release steps, and the
transfer of ownership when reset releases constructor fields.
-/

@[expose] public section

namespace CertiLean.Runtime

/-- Number of owning occurrences of `address` in one runtime value. -/
def Value.ownedAddressCount (address : Address) : Value → Nat
  | .heap candidate => if candidate = address then 1 else 0
  | .tagged _ | .scalar _ => 0

/-- Number of owning occurrences of `address` in a list of runtime values. -/
def ownedAddressCount (address : Address) : List Value → Nat
  | [] => 0
  | value :: values =>
      value.ownedAddressCount address + ownedAddressCount address values

/-- The empty list owns no address. -/
@[simp]
theorem ownedAddressCount_nil (address : Address) :
    ownedAddressCount address [] = 0 := rfl

/-- The owning occurrences in a cons are those of the head plus those of the tail. -/
@[simp]
theorem ownedAddressCount_cons
    (address : Address) (value : Value) (values : List Value) :
    ownedAddressCount address (value :: values) =
      value.ownedAddressCount address + ownedAddressCount address values := rfl

/-- The owning occurrences in an append are those of the left list plus those of the right list. -/
theorem ownedAddressCount_append
    (address : Address) (left right : List Value) :
    ownedAddressCount address (left ++ right) =
      ownedAddressCount address left + ownedAddressCount address right := by
  induction left with
  | nil =>
      simp [ownedAddressCount]
  | cons value values ih =>
      simp [ownedAddressCount, ih, Nat.add_assoc]

/-- The number of owning occurrences of `target` among the synchronous children of `object`
(`Payload.synchronousChildren?`); zero for an object without them (promises, tasks, external objects of a class that
is not plain and the invalid tags). -/
def HeapObject.synchronousOwnedCount
    (object : HeapObject) (target : Address) : Nat :=
  match object.payload.synchronousChildren? with
  | none => 0
  | some children => ownedAddressCount target children

/-- The number of owning occurrences of `target` among the synchronous children of the object at `source`;
zero when `source` holds no object. -/
def Heap.ownedContribution
    (heap : Heap) (source target : Address) : Nat :=
  match heap source with
  | none => 0
  | some object => object.synchronousOwnedCount target

/--
Incoming synchronous heap edges to `target` from addresses below `bound`.

`State.HeapBelowNext` makes `state.next` a complete finite bound for all live
heap objects.
-/
def Heap.ownedCountUpTo
    (heap : Heap) : Nat → Address → Nat
  | 0, _ => 0
  | bound + 1, target =>
      heap.ownedCountUpTo bound target +
        heap.ownedContribution bound target

/-- `Heap.ownedCountUpTo` at a successor bound adds the contribution of the address `bound`. -/
@[simp]
theorem Heap.ownedCountUpTo_succ
    (heap : Heap) (bound target : Address) :
    heap.ownedCountUpTo (bound + 1) target =
      heap.ownedCountUpTo bound target +
        heap.ownedContribution bound target := rfl

/-- An insertion at an address at or above `bound` leaves `ownedCountUpTo bound` unchanged. -/
theorem Heap.ownedCountUpTo_insert_above
    (heap : Heap) (address : Address) (replacement : HeapObject)
    (bound target : Address)
    (hbound : bound ≤ address) :
    (heap.insert address replacement).ownedCountUpTo bound target =
      heap.ownedCountUpTo bound target := by
  revert address
  induction bound with
  | zero =>
      intro _ _
      rfl
  | succ bound ih =>
      intro address hbound
      simp only [Nat.succ_eq_add_one, Heap.ownedCountUpTo_succ]
      have hlt : bound < address :=
        Nat.lt_of_lt_of_le (Nat.lt_succ_self bound) hbound
      rw [ih address (Nat.le_of_lt hlt)]
      have haddress : bound ≠ address := Nat.ne_of_lt hlt
      simp [Heap.ownedContribution, Heap.insert_other, haddress]

/-- Replacing the object at an address below `bound` by an object with the same payload leaves `ownedCountUpTo
bound` unchanged. -/
theorem Heap.ownedCountUpTo_insert_samePayload
    (heap : Heap) (address : Address)
    (previous replacement : HeapObject)
    (bound target : Address)
    (hlookup : heap address = some previous)
    (hpayload : replacement.payload = previous.payload)
    (haddress : address < bound) :
    (heap.insert address replacement).ownedCountUpTo bound target =
      heap.ownedCountUpTo bound target := by
  revert address
  induction bound with
  | zero =>
      intro _ _ _
      rfl
  | succ bound ih =>
      intro address hlookup haddress
      simp only [Nat.succ_eq_add_one, Heap.ownedCountUpTo_succ]
      by_cases hlast : address = bound
      · subst address
        rw [Heap.ownedCountUpTo_insert_above
          (hbound := Nat.le_refl bound)]
        simp [Heap.ownedContribution, HeapObject.synchronousOwnedCount,
          hlookup, hpayload]
      · have hlt : address < bound :=
          Nat.lt_of_le_of_ne (Nat.le_of_lt_succ haddress) hlast
        rw [ih address hlookup hlt]
        have hother : bound ≠ address := fun h => hlast h.symm
        simp [Heap.ownedContribution, Heap.insert_other, hother]

/-- Erasing an address at or above `bound` leaves `ownedCountUpTo bound` unchanged. -/
theorem Heap.ownedCountUpTo_erase_above
    (heap : Heap) (address bound target : Address)
    (hbound : bound ≤ address) :
    (heap.erase address).ownedCountUpTo bound target =
      heap.ownedCountUpTo bound target := by
  revert address
  induction bound with
  | zero =>
      intro _ _
      rfl
  | succ bound ih =>
      intro address hbound
      simp only [Nat.succ_eq_add_one, Heap.ownedCountUpTo_succ]
      have hlt : bound < address :=
        Nat.lt_of_lt_of_le (Nat.lt_succ_self bound) hbound
      rw [ih address (Nat.le_of_lt hlt)]
      have haddress : bound ≠ address := Nat.ne_of_lt hlt
      simp [Heap.ownedContribution, Heap.erase_other, haddress]

/-- For an address below `bound`, `ownedCountUpTo bound target` is the contribution of that address plus
`ownedCountUpTo bound target` of the heap with that address erased. -/
theorem Heap.ownedCountUpTo_erase
    (heap : Heap) (address bound target : Address)
    (haddress : address < bound) :
    heap.ownedCountUpTo bound target =
      heap.ownedContribution address target +
        (heap.erase address).ownedCountUpTo bound target := by
  revert address
  induction bound with
  | zero =>
      intro address haddress
      exact (Nat.not_lt_zero address haddress).elim
  | succ bound ih =>
      intro address haddress
      simp only [Nat.succ_eq_add_one, Heap.ownedCountUpTo_succ]
      by_cases hlast : address = bound
      · subst address
        rw [Heap.ownedCountUpTo_erase_above
          (hbound := Nat.le_refl bound)]
        simp [Heap.ownedContribution, Heap.erase_self, Nat.add_comm]
      · have hlt : address < bound :=
          Nat.lt_of_le_of_ne (Nat.le_of_lt_succ haddress) hlast
        rw [ih address hlt]
        have hother : bound ≠ address := fun h => hlast h.symm
        have hcontribution :
            (heap.erase address).ownedContribution bound target =
              heap.ownedContribution bound target := by
          simp [Heap.ownedContribution, Heap.erase_other, hother]
        rw [hcontribution]
        omega

/-- The number of owning occurrences of `target` among the synchronous children of the objects at the
addresses below `state.next`. -/
def State.heapOwnedCount (state : State) (target : Address) : Nat :=
  state.heap.ownedCountUpTo state.next target

/-- Replacing an object below `state.next` by an object with the same payload leaves `State.heapOwnedCount`
unchanged. -/
theorem State.replaceObject_heapOwnedCount
    (state : State) (address target : Address)
    (previous replacement : HeapObject)
    (hlookup : state.heap address = some previous)
    (hpayload : replacement.payload = previous.payload)
    (haddress : address < state.next) :
    (state.replaceObject address replacement).heapOwnedCount target =
      state.heapOwnedCount target := by
  exact Heap.ownedCountUpTo_insert_samePayload
    state.heap address previous replacement state.next target
    hlookup hpayload haddress

/-- Erasing an object below `state.next` whose synchronous children are `children` lowers `heapOwnedCount
target` by the owning occurrences of `target` in `children`. -/
theorem State.eraseObject_heapOwnedCount
    (state : State) (address target : Address)
    (object : HeapObject) (children : List Value)
    (hlookup : state.heap address = some object)
    (hchildren :
      object.payload.synchronousChildren? = some children)
    (haddress : address < state.next) :
    state.heapOwnedCount target =
      ownedAddressCount target children +
        (state.eraseObject address).heapOwnedCount target := by
  unfold State.heapOwnedCount State.eraseObject
  rw [Heap.ownedCountUpTo_erase state.heap address state.next target haddress]
  simp [Heap.ownedContribution, HeapObject.synchronousOwnedCount, hlookup,
    hchildren]

end CertiLean.Runtime

namespace CertiLean.Runtime

/-- Logical reference count, excluding persistent and compact-region objects and stuck counts
(`RefCount.stuck`), whose objects are never freed. -/
def RefCount.count? : RefCount → Option Nat
  | .uncounted | .stuck => none
  | .singleThreaded references | .multiThreaded references =>
      some references

/-- A tagged value owns no address. -/
@[simp]
theorem Value.ownedAddressCount_tagged
    (payload address : Nat) :
    (Value.tagged payload).ownedAddressCount address = 0 := rfl

/-- `.heap address` owns `address` once. -/
@[simp]
theorem Value.ownedAddressCount_heap_self (address : Address) :
    (Value.heap address).ownedAddressCount address = 1 := by
  simp [Value.ownedAddressCount]

/-- `.heap source` does not own an address other than `source`. -/
@[simp]
theorem Value.ownedAddressCount_heap_other
    (source target : Address) (haddress : source ≠ target) :
    (Value.heap source).ownedAddressCount target = 0 := by
  simp [Value.ownedAddressCount, haddress]

/-- If a non-final decrement turns `references` into `next` and `next` has the logical count `count`, then
`references` has the logical count `count + 1`. -/
theorem RefCount.count?_of_decrementNonfinal
    (references next : RefCount) (count : Nat)
    (hdecrement : references.decrementNonfinal = some next)
    (hnext : next.count? = some count) :
    references.count? = some (count + 1) := by
  cases references with
  | uncounted =>
      simp [RefCount.decrementNonfinal] at hdecrement
      subst next
      simp [RefCount.count?] at hnext
  | singleThreaded current | multiThreaded current =>
      cases current with
      | zero =>
          simp [RefCount.decrementNonfinal] at hdecrement
      | succ current =>
          cases current with
          | zero =>
              simp [RefCount.decrementNonfinal] at hdecrement
          | succ current =>
              simp [RefCount.decrementNonfinal] at hdecrement
              subst next
              simpa [RefCount.count?] using hnext
  | stuck =>
      simp [RefCount.decrementNonfinal] at hdecrement
      subst next
      simp [RefCount.count?] at hnext

/-- A non-final decrement of a count without `count?` (uncounted or stuck) leaves it as it is. -/
theorem RefCount.decrementNonfinal_eq_self_of_count?_eq_none {references next : RefCount}
    (hnone : references.count? = none)
    (hdecrement : references.decrementNonfinal = some next) :
    next = references := by
  cases references with
  | uncounted | stuck =>
      simp only [RefCount.decrementNonfinal, Option.some.injEq] at hdecrement
      exact hdecrement.symm
  | singleThreaded current | multiThreaded current => simp [RefCount.count?] at hnone

/-- A final count has the logical count 1. -/
theorem RefCount.Final_count?
    (references : RefCount) (hfinal : references.Final) :
    references.count? = some 1 := by
  cases hfinal <;> rfl

/--
Every counted object is owned exactly by the remaining external roots, live
synchronous heap edges, and queued decrements.

The worklist represents owning references that have left program state but
whose decrements have not yet been applied by `lean_dec_ref_cold`.
-/
def State.OwnershipBalanced
    (state : State) (roots worklist : List Value) : Prop :=
  ∀ address object references,
    state.heap address = some object →
    object.header.references.count? = some references →
    references =
      ownedAddressCount address roots +
        state.heapOwnedCount address +
        ownedAddressCount address worklist

/--
Every counted object has at least as many references as owners among the remaining external
roots, live synchronous heap edges and queued decrements: the `≤` form of
`State.OwnershipBalanced`. `State.OwnershipBalanced.covers` and
`State.ownershipBalanced_iff_covers` relate the two.
-/
def State.Covers (state : State) (roots worklist : List Value) : Prop :=
  ∀ address object references,
    state.heap address = some object →
    object.header.references.count? = some references →
    ownedAddressCount address roots + state.heapOwnedCount address +
        ownedAddressCount address worklist ≤
      references

/-- A balanced state covers its owners. -/
theorem State.OwnershipBalanced.covers {state : State} {roots worklist : List Value}
    (hbalanced : state.OwnershipBalanced roots worklist) : state.Covers roots worklist :=
  fun address object references hlookup hreferences =>
    Nat.le_of_eq (hbalanced address object references hlookup hreferences).symm

/-- A state is balanced exactly when it covers its owners and no counted object has more
references than owners. -/
theorem State.ownershipBalanced_iff_covers (state : State) (roots worklist : List Value) :
    state.OwnershipBalanced roots worklist ↔
      state.Covers roots worklist ∧
        ∀ address object references,
          state.heap address = some object →
          object.header.references.count? = some references →
          references ≤
            ownedAddressCount address roots + state.heapOwnedCount address +
              ownedAddressCount address worklist := by
  constructor
  · intro hbalanced
    exact ⟨hbalanced.covers, fun address object references hlookup hreferences =>
      Nat.le_of_eq (hbalanced address object references hlookup hreferences)⟩
  · rintro ⟨hcovers, hbelow⟩ address object references hlookup hreferences
    exact Nat.le_antisymm (hbelow address object references hlookup hreferences)
      (hcovers address object references hlookup hreferences)

/-- An object with a final count at the head of the worklist of a covering state has no other
owner. -/
theorem SynchronousReleaseStep.final_has_no_other_owners_of_covers
    (roots rest : List Value) (state : State)
    (address : Address) (object : HeapObject)
    (hcovers : state.Covers roots (.heap address :: rest))
    (hlookup : state.heap address = some object)
    (hfinal : object.header.references.Final) :
    ownedAddressCount address roots = 0 ∧
      state.heapOwnedCount address = 0 ∧
      ownedAddressCount address rest = 0 := by
  have hcount := hcovers address object 1 hlookup
    (RefCount.Final_count? _ hfinal)
  simp only [ownedAddressCount_cons,
    Value.ownedAddressCount_heap_self] at hcount
  omega

/-- In a state balanced for `roots` and the worklist `.heap address :: rest`, an object at `address` with a
final count has no other owner: none among `roots`, the heap or `rest`. -/
theorem SynchronousReleaseStep.final_has_no_other_owners
    (roots rest : List Value) (state : State)
    (address : Address) (object : HeapObject)
    (hbalanced :
      state.OwnershipBalanced roots (.heap address :: rest))
    (hlookup : state.heap address = some object)
    (hfinal : object.header.references.Final) :
    ownedAddressCount address roots = 0 ∧
      state.heapOwnedCount address = 0 ∧
      ownedAddressCount address rest = 0 :=
  final_has_no_other_owners_of_covers roots rest state address object hbalanced.covers
    hlookup hfinal

/-- One synchronous release step from a state whose objects lie below `next` preserves
`State.OwnershipBalanced roots`, from the old worklist to the new one. -/
theorem SynchronousReleaseStep.preserves_ownershipBalanced_of_heapBelowNext
    (roots worklist worklist' : List Value) (state state' : State)
    (hstep : SynchronousReleaseStep worklist state worklist' state')
    (hstate : state.HeapBelowNext)
    (hbalanced : state.OwnershipBalanced roots worklist) :
    state'.OwnershipBalanced roots worklist' := by
  unfold State.OwnershipBalanced at hbalanced ⊢
  cases hstep with
  | tagged =>
      intro address object references hlookup hcount
      have hold := hbalanced address object references hlookup hcount
      simpa [ownedAddressCount] using hold
  | @uncounted object address _ _ hlookup hunaccounted =>
      intro candidate candidateObject references
        hcandidate hcount
      have hold :=
        hbalanced candidate candidateObject references hcandidate hcount
      by_cases haddress : candidate = address
      · subst candidate
        have hobject : object = candidateObject :=
          Option.some.inj <| hlookup.symm.trans hcandidate
        subst candidateObject
        simp [hunaccounted, RefCount.count?] at hcount
      · simpa [ownedAddressCount, Value.ownedAddressCount, haddress,
          Ne.symm haddress] using hold
  | @nonfinal object nextReferences address _ _ hlookup hdecrement =>
      intro candidate candidateObject count
        hcandidate hcount
      have hbelow :=
        hstate address object hlookup
      have hheap (target : Address) :=
        State.replaceObject_heapOwnedCount state address target object
          (object.withReferences nextReferences) hlookup rfl hbelow
      by_cases haddress : candidate = address
      · subst candidate
        have hobject :
            object.withReferences nextReferences = candidateObject :=
          Option.some.inj <| by
            simpa [State.replaceObject] using hcandidate
        subst candidateObject
        have hnext : nextReferences.count? = some count := by
          simpa [HeapObject.withReferences] using hcount
        have hprevious :=
          RefCount.count?_of_decrementNonfinal
            object.header.references nextReferences count
            hdecrement hnext
        have hold :=
          hbalanced address object (count + 1) hlookup hprevious
        rw [hheap address]
        simp only [ownedAddressCount_cons,
          Value.ownedAddressCount_heap_self] at hold
        omega
      · have hlookupOld :
            state.heap candidate = some candidateObject := by
          simpa [State.replaceObject, Heap.insert, haddress] using hcandidate
        have hold :=
          hbalanced candidate candidateObject count hlookupOld hcount
        rw [hheap candidate]
        simpa [ownedAddressCount, Value.ownedAddressCount, haddress,
          Ne.symm haddress] using hold
  | @final object children address _ _ hlookup _ hchildren =>
      intro candidate candidateObject count
        hcandidate hcount
      have haddress : candidate ≠ address := by
        intro heq
        subst candidate
        simp [State.eraseObject] at hcandidate
      have hlookupOld :
          state.heap candidate = some candidateObject := by
        simpa [State.eraseObject, Heap.erase, haddress] using hcandidate
      have hold :=
        hbalanced candidate candidateObject count hlookupOld hcount
      have hbelow :=
        hstate address object hlookup
      have hheap :=
        State.eraseObject_heapOwnedCount state address candidate object
          children hlookup hchildren hbelow
      rw [hheap] at hold
      simp [ownedAddressCount_append, ownedAddressCount,
        Value.ownedAddressCount, Ne.symm haddress,
        Nat.add_assoc] at hold ⊢
      omega

/--
One release step from a well-formed state preserves ownership balance: the
frontier invariant of `State.WellFormed` is all that
`SynchronousReleaseStep.preserves_ownershipBalanced_of_heapBelowNext` uses.
-/
theorem SynchronousReleaseStep.preserves_ownershipBalanced
    (roots worklist worklist' : List Value) (state state' : State)
    (hstep : SynchronousReleaseStep worklist state worklist' state')
    (hstate : state.WellFormed limits)
    (hbalanced : state.OwnershipBalanced roots worklist) :
    state'.OwnershipBalanced roots worklist' :=
  hstep.preserves_ownershipBalanced_of_heapBelowNext
    roots worklist worklist' state state'
    hstate.heapBelowNext hbalanced

/-- A synchronous release (a sequence of release steps) from a state whose objects lie below `next` preserves
`State.OwnershipBalanced roots`, from the first worklist to the last one. -/
theorem SynchronousRelease.preserves_ownershipBalanced_of_heapBelowNext
    (roots worklist worklist' : List Value) (state state' : State)
    (hrelease : SynchronousRelease worklist state worklist' state')
    (hstate : state.HeapBelowNext)
    (hbalanced : state.OwnershipBalanced roots worklist) :
    state'.OwnershipBalanced roots worklist' := by
  induction hrelease with
  | refl =>
      exact hbalanced
  | tail hstep _ ih =>
      have hstate' :=
        hstep.preserves_heapBelowNext hstate
      have hbalanced' :=
        hstep.preserves_ownershipBalanced_of_heapBelowNext
          _ _ _ _ _ hstate hbalanced
      exact ih hstate' hbalanced'

end CertiLean.Runtime

namespace CertiLean.Runtime

/--
Replacing one known list element by tagged zero removes exactly that
element's owning-address contribution.
-/
theorem ownedAddressCount_set_erased
    (values : List Value) (index : Nat) (child : Value)
    (target : Address)
    (hfield : values[index]? = some child) :
    ownedAddressCount target values =
      child.ownedAddressCount target +
        ownedAddressCount target
          (values.set index Value.erased) := by
  induction values generalizing index with
  | nil =>
      simp at hfield
  | cons value values ih =>
      cases index with
      | zero =>
          simp at hfield
          subst value
          simp [ownedAddressCount, Value.erased, Value.ownedAddressCount]
      | succ index =>
          simp only [List.getElem?_cons_succ] at hfield
          simp only [List.set_cons_succ, ownedAddressCount_cons]
          rw [ih index hfield]
          omega

/--
Clearing one known constructor field removes exactly that field's incoming
heap-edge contribution.
-/
theorem HeapObject.synchronousOwnedCount_withObjectField_erased
    (object : HeapObject)
    (objectFields : List Value)
    (usizeFields : List UInt64)
    (scalarBytes : List UInt8)
    (index : Nat) (child : Value) (target : Address)
    (hpayload :
      object.payload =
        .constructor objectFields usizeFields scalarBytes)
    (hfield : objectFields[index]? = some child) :
    object.synchronousOwnedCount target =
      child.ownedAddressCount target +
        (object.withObjectField index Value.erased).synchronousOwnedCount
          target := by
  simp only [HeapObject.synchronousOwnedCount,
    hpayload, Payload.synchronousChildren?, HeapObject.withObjectField]
  exact ownedAddressCount_set_erased
    objectFields index child target hfield

/-- Replacing the constructor at an address below `bound` by the same object with the field `index` set to
`Value.erased` lowers `ownedCountUpTo bound target` by the owning occurrences of `target` in the old field
value `child`. -/
theorem Heap.ownedCountUpTo_insert_withObjectField_erased
    (heap : Heap) (address bound target : Address)
    (object : HeapObject)
    (objectFields : List Value)
    (usizeFields : List UInt64)
    (scalarBytes : List UInt8)
    (index : Nat) (child : Value)
    (hlookup : heap address = some object)
    (hpayload :
      object.payload =
        .constructor objectFields usizeFields scalarBytes)
    (hfield : objectFields[index]? = some child)
    (haddress : address < bound) :
    heap.ownedCountUpTo bound target =
      child.ownedAddressCount target +
        (heap.insert address <|
          object.withObjectField index Value.erased).ownedCountUpTo
            bound target := by
  revert address
  induction bound with
  | zero =>
      intro address hlookup haddress
      exact (Nat.not_lt_zero address haddress).elim
  | succ bound ih =>
      intro address hlookup haddress
      simp only [Nat.succ_eq_add_one, Heap.ownedCountUpTo_succ]
      by_cases hlast : address = bound
      · subst address
        rw [Heap.ownedCountUpTo_insert_above
          (hbound := Nat.le_refl bound)]
        simp only [Heap.ownedContribution, hlookup]
        rw [object.synchronousOwnedCount_withObjectField_erased
          objectFields usizeFields scalarBytes index child target
          hpayload hfield]
        simp [Heap.insert]
        omega
      · have hlt : address < bound :=
          Nat.lt_of_le_of_ne (Nat.le_of_lt_succ haddress) hlast
        rw [ih address hlookup hlt]
        have hother : bound ≠ address := fun h => hlast h.symm
        simp [Heap.ownedContribution, Heap.insert, hother,
          Nat.add_assoc]

/--
Replacing one allocated constructor by the same object with a selected field
cleared removes exactly that field's incoming ownership contribution.
-/
theorem State.heapOwnedCount_withObjectField_erased
    (state : State) (address target : Address)
    (object : HeapObject)
    (objectFields : List Value)
    (usizeFields : List UInt64)
    (scalarBytes : List UInt8)
    (index : Nat) (child : Value)
    (hlookup : state.heap address = some object)
    (hpayload :
      object.payload =
        .constructor objectFields usizeFields scalarBytes)
    (hfield : objectFields[index]? = some child)
    (haddress : address < state.next) :
    state.heapOwnedCount target =
      child.ownedAddressCount target +
        (state.replaceObject address <|
          object.withObjectField index Value.erased).heapOwnedCount target := by
  unfold State.heapOwnedCount State.replaceObject
  exact Heap.ownedCountUpTo_insert_withObjectField_erased
    state.heap address state.next target object objectFields
    usizeFields scalarBytes index child hlookup hpayload hfield haddress

/--
Moving one constructor field from the heap into the release worklist keeps the reference count and
the owner count of every object, once the physical slot is logically cleared: an object of the
new state is in the old one with the same count, and its owners with the worklist `[child]` are
its owners before with the empty worklist. `State.OwnershipBalanced.transferConstructorField`
reads the ownership equation off it; the `≤` form `State.Covers` follows the same way.
-/
theorem State.transferConstructorField_owners
    (state : State) (roots : List Value)
    (address : Address) (object : HeapObject)
    (objectFields : List Value)
    (usizeFields : List UInt64)
    (scalarBytes : List UInt8)
    (index : Nat) (child : Value)
    (hlookup : state.heap address = some object)
    (hpayload :
      object.payload =
        .constructor objectFields usizeFields scalarBytes)
    (hfield : objectFields[index]? = some child)
    (haddress : address < state.next)
    {candidate : Address} {candidateObject : HeapObject} {references : Nat}
    (hcandidate :
      (state.replaceObject address <|
        object.withObjectField index Value.erased).heap candidate = some candidateObject)
    (hreferences : candidateObject.header.references.count? = some references) :
    ∃ oldObject, state.heap candidate = some oldObject ∧
      oldObject.header.references.count? = some references ∧
      ownedAddressCount candidate roots +
          (state.replaceObject address <|
            object.withObjectField index Value.erased).heapOwnedCount candidate +
          ownedAddressCount candidate [child] =
        ownedAddressCount candidate roots + state.heapOwnedCount candidate +
          ownedAddressCount candidate [] := by
  have howners :
      ownedAddressCount candidate roots +
          (state.replaceObject address <|
            object.withObjectField index Value.erased).heapOwnedCount candidate +
          ownedAddressCount candidate [child] =
        ownedAddressCount candidate roots + state.heapOwnedCount candidate +
          ownedAddressCount candidate [] := by
    rw [State.heapOwnedCount_withObjectField_erased
      state address candidate object objectFields usizeFields
      scalarBytes index child hlookup hpayload hfield haddress]
    simp only [ownedAddressCount_nil, Nat.add_zero, ownedAddressCount_cons]
    omega
  by_cases hcandidateAddress : candidate = address
  · subst candidate
    have hcandidateObject :
        candidateObject =
          object.withObjectField index Value.erased := by
      apply Option.some.inj
      simpa [State.replaceObject] using hcandidate.symm
    subst candidateObject
    exact ⟨object, hlookup,
      by simpa [HeapObject.withObjectField, hpayload] using hreferences, howners⟩
  · exact ⟨candidateObject,
      by simpa [State.replaceObject, Heap.insert, hcandidateAddress] using hcandidate,
      hreferences, howners⟩

/--
Moving one constructor field from the heap into the release worklist preserves
the ordinary ownership equation once the physical slot is logically cleared.
-/
theorem State.OwnershipBalanced.transferConstructorField
    (state : State) (roots : List Value)
    (address : Address) (object : HeapObject)
    (objectFields : List Value)
    (usizeFields : List UInt64)
    (scalarBytes : List UInt8)
    (index : Nat) (child : Value)
    (hbalanced : state.OwnershipBalanced roots [])
    (hlookup : state.heap address = some object)
    (hpayload :
      object.payload =
        .constructor objectFields usizeFields scalarBytes)
    (hfield : objectFields[index]? = some child)
    (haddress : address < state.next) :
    (state.replaceObject address <|
      object.withObjectField index Value.erased).OwnershipBalanced
        roots [child] := by
  intro candidate candidateObject references hcandidate hreferences
  obtain ⟨oldObject, hold, holdReferences, howners⟩ :=
    State.transferConstructorField_owners state roots address object objectFields usizeFields
      scalarBytes index child hlookup hpayload hfield haddress hcandidate hreferences
  rw [howners]
  exact hbalanced candidate oldObject references hold holdReferences

/--
A count-one object represented exactly once among the external roots cannot
simultaneously occur at the head of the release worklist.
-/
theorem State.OwnershipBalanced.releaseHead_ne_uniqueRoot
    (state : State) (roots : List Value)
    (root candidate : Address)
    (object : HeapObject) (rest : List Value)
    (hbalanced :
      state.OwnershipBalanced roots (.heap candidate :: rest))
    (hrootOwned :
      ownedAddressCount root roots = 1)
    (hlookup : state.heap root = some object)
    (hreferences :
      object.header.references.count? = some 1) :
    candidate ≠ root := by
  intro heq
  subst candidate
  have hold :=
    hbalanced root object 1 hlookup hreferences
  simp only [ownedAddressCount_cons,
    Value.ownedAddressCount_heap_self] at hold
  rw [hrootOwned] at hold
  omega

/-- Heap replacement at two distinct addresses commutes. -/
theorem Heap.insert_comm
    (heap : Heap) (firstAddress secondAddress : Address)
    (firstObject secondObject : HeapObject)
    (hne : firstAddress ≠ secondAddress) :
    (heap.insert firstAddress firstObject).insert
        secondAddress secondObject =
      (heap.insert secondAddress secondObject).insert
        firstAddress firstObject := by
  funext candidate
  by_cases hfirst : candidate = firstAddress
  · subst candidate
    simp [Heap.insert, hne]
  · by_cases hsecond : candidate = secondAddress
    · subst candidate
      simp [Heap.insert, Ne.symm hne]
    · simp [Heap.insert, hfirst, hsecond]

/-- State replacement at two distinct heap addresses commutes. -/
theorem State.replaceObject_comm
    (state : State) (firstAddress secondAddress : Address)
    (firstObject secondObject : HeapObject)
    (hne : firstAddress ≠ secondAddress) :
    (state.replaceObject firstAddress firstObject).replaceObject
        secondAddress secondObject =
      (state.replaceObject secondAddress secondObject).replaceObject
        firstAddress firstObject := by
  cases state
  simp only [State.replaceObject]
  rw [Heap.insert_comm _ _ _ _ _ hne]

/-- Erasing one address commutes with replacement at another address. -/
theorem Heap.erase_insert_comm
    (heap : Heap) (erasedAddress replacedAddress : Address)
    (replacement : HeapObject)
    (hne : erasedAddress ≠ replacedAddress) :
    (heap.insert replacedAddress replacement).erase erasedAddress =
      (heap.erase erasedAddress).insert replacedAddress replacement := by
  funext candidate
  by_cases herased : candidate = erasedAddress
  · subst candidate
    simp [Heap.erase, Heap.insert, hne]
  · by_cases hreplaced : candidate = replacedAddress
    · subst candidate
      simp [Heap.erase, Heap.insert, Ne.symm hne]
    · simp [Heap.erase, Heap.insert, herased, hreplaced]

/-- State erasure commutes with replacement at another heap address. -/
theorem State.eraseObject_replaceObject_comm
    (state : State) (erasedAddress replacedAddress : Address)
    (replacement : HeapObject)
    (hne : erasedAddress ≠ replacedAddress) :
    (state.replaceObject replacedAddress replacement).eraseObject
        erasedAddress =
      (state.eraseObject erasedAddress).replaceObject
        replacedAddress replacement := by
  cases state
  simp only [State.replaceObject, State.eraseObject]
  rw [Heap.erase_insert_comm _ _ _ _ hne]

/--
A synchronous release step commutes with a pending constructor-field clear
when the reset object occurs exactly once among the external roots.
-/
theorem SynchronousReleaseStep.clearConstructorField_withRoots
    (hstep :
      SynchronousReleaseStep worklist state worklist' state')
    (roots : List Value)
    (root : Address) (object : HeapObject)
    (objectFields : List Value)
    (usizeFields : List UInt64)
    (scalarBytes : List UInt8)
    (index : Nat)
    (hlookup : state.heap root = some object)
    (hpayload :
      object.payload =
        .constructor objectFields usizeFields scalarBytes)
    (hreferences :
      object.header.references = .singleThreaded 1)
    (hbalanced :
      (state.replaceObject root <|
        object.withObjectField index Value.erased).OwnershipBalanced
          roots worklist)
    (hrootOwned :
      ownedAddressCount root roots = 1) :
    SynchronousReleaseStep worklist
      (state.replaceObject root <|
        object.withObjectField index Value.erased)
      worklist'
      (state'.replaceObject root <|
        object.withObjectField index Value.erased) ∧
      state'.heap root = some object := by
  have hlookupCleared :
      (state.replaceObject root <|
        object.withObjectField index Value.erased).heap root =
          some (object.withObjectField index Value.erased) := by
    simp [State.replaceObject]
  have hreferencesCleared :
      (object.withObjectField index
        Value.erased).header.references.count? = some 1 := by
    simp [HeapObject.withObjectField, hpayload,
      hreferences, RefCount.count?]
  cases hstep with
  | tagged =>
      exact ⟨.tagged _ _ _, hlookup⟩
  | @uncounted stepObject stepAddress rest _ hstepLookup hstepReferences =>
      have hne : stepAddress ≠ root :=
        State.OwnershipBalanced.releaseHead_ne_uniqueRoot
          _ roots root stepAddress _ _ hbalanced hrootOwned
          hlookupCleared hreferencesCleared
      have hstepLookupCleared :
          (state.replaceObject root <|
            object.withObjectField index Value.erased).heap
              stepAddress = some stepObject := by
        simpa [State.replaceObject, Heap.insert, hne] using hstepLookup
      exact
        ⟨.uncounted hstepLookupCleared hstepReferences, hlookup⟩
  | @nonfinal stepObject references stepAddress rest _
      hstepLookup hdecrement =>
      have hne : stepAddress ≠ root :=
        State.OwnershipBalanced.releaseHead_ne_uniqueRoot
          _ roots root stepAddress _ _ hbalanced hrootOwned
          hlookupCleared hreferencesCleared
      have hstepLookupCleared :
          (state.replaceObject root <|
            object.withObjectField index Value.erased).heap
              stepAddress = some stepObject := by
        simpa [State.replaceObject, Heap.insert, hne] using hstepLookup
      have hcommute :=
        State.replaceObject_comm state root stepAddress
          (object.withObjectField index Value.erased)
          (stepObject.withReferences references) hne.symm
      rw [← hcommute]
      exact
        ⟨.nonfinal hstepLookupCleared hdecrement,
          by
            simpa [State.replaceObject, Heap.insert, Ne.symm hne] using
              hlookup⟩
  | @final stepObject children stepAddress rest _
      hstepLookup hfinal hchildren =>
      have hne : stepAddress ≠ root :=
        State.OwnershipBalanced.releaseHead_ne_uniqueRoot
          _ roots root stepAddress _ _ hbalanced hrootOwned
          hlookupCleared hreferencesCleared
      have hstepLookupCleared :
          (state.replaceObject root <|
            object.withObjectField index Value.erased).heap
              stepAddress = some stepObject := by
        simpa [State.replaceObject, Heap.insert, hne] using hstepLookup
      have hcommute :=
        State.eraseObject_replaceObject_comm state stepAddress root
          (object.withObjectField index Value.erased) hne
      rw [← hcommute]
      exact
        ⟨.final hstepLookupCleared hfinal hchildren,
          by
            simpa [State.eraseObject, Heap.erase, Ne.symm hne] using
              hlookup⟩

/--
A complete synchronous release commutes with a pending constructor-field
clear when the reset object remains uniquely represented among the roots.
-/
theorem SynchronousRelease.clearConstructorField_of_heapBelowNext_withRoots
    (hrelease :
      SynchronousRelease worklist state finalWorklist final)
    (roots : List Value)
    (root : Address) (object : HeapObject)
    (objectFields : List Value)
    (usizeFields : List UInt64)
    (scalarBytes : List UInt8)
    (index : Nat)
    (hstate : state.HeapBelowNext)
    (hlookup : state.heap root = some object)
    (hpayload :
      object.payload =
        .constructor objectFields usizeFields scalarBytes)
    (hreferences :
      object.header.references = .singleThreaded 1)
    (hbalanced :
      (state.replaceObject root <|
        object.withObjectField index Value.erased).OwnershipBalanced
          roots worklist)
    (hrootOwned :
      ownedAddressCount root roots = 1) :
    SynchronousRelease worklist
      (state.replaceObject root <|
        object.withObjectField index Value.erased)
      finalWorklist
      (final.replaceObject root <|
        object.withObjectField index Value.erased) ∧
      final.heap root = some object := by
  generalize hcurrent : state = currentState at hrelease
  induction hrelease generalizing state object with
  | refl =>
      cases hcurrent
      exact ⟨.refl _ _, hlookup⟩
  | tail hstep hrest ih =>
      cases hcurrent
      have hclearedBelow :=
        State.replaceObject_heapBelowNext
          _ root object
            (object.withObjectField index Value.erased)
          hstate hlookup
      obtain ⟨hstepCleared, hlookup'⟩ :=
        hstep.clearConstructorField_withRoots
          roots root object objectFields usizeFields scalarBytes index
          hlookup hpayload hreferences hbalanced hrootOwned
      have hstate' :=
        hstep.preserves_heapBelowNext hstate
      have hbalanced' :=
        hstepCleared.preserves_ownershipBalanced_of_heapBelowNext
          roots _ _ _ _ hclearedBelow hbalanced
      obtain ⟨hrestCleared, hlookupFinal⟩ :=
        ih object hstate' hlookup' hpayload hreferences
          hbalanced' rfl
      exact
        ⟨.tail hstepCleared hrestCleared, hlookupFinal⟩

/--
A synchronous release step on the logically cleared heap reconstructs the
corresponding physical decrement-before-clear step.
-/
theorem SynchronousReleaseStep.restoreConstructorField_withRoots
    (roots : List Value)
    (root : Address) (object : HeapObject)
    (objectFields : List Value)
    (usizeFields : List UInt64)
    (scalarBytes : List UInt8)
    (index : Nat)
    (hstep :
      SynchronousReleaseStep worklist
        (state.replaceObject root <|
          object.withObjectField index Value.erased)
        worklist' cleared')
    (hlookup : state.heap root = some object)
    (hpayload :
      object.payload =
        .constructor objectFields usizeFields scalarBytes)
    (hreferences :
      object.header.references = .singleThreaded 1)
    (hbalanced :
      (state.replaceObject root <|
        object.withObjectField index Value.erased).OwnershipBalanced
          roots worklist)
    (hrootOwned :
      ownedAddressCount root roots = 1) :
    ∃ state',
      SynchronousReleaseStep worklist state worklist' state' ∧
        cleared' =
          state'.replaceObject root
            (object.withObjectField index Value.erased) ∧
        state'.heap root = some object := by
  have hlookupCleared :
      (state.replaceObject root <|
        object.withObjectField index Value.erased).heap root =
          some (object.withObjectField index Value.erased) := by
    simp [State.replaceObject]
  have hreferencesCleared :
      (object.withObjectField index
        Value.erased).header.references.count? = some 1 := by
    simp [HeapObject.withObjectField, hpayload,
      hreferences, RefCount.count?]
  cases hstep with
  | tagged =>
      exact ⟨state, .tagged _ _ _, rfl, hlookup⟩
  | @uncounted stepObject stepAddress rest _
      hstepLookup hstepReferences =>
      have hne : stepAddress ≠ root :=
        State.OwnershipBalanced.releaseHead_ne_uniqueRoot
          _ roots root stepAddress _ _ hbalanced hrootOwned
          hlookupCleared hreferencesCleared
      have hstepLookupOriginal :
          state.heap stepAddress = some stepObject := by
        simpa [State.replaceObject, Heap.insert, hne] using hstepLookup
      exact
        ⟨state, .uncounted hstepLookupOriginal hstepReferences,
          rfl, hlookup⟩
  | @nonfinal stepObject references stepAddress rest _
      hstepLookup hdecrement =>
      have hne : stepAddress ≠ root :=
        State.OwnershipBalanced.releaseHead_ne_uniqueRoot
          _ roots root stepAddress _ _ hbalanced hrootOwned
          hlookupCleared hreferencesCleared
      have hstepLookupOriginal :
          state.heap stepAddress = some stepObject := by
        simpa [State.replaceObject, Heap.insert, hne] using hstepLookup
      have hcommute :=
        State.replaceObject_comm state root stepAddress
          (object.withObjectField index Value.erased)
          (stepObject.withReferences references) hne.symm
      exact
        ⟨state.replaceObject stepAddress <|
            stepObject.withReferences references,
          .nonfinal hstepLookupOriginal hdecrement,
          hcommute,
          by
            simpa [State.replaceObject, Heap.insert, Ne.symm hne] using
              hlookup⟩
  | @final stepObject children stepAddress rest _
      hstepLookup hfinal hchildren =>
      have hne : stepAddress ≠ root :=
        State.OwnershipBalanced.releaseHead_ne_uniqueRoot
          _ roots root stepAddress _ _ hbalanced hrootOwned
          hlookupCleared hreferencesCleared
      have hstepLookupOriginal :
          state.heap stepAddress = some stepObject := by
        simpa [State.replaceObject, Heap.insert, hne] using hstepLookup
      have hcommute :=
        State.eraseObject_replaceObject_comm state stepAddress root
          (object.withObjectField index Value.erased) hne
      exact
        ⟨state.eraseObject stepAddress,
          .final hstepLookupOriginal hfinal hchildren,
          hcommute,
          by
            simpa [State.eraseObject, Heap.erase, Ne.symm hne] using
              hlookup⟩

/--
A complete release on the logically cleared heap reconstructs the corresponding
physical decrement-before-clear release.
-/
theorem SynchronousRelease.restoreConstructorField_withRoots
    (roots : List Value)
    (root : Address) (object : HeapObject)
    (objectFields : List Value)
    (usizeFields : List UInt64)
    (scalarBytes : List UInt8)
    (index : Nat)
    (hrelease :
      SynchronousRelease worklist
        (state.replaceObject root <|
          object.withObjectField index Value.erased)
        finalWorklist clearedFinal)
    (hstate : state.WellFormed limits)
    (hlookup : state.heap root = some object)
    (hpayload :
      object.payload =
        .constructor objectFields usizeFields scalarBytes)
    (hreferences :
      object.header.references = .singleThreaded 1)
    (hbalanced :
      (state.replaceObject root <|
        object.withObjectField index Value.erased).OwnershipBalanced
          roots worklist)
    (hrootOwned :
      ownedAddressCount root roots = 1) :
    ∃ final,
      SynchronousRelease worklist state finalWorklist final ∧
        clearedFinal =
          final.replaceObject root
            (object.withObjectField index Value.erased) ∧
        final.heap root = some object := by
  generalize hcleared :
    state.replaceObject root
      (object.withObjectField index Value.erased) = clearedState at hrelease
  induction hrelease generalizing state object with
  | refl =>
      exact ⟨state, .refl _ _, hcleared.symm, hlookup⟩
  | tail hstep hrest ih =>
      have hclearedWellFormed :
          State.WellFormed limits
            (state.replaceObject root <|
              object.withObjectField index Value.erased) := by
        apply State.replaceObject_wellFormed
          state root object
            (object.withObjectField index Value.erased)
          hstate hlookup
        exact HeapObject.withObjectField_valid
          object index Value.erased
          (hstate.validObjects root object hlookup)
          hpayload (by trivial)
      rw [← hcleared] at hstep
      obtain ⟨middle, hstepPhysical, hmiddle, hmiddleLookup⟩ :=
        hstep.restoreConstructorField_withRoots
          roots root object objectFields usizeFields scalarBytes index
          hlookup hpayload hreferences hbalanced hrootOwned
      have hmiddleWellFormed :=
        hstepPhysical.preserves_wellFormed _ _ _ _ hstate
      have hmiddleBalanced :=
        hstep.preserves_ownershipBalanced
          roots _ _ _ _ hclearedWellFormed hbalanced
      rw [hmiddle] at hmiddleBalanced
      obtain ⟨final, hrestPhysical, hfinal, hfinalLookup⟩ :=
        ih object hmiddleWellFormed hmiddleLookup hpayload
          hreferences hmiddleBalanced hmiddle.symm
      exact
        ⟨final, .tail hstepPhysical hrestPhysical,
          hfinal, hfinalLookup⟩

/--
One concrete decrement-then-clear constructor-field release preserves ordinary
ownership balance and retains the count-one reset object.
-/
theorem ConstructorReleaseField.preserves_ownershipBalanced_of_heapBelowNext_withRoots
    (hreleaseField :
      ConstructorReleaseField address index state state')
    (roots : List Value)
    (resetObject : HeapObject)
    (hstate : state.HeapBelowNext)
    (hbalanced :
      state.OwnershipBalanced roots [])
    (hrootOwned :
      ownedAddressCount address roots = 1)
    (hrootLookup :
      state.heap address = some resetObject)
    (hrootReferences :
      resetObject.header.references = .singleThreaded 1) :
    state'.OwnershipBalanced roots [] ∧
      ∃ finalObject,
        state'.heap address = some finalObject ∧
          finalObject.header.references = .singleThreaded 1 := by
  cases hreleaseField with
  | @intro object objectFields _ child _ released _
      releasedObject releasedFields releasedUSize releasedScalar
      usizeFields scalarBytes hlookup hpayload hfield hrelease
      hlookupReleased hpayloadReleased hfieldReleased =>
      have hresetObject : resetObject = object :=
        Option.some.inj <| hrootLookup.symm.trans hlookup
      subst resetObject
      have haddress :=
        hstate address object hlookup
      have htransferred :=
        hbalanced.transferConstructorField
          state roots address object objectFields
          usizeFields scalarBytes index child
          hlookup hpayload hfield haddress
      obtain ⟨hreleaseCleared, hlookupFinal⟩ :=
        hrelease.clearConstructorField_of_heapBelowNext_withRoots
          roots address object objectFields usizeFields scalarBytes index
          hstate hlookup hpayload hrootReferences htransferred hrootOwned
      have hreleasedObject : releasedObject = object :=
        Option.some.inj <| hlookupReleased.symm.trans hlookupFinal
      subst releasedObject
      have hclearedBelow :
          (state.replaceObject address <|
            object.withObjectField index Value.erased).HeapBelowNext := by
        apply State.replaceObject_heapBelowNext
          state address object
            (object.withObjectField index Value.erased)
          hstate hlookup
      have hfinalBalanced :=
        hreleaseCleared.preserves_ownershipBalanced_of_heapBelowNext
          roots [child] []
          (state.replaceObject address <|
            object.withObjectField index Value.erased)
          (released.replaceObject address <|
            object.withObjectField index Value.erased)
          hclearedBelow htransferred
      exact
        ⟨hfinalBalanced,
          object.withObjectField index Value.erased,
          by simp [State.replaceObject],
          by
            simp [HeapObject.withObjectField, hpayload,
              hrootReferences]⟩

/--
The ABI-valid arbitrary-root field-release theorem specializes the heap-frontier
result to a well-formed runtime state.
-/
theorem ConstructorReleaseField.preserves_ownershipBalanced_withRoots
    (hreleaseField :
      ConstructorReleaseField address index state state')
    (roots : List Value)
    (resetObject : HeapObject)
    (hstate : state.WellFormed limits)
    (hbalanced :
      state.OwnershipBalanced roots [])
    (hrootOwned :
      ownedAddressCount address roots = 1)
    (hrootLookup :
      state.heap address = some resetObject)
    (hrootReferences :
      resetObject.header.references = .singleThreaded 1) :
    state'.OwnershipBalanced roots [] ∧
      ∃ finalObject,
        state'.heap address = some finalObject ∧
          finalObject.header.references = .singleThreaded 1 :=
  hreleaseField.preserves_ownershipBalanced_of_heapBelowNext_withRoots
    roots resetObject hstate.heapBelowNext hbalanced hrootOwned
    hrootLookup hrootReferences

/--
In a well-formed state balanced for `roots` and the empty worklist, where `roots`
own the reset object once and its count is single-threaded 1, releasing `count`
consecutive constructor fields from index `start` preserves that balance and
leaves an object of count single-threaded 1 at the reset address.
-/
theorem ConstructorReleaseFields.preserves_ownershipBalanced_withRoots
    (hreleaseFields :
      ConstructorReleaseFields address start count state state')
    (roots : List Value)
    (resetObject : HeapObject)
    (hstate : state.WellFormed limits)
    (hbalanced :
      state.OwnershipBalanced roots [])
    (hrootOwned :
      ownedAddressCount address roots = 1)
    (hrootLookup :
      state.heap address = some resetObject)
    (hrootReferences :
      resetObject.header.references = .singleThreaded 1) :
    state'.OwnershipBalanced roots [] ∧
      ∃ finalObject,
        state'.heap address = some finalObject ∧
          finalObject.header.references = .singleThreaded 1 := by
  induction hreleaseFields generalizing resetObject with
  | zero =>
      exact
        ⟨hbalanced, resetObject, hrootLookup, hrootReferences⟩
  | succ hfield hrest ih =>
      obtain
          ⟨hmiddleBalanced, middleObject,
            hmiddleLookup, hmiddleReferences⟩ :=
        hfield.preserves_ownershipBalanced_withRoots
          roots resetObject hstate hbalanced hrootOwned
          hrootLookup hrootReferences
      exact ih middleObject
        (hfield.preserves_wellFormed hstate)
        hmiddleBalanced hmiddleLookup hmiddleReferences

/-! ## Covers under the synchronous release -/
/-- `count` copies of `.heap source` own `target` `count` times if it is `source`. -/
theorem ownedAddressCount_replicate_heap (source target : Address) (count : Nat) :
    ownedAddressCount target (List.replicate count (.heap source)) =
      if source = target then count else 0 := by
  induction count with
  | zero => simp
  | succ count ih =>
      rw [List.replicate_succ, ownedAddressCount_cons, ih]
      by_cases h : source = target
      · subst h; rw [Value.ownedAddressCount_heap_self]; simp; omega
      · rw [Value.ownedAddressCount_heap_other _ _ h]; simp [h]

/-- A list holding `.heap address` owns `address` at least once. -/
theorem ownedAddressCount_pos_of_mem {address : Address} {values : List Value}
    (hmem : Value.heap address ∈ values) : 0 < ownedAddressCount address values := by
  induction values with
  | nil => cases hmem
  | cons value values ih =>
      rw [ownedAddressCount_cons]
      rcases List.mem_cons.mp hmem with h | h
      · subst h; rw [Value.ownedAddressCount_heap_self]; omega
      · have := ih h; omega

/-- The references of the object at `address` that the owners `roots`, the heap and
`worklist` do not account for (zero for a missing object and for an object whose count has no
logical value, uncounted or stuck). -/
def State.surplusCount (state : State) (roots worklist : List Value) (address : Address) : Nat :=
  match state.heap address with
  | some object =>
      match object.header.references.count? with
      | some references =>
          references - (ownedAddressCount address roots + state.heapOwnedCount address +
            ownedAddressCount address worklist)
      | none => 0
  | none => 0

/-- The surplus of a counted object is its count minus its owners. -/
theorem State.surplusCount_of_lookup {state : State} {roots worklist : List Value}
    {address : Address} {object : HeapObject} {references : Nat}
    (hlookup : state.heap address = some object)
    (hreferences : object.header.references.count? = some references) :
    state.surplusCount roots worklist address =
      references - (ownedAddressCount address roots + state.heapOwnedCount address +
        ownedAddressCount address worklist) := by
  simp only [State.surplusCount, hlookup, hreferences]

/-- `State.surplusCount` copies of `.heap address` for every address below `bound`. -/
def State.surplusUpTo (state : State) (roots worklist : List Value) : Nat → List Value
  | 0 => []
  | bound + 1 => List.replicate (state.surplusCount roots worklist bound) (.heap bound) ++
      state.surplusUpTo roots worklist bound

/-- `State.surplusUpTo` owns each address below `bound` as often as its surplus. -/
theorem State.ownedAddressCount_surplusUpTo (state : State) (roots worklist : List Value)
    (target : Address) (bound : Nat) :
    ownedAddressCount target (state.surplusUpTo roots worklist bound) =
      if target < bound then state.surplusCount roots worklist target else 0 := by
  induction bound with
  | zero => simp [State.surplusUpTo]
  | succ bound ih =>
      rw [State.surplusUpTo, ownedAddressCount_append, ih, ownedAddressCount_replicate_heap]
      by_cases h : bound = target
      · subst h; simp
      · by_cases hlt : target < bound
        · simp [h, hlt, Nat.lt_succ_of_lt hlt]
        · have hge : ¬target < bound + 1 := fun hsucc =>
            (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hsucc)).elim hlt (fun he => h he.symm)
          simp [h, hlt, hge]

/-- A covering state whose objects lie below `next` is balanced once the surplus references
(`State.surplusUpTo`) count as roots. -/
theorem State.Covers.ownershipBalanced_surplus {state : State} {roots worklist : List Value}
    (hcovers : state.Covers roots worklist) (hbelow : state.HeapBelowNext) :
    state.OwnershipBalanced (roots ++ state.surplusUpTo roots worklist state.next) worklist := by
  intro address object references hlookup hreferences
  have hle := hcovers address object references hlookup hreferences
  rw [ownedAddressCount_append, State.ownedAddressCount_surplusUpTo]
  simp only [hbelow address object hlookup, ↓reduceIte,
    State.surplusCount_of_lookup hlookup hreferences]
  omega

/-- A state balanced for `roots ++ extra` covers `roots`. -/
theorem State.OwnershipBalanced.covers_of_append {state : State}
    {roots extra worklist : List Value}
    (hbalanced : state.OwnershipBalanced (roots ++ extra) worklist) :
    state.Covers roots worklist := by
  intro address object references hlookup hreferences
  have h := hbalanced address object references hlookup hreferences
  rw [ownedAddressCount_append] at h
  omega

/-- A synchronous release from a state whose objects lie below `next` preserves
`State.Covers`. -/
theorem SynchronousRelease.preserves_covers {roots worklist worklist' : List Value}
    {state state' : State}
    (hrelease : SynchronousRelease worklist state worklist' state')
    (hbelow : state.HeapBelowNext) (hcovers : state.Covers roots worklist) :
    state'.Covers roots worklist' :=
  (hrelease.preserves_ownershipBalanced_of_heapBelowNext _ _ _ _ _ hbelow
    (hcovers.ownershipBalanced_surplus hbelow)).covers_of_append

/-- A synchronous release from a balanced state whose objects lie below `next` frees no
object that a root points to. -/
theorem SynchronousRelease.heap_isSome_of_ownershipBalanced
    {roots worklist worklist' : List Value} {state state' : State} {address : Address}
    (hrelease : SynchronousRelease worklist state worklist' state')
    (hbelow : state.HeapBelowNext) (hbalanced : state.OwnershipBalanced roots worklist)
    (hmem : Value.heap address ∈ roots) (hlive : (state.heap address).isSome) :
    (state'.heap address).isSome := by
  induction hrelease with
  | refl => exact hlive
  | tail hstep _ ih =>
      apply ih (hstep.preserves_heapBelowNext hbelow)
        (hstep.preserves_ownershipBalanced_of_heapBelowNext _ _ _ _ _ hbelow hbalanced)
      cases hstep with
      | tagged => exact hlive
      | uncounted => exact hlive
      | nonfinal =>
          simp only [State.replaceObject, Heap.insert]
          split
          · rfl
          · exact hlive
      | final hlookup' hfinal' _ =>
          have hzero := (SynchronousReleaseStep.final_has_no_other_owners _ _ _ _ _ hbalanced
            hlookup' hfinal').1
          have hpos := ownedAddressCount_pos_of_mem hmem
          simp only [State.eraseObject]
          rw [Heap.erase_other]
          · exact hlive
          · rintro rfl; omega

/-- A synchronous release from a covering state whose objects lie below `next` frees no object
that a root points to. -/
theorem SynchronousRelease.heap_isSome_of_covers
    {roots worklist worklist' : List Value} {state state' : State} {address : Address}
    (hrelease : SynchronousRelease worklist state worklist' state')
    (hbelow : state.HeapBelowNext) (hcovers : state.Covers roots worklist)
    (hmem : Value.heap address ∈ roots) (hlive : (state.heap address).isSome) :
    (state'.heap address).isSome :=
  hrelease.heap_isSome_of_ownershipBalanced hbelow (hcovers.ownershipBalanced_surplus hbelow)
    (List.mem_append_left _ hmem) hlive

/-- A count after an increment by `count` is a count before it plus `count`. -/
theorem RefCount.count?_of_increment {references : RefCount} {count after : Nat}
    (hafter : (references.increment count).count? = some after) :
    ∃ before, references.count? = some before ∧ after = before + count := by
  cases references with
  | uncounted | stuck => simp [RefCount.increment, RefCount.count?] at hafter
  | singleThreaded current | multiThreaded current =>
      simp only [RefCount.increment] at hafter
      split at hafter
      · exact ⟨current, rfl, (Option.some.inj hafter).symm⟩
      · simp [RefCount.count?] at hafter

/-- A list of `count` copies of `value` owns each address `count` times as often as `value`. -/
theorem ownedAddressCount_replicate (target : Address) (value : Value) (count : Nat) :
    ownedAddressCount target (List.replicate count value) =
      count * value.ownedAddressCount target := by
  induction count with
  | zero => simp
  | succ count ih => rw [List.replicate_succ, ownedAddressCount_cons, ih, Nat.succ_mul]; omega

/-- A non-persistent `inc` of an object present in the heap has a step (`Increment.heap`). -/
theorem Increment.exists_of_heap_isSome {state : State} {address : Address}
    (hlive : (state.heap address).isSome) (count : Nat) (check : Bool) :
    ∃ state', Increment (.heap address) count check false state state' := by
  obtain ⟨object, hlookup⟩ := Option.isSome_iff_exists.mp hlive
  exact ⟨_, .heap hlookup⟩

/-- A count of which every value is positive is uncounted, final, or has a non-final
decrement. -/
theorem RefCount.eq_uncounted_or_final_or_decrementNonfinal (references : RefCount)
    (hpos : ∀ count, references.count? = some count → 0 < count) :
    references = .uncounted ∨ references.Final ∨
      ∃ references', references.decrementNonfinal = some references' := by
  cases references with
  | uncounted => exact .inl rfl
  | singleThreaded count =>
      match count, hpos count rfl with
      | 1, _ => exact .inr (.inl .singleThreaded)
      | count + 2, _ => exact .inr (.inr ⟨_, rfl⟩)
  | multiThreaded count =>
      match count, hpos count rfl with
      | 1, _ => exact .inr (.inl .multiThreaded)
      | count + 2, _ => exact .inr (.inr ⟨_, rfl⟩)
  | stuck => exact .inr (.inr ⟨_, rfl⟩)

end CertiLean.Runtime
