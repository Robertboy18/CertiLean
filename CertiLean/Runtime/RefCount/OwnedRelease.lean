/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.RefCount.ReleaseReady
public import CertiLean.Runtime.TreeSize

/-!
# The release cascade is framed by the owned objects

`OwnedReach heap worklist address`: the address is named by the worklist or by a synchronous
child (`Payload.synchronousChildren?`) of an object at an owned address. The children are the
fields of a constructor, the fixed arguments of a closure, the elements of an array, the value
and closure of a thunk and the value of a reference, so closures and arrays own their contents
at every count and every object kind, with no readiness premise.

* `SynchronousRelease.keepsUnowned`: every run of the release cascade, from every state and
  worklist, keeps every address that the worklist does not own, and owns no new address
  (`SynchronousReleaseStep.ownedReach`, through `OwnedReach.of_heap`).
* `ConstructorReleaseFields.keepsUnowned` and `ReferenceDecrement.keepsUnowned`: so do the
  release of the fields of a constructor and every reference decrement (`lean_dec`, its
  persistent and tagged forms, and the decrements of a known shared or exclusive constructor).
* `OwnedReach.within` bounds the owned addresses by every set closed under the children, and
  `ReachesWith.ownedReach`: every address that a `ReleaseReady` worklist reaches is owned.
-/

@[expose] public section

namespace CertiLean.Runtime

/-- `OwnedReach heap worklist address`: the worklist names `address`, or a synchronous child of
an object at an owned address names it. -/
inductive OwnedReach (heap : Heap) (worklist : List Value) : Address → Prop
  | root {address : Address} (member : Value.heap address ∈ worklist) :
      OwnedReach heap worklist address
  | child {holder address : Address} {object : HeapObject} {values : List Value}
      (owns : OwnedReach heap worklist holder) (lookup : heap holder = some object)
      (children : object.payload.synchronousChildren? = some values)
      (member : Value.heap address ∈ values) :
      OwnedReach heap worklist address

namespace OwnedReach

/-- **Every set that holds the roots of the worklist and the children of its present objects
holds every owned address, for every heap and worklist.** -/
theorem within {heap : Heap} {worklist : List Value} {held : Address → Prop}
    (roots : ∀ address, Value.heap address ∈ worklist → held address)
    (closed : ∀ holder address object values, held holder → heap holder = some object →
      object.payload.synchronousChildren? = some values → Value.heap address ∈ values →
        held address)
    {address : Address} (owns : OwnedReach heap worklist address) : held address := by
  induction owns with
  | root member => exact roots _ member
  | child _ lookup children member holds => exact closed _ _ _ _ holds lookup children member

/-- **An address owned in `heap'` is owned in `heap`, when every object of `heap'` names among
its children only children of the object at its address in `heap` and every root of the new
worklist is owned, for every pair of heaps.** -/
theorem of_heap {heap heap' : Heap} {worklist worklist' : List Value}
    (smaller : ∀ holder object' values', heap' holder = some object' →
      object'.payload.synchronousChildren? = some values' → ∃ object values,
        heap holder = some object ∧ object.payload.synchronousChildren? = some values ∧
          ∀ address, Value.heap address ∈ values' → Value.heap address ∈ values)
    (roots : ∀ address, Value.heap address ∈ worklist' → OwnedReach heap worklist address)
    {address : Address} (owns : OwnedReach heap' worklist' address) :
    OwnedReach heap worklist address := by
  induction owns with
  | root member => exact roots _ member
  | child _ lookup children member owned =>
      obtain ⟨object, values, lookup', children', sub⟩ := smaller _ _ _ lookup children
      exact .child owned lookup' children' (sub _ member)

/-- An address owned in a heap within the children of `heap` is owned in `heap`, when every
root of the new worklist is. -/
theorem of_childrenWithin {heap heap' : Heap} {worklist worklist' : List Value}
    (smaller : heap'.ChildrenWithin heap)
    (roots : ∀ address, Value.heap address ∈ worklist' → OwnedReach heap worklist address)
    {address : Address} (owns : OwnedReach heap' worklist' address) :
    OwnedReach heap worklist address :=
  owns.of_heap (fun _ _ values' lookup children =>
    let ⟨object, lookup', same⟩ := smaller _ _ lookup
    ⟨object, values', lookup', same.symm.trans children, fun _ member => member⟩) roots

end OwnedReach

/-- Every address that a worklist reaches (`Reaches`, the objects of `ReleaseReady`) is owned. -/
theorem ReachesWith.ownedReach {state : State} {worklist : List Value} {address : Address}
    (reaches : Reaches state worklist address) : OwnedReach state.heap worklist address := by
  induction reaches with
  | root member => exact .root member
  | field _ lookup _ payload member owned =>
      exact .child owned lookup (by rw [payload]; rfl) member
  | closureField _ lookup _ payload member owned =>
      exact .child owned lookup (by rw [payload]; rfl) member
  | element _ _ _ held => cases held

/-- **A step of the release cascade owns no new address, for every state and worklist.** -/
theorem SynchronousReleaseStep.ownedReach {worklist worklist' : List Value}
    {state state' : State} (step : SynchronousReleaseStep worklist state worklist' state')
    {address : Address} (owns : OwnedReach state'.heap worklist' address) :
    OwnedReach state.heap worklist address := by
  refine OwnedReach.of_childrenWithin step.childrenWithin ?_ owns
  intro candidate member
  cases step with
  | tagged => exact .root (List.mem_cons_of_mem _ member)
  | uncounted => exact .root (List.mem_cons_of_mem _ member)
  | nonfinal => exact .root (List.mem_cons_of_mem _ member)
  | final lookup _ children =>
      rcases List.mem_append.mp member with child | rest
      · exact .child (.root (List.mem_cons_self ..)) lookup children child
      · exact .root (List.mem_cons_of_mem _ rest)

/-- **A step of the release cascade keeps every address that the worklist does not own.** -/
theorem SynchronousReleaseStep.keeps {worklist worklist' : List Value} {state state' : State}
    (step : SynchronousReleaseStep worklist state worklist' state') {address : Address}
    (unowned : ¬OwnedReach state.heap worklist address) :
    state'.heap address = state.heap address := by
  cases step with
  | tagged => rfl
  | uncounted => rfl
  | nonfinal =>
      simp only [State.replaceObject, Heap.insert]
      split
      · next same => subst same; exact (unowned (.root (List.mem_cons_self ..))).elim
      · rfl
  | final =>
      simp only [State.eraseObject, Heap.erase]
      split
      · next same => subst same; exact (unowned (.root (List.mem_cons_self ..))).elim
      · rfl

/-- **Every run of the release cascade keeps every address that its worklist does not own, and
the rest of the worklist does not own it, for every state, worklist and object kind.** The owned
objects include the fixed arguments of closures and the elements of arrays at every count. -/
theorem SynchronousRelease.keepsUnowned {worklist worklist' : List Value} {state state' : State}
    (release : SynchronousRelease worklist state worklist' state') {address : Address}
    (unowned : ¬OwnedReach state.heap worklist address) :
    state'.heap address = state.heap address ∧ ¬OwnedReach state'.heap worklist' address := by
  revert unowned
  induction release with
  | refl => exact fun unowned => ⟨rfl, unowned⟩
  | tail step _ rest =>
      intro unowned
      obtain ⟨same, unowned'⟩ := rest fun owns => unowned (step.ownedReach owns)
      exact ⟨same.trans (step.keeps unowned), unowned'⟩

/-- **Releasing a constructor field keeps every address that the constructor does not own, and
the constructor still does not own it, for every state, address and field.** -/
theorem ConstructorReleaseField.keepsUnowned {holder : Address} {index : Nat}
    {state state' : State} (field : ConstructorReleaseField holder index state state')
    {address : Address} (unowned : ¬OwnedReach state.heap [.heap holder] address) :
    state'.heap address = state.heap address ∧
      ¬OwnedReach state'.heap [.heap holder] address := by
  cases field with
  | intro lookup payload field release lookup' payload' _ =>
      obtain ⟨kept, -⟩ := release.keepsUnowned (address := address) (by
        intro owns
        refine unowned (owns.of_childrenWithin (Heap.ChildrenWithin.refl _) fun _ member => ?_)
        refine .child (.root (List.mem_singleton_self _)) lookup (by rw [payload]; rfl) ?_
        rw [List.mem_singleton.mp member]
        exact List.mem_of_getElem? field)
      refine ⟨?_, fun owns => unowned ((owns.of_heap ?_ fun _ member => .root member)
        |>.of_childrenWithin release.childrenWithin fun _ member => .root member)⟩
      · simp only [State.replaceObject, Heap.insert]
        split
        · next same => subst same; exact (unowned (.root (List.mem_singleton_self _))).elim
        · exact kept
      · intro candidate object values lookup'' children
        simp only [State.replaceObject, Heap.insert] at lookup''
        split at lookup''
        · next same =>
            subst same
            cases lookup''
            refine ⟨_, _, lookup', by rw [payload']; rfl, fun _ member => ?_⟩
            simp only [HeapObject.withObjectField, payload', Payload.synchronousChildren?,
              Option.some.injEq] at children
            subst children
            rcases List.mem_or_eq_of_mem_set member with kept | erased
            · exact kept
            · simp [Value.erased] at erased
        · exact ⟨object, values, lookup'', children, fun _ member => member⟩

/-- **Releasing the fields of a constructor keeps every address that the constructor does not
own, for every state, address and field range.** -/
theorem ConstructorReleaseFields.keepsUnowned {holder : Address} {start count : Nat}
    {state state' : State} (fields : ConstructorReleaseFields holder start count state state')
    {address : Address} (unowned : ¬OwnedReach state.heap [.heap holder] address) :
    state'.heap address = state.heap address ∧
      ¬OwnedReach state'.heap [.heap holder] address := by
  revert unowned
  induction fields with
  | zero => exact fun unowned => ⟨rfl, unowned⟩
  | succ field _ rest =>
      intro unowned
      obtain ⟨kept, unowned'⟩ := field.keepsUnowned unowned
      obtain ⟨same, unowned''⟩ := rest unowned'
      exact ⟨same.trans kept, unowned''⟩

/-- **Every reference decrement keeps every address that its value does not own, for every
value, count, object count and state** (`lean_dec`, its persistent and tagged forms, and the
decrements of a known shared or exclusive constructor). -/
theorem ReferenceDecrement.keepsUnowned {value : Value} {count : Nat} {check persistent : Bool}
    {knownObjects : Option Nat} {state state' : State}
    (step : ReferenceDecrement value count check persistent knownObjects state state')
    {address : Address} (unowned : ¬OwnedReach state.heap [value] address) :
    state'.heap address = state.heap address := by
  cases step with
  | persistent => rfl
  | taggedChecked => rfl
  | genericHeap _ release => exact (release.keepsUnowned unowned).1
  | knownShared _ _ _ release => exact (release.keepsUnowned unowned).1
  | knownExclusive _ _ _ _ _ fields =>
      simp only [State.eraseObject, Heap.erase]
      split
      · next same => subst same; exact (unowned (.root (List.mem_singleton_self _))).elim
      · exact (fields.keepsUnowned unowned).1

end CertiLean.Runtime
