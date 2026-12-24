/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Heap.Covered.Locals

/-!
# Tests for owned locals covered by their counts

Instances of the premises of the steps of `OwnedLocalsCovered`, `State.CascadeHeap` and
`DecrementReady.of_cascadeHeap` (`Heap/CoveredLocals.lean`):

* `pairState_covered`: at `pairState`, `x` names a constructor of count 1 whose only object field
  names a constructor of count 1, and `OwnedLocalsCovered [] [x]` holds.
* `pairState_increment`: `inc x` raises the count of the outer constructor to 2, and `x` is owned
  twice (`OwnedLocalsCovered.increment`).
* `pairState_children` and `pairState_cascade`: both objects are single-threaded constructors
  whose fields are present (`ChildrenPresent`, `State.CascadeHeap`).
* `pairState_decrementReady`: so the final `dec x` is `DecrementReady`
  (`DecrementReady.of_cascadeHeap`). It is the cascade case: the release frees the field too, so
  the state is not `DecrementKept x` (the same shape as `cascadeState` of
  `CertiLeanTest.Certify.CountedDecrement`), and the fact `fun _ => True` of the counted route
  does not give it.
* `pairState_increment_cascade`: `inc x` keeps `State.CascadeHeap`.
* `pairState_release`, `pairState_decrement` and `pairState_decrement_scope`: that final `dec x`
  frees both objects; `OwnedLocalsCovered` holds after it for no owned local
  (`OwnedLocalsCovered.decrement`), and the state is `ReleasableExcept` with no reuse cells and
  `State.CascadeHeap`.
* `pairState_knownStep` and `pairState_decrementKnown`: the known-layout `dec x` with object count
  1 that `LCNF.ExplicitRC` emits at a variable of known constructor. `outer` is exclusive
  (`ReferenceDecrement.knownExclusive`), so its field is released, which frees `inner`, and `outer`
  is removed; `OwnedLocalsCovered` holds after it for no owned local (`OwnedLocalsCovered.decrement`
  at a known object count).
* `pairState_project`: binding `y` to the field of `x` (a projection) keeps
  `OwnedLocalsCovered [] [x]` (`OwnedLocalsCovered.write`).
* `pairState_wrap` and `pairState_wrap_scope`: `let y := some x` moves `x` into a new cell at
  address 2, owned by `y` (`OwnedLocalsCovered.allocateConstructor`), and the heap keeps
  `ChildrenPresent` and `State.CascadeHeap` (`ChildrenPresent.allocateConstructor`,
  `State.CascadeHeap.allocateConstructor`).
* `mpzState_not_cascade`, outside: a heap with a counted MPZ object (the owned big natural number
  of a `dec` that stays rejected) is not `State.CascadeHeap`.
-/
namespace CertiLeanTest.Heap.CoveredLocals

open CertiLean CertiLean.Runtime

/-- A constructor of count 1 whose only object field names the object at address 1. -/
def outer : HeapObject where
  header := { references := .singleThreaded 1, tag := 0, other := 0 }
  payload := .constructor [.heap 1] [] []

/-- A constructor with no fields and count 1. -/
def inner : HeapObject where
  header := { references := .singleThreaded 1, tag := 0, other := 0 }
  payload := .constructor [] [] []

/-- `x` names `outer` at address 0, whose field names `inner` at address 1. -/
def pairState : State :=
  ({ locals := fun _ => none
     heap := (Heap.empty.insert 0 outer).insert 1 inner
     next := 2 } : State).write ⟨`x⟩ (.heap 0)

/-- The objects of `pairState` are `outer` at address 0 and `inner` at address 1. -/
theorem pairState_heap {address : Address} {object : HeapObject}
    (lookup : pairState.heap address = some object) :
    (address = 0 ∧ object = outer) ∨ (address = 1 ∧ object = inner) := by
  by_cases one : address = 1
  · subst one
    have found : pairState.heap 1 = some inner := rfl
    rw [found] at lookup
    cases lookup
    exact .inr ⟨rfl, rfl⟩
  · by_cases zero : address = 0
    · subst zero
      have found : pairState.heap 0 = some outer := rfl
      rw [found] at lookup
      cases lookup
      exact .inl ⟨rfl, rfl⟩
    · have absent : pairState.heap address = none := by
        simp [pairState, State.write, Heap.insert, Heap.empty, one, zero]
      rw [absent] at lookup
      cases lookup

/-- The owned values of `[x]` at `pairState`. -/
theorem pairState_values :
    ([⟨`x⟩] : List Lean.FVarId).filterMap pairState.read = [.heap 0] := rfl

/-- `pairState` is `OwnedLocalsCovered [] [x]`: the heap is below the frontier `2`, the count
1 of `outer` covers `x`, and the count 1 of `inner` covers the field of `outer`. -/
theorem pairState_covered : OwnedLocalsCovered [] [⟨`x⟩] pairState := by
  refine Source.Ownership.Invariant.Entry.refl (fun address object lookup => ?_)
    (fun address object references lookup count => ?_) (fun address member => ?_)
  · rcases pairState_heap lookup with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  · rw [pairState_values]
    rcases pairState_heap lookup with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have one : outer.header.references.count? = some 1 := rfl
      rw [one] at count
      cases count
      have edges : pairState.heapOwnedCount 0 = 0 := rfl
      rw [edges]
      decide
    · have one : inner.header.references.count? = some 1 := rfl
      rw [one] at count
      cases count
      have edges : pairState.heapOwnedCount 1 = 1 := rfl
      rw [edges]
      decide
  · rw [pairState_values, List.append_nil, List.mem_singleton] at member
    cases member
    rfl

/-- Every object of `pairState` is a single-threaded constructor whose object fields name present
objects. -/
theorem pairState_children : Source.Ownership.Invariant.ChildrenPresent pairState := by
  intro address object lookup
  rcases pairState_heap lookup with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨[.heap 1], rfl, fun value member => ?_⟩
    rw [List.mem_singleton] at member
    subst member
    rfl
  · exact ⟨[], rfl, fun _ member => nomatch member⟩

/-- `pairState` is `State.CascadeHeap`: both objects are single-threaded constructors. -/
theorem pairState_cascade : pairState.CascadeHeap := by
  intro address object lookup
  rcases pairState_heap lookup with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact .inr ⟨1, [.heap 1], [], [], rfl, rfl⟩
  · exact .inr ⟨1, [], [], [], rfl, rfl⟩

/-- The final `dec x` at `pairState` is `DecrementReady` (`DecrementReady.of_cascadeHeap`). -/
theorem pairState_decrementReady :
    CompCert.V318.Concrete.Runtime.DecrementReady ⟨`x⟩ pairState :=
  CompCert.V318.Concrete.Runtime.DecrementReady.of_cascadeHeap pairState_covered
    (List.mem_singleton_self _) pairState_children pairState_cascade

/-- The single-threaded count of `outer` has room for `inc x` by 1. -/
theorem pairState_room : ∀ address object references, Value.heap 0 = .heap address →
    pairState.heap address = some object →
      object.header.references = .singleThreaded references → references + 1 < 2 ^ 31 := by
  intro address object references same lookup single
  cases same
  have found : pairState.heap 0 = some outer := rfl
  rw [found] at lookup
  cases lookup
  have one : outer.header.references = .singleThreaded 1 := rfl
  rw [one] at single
  cases single
  decide

/-- `inc x` by 1 at `pairState` raises the count of `outer` to 2, and `x` is owned twice
(`OwnedLocalsCovered.increment`). -/
theorem pairState_increment :
    OwnedLocalsCovered [] [⟨`x⟩, ⟨`x⟩]
      (pairState.replaceObject 0 (outer.withReferences (outer.header.references.increment 1))) :=
  pairState_covered.increment (objectId := ⟨`x⟩) (value := .heap 0) (count := 1)
    (check := true) rfl (Increment.heap rfl)

/-- The two owned copies of `x` after `inc x` swapped (`OwnedLocalsCovered.perm`). -/
theorem pairState_increment_swap :
    OwnedLocalsCovered [] [⟨`x⟩, ⟨`x⟩]
      (pairState.replaceObject 0 (outer.withReferences (outer.header.references.increment 1))) :=
  pairState_increment.perm (.swap (⟨`x⟩ : Lean.FVarId) ⟨`x⟩ [])

/-- After `inc x` by 1 at `pairState` both objects are still single-threaded constructors
(`State.CascadeHeap.increment`). -/
theorem pairState_increment_cascade :
    (pairState.replaceObject 0
      (outer.withReferences (outer.header.references.increment 1))).CascadeHeap :=
  pairState_cascade.increment (value := .heap 0) (check := true) (Increment.heap rfl)
    pairState_room

/-- The final `dec x` at `pairState` releases `outer` and then its field `inner`. -/
theorem pairState_release :
    SynchronousRelease [.heap 0] pairState [] ((pairState.eraseObject 0).eraseObject 1) :=
  .tail (.final (object := outer) rfl .singleThreaded rfl)
    (.tail (.final (object := inner) rfl .singleThreaded rfl) (.refl _ _))

/-- After the final `dec x` at `pairState`, which frees both objects, `OwnedLocalsCovered` holds
for no owned local (`OwnedLocalsCovered.decrement`). -/
theorem pairState_decrement :
    OwnedLocalsCovered [] [] ((pairState.eraseObject 0).eraseObject 1) :=
  pairState_covered.decrement (kept := []) (value := .heap 0) (count := 1) (check := false) rfl
    (.genericHeap rfl pairState_release)

/-- The known-layout `dec x` at `pairState` with object count 1: `outer` is exclusive, so the
release of its field frees `inner`, the field is cleared, and `outer` is removed. -/
theorem pairState_knownStep :
    ReferenceDecrement (.heap 0) 1 false false (some 1) pairState
      (((pairState.eraseObject 1).replaceObject 0
        (outer.withObjectField 0 Value.erased)).eraseObject 0) :=
  .knownExclusive rfl rfl rfl rfl (by decide)
    (.succ (.intro rfl rfl rfl (.tail (.final (object := inner) rfl .singleThreaded rfl)
      (.refl _ _)) rfl rfl rfl) (.zero _ _ _))

/-- After that known-layout `dec x`, `OwnedLocalsCovered` holds for no owned local
(`OwnedLocalsCovered.decrement` at a known object count). -/
theorem pairState_decrementKnown :
    OwnedLocalsCovered [] []
      (((pairState.eraseObject 1).replaceObject 0
        (outer.withObjectField 0 Value.erased)).eraseObject 0) :=
  pairState_covered.decrement (kept := []) rfl pairState_knownStep

/-- After that final `dec x` the empty heap is `ReleasableExcept` with no reuse cells for no token
(`Entry.releasable_of_decrement`) and `State.CascadeHeap` (`State.CascadeHeap.decrement`). -/
theorem pairState_decrement_scope :
    Source.Ownership.Invariant.ReleasableExcept ((pairState.eraseObject 0).eraseObject 1) [] []
      [] ∧
      ((pairState.eraseObject 0).eraseObject 1).CascadeHeap :=
  ⟨Source.Ownership.Invariant.Entry.releasable_of_decrement (value := .heap 0) (tokens := [])
      (check := false) pairState_covered pairState_children (.genericHeap rfl pairState_release),
    pairState_cascade.decrement (value := .heap 0) (check := false)
      (.genericHeap rfl pairState_release)⟩

/-- Binding `y` to the field `.heap 1` of `x` at `pairState`, as a projection does, keeps
`OwnedLocalsCovered [] [x]` (`OwnedLocalsCovered.write`). -/
theorem pairState_project : OwnedLocalsCovered [] [⟨`x⟩] (pairState.write ⟨`y⟩ (.heap 1)) :=
  pairState_covered.write fun other member => by
    cases List.mem_singleton.mp member
    decide

/-- The constructor information of `Option.some`: index `1`, one object field. -/
def someInfo : Lean.Compiler.LCNF.CtorInfo :=
  { name := ``Option.some, cidx := 1, size := 1, usize := 0, ssize := 0 }

/-- `let y := some x` at `pairState` moves the value `.heap 0` of `x` into a new cell at address 2,
which `y` owns (`OwnedLocalsCovered.allocateConstructor`). -/
theorem pairState_wrap :
    OwnedLocalsCovered [] [⟨`y⟩]
      ((pairState.allocateConstructor someInfo [.heap 0]).1.write ⟨`y⟩ (.heap 2)) :=
  OwnedLocalsCovered.allocateConstructor (consumed := [⟨`x⟩]) (kept := []) pairState_covered
    pairState_children someInfo fun _ member => nomatch member

/-- After `let y := some x` the objects of the heap have present synchronous children and are
single-threaded constructors (`ChildrenPresent.allocateConstructor`,
`State.CascadeHeap.allocateConstructor`). -/
theorem pairState_wrap_scope :
    Source.Ownership.Invariant.ChildrenPresent
        (pairState.allocateConstructor someInfo [.heap 0]).1 ∧
      (pairState.allocateConstructor someInfo [.heap 0]).1.CascadeHeap :=
  ⟨pairState_children.allocateConstructor (fun value member => by
      cases List.mem_singleton.mp member
      rfl) someInfo,
    pairState_cascade.allocateConstructor someInfo [.heap 0]⟩

/-- A big natural number `2 ^ 63`, an MPZ object of count 1. -/
def bigNat : HeapObject where
  header := { references := .singleThreaded 1, tag := 250, other := 0 }
  payload := .mpz (2 ^ 63)

/-- `n` names `bigNat` at address 0. -/
def mpzState : State :=
  ({ locals := fun _ => none
     heap := Heap.empty.insert 0 bigNat
     next := 1 } : State).write ⟨`n⟩ (.heap 0)

/-- Outside: a heap with a counted MPZ object is not `State.CascadeHeap`, so
`DecrementReady.of_cascadeHeap` does not reach the final `dec n` of an owned big natural number,
whose target release has no rule (`ConstructorRelease` frees constructors only). -/
theorem mpzState_not_cascade : ¬ mpzState.CascadeHeap := by
  intro cascade
  rcases cascade 0 bigNat rfl with uncounted | ⟨_, _, _, _, _, payload⟩
  · cases uncounted
  · cases payload

end CertiLeanTest.Heap.CoveredLocals
