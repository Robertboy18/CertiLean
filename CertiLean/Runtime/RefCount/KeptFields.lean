/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Release

/-!
# Fields that a release keeps alive

When the source release frees a constructor (`SynchronousReleaseStep.final`), it pushes the
object fields onto the worklist. `KeptFields state fields` says that the release of `fields`
from `state` frees none of the heap objects they name: each is uncounted, saturated (`stuck`)
or has a single-threaded count above the number of times `fields` names it, so each step on a
heap field is `SynchronousReleaseStep.uncounted` or `SynchronousReleaseStep.nonfinal`.

* `KeptFields.of_tagged`, `KeptFields.tail` and `KeptFields.decrementNonfinal`: tagged fields
  are kept, and the property passes to the rest of the worklist after a skip or a non-final
  decrement of its head.
* `heapCount`: the number of heap fields, the most by which the release lowers the count of
  one object, with `heapCount_eq_zero_of_tagged`.
* `State.eraseObject_heap_some` and `State.replaceObject_withReferences_self`: a lookup after an
  erasure, and the replacement of an object by itself; `SynchronousReleaseStep.stuck`: the
  release step of a stuck object keeps the state.
* `SynchronousRelease.decrementNonfinal_of_not_final`: the release of one pointer to an object
  whose count is not final is its non-final decrement, and
  `SynchronousRelease.eq_of_decrementNonfinal_self`: the release of one pointer to an uncounted or
  stuck object keeps the state.
* `PairObject` and `PairCell`: a constructor of count 1 with object fields `[v, .tagged n]`,
  where `v` is tagged or an object of known count, read through a local. `PairCell` passes
  through the projection of field 0 (`PairObject.objectProjection`, `PairObject.write`) and an
  increment of the field (`PairCell.increment`), and gives the release premise of the final
  `dec` (`PairCell.keptFields`).

`Simulation.Concrete.Data.ReleaseFields` pairs these releases with the field pass of
`lean_del_core`.
-/

@[expose] public section

namespace CertiLean.Runtime

/--
`KeptFields state fields`: every heap object that the worklist `fields` names is uncounted,
saturated, or has a single-threaded count above the number of times `fields` names it.
-/
def KeptFields (state : State) (fields : List Value) : Prop :=
  ∀ address, Value.heap address ∈ fields →
    ∃ object, state.heap address = some object ∧
      (object.header.references = .uncounted ∨ object.header.references = .stuck ∨
        ∃ references, object.header.references = .singleThreaded references ∧
          fields.countP (fun value => decide (value = .heap address)) < references)

/-- The number of heap values in a list of values. -/
def heapCount : List Value → Nat
  | [] => 0
  | value :: rest => (match value with | .heap _ => 1 | _ => 0) + heapCount rest

/-- A list of tagged values names no heap object. -/
theorem heapCount_eq_zero_of_tagged :
    ∀ {values : List Value}, (∀ value ∈ values, ∃ payload, value = .tagged payload) →
      heapCount values = 0
  | [], _ => rfl
  | value :: rest, tagged => by
      obtain ⟨payload, rfl⟩ := tagged value (List.mem_cons_self ..)
      show 0 + heapCount rest = 0
      rw [Nat.zero_add]
      exact heapCount_eq_zero_of_tagged (fun other member =>
        tagged other (List.mem_cons_of_mem _ member))

/-- A list of tagged values names no heap object, so it keeps every object it names. -/
theorem KeptFields.of_tagged {state : State} {values : List Value}
    (tagged : ∀ value ∈ values, ∃ payload, value = .tagged payload) :
    KeptFields state values := by
  intro address member
  obtain ⟨_, impossible⟩ := tagged _ member
  cases impossible

/-- `KeptFields` of a worklist holds of its tail. -/
theorem KeptFields.tail {state : State} {value : Value} {fields : List Value}
    (kept : KeptFields state (value :: fields)) : KeptFields state fields := by
  intro address member
  obtain ⟨object, lookup, counted⟩ := kept address (List.mem_cons_of_mem _ member)
  refine ⟨object, lookup, counted.imp id <| Or.imp id ?_⟩
  rintro ⟨references, single, below⟩
  refine ⟨references, single, Nat.lt_of_le_of_lt ?_ below⟩
  rw [List.countP_cons]
  exact Nat.le_add_right _ _

/--
`KeptFields` of a worklist headed by the object at `address` holds of its tail after the
non-final decrement of that object.
-/
theorem KeptFields.decrementNonfinal {state : State} {address : Address}
    {object : HeapObject} {references : RefCount} {fields : List Value}
    (kept : KeptFields state (.heap address :: fields))
    (lookup : state.heap address = some object)
    (decrement : object.header.references.decrementNonfinal = some references) :
    KeptFields (state.replaceObject address (object.withReferences references)) fields := by
  intro candidate member
  by_cases same : candidate = address
  · subst same
    obtain ⟨found, foundLookup, counted⟩ := kept candidate (List.mem_cons_self ..)
    obtain rfl : found = object := Option.some.inj (foundLookup.symm.trans lookup)
    refine ⟨found.withReferences references,
      by simp [State.replaceObject, Heap.insert], ?_⟩
    rcases counted with uncounted | stuck | ⟨count, single, below⟩
    · rw [uncounted] at decrement
      simp only [RefCount.decrementNonfinal, Option.some.injEq] at decrement
      exact Or.inl decrement.symm
    · rw [stuck] at decrement
      simp only [RefCount.decrementNonfinal, Option.some.injEq] at decrement
      exact Or.inr (Or.inl decrement.symm)
    · rw [single] at decrement
      rw [List.countP_cons] at below
      simp only [↓reduceIte, decide_true] at below
      obtain ⟨smaller, rfl⟩ : ∃ smaller, count = smaller + 2 := ⟨count - 2, by omega⟩
      simp only [RefCount.decrementNonfinal, Option.some.injEq] at decrement
      exact Or.inr (Or.inr ⟨smaller + 1, decrement.symm, by omega⟩)
  · obtain ⟨found, foundLookup, counted⟩ := kept.tail candidate member
    exact ⟨found, by simp [State.replaceObject, Heap.insert, same, foundLookup], counted⟩

/-- A lookup in a state with an object erased is a lookup of another object. -/
theorem State.eraseObject_heap_some {state : State} {erased address : Address}
    {object : HeapObject} (lookup : (state.eraseObject erased).heap address = some object) :
    address ≠ erased ∧ state.heap address = some object := by
  by_cases same : address = erased
  · subst same
    simp [State.eraseObject, Heap.erase] at lookup
  · exact ⟨same, by simpa [State.eraseObject, Heap.erase, same] using lookup⟩

/-- Replacing an object by itself with its own count leaves the state as it was. -/
theorem State.replaceObject_withReferences_self {state : State} {address : Address}
    {object : HeapObject} (lookup : state.heap address = some object) :
    state.replaceObject address (object.withReferences object.header.references) = state := by
  cases state with
  | mk locals heap next =>
      simp only [State.replaceObject, State.mk.injEq, true_and, and_true]
      funext candidate
      by_cases same : candidate = address
      · subst same
        simp only [Heap.insert, ↓reduceIte]
        exact lookup.symm
      · simp [Heap.insert, same]

/-- The release step of a pointer to a saturated (`stuck`) object keeps the state: it is the
non-final decrement that replaces the object by itself. -/
theorem SynchronousReleaseStep.stuck {state : State} {address : Address} {object : HeapObject}
    {rest : List Value} (lookup : state.heap address = some object)
    (stuck : object.header.references = .stuck) :
    SynchronousReleaseStep (.heap address :: rest) state rest state := by
  have step := SynchronousReleaseStep.nonfinal (rest := rest) lookup
    (show object.header.references.decrementNonfinal = some object.header.references by
      rw [stuck]; rfl)
  rwa [State.replaceObject_withReferences_self lookup] at step

/-- A synchronous release of one pointer to an object whose count is not final is its non-final
decrement: the release step of an uncounted object keeps the state, which is the replacement of
the object by itself. -/
theorem SynchronousRelease.decrementNonfinal_of_not_final {state final : State}
    {address : Address} {object : HeapObject} (lookup : state.heap address = some object)
    (notFinal : ¬ object.header.references.Final)
    (release : SynchronousRelease [.heap address] state [] final)
    (check : Bool) (knownObjects : Option Nat) :
    DecrementNonfinal (.heap address) check false knownObjects state final := by
  have empty : ∀ {state final : State}, SynchronousRelease [] state [] final → final = state := by
    intro state final release
    cases release with
    | refl => rfl
    | tail step _ => cases step
  cases release with
  | tail step rest =>
      cases step with
      | uncounted found references =>
          rw [lookup] at found
          cases found
          rw [empty rest]
          have decrement :
              object.header.references.decrementNonfinal = some object.header.references := by
            rw [references]
            rfl
          have step :=
            DecrementNonfinal.heap (check := check) (knownObjects := knownObjects) lookup decrement
          rwa [State.replaceObject_withReferences_self lookup] at step
      | nonfinal found decrement =>
          rw [lookup] at found
          cases found
          rw [empty rest]
          exact .heap lookup decrement
      | final found isFinal _ =>
          rw [lookup] at found
          cases found
          exact absurd isFinal notFinal

/-- A synchronous release of one pointer to an object whose count is not final and decrements to
itself (`RefCount.uncounted` and `RefCount.stuck`) keeps the state. -/
theorem SynchronousRelease.eq_of_decrementNonfinal_self {state final : State}
    {address : Address} {object : HeapObject} (lookup : state.heap address = some object)
    (self : object.header.references.decrementNonfinal = some object.header.references)
    (notFinal : ¬ object.header.references.Final)
    (release : SynchronousRelease [.heap address] state [] final) : final = state := by
  cases release.decrementNonfinal_of_not_final lookup notFinal false none with
  | heap found decrement =>
      rw [lookup] at found
      cases found
      rw [self] at decrement
      cases decrement
      exact State.replaceObject_withReferences_self lookup

/--
`PairObject objectId field fieldCount state`: `objectId` reads a heap constructor of
single-threaded count 1 whose object fields are `[field, .tagged tag]` for some `tag`, and
`field` is tagged or names an object at another address whose count is single-threaded
`fieldCount`.
-/
def PairObject (objectId : Lean.FVarId) (field : Value) (fieldCount : Nat) (state : State) :
    Prop :=
  ∃ address object tag usizeFields scalarBytes,
    state.read objectId = some (.heap address) ∧
      state.heap address = some object ∧
      object.header.references = .singleThreaded 1 ∧
      object.payload = .constructor [field, .tagged tag] usizeFields scalarBytes ∧
      ((∃ payload, field = .tagged payload) ∨
        ∃ fieldAddress fieldObject,
          field = .heap fieldAddress ∧ fieldAddress ≠ address ∧
            state.heap fieldAddress = some fieldObject ∧
            fieldObject.header.references = .singleThreaded fieldCount)

/--
`PairCell objectId fieldId fieldCount state`: `fieldId` reads a value `field` with
`PairObject objectId field fieldCount state`.
-/
def PairCell (objectId fieldId : Lean.FVarId) (fieldCount : Nat) (state : State) : Prop :=
  ∃ field, state.read fieldId = some field ∧ PairObject objectId field fieldCount state

/--
Projecting field 0 of the object that `objectId` reads at a `PairObject` returns `field` and
leaves the state as it was.
-/
theorem PairObject.objectProjection {objectId : Lean.FVarId} {field object result : Value}
    {fieldCount : Nat} {state evaluated : State}
    (pair : PairObject objectId field fieldCount state)
    (read : state.read objectId = some object)
    (projection : ObjectProjection 0 object state evaluated result) :
    evaluated = state ∧ result = field := by
  obtain ⟨address, found, _, _, _, objectRead, lookup, _, payload, _⟩ := pair
  cases projection with
  | constructor projectionLookup projectionPayload projectionField =>
      cases read.symm.trans objectRead
      obtain rfl := Option.some.inj (projectionLookup.symm.trans lookup)
      rw [payload] at projectionPayload
      cases projectionPayload
      exact ⟨rfl, (Option.some.inj projectionField).symm⟩

/--
Writing the field of a `PairObject` to another local `fieldId` gives a `PairCell`.
-/
theorem PairObject.write {objectId fieldId : Lean.FVarId} {field : Value} {fieldCount : Nat}
    {state : State}
    (pair : PairObject objectId field fieldCount state)
    (distinct : objectId.name ≠ fieldId.name) :
    PairCell objectId fieldId fieldCount (state.write fieldId field) := by
  obtain ⟨address, object, tag, usizeFields, scalarBytes, objectRead, rest⟩ := pair
  exact ⟨field, by simp [State.write, State.read],
    address, object, tag, usizeFields, scalarBytes,
    by rw [State.read_write_of_name_ne _ _ _ _ distinct]; exact objectRead, rest⟩

/--
A checked nonpersistent increment by one of the value of `fieldId` at a `PairCell` whose field
count has room below `2 ^ 31` gives the `PairCell` with the field's count raised by one. Without
room the increment makes the field's count `stuck`, which `PairCell` excludes.
-/
theorem PairCell.increment {objectId fieldId : Lean.FVarId} {fieldCount : Nat}
    {state later : State} {value : Value}
    (cell : PairCell objectId fieldId fieldCount state)
    (read : state.read fieldId = some value)
    (step : Increment value 1 true false state later)
    (room : fieldCount + 1 < 2 ^ 31) :
    PairCell objectId fieldId (fieldCount + 1) later := by
  obtain ⟨field, fieldRead, address, object, tag, usizeFields, scalarBytes, objectRead, lookup,
    single, payload, kind⟩ := cell
  obtain rfl : value = field := Option.some.inj (read.symm.trans fieldRead)
  cases step with
  | taggedChecked payloadValue =>
      exact ⟨_, fieldRead, address, object, tag, usizeFields, scalarBytes, objectRead, lookup,
        single, payload, Or.inl ⟨payloadValue, rfl⟩⟩
  | heap fieldLookup =>
      rcases kind with ⟨_, impossible⟩ | ⟨found, foundObject, found_eq, distinct, foundLookup,
        foundSingle⟩
      · cases impossible
      · cases found_eq
        obtain rfl := Option.some.inj (fieldLookup.symm.trans foundLookup)
        rename_i fieldObject fieldAddress
        refine ⟨_, fieldRead, address, object, tag, usizeFields, scalarBytes, objectRead,
          ?_, single, payload,
          Or.inr ⟨fieldAddress,
            fieldObject.withReferences (fieldObject.header.references.increment 1), rfl,
            distinct, ?_, ?_⟩⟩
        · simp [State.replaceObject, Heap.insert, Ne.symm distinct, lookup]
        · simp [State.replaceObject, Heap.insert]
        · show (HeapObject.withReferences _ _).header.references = _
          simp only [HeapObject.withReferences, foundSingle]
          exact ite_eq_left room

/--
At a `PairCell` whose field count is above 1, the object that `objectId` reads is a
constructor of count 1 whose object fields the release keeps alive (`KeptFields`) and name at
most one heap object: the release premise of `decReleaseSimulation_of_keptFields` and
`checkedDecReleaseSimulation_of_keptFields` with one heap field.
-/
theorem PairCell.keptFields {objectId fieldId : Lean.FVarId} {fieldCount : Nat}
    {state : State}
    (cell : PairCell objectId fieldId fieldCount state)
    (fieldCount_gt : 1 < fieldCount) :
    ∀ address, state.read objectId = some (.heap address) →
      ∃ object objectFields usizeFields scalarBytes,
        state.heap address = some object ∧
          object.header.references = .singleThreaded 1 ∧
          object.payload = .constructor objectFields usizeFields scalarBytes ∧
          KeptFields state objectFields ∧
          heapCount objectFields ≤ 1 := by
  intro candidate candidateRead
  obtain ⟨field, _, address, object, tag, usizeFields, scalarBytes, objectRead, lookup,
    single, payload, kind⟩ := cell
  obtain rfl : candidate = address := by
    have := candidateRead.symm.trans objectRead
    cases this
    rfl
  refine ⟨object, [field, .tagged tag], usizeFields, scalarBytes, lookup, single, payload,
    ?_, ?_⟩
  · rcases kind with ⟨fieldPayload, rfl⟩ | ⟨fieldAddress, fieldObject, rfl, _, fieldLookup,
      fieldSingle⟩
    · exact KeptFields.of_tagged (by simp)
    · intro named member
      simp only [List.mem_cons, Value.heap.injEq, reduceCtorEq, List.not_mem_nil,
        or_false] at member
      subst member
      exact ⟨fieldObject, fieldLookup, Or.inr (Or.inr ⟨fieldCount, fieldSingle, by simp; omega⟩)⟩
  · rcases kind with ⟨fieldPayload, rfl⟩ | ⟨fieldAddress, _, rfl, _⟩
    · simp [heapCount]
    · simp [heapCount]

end CertiLean.Runtime
