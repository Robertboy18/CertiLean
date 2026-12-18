/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Heap.DecrementCall
import CertiLean.Simulation.Concrete.Cases.ObjTag

/-!
# Releases of shared objects that are not constructors

A body may release a parameter that is not of a constructor type, a closure for example, whose
object another reference of the caller keeps alive: the release only lowers its count. This
module gives the source facts of such a release.

* `SharedValues values state`: every heap object that `values` names is single-threaded, is not a
  constructor and has a count above the number of times `values` names it.
* `SynchronousRelease.eq_of_shared`: the release of an object of count `n + 2` lowers its count to
  `n + 1` and changes nothing else.
* `ReleaseReady.replaceUnreached`: replacing an object that the worklist does not reach by one with
  the same payload keeps `ReleaseReady`.
* `OwnedLocalsReady.replaceShared`: replacing a single-threaded object that is not a constructor
  by one with the same payload and a single-threaded count keeps `OwnedLocalsReady`, since the
  owned locals reach only uncounted objects and constructors.
* `SharedValues.decrement`: the source decrement `dec x 1 c false none` of a local `x` among the
  shared locals keeps `OwnedLocalsReady`, keeps `SharedValues` of the other shared locals and
  keeps every constructor of the heap.
* `DecrementReady.of_sharedValues`: such a decrement is not final.
* `ObjectTagDiscriminant.of_constructors`: a constructor value stays one in a state that keeps
  every constructor of the heap.
* `State.sharedClosure_sharedValues`: a closure of count 2 named once is `SharedValues`.

All results hold for every state, every list of values and every list of locals.
-/

namespace CertiLean.Runtime

/-- `SharedValues values state`: every heap object that `values` names is single-threaded, is
not a constructor and has a count above the number of times `values` names it. A release of one of
them only lowers its count (`SharedValues.decrement`). -/
def SharedValues (values : List Value) (state : State) : Prop :=
  ∀ address, Value.heap address ∈ values →
    ∃ object references, state.heap address = some object ∧
      object.header.references = .singleThreaded references ∧
      (∀ objectFields usizeFields scalarBytes,
        object.payload ≠ .constructor objectFields usizeFields scalarBytes) ∧
      values.count (.heap address) < references

/-- `SharedValues` of a list holds of each of its sublists. -/
theorem SharedValues.sublist {values smaller : List Value} {state : State}
    (shared : SharedValues values state) (sublist : List.Sublist smaller values) :
    SharedValues smaller state := by
  intro address member
  obtain ⟨object, references, lookup, counted, closure, below⟩ :=
    shared address (sublist.subset member)
  exact ⟨object, references, lookup, counted, closure,
    Nat.lt_of_le_of_lt (sublist.count_le _) below⟩

/-- `SharedValues` depends on the state only through its heap. -/
theorem SharedValues.of_heap_eq {values : List Value} {state state' : State}
    (shared : SharedValues values state) (heap_eq : state'.heap = state.heap) :
    SharedValues values state' := by
  intro address member
  rw [heap_eq]
  exact shared address member

/-- The release of a single-threaded object of count `references + 2` lowers its count to
`references + 1` and changes nothing else. -/
theorem SynchronousRelease.eq_of_shared {state later : State} {address : Address}
    {object : HeapObject} {references : Nat} (lookup : state.heap address = some object)
    (counted : object.header.references = .singleThreaded (references + 2))
    (release : SynchronousRelease [.heap address] state [] later) :
    later = state.replaceObject address
      (object.withReferences (.singleThreaded (references + 1))) := by
  cases release with
  | tail step rest =>
    cases step with
    | uncounted found uncounted =>
      rw [lookup] at found
      cases found
      rw [counted] at uncounted
      cases uncounted
    | nonfinal found decrement =>
      rw [lookup] at found
      cases found
      rw [counted] at decrement
      simp only [RefCount.decrementNonfinal, Option.some.injEq] at decrement
      subst decrement
      cases rest with
      | refl => rfl
      | tail step _ => cases step
    | final found final _ =>
      rw [lookup] at found
      cases found
      rw [counted] at final
      cases final

/-- Replacing an object that the worklist does not reach by one with the same payload, whose
count is single-threaded only when the old one was, keeps `ReleaseReady`: the replaced state
reaches only what the old one reaches, and keeps the objects and the field counts there. -/
theorem ReleaseReady.replaceUnreached {state : State} {worklist : List Value}
    {address : Address} {object replacement : HeapObject} (ready : ReleaseReady state worklist)
    (lookup : state.heap address = some object) (payload : replacement.payload = object.payload)
    (single : ∀ references, replacement.header.references = .singleThreaded references →
      ∃ references', object.header.references = .singleThreaded references')
    (unreached : ¬ Reaches state worklist address) :
    ReleaseReady (state.replaceObject address replacement) worklist := by
  have restored :
      ((state.replaceObject address replacement).replaceObject address object).heap =
        state.heap := by
    funext candidate
    by_cases same : candidate = address
    · subst same
      simp [State.replaceObject, lookup]
    · simp [State.replaceObject, Heap.insert, same]
  intro target reaches
  have back : Reaches state worklist target :=
    ReachesWith.of_heap_eq restored
      (reaches.replaceObject (by simp [State.replaceObject]) payload.symm single)
  obtain ⟨found, foundLookup, kind⟩ := ready target back
  have different : target ≠ address := fun same => unreached (same ▸ back)
  refine ⟨found, by simpa [State.replaceObject, Heap.insert, different] using foundLookup, ?_⟩
  rw [State.heapRefs_replaceObject lookup payload]
  exact kind

/-- Replacing a single-threaded object that is not a constructor by one with the same payload and
a single-threaded count keeps `OwnedLocalsReady`: the owned locals reach only uncounted objects
and constructors (`ReleaseReady`), so not this one (`ReleaseReady.replaceUnreached`), and the
paths to the borrowed objects survive (`ReachesWith.replaceObject`). -/
theorem OwnedLocalsReady.replaceShared {owned borrowed : List Lean.FVarId} {state : State}
    {address : Address} {object replacement : HeapObject} {references references' : Nat}
    (ready : OwnedLocalsReady owned borrowed state) (lookup : state.heap address = some object)
    (counted : object.header.references = .singleThreaded references)
    (closure : ∀ objectFields usizeFields scalarBytes,
      object.payload ≠ .constructor objectFields usizeFields scalarBytes)
    (payload : replacement.payload = object.payload)
    (replaced : replacement.header.references = .singleThreaded references') :
    OwnedLocalsReady owned borrowed (state.replaceObject address replacement) := by
  have unreached : ¬ Reaches state (owned.filterMap state.read) address := by
    intro reaches
    obtain ⟨found, foundLookup, kind⟩ := ready.1 address reaches
    rw [lookup] at foundLookup
    cases foundLookup
    rcases kind with uncounted | ⟨_, _, ⟨_, _, _, constructor⟩ | ⟨⟨⟩, _⟩ | ⟨⟨⟩, _⟩ |
      ⟨⟨⟩, _⟩ | ⟨⟨⟩, _⟩, _⟩
    · rw [counted] at uncounted
      cases uncounted
    · exact closure _ _ _ constructor
  refine ⟨ReleaseReady.replaceUnreached ready.1 lookup payload (fun _ _ => ⟨_, counted⟩)
      unreached, fun candidate found foundLookup => ?_,
    State.SingleThreadedHeap.replaceObject ready.2.2.1 references' replaced,
    State.FieldsBelowNext.replaceObject ready.2.2.2.1 lookup payload,
    fun borrowedId member target read =>
      (ready.2.2.2.2 borrowedId member target read).replaceObject lookup payload
        fun _ _ => ⟨_, replaced⟩⟩
  by_cases same : candidate = address
  · subst same
    exact ready.2.1 _ _ lookup
  · exact ready.2.1 _ found (by simpa [State.replaceObject, Heap.insert, same] using foundLookup)

/--
**The release of a shared local.** The source decrement `dec x 1 c false none` of a local `x`
among the locals `shared`, from a state whose owned locals `owned` and borrowed locals `borrowed`
are `OwnedLocalsReady` and whose values of `shared` are `SharedValues`, keeps `OwnedLocalsReady`
(`OwnedLocalsReady.replaceShared`), keeps `SharedValues` of the values of `shared.erase x` and
keeps every constructor of the heap: a tagged value changes nothing, and the object of a heap value
has a count of at least 2, which the release lowers by one (`SynchronousRelease.eq_of_shared`).
-/
theorem SharedValues.decrement {owned borrowed shared : List Lean.FVarId}
    {objectId : Lean.FVarId} {value : Value} {check : Bool} {state later : State}
    (ready : OwnedLocalsReady owned borrowed state)
    (sharedReady : SharedValues (shared.filterMap state.read) state)
    (member : objectId ∈ shared) (read : state.read objectId = some value)
    (step : ReferenceDecrement value 1 check false none state later) :
    OwnedLocalsReady owned borrowed later ∧
      SharedValues ((shared.erase objectId).filterMap later.read) later ∧
      ∀ address object, state.heap address = some object →
        (∃ objectFields usizeFields scalarBytes,
          object.payload = .constructor objectFields usizeFields scalarBytes) →
        later.heap address = some object := by
  have reads : later.read = state.read := funext step.preserves_read
  have erased :
      List.Sublist ((shared.erase objectId).filterMap state.read) (shared.filterMap state.read) :=
    List.erase_sublist.filterMap _
  rw [reads]
  rcases value with payload | address | scalar
  · cases step
    exact ⟨ready, sharedReady.sublist erased, fun _ _ lookup _ => lookup⟩
  · cases step with
    | genericHeap _ release =>
    have named : Value.heap address ∈ shared.filterMap state.read :=
      List.mem_filterMap.mpr ⟨objectId, member, read⟩
    obtain ⟨object, references, lookup, counted, closure, below⟩ := sharedReady address named
    have positive := List.count_pos_iff.mpr named
    obtain ⟨references, rfl⟩ : ∃ smaller, references = smaller + 2 :=
      ⟨references - 2, by omega⟩
    obtain rfl := release.eq_of_shared lookup counted
    refine ⟨ready.replaceShared lookup counted closure rfl rfl, ?_, ?_⟩
    · intro target targetNamed
      by_cases same : target = address
      · subst target
        have counts :
            (shared.filterMap state.read).count (.heap address) =
              ((shared.erase objectId).filterMap state.read).count (.heap address) + 1 := by
          have perm := (List.perm_cons_erase member).filterMap state.read
          rw [List.filterMap_cons_some read] at perm
          rw [perm.count_eq, List.count_cons]
          simp
        exact ⟨object.withReferences (.singleThreaded (references + 1)), references + 1,
          by simp [State.replaceObject, Heap.insert], rfl, closure, by omega⟩
      · obtain ⟨found, foundReferences, foundLookup, foundCounted, foundClosure, foundBelow⟩ :=
          sharedReady target (erased.subset targetNamed)
        exact ⟨found, foundReferences,
          by simpa [State.replaceObject, Heap.insert, same] using foundLookup, foundCounted,
          foundClosure, Nat.lt_of_le_of_lt (erased.count_le _) foundBelow⟩
    · rintro target found foundLookup ⟨objectFields, usizeFields, scalarBytes, constructor⟩
      by_cases same : target = address
      · subst target
        rw [lookup] at foundLookup
        cases foundLookup
        exact absurd constructor (closure _ _ _)
      · simpa [State.replaceObject, Heap.insert, same] using foundLookup
  · cases step

/-- A closure of count 2 at address 0, with the locals `locals`. -/
def State.sharedClosure (locals : Lean.FVarId → Option Value) : State where
  locals := locals
  heap := fun address =>
    if address = 0 then some ⟨⟨.singleThreaded 2, 245, 0⟩, .closure `f 1 []⟩ else none
  next := 1

/-- The closure of `State.sharedClosure`, named once, is `SharedValues`: the premise of
`SharedValues.decrement` holds of a real state. -/
theorem State.sharedClosure_sharedValues (locals : Lean.FVarId → Option Value) :
    SharedValues [.heap 0] (State.sharedClosure locals) := by
  intro address member
  simp only [List.mem_singleton, Value.heap.injEq] at member
  subst member
  exact ⟨_, 2, rfl, rfl, fun _ _ _ => nofun, by decide⟩

end CertiLean.Runtime

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean

/-- A decrement of a local whose value is among `SharedValues` is not final: its object has a
count of at least 2. -/
theorem DecrementReady.of_sharedValues {shared : List FVarId} {objectId : FVarId}
    {source : Runtime.State}
    (sharedReady : CertiLean.Runtime.SharedValues (shared.filterMap source.read) source)
    (member : objectId ∈ shared) : DecrementReady objectId source := by
  intro address object read lookup final
  have named := List.mem_filterMap.mpr ⟨objectId, member, read⟩
  obtain ⟨found, references, foundLookup, counted, _, below⟩ := sharedReady address named
  have positive := List.count_pos_iff.mpr named
  rw [lookup] at foundLookup
  cases foundLookup
  rw [counted] at final
  cases final
  omega

/-- A constructor value stays one in a state that keeps every constructor of the heap. -/
theorem ObjectTagDiscriminant.of_constructors {state state' : CertiLean.Runtime.State}
    {value : CertiLean.Runtime.Value}
    (kept : ∀ address object, state.heap address = some object →
      (∃ objectFields usizeFields scalarBytes,
        object.payload = .constructor objectFields usizeFields scalarBytes) →
      state'.heap address = some object)
    (tagged : ObjectTagDiscriminant state value) : ObjectTagDiscriminant state' value := by
  cases tagged with
  | tagged payload fits => exact .tagged payload fits
  | heap address object lookup objectFields usizeFields scalarBytes constructor =>
      exact .heap address object (kept address object lookup ⟨_, _, _, constructor⟩)
        objectFields usizeFields scalarBytes constructor

end CertiLean.CompCert.V318.Concrete.Runtime
