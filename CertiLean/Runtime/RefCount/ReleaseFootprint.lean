/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.RefCount.ReleaseReady

/-!
# The footprint of a release cascade

A release of a worklist `worklist` from a state where `worklist ++ rest` is `ReleaseReady` frees
no object that `rest` reaches: every count covers every name of the object in the two worklists
and in the heap, so an object of `rest` keeps at least one count through the release of
`worklist`, and so does every object on a path from `rest`.

* `ReachesWith.after_erase`, `ReachesWith.after_step`, `ReachesWith.after_release`: every object
  that `rest` reaches before a step (a run) of the release of `worklist` it reaches after it, by the
  same path.
* `ReleaseReady.release_rest`: after the run, `worklist' ++ rest` is `ReleaseReady` again, and every
  object that `rest` reached is still allocated and reached.
* `ReleaseReady.freed_not_reaches`: so the objects that the run frees are disjoint from the objects
  that `rest` reaches.
* `OwnedLocalsReady.releaseKeeping`, `OwnedLocalsReady.decrementKeeping`: the release (a `dec` by
  one, not persistent) of the owned local heading the owned locals leaves the other owned locals
  `OwnedLocalsReady` and keeps every borrowed local whose object the other owned locals reach
  (`OwnedLocalsReady.release` keeps none).

All statements hold for every state, every pair of worklists, every pair of flags `closures` and
`bigs` and every run; no example is special-cased.
-/

@[expose] public section

namespace CertiLean.Runtime

/-- **The final release of an object keeps what the rest reaches.** When the head of `worklist`,
an object of a final count, is erased from a state where `worklist ++ rest` is `ReleaseReady` on a
heap below its frontier, every object that `rest` reaches is not that object, and `rest` reaches it
after the erasure by the same path: the object has count 1, so neither `rest` nor any object of the
heap names it. -/
theorem ReachesWith.after_erase {closures bigs : Bool} {state : State} {worklist rest : List Value}
    {address target : Address} {object : HeapObject}
    (ready : ReleaseReady state ((.heap address :: worklist) ++ rest) closures bigs)
    (bounded : state.HeapBelowNext) (lookup : state.heap address = some object)
    (final : object.header.references.Final) (reaches : Reaches state rest target) :
    Reaches (state.eraseObject address) rest target ∧ target ≠ address := by
  obtain ⟨found, foundLookup, counted⟩ :=
    ready address (.root (List.mem_append_left _ List.mem_cons_self))
  obtain rfl : object = found := Option.some.inj (lookup.symm.trans foundLookup)
  have single : object.header.references = .singleThreaded 1 := by
    rcases counted with uncounted | stuck | ⟨references, single, _, _⟩
    · rw [uncounted] at final
      cases final
    · rw [stuck] at final
      cases final
    · rw [single] at final
      cases final
      exact single
  have once := ready.count_le_one (List.mem_append_left _ List.mem_cons_self) lookup single
  have head : 1 ≤ (Value.heap address :: worklist).count (.heap address) :=
    List.count_pos_iff.mpr List.mem_cons_self
  rw [List.count_append] at once
  induction reaches with
  | root member =>
    refine ⟨.root member, ?_⟩
    rintro rfl
    have := List.count_pos_iff.mpr member
    omega
  | field _ holderLookup holderSingle holderPayload member after =>
    obtain ⟨erased, different⟩ := after
    refine ⟨.field erased (by simpa [State.eraseObject, Heap.erase, different] using holderLookup)
      holderSingle holderPayload member, ?_⟩
    intro same
    rw [same] at member
    have named := State.refsTo_le_heapRefs (arrays := false) (thunks := false) (address := address)
      holderLookup (bounded _ _ holderLookup)
    rw [holderPayload] at named
    simp only [Payload.refsTo] at named
    have := List.count_pos_iff.mpr member
    omega
  | closureField _ holderLookup holderSingle holderPayload member after =>
    obtain ⟨erased, different⟩ := after
    refine ⟨.closureField erased
      (by simpa [State.eraseObject, Heap.erase, different] using holderLookup)
      holderSingle holderPayload member, ?_⟩
    intro same
    rw [same] at member
    have named := State.refsTo_le_heapRefs (arrays := false) (thunks := false) (address := address)
      holderLookup (bounded _ _ holderLookup)
    rw [holderPayload] at named
    simp only [Payload.refsTo] at named
    have := List.count_pos_iff.mpr member
    omega
  | element _ _ _ held => cases held

/-- **A release step keeps what the rest reaches.** Every object that `rest` reaches before a
step of the release of `worklist`, from a state where `worklist ++ rest` is `ReleaseReady` on a
heap below its frontier, `rest` reaches after it: a tagged or uncounted head changes nothing, a
nonfinal decrement keeps every payload and leaves a single-threaded count single-threaded, and a
final release erases an object that `rest` does not reach (`ReachesWith.after_erase`). -/
theorem ReachesWith.after_step {closures bigs : Bool} {state state' : State}
    {worklist worklist' rest : List Value} {address : Address}
    (ready : ReleaseReady state (worklist ++ rest) closures bigs)
    (bounded : state.HeapBelowNext)
    (step : SynchronousReleaseStep worklist state worklist' state')
    (reaches : Reaches state rest address) : Reaches state' rest address := by
  cases step with
  | tagged | uncounted => exact reaches
  | nonfinal lookup decrement =>
    refine reaches.replaceObject lookup rfl fun held => ?_
    rcases held with stuck | ⟨count, single⟩
    · rw [stuck] at decrement
      exact .inl (Option.some.inj decrement).symm
    rw [single] at decrement
    match count, decrement with
    | 0, decrement => exact absurd decrement (by simp [RefCount.decrementNonfinal])
    | 1, decrement => exact absurd decrement (by simp [RefCount.decrementNonfinal])
    | count + 2, decrement => exact .inr ⟨count + 1, (Option.some.inj decrement).symm⟩
  | final lookup final _ => exact (reaches.after_erase ready bounded lookup final).1

/-- **A run of the release keeps what the rest reaches.** Every object that `rest` reaches before
a run of the release of `worklist`, from a state where `worklist ++ rest` is `ReleaseReady` on a
heap below its frontier, `rest` reaches where the run stops, for every run. -/
theorem ReachesWith.after_release {closures bigs : Bool} {state later : State}
    {worklist worklist' rest : List Value} {address : Address}
    (ready : ReleaseReady state (worklist ++ rest) closures bigs)
    (bounded : state.HeapBelowNext)
    (release : SynchronousRelease worklist state worklist' later)
    (reaches : Reaches state rest address) : Reaches later rest address := by
  induction release with
  | refl => exact reaches
  | tail step _ next =>
    exact next (ready.step bounded (step.append rest)) (step.preserves_heapBelowNext bounded)
      (reaches.after_step ready bounded step)

/--
**The release of a worklist beside a ready rest, framed.** For every run of the release of
`worklist` from a state where `worklist ++ rest` is `ReleaseReady` on a heap below its frontier,
the worklist where the run stops followed by `rest` is `ReleaseReady` where it stops, and every
object that `rest` reaches before the run is allocated after it and reached by `rest` there.
-/
theorem ReleaseReady.release_rest {closures bigs : Bool} {state later : State}
    {worklist worklist' rest : List Value}
    (ready : ReleaseReady state (worklist ++ rest) closures bigs)
    (bounded : state.HeapBelowNext)
    (release : SynchronousRelease worklist state worklist' later) :
    ReleaseReady later (worklist' ++ rest) closures bigs ∧
      ∀ address, Reaches state rest address →
        (∃ object, later.heap address = some object) ∧ Reaches later rest address := by
  have after := ready.release bounded (release.append rest)
  refine ⟨after, fun address reaches => ?_⟩
  have kept := reaches.after_release ready bounded release
  obtain ⟨object, lookup, _⟩ :=
    after address (kept.mono fun _ member => List.mem_append_right _ member)
  exact ⟨⟨object, lookup⟩, kept⟩

/-- **The freed objects are disjoint from the rest.** No object that a run of the release of
`worklist` frees, from a state where `worklist ++ rest` is `ReleaseReady` on a heap below its
frontier, is reached by `rest` before the run. -/
theorem ReleaseReady.freed_not_reaches {closures bigs : Bool} {state later : State}
    {worklist worklist' rest : List Value} {address : Address}
    (ready : ReleaseReady state (worklist ++ rest) closures bigs)
    (bounded : state.HeapBelowNext)
    (release : SynchronousRelease worklist state worklist' later)
    (freed : later.heap address = none) : ¬ Reaches state rest address := fun reaches => by
  obtain ⟨⟨_, lookup⟩, _⟩ := (ready.release_rest bounded release).2 address reaches
  rw [freed] at lookup
  cases lookup

/--
**The release of the owned local heading the owned locals keeps the borrowed locals of the
others.** A release of the value of the owned local `x` heading the owned locals leaves the other
owned locals `OwnedLocalsReady`, with every local of `kept` borrowed, when each of them that holds
a heap object holds one that the other owned locals reach: the release frees nothing that they
reach (`ReachesWith.after_release`). At `kept = []` this is `OwnedLocalsReady.release`.
-/
theorem OwnedLocalsReady.releaseKeeping {closures : Bool} {owned borrowed kept : List Lean.FVarId}
    {state later : State} {objectId : Lean.FVarId} {value : Value} {rest : List Value}
    (ready : OwnedLocalsReady (objectId :: owned) borrowed state closures)
    (read : state.read objectId = some value)
    (release : SynchronousRelease [value] state rest later)
    (reached : ∀ keptId ∈ kept, ∀ address, state.read keptId = some (.heap address) →
      Reaches state (owned.filterMap state.read) address) :
    OwnedLocalsReady owned kept later closures := by
  obtain ⟨locals, below, single, fields, _⟩ := ready.release read release
  refine ⟨locals, below, single, fields, fun keptId member address keptRead => ?_⟩
  have reads : later.read = state.read := funext release.preserves_read
  rw [reads] at keptRead ⊢
  have values : (objectId :: owned).filterMap state.read =
      [value] ++ owned.filterMap state.read := by
    simp [read]
  have whole := ready.1
  unfold LocalsReady at whole
  rw [values] at whole
  exact (reached keptId member address keptRead).after_release whole ready.2.1 release

/-- **A decrement of the owned local heading the owned locals keeps the borrowed locals of the
others.** Every decrement `dec x` (by one, not persistent) of the owned local `x` heading the
owned locals leaves the other owned locals `OwnedLocalsReady` with the borrowed locals `kept` whose
objects they reach, for every count and check flag (`OwnedLocalsReady.releaseKeeping`). -/
theorem OwnedLocalsReady.decrementKeeping {closures : Bool}
    {owned borrowed kept : List Lean.FVarId} {state later : State} {objectId : Lean.FVarId}
    {value : Value} {check : Bool}
    (ready : OwnedLocalsReady (objectId :: owned) borrowed state closures)
    (read : state.read objectId = some value)
    (decrement : ReferenceDecrement value 1 check false none state later)
    (reached : ∀ keptId ∈ kept, ∀ address, state.read keptId = some (.heap address) →
      Reaches state (owned.filterMap state.read) address) :
    OwnedLocalsReady owned kept later closures := by
  cases decrement with
  | taggedChecked payload =>
    exact ready.releaseKeeping read (.tail (.tagged payload [] _) (.refl [] _)) reached
  | genericHeap _ release => exact ready.releaseKeeping read release reached

end CertiLean.Runtime
