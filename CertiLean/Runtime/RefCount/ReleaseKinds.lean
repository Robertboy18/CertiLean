/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.RefCount.ReleaseRun
import CertiLean.Runtime.ReleaseOrder

/-!
# Releases of objects of the kinds that the cascade frees

`lean_del_core` frees every object whose count reaches zero, in its own order. The source release
does the same in depth-first order, and a release that ends does so in every order with the same
final state (`SynchronousReleaseAny`). So the C release needs no bound on the counts from the
heap: when the source release ends, it is enough that every object it may touch is of a kind that
the cascade frees.

* `HeapObject.Released closures bigs scalars arrays thunks`: the object is uncounted, stuck, or
  single-threaded of a payload that the cascade frees (`Payload.Cascades`).
* `ReleaseKinds state worklist closures bigs scalars arrays thunks`: every allocated object that the
  worklist reaches is `HeapObject.Released`. `ReleaseReady` gives it (`ReleaseReady.kinds`), and
  every release run keeps it (`ReleaseKinds.release`); it asks nothing of the counts.
* `ReleaseRuns state worklist closures bigs scalars arrays thunks`: `ReleaseKinds` of a worklist
  whose release ends. Every step of the release keeps it (`ReleaseRuns.step`), and an object of
  count 1 is on such a worklist at most once (`ReleaseRuns.count_le_one`).
* `State.ReleasedHeap closures bigs scalars arrays thunks`: every allocated object is
  `HeapObject.Released`; then every worklist is `ReleaseKinds` (`State.ReleasedHeap.kinds`).

All hold for every state and every worklist.
-/

namespace CertiLean.Runtime

/-- `object.Released closures bigs scalars arrays thunks`: a release never frees `object` (uncounted
or stuck), or `object` is single-threaded and its payload is one that the release cascade frees
(`Payload.Cascades`). It excludes thread-shared objects, tasks, promises and external objects, and
at a flag that is `false` the kinds of that flag, a single-threaded thunk or reference for
`thunks`. -/
def HeapObject.Released (object : HeapObject) (closures : Bool := false) (bigs : Bool := false)
    (scalars : Bool := false) (arrays : Bool := false) (thunks : Bool := false) : Prop :=
  object.header.references = .uncounted ∨ object.header.references = .stuck ∨
    ∃ references, object.header.references = .singleThreaded references ∧
      object.payload.Cascades closures bigs scalars arrays thunks

/-- `ReleaseKinds state worklist closures bigs scalars arrays thunks`: every allocated object of
`state` that the worklist reaches (`ReachesWith arrays thunks`) is `HeapObject.Released` at the
flags. It asks nothing of the counts, so it does not say that the release of the worklist ends. -/
def ReleaseKinds (state : State) (worklist : List Value) (closures : Bool := false)
    (bigs : Bool := false) (scalars : Bool := false) (arrays : Bool := false)
    (thunks : Bool := false) : Prop :=
  ∀ address object, ReachesWith arrays thunks state worklist address →
    state.heap address = some object → object.Released closures bigs scalars arrays thunks

/-- `state.ReleasedHeap closures bigs scalars arrays thunks`: every allocated object of `state` is
`HeapObject.Released` at the flags. -/
def State.ReleasedHeap (state : State) (closures : Bool := false) (bigs : Bool := false)
    (scalars : Bool := false) (arrays : Bool := false) (thunks : Bool := false) : Prop :=
  ∀ address object, state.heap address = some object →
    object.Released closures bigs scalars arrays thunks

variable {closures bigs scalars arrays thunks : Bool} {state : State} {worklist : List Value}

/-- On a heap of released kinds every worklist is `ReleaseKinds`. -/
theorem State.ReleasedHeap.kinds (heap : state.ReleasedHeap closures bigs scalars arrays thunks)
    (worklist : List Value) : ReleaseKinds state worklist closures bigs scalars arrays thunks :=
  fun address object _ lookup => heap address object lookup

/-- A `ReleaseReadyExcept` worklist is `ReleaseKinds`: it forgets the counts and the cells. -/
theorem ReleaseReadyExcept.kinds {cells : List Address}
    (ready : ReleaseReadyExcept cells state worklist closures bigs scalars arrays thunks) :
    ReleaseKinds state worklist closures bigs scalars arrays thunks := by
  intro address object reaches lookup
  obtain ⟨_, found, foundLookup, counted⟩ := ready address reaches
  obtain rfl := Option.some.inj (lookup.symm.trans foundLookup)
  exact counted.imp_right (Or.imp_right fun ⟨count, single, cascades, _⟩ =>
    ⟨count, single, cascades⟩)

/-- A `ReleaseReady` worklist is `ReleaseKinds`: it forgets the counts. -/
theorem ReleaseReady.kinds
    (ready : ReleaseReady state worklist closures bigs scalars arrays thunks) :
    ReleaseKinds state worklist closures bigs scalars arrays thunks :=
  (ReleaseReadyExcept.nil_iff.mpr ready).kinds

/-- A path of a later state is one of an earlier state, when the later roots are reached there and
every object of the later heap has the payload of an object of the earlier heap at its address,
which is single-threaded or stuck when the later object is. -/
theorem ReachesWith.of_later {later : State} {laterWorklist : List Value} {address : Address}
    (roots : ∀ address, Value.heap address ∈ laterWorklist →
      ReachesWith arrays thunks state worklist address)
    (objects : ∀ {holder : Address} {object : HeapObject}, later.heap holder = some object →
      ∃ original, state.heap holder = some original ∧ original.payload = object.payload ∧
        (object.header.references.SingleOrStuck → original.header.references.SingleOrStuck))
    (reaches : ReachesWith arrays thunks later laterWorklist address) :
    ReachesWith arrays thunks state worklist address := by
  induction reaches with
  | root member => exact roots _ member
  | field _ lookup single payload member reaches =>
      obtain ⟨_, original, same, held⟩ := objects lookup
      exact .field reaches original (held single) (same.trans payload) member
  | closureField _ lookup single payload member reaches =>
      obtain ⟨_, original, same, held⟩ := objects lookup
      exact .closureField reaches original (held single) (same.trans payload) member
  | element _ lookup single payload member reaches =>
      obtain ⟨_, original, same, held⟩ := objects lookup
      exact .element reaches original (held single) (same ▸ payload) member

/-- An object that a release never frees or that is single-threaded stays so at a non-final
decrement, whose count stays single-threaded when it was. -/
theorem HeapObject.Released.decrementNonfinal {object : HeapObject} {references : RefCount}
    (released : object.Released closures bigs scalars arrays thunks)
    (decrement : object.header.references.decrementNonfinal = some references) :
    (object.withReferences references).Released closures bigs scalars arrays thunks ∧
      object.header.references.SingleOrStuck ∨
        object.header.references = .uncounted ∧ references = .uncounted := by
  rcases released with uncounted | stuck | ⟨count, single, cascades⟩
  · rw [uncounted] at decrement
    cases decrement
    exact .inr ⟨uncounted, rfl⟩
  · rw [stuck] at decrement
    cases decrement
    exact .inl ⟨.inr (.inl rfl), .inl stuck⟩
  · refine .inl ⟨?_, .inr ⟨count, single⟩⟩
    rw [single] at decrement
    match count, decrement with
    | smaller + 2, decrement =>
        cases decrement
        exact .inr (.inr ⟨smaller + 1, rfl, cascades⟩)

/-- Every step of a release keeps `ReleaseKinds`. -/
theorem ReleaseKinds.step {item : Value} {rest later : List Value} {after : State}
    (kinds : ReleaseKinds state (item :: rest) closures bigs scalars arrays thunks)
    (step : SynchronousReleaseStep (item :: rest) state later after) :
    ReleaseKinds after later closures bigs scalars arrays thunks := by
  cases step with
  | tagged | uncounted =>
      intro address object reaches lookup
      exact kinds address object
        (reaches.mono fun _ member => List.mem_cons_of_mem _ member) lookup
  | nonfinal lookup decrement =>
      rename_i object references address
      have kind := kinds address object (.root (List.mem_cons_self ..)) lookup
      have after := kind.decrementNonfinal decrement
      intro target targetObject reaches targetLookup
      have before : ReachesWith arrays thunks state (.heap address :: rest) target :=
        reaches.of_later (fun _ member => .root (List.mem_cons_of_mem _ member)) <| by
          intro holder holderObject holderLookup
          by_cases same : holder = address
          · subst same
            simp only [State.replaceObject, Heap.insert_self, Option.some.injEq] at holderLookup
            subst holderLookup
            refine ⟨object, lookup, rfl, fun held => ?_⟩
            rcases after with ⟨_, single⟩ | ⟨_, rfl⟩
            · exact single
            · rcases held with stuck | ⟨_, single⟩
              · cases stuck
              · cases single
          · simp only [State.replaceObject, Heap.insert, same, ↓reduceIte] at holderLookup
            exact ⟨holderObject, holderLookup, rfl, id⟩
      by_cases same : target = address
      · subst same
        simp only [State.replaceObject, Heap.insert_self, Option.some.injEq] at targetLookup
        subst targetLookup
        rcases after with ⟨released, _⟩ | ⟨_, rfl⟩
        · exact released
        · exact .inl rfl
      · simp only [State.replaceObject, Heap.insert, same, ↓reduceIte] at targetLookup
        exact kinds target targetObject before targetLookup
  | final lookup final released =>
      rename_i object children address
      have kind := kinds address object (.root (List.mem_cons_self ..)) lookup
      have child : ∀ target, Value.heap target ∈ children →
          ReachesWith arrays thunks state (.heap address :: rest) target := by
        rcases kind with uncounted | stuck | ⟨count, single, cascades⟩
        · rw [uncounted] at final
          cases final
        · rw [stuck] at final
          cases final
        · exact fun target member =>
            .child (.root (List.mem_cons_self ..)) lookup single cascades released member
      intro target targetObject reaches targetLookup
      refine kinds target targetObject (reaches.of_later (fun target member => ?_) ?_)
        (State.eraseObject_heap_some targetLookup).2
      · exact (List.mem_append.mp member).elim (child target)
          fun member => .root (List.mem_cons_of_mem _ member)
      · intro holder holderObject holderLookup
        exact ⟨holderObject, (State.eraseObject_heap_some holderLookup).2, rfl, id⟩

/-- Every release run keeps `ReleaseKinds`. -/
theorem ReleaseKinds.release {later : List Value} {after : State}
    (kinds : ReleaseKinds state worklist closures bigs scalars arrays thunks)
    (release : SynchronousRelease worklist state later after) :
    ReleaseKinds after later closures bigs scalars arrays thunks := by
  induction release with
  | refl => exact kinds
  | @tail worklist _ _ _ _ _ step _ next =>
      cases worklist with
      | nil => cases step
      | cons => exact next (kinds.step step)

/-- `ReleaseKinds` depends on the worklist only through the heap values that it names. -/
theorem ReleaseKinds.mono {worklist' : List Value}
    (kinds : ReleaseKinds state worklist closures bigs scalars arrays thunks)
    (names : ∀ address, Value.heap address ∈ worklist' → Value.heap address ∈ worklist) :
    ReleaseKinds state worklist' closures bigs scalars arrays thunks :=
  fun address object reaches lookup => kinds address object (reaches.mono names) lookup

/-- A release that reaches a big number of count 1 allows big numbers. -/
theorem ReleaseKinds.bigs_of_mpz {address : Address} {object : HeapObject} {value : Int}
    (kinds : ReleaseKinds state [.heap address] closures bigs scalars arrays thunks)
    (lookup : state.heap address = some object)
    (single : object.header.references = .singleThreaded 1) (payload : object.payload = .mpz value) :
    bigs = true := by
  have released := kinds address object (.root (List.mem_cons_self ..)) lookup
  cases arrays <;> cases thunks <;>
    simpa [HeapObject.Released, Payload.Cascades, Payload.ScalarOf, Payload.elements?, single,
      payload] using released

/-- `ReleaseRuns state worklist closures bigs scalars arrays thunks`: the worklist is `ReleaseKinds`
at the flags and its source release ends, in some order and so in every order. -/
structure ReleaseRuns (state : State) (worklist : List Value) (closures : Bool := false)
    (bigs : Bool := false) (scalars : Bool := false) (arrays : Bool := false)
    (thunks : Bool := false) : Prop where
  /-- Every allocated object that the worklist reaches is of a kind that the cascade frees. -/
  kinds : ReleaseKinds state worklist closures bigs scalars arrays thunks
  /-- The source release of the worklist ends. -/
  ends : ∃ final, SynchronousReleaseAny worklist state [] final

/-- A `ReleaseReadyExcept` worklist of object values in a well-formed state is `ReleaseRuns`: the
counts cover every name, so its source release ends (`ReleaseReadyExcept.exists_release`). -/
theorem ReleaseReadyExcept.runs {limits : RuntimeLimits} {cells : List Address}
    (ready : ReleaseReadyExcept cells state worklist closures bigs scalars arrays thunks)
    (wellFormed : state.WellFormed limits) (objects : allObjectValues worklist) :
    ReleaseRuns state worklist closures bigs scalars arrays thunks :=
  have ⟨final, run, _⟩ := ready.exists_release _ (Nat.le_refl _) wellFormed objects
  ⟨ready.kinds, final, run.synchronousReleaseAny⟩

/-- A permutation of the worklist keeps `ReleaseRuns`. -/
theorem ReleaseRuns.perm {worklist' : List Value}
    (runs : ReleaseRuns state worklist closures bigs scalars arrays thunks)
    (perm : worklist.Perm worklist') :
    ReleaseRuns state worklist' closures bigs scalars arrays thunks :=
  ⟨runs.kinds.mono fun _ member => perm.mem_iff.mpr member,
    runs.ends.imp fun _ run => run.perm perm.symm⟩

/-- Every step of the release of a worklist that ends keeps `ReleaseRuns`. -/
theorem ReleaseRuns.step {item : Value} {rest later : List Value} {after : State}
    (runs : ReleaseRuns state (item :: rest) closures bigs scalars arrays thunks)
    (step : SynchronousReleaseStep (item :: rest) state later after) :
    ReleaseRuns after later closures bigs scalars arrays thunks :=
  ⟨runs.kinds.step step, runs.ends.imp fun _ run => run.after (.step (.refl _) step)⟩

/-- Every heap value of a worklist whose release ends is allocated, of a kind that the cascade
frees, and its count is not the single-threaded `0`. -/
theorem ReleaseRuns.root {address : Address}
    (runs : ReleaseRuns state worklist closures bigs scalars arrays thunks)
    (member : .heap address ∈ worklist) :
    ∃ object, state.heap address = some object ∧
      (object.header.references = .uncounted ∨ object.header.references = .stuck ∨
        ∃ references, object.header.references = .singleThreaded references ∧
          0 < references ∧ object.payload.Cascades closures bigs scalars arrays thunks) := by
  obtain ⟨final, run⟩ := runs.ends
  obtain ⟨_, _, step⟩ := run.enabled member []
  obtain ⟨object, lookup, positive⟩ : ∃ object, state.heap address = some object ∧
      object.header.references ≠ .singleThreaded 0 := by
    cases step with
    | uncounted lookup references => exact ⟨_, lookup, by rw [references]; nofun⟩
    | nonfinal lookup decrement =>
        exact ⟨_, lookup, fun zero => by rw [zero] at decrement; cases decrement⟩
    | final lookup final _ => exact ⟨_, lookup, fun zero => by rw [zero] at final; cases final⟩
  refine ⟨object, lookup, (runs.kinds address object (.root member) lookup).imp_right
    (Or.imp_right fun ⟨count, single, cascades⟩ => ⟨count, single, ?_, cascades⟩)⟩
  cases count with
  | zero => exact absurd single positive
  | succ count => exact Nat.succ_pos count

/-- An object of single-threaded count 1 is at most once on a worklist whose release ends: its
first release erases it. -/
theorem ReleaseRuns.count_le_one {address : Address} {object : HeapObject}
    (runs : ReleaseRuns state worklist closures bigs scalars arrays thunks)
    (lookup : state.heap address = some object)
    (single : object.header.references = .singleThreaded 1) :
    worklist.count (.heap address) ≤ 1 := by
  refine Nat.le_of_not_lt fun more => ?_
  have member : Value.heap address ∈ worklist := List.count_pos_iff.mp (by omega)
  have perm := List.perm_cons_erase member
  have again : Value.heap address ∈ worklist.erase (.heap address) := by
    refine List.count_pos_iff.mp ?_
    rw [List.count_erase_self]
    omega
  have front := runs.perm perm
  obtain ⟨_, run⟩ := front.ends
  obtain ⟨_, _, step⟩ := run.enabled (List.mem_cons_self ..) (worklist.erase (.heap address))
  cases step with
  | uncounted found references =>
      cases lookup.symm.trans found
      rw [single] at references
      cases references
  | nonfinal found decrement =>
      cases lookup.symm.trans found
      rw [single] at decrement
      cases decrement
  | final found final released =>
      have step := SynchronousReleaseStep.final (rest := worklist.erase (.heap address)) found
        final released
      obtain ⟨_, erased, _⟩ := (front.step step).root (List.mem_append_right _ again)
      exact (State.eraseObject_heap_some erased).1 rfl

end CertiLean.Runtime
