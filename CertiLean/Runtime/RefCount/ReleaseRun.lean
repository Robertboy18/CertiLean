/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.RefCount.LastReference
import CertiLean.Runtime.TreeSize

/-!
# The release cascade of a ready worklist runs to the end, framed

`lean_dec_ref_cold` frees an object of count 1 and then, recursively, every owned child whose
count reaches zero. This module states that the source model of that loop (`SynchronousRelease`)
always has a complete run on a `ReleaseReady` worklist, and that the run changes no object that
the worklist does not reach:

* `Payload.Cascades.children_objects`: the synchronous children of a valid object that the cascade
  frees are object values (no unboxed scalar), so the release never stops at one.
* `ReachesWith.of_step`: an object that the worklist after a step of the release reaches in the
  state after it, the worklist before the step reaches in the state before it (the step keeps the
  shapes, `SynchronousReleaseStep.shapesOf`, and its new roots are children of the freed object).
* `ReleaseReady.exists_release`: from every well-formed state, every `ReleaseReady` worklist of
  object values has a run of the release to the empty worklist, and the final heap agrees with the
  start heap at every address that the worklist does not reach (the frame). The run is the
  recursive cascade over the owned children; it terminates because each final step erases an
  object (`State.liveCount` drops by one) and every other step shortens the worklist.
* `ReleaseReady.exists_referenceDecrement`: so a nonpersistent single decrement without a known
  object count (`lean_dec`) of an object whose worklist is `ReleaseReady` has a source step, with
  the same frame.
* `SynchronousRelease.liveCount_le_treeSize`: a run of the release to the empty worklist erases
  at most the sum of `Heap.TreeSizeAtMost` bounds of its worklist (the descent by `Heap.treeSize`
  over the owned children: each freed object takes one from its bound, and its children share the
  rest).

All statements hold for every state, worklist and value of the flags `closures`, `bigs`,
`scalars` and `arrays`.
-/

namespace CertiLean.Runtime

/-- The synchronous children of a valid object whose payload the cascade frees are object
values. -/
theorem Payload.Cascades.children_objects {closures bigs scalars arrays thunks : Bool}
    {limits : RuntimeLimits} {object : HeapObject} {children : List Value}
    (valid : object.Valid limits)
    (cascades : object.payload.Cascades closures bigs scalars arrays thunks)
    (released : object.payload.synchronousChildren? = some children) :
    allObjectValues children := by
  obtain ⟨_, shape⟩ := valid
  rcases cascades with ⟨_, _, _, payload⟩ | ⟨_, _, _, _, payload, _⟩ | ⟨_, _, payload⟩ |
      ⟨_, _, scalar⟩ | ⟨elements, found, _⟩
  case inr.inr.inr.inl =>
    cases scalar.children.symm.trans released
    exact fun _ member => absurd member List.not_mem_nil
  case inr.inr.inr.inr =>
    cases (Payload.elements?_spec found).1.symm.trans released
    replace found := Payload.elements?_true found
    cases payload : object.payload with
    | array =>
        rw [payload] at shape found
        cases found
        exact shape.2.2.2.2
    | thunk value closure =>
        rw [payload] at shape found
        cases found
        intro child member
        rcases List.mem_append.mp member with member | member <;>
          obtain rfl := Option.mem_toList.mp member
        · exact shape.2.2.1
        · exact shape.2.2.2
    | ref =>
        rw [payload] at shape found
        cases found
        intro child member
        obtain rfl := Option.mem_toList.mp member
        exact shape.2.2
    | _ =>
        rw [payload] at found
        cases found
  all_goals
    rw [payload] at released shape
    simp only [Payload.synchronousChildren?, Option.some.injEq] at released
    subst released
  · exact shape.2.2.2.2
  · exact shape.2.2.2.2
  all_goals exact fun _ member => absurd member List.not_mem_nil

/-- **A step of the release reaches no new object, for every state and
`ReleaseReadyExcept` worklist.** An object that the worklist after the step reaches in the state after it, the
worklist before the step reaches in the state before it: a final step pushes the children of the
freed object (`ReachesWith.child`), and the other steps drop the head and keep every payload. -/
theorem ReleaseReadyExcept.reaches_of_step {closures bigs scalars arrays thunks : Bool}
    {cells : List Address} {state state' : State}
    {worklist worklist' : List Value} {address : Address}
    (ready : ReleaseReadyExcept cells state worklist closures bigs scalars arrays thunks)
    (step : SynchronousReleaseStep worklist state worklist' state')
    (reaches : ReachesWith arrays thunks state' worklist' address) :
    ReachesWith arrays thunks state worklist address := by
  refine ReachesWith.of_roots (fun target member => ?_)
    (ReachesWith.of_shapesOf step.shapesOf reaches)
  cases step with
  | tagged | uncounted | nonfinal => exact .root (List.mem_cons_of_mem _ member)
  | @final object children address' _ _ lookup final released =>
    rcases List.mem_append.1 member with child | later
    · obtain ⟨_, found, foundLookup, counted⟩ := ready address' (.root List.mem_cons_self)
      obtain rfl : object = found := Option.some.inj (lookup.symm.trans foundLookup)
      rcases counted with uncounted | stuck | ⟨_, single, cascades, _⟩
      · rw [uncounted] at final
        cases final
      · rw [stuck] at final
        cases final
      · exact ReachesWith.child (.root List.mem_cons_self) lookup single cascades released child
    · exact .root (List.mem_cons_of_mem _ later)

/-- **A step of the release reaches no new object, for every state and `ReleaseReady`
worklist.** It is `ReleaseReadyExcept.reaches_of_step` with no held-out cell. -/
theorem ReachesWith.of_step {closures bigs scalars arrays thunks : Bool} {state state' : State}
    {worklist worklist' : List Value} {address : Address}
    (ready : ReleaseReady state worklist closures bigs scalars arrays thunks)
    (step : SynchronousReleaseStep worklist state worklist' state')
    (reaches : ReachesWith arrays thunks state' worklist' address) :
    ReachesWith arrays thunks state worklist address :=
  (ReleaseReadyExcept.nil_iff.mpr ready).reaches_of_step step reaches

/-- **The recursive release cascade of a ready worklist runs to the end, framed, for every
well-formed state, every `ReleaseReadyExcept` worklist of object values and every value of the flags.**
Every such worklist has a run of `SynchronousRelease` to the empty worklist, and its final heap
agrees with the start heap at every address that the worklist does not reach. -/
theorem ReleaseReadyExcept.exists_release {limits : RuntimeLimits} {cells : List Address}
    {closures bigs scalars arrays thunks : Bool} :
    ∀ (bound : Nat) {state : State} {worklist : List Value}, state.liveCount ≤ bound →
      state.WellFormed limits →
        ReleaseReadyExcept cells state worklist closures bigs scalars arrays thunks →
      allObjectValues worklist →
      ∃ final, SynchronousRelease worklist state [] final ∧
        ∀ address, ¬ ReachesWith arrays thunks state worklist address →
          final.heap address = state.heap address := by
  intro bound
  induction bound using Nat.strongRecOn with
  | _ bound outer =>
  intro state worklist live wellFormed ready objects
  induction worklist generalizing state with
  | nil => exact ⟨state, .refl _ _, fun _ _ => rfl⟩
  | cons item rest inner =>
  have restObjects := allObjectValues_of_cons _ _ objects
  have skip : ∀ step : SynchronousReleaseStep (item :: rest) state rest state,
      ∃ final, SynchronousRelease (item :: rest) state [] final ∧
        ∀ address, ¬ ReachesWith arrays thunks state (item :: rest) address →
          final.heap address = state.heap address := fun step => by
    obtain ⟨final, run, frame⟩ := inner live wellFormed ready.tail restObjects
    exact ⟨final, .tail step run, fun address unreached =>
      frame address fun reaches => unreached (ready.reaches_of_step step reaches)⟩
  cases item with
  | scalar _ => exact absurd (objects _ List.mem_cons_self) id
  | tagged payload => exact skip (.tagged payload rest state)
  | heap address =>
  obtain ⟨_, object, lookup, counted⟩ := ready address (.root List.mem_cons_self)
  rcases counted with uncounted | stuck | ⟨references, single, cascades, covered⟩
  · exact skip (.uncounted lookup uncounted)
  · exact skip (.stuck lookup stuck)
  have named : 1 ≤ (Value.heap address :: rest).count (.heap address) :=
    List.count_pos_iff.2 List.mem_cons_self
  match references, single with
  | 0, _ => omega
  | count + 2, single =>
    have decrement : object.header.references.decrementNonfinal =
        some (.singleThreaded (count + 1)) := by rw [single]; rfl
    have step := SynchronousReleaseStep.nonfinal (rest := rest) lookup decrement
    obtain ⟨final, run, frame⟩ := inner
      (Nat.le_trans (Nat.le_of_eq (State.liveCount_replaceObject lookup)) live)
      (step.preserves_wellFormed _ _ _ _ wellFormed) (ready.nonfinal lookup decrement)
      restObjects
    refine ⟨final, .tail step run, fun target unreached => ?_⟩
    have other : target ≠ address := fun same => unreached (same ▸ .root List.mem_cons_self)
    rw [frame target fun reaches => unreached (ready.reaches_of_step step reaches)]
    simp [State.replaceObject, Heap.insert, other]
  | 1, single =>
    obtain ⟨children, released⟩ := cascades.exists_children
    have final : object.header.references.Final := single ▸ .singleThreaded
    have step := SynchronousReleaseStep.final (rest := rest) lookup final released
    have dropped := State.liveCount_eraseObject lookup (wellFormed.heapBelowNext _ _ lookup)
    have childObjects := cascades.children_objects (wellFormed.validObjects _ _ lookup) released
    obtain ⟨last, run, frame⟩ := outer _ (by omega) (Nat.le_refl _)
      (step.preserves_wellFormed _ _ _ _ wellFormed)
      (ready.final lookup wellFormed.heapBelowNext final released)
      fun value member => (List.mem_append.1 member).elim (childObjects value) (restObjects value)
    refine ⟨last, .tail step run, fun target unreached => ?_⟩
    have other : target ≠ address := fun same => unreached (same ▸ .root List.mem_cons_self)
    rw [frame target fun reaches => unreached (ready.reaches_of_step step reaches)]
    simp [State.eraseObject, Heap.erase, other]

/-- `ReleaseReadyExcept.exists_release` with no held-out cell: every `ReleaseReady` worklist of object
values has a run of its release to the empty worklist, framed. -/
theorem ReleaseReady.exists_release {limits : RuntimeLimits}
    {closures bigs scalars arrays thunks : Bool} :
    ∀ (bound : Nat) {state : State} {worklist : List Value}, state.liveCount ≤ bound →
      state.WellFormed limits → ReleaseReady state worklist closures bigs scalars arrays thunks →
      allObjectValues worklist →
      ∃ final, SynchronousRelease worklist state [] final ∧
        ∀ address, ¬ ReachesWith arrays thunks state worklist address →
          final.heap address = state.heap address :=
  fun bound _ _ live wellFormed ready =>
    ReleaseReadyExcept.exists_release bound live wellFormed (ReleaseReadyExcept.nil_iff.mpr ready)

/-- **A `lean_dec` of a ready object has a source step, framed, for every well-formed state.** A
nonpersistent single decrement without a known object count of an object whose worklist is
`ReleaseReady` has a final state (`ReferenceDecrement.genericHeap` with the run of
`ReleaseReady.exists_release`) that agrees with the start state at every address that the object
does not reach. -/
theorem ReleaseReady.exists_referenceDecrement {limits : RuntimeLimits}
    {closures bigs scalars arrays thunks : Bool} {state : State} {address : Address} {check : Bool}
    (wellFormed : state.WellFormed limits)
    (ready : ReleaseReady state [.heap address] closures bigs scalars arrays thunks) :
    ∃ final, ReferenceDecrement (.heap address) 1 check false none state final ∧
      ∀ target, ¬ ReachesWith arrays thunks state [.heap address] target →
        final.heap target = state.heap target := by
  obtain ⟨final, run, frame⟩ := ReleaseReady.exists_release _ (Nat.le_refl _) wellFormed ready
    fun _ member => by rw [List.mem_singleton.1 member]; trivial
  exact ⟨final, .genericHeap rfl run, frame⟩

/-- One step of the release keeps a budget of `Heap.TreeSizeAtMost` bounds: bounds for the
worklist after the step, in the heap after it, whose sum plus the objects that the step erases is
at most the sum before it. -/
private theorem SynchronousReleaseStep.treeSize_budget {worklist worklist' : List Value}
    {state state' : State} (step : SynchronousReleaseStep worklist state worklist' state')
    (below : state.HeapBelowNext) (pairs : List (Value × Nat))
    (worklist_eq : pairs.map Prod.fst = worklist)
    (bounded : ∀ pair ∈ pairs, state.heap.TreeSizeAtMost pair.1 pair.2) :
    ∃ mid : List (Value × Nat), mid.map Prod.fst = worklist' ∧
      (∀ pair ∈ mid, state'.heap.TreeSizeAtMost pair.1 pair.2) ∧
      state.liveCount + (mid.map Prod.snd).sum ≤ state'.liveCount + (pairs.map Prod.snd).sum := by
  have within := step.childrenWithin
  have split : ∀ {value : Value} {rest : List Value}, pairs.map Prod.fst = value :: rest →
      ∃ n tail, pairs = (value, n) :: tail ∧ tail.map Prod.fst = rest := fun {value rest} => by
    match pairs with
    | [] => intro equation; simp at equation
    | (_, n) :: tail =>
      intro equation
      simp only [List.map_cons, List.cons.injEq] at equation
      exact ⟨n, tail, by rw [equation.1], equation.2⟩
  cases step with
  | tagged =>
    obtain ⟨n, tail, rfl, tail_eq⟩ := split worklist_eq
    exact ⟨tail, tail_eq, fun pair member => bounded pair (.tail _ member),
      by simp only [List.map_cons, List.sum_cons]; omega⟩
  | uncounted =>
    obtain ⟨n, tail, rfl, tail_eq⟩ := split worklist_eq
    exact ⟨tail, tail_eq, fun pair member => bounded pair (.tail _ member),
      by simp only [List.map_cons, List.sum_cons]; omega⟩
  | nonfinal lookup =>
    obtain ⟨n, tail, rfl, tail_eq⟩ := split worklist_eq
    refine ⟨tail, tail_eq, fun pair member => (bounded pair (.tail _ member)).of_heap within, ?_⟩
    rw [State.liveCount_replaceObject lookup]
    simp only [List.map_cons, List.sum_cons]; omega
  | @final _ children _ _ _ lookup _ released =>
    obtain ⟨n, tail, rfl, tail_eq⟩ := split worklist_eq
    obtain ⟨bound, bounds, sum_le⟩ := (bounded _ List.mem_cons_self).children lookup released
    have dropped := State.liveCount_eraseObject lookup (below _ _ lookup)
    refine ⟨children.map (fun child => (child, bound child)) ++ tail,
      by simp [tail_eq, Function.comp_def],
      fun pair member => ?_, ?_⟩
    · rcases List.mem_append.1 member with member | member
      · obtain ⟨child, child_mem, rfl⟩ := List.mem_map.1 member
        exact (bounds child child_mem).of_heap within
      · exact (bounded pair (.tail _ member)).of_heap within
    · have sums : (children.map (fun child => (child, bound child)) ++ tail).map Prod.snd =
          children.map bound ++ tail.map Prod.snd := by simp
      rw [sums, List.sum_append]
      simp only [List.map_cons, List.sum_cons]
      omega

/-- **A release frees at most the tree sizes of its worklist.** A run of the release cascade to the
empty worklist from a state whose heap objects lie below `next` erases at most
`(pairs.map Prod.snd).sum` objects, for every list `pairs` of the worklist's values in order, each
with a `Heap.TreeSizeAtMost` bound in the start heap: each freed object takes one from the bound of
its reference, and its owned children share the rest (`Heap.TreeSizeAtMost.children`). -/
theorem SynchronousRelease.liveCount_le_treeSize {worklist : List Value} {state final : State}
    (release : SynchronousRelease worklist state [] final) (below : state.HeapBelowNext)
    (pairs : List (Value × Nat)) (worklist_eq : pairs.map Prod.fst = worklist)
    (bounded : ∀ pair ∈ pairs, state.heap.TreeSizeAtMost pair.1 pair.2) :
    state.liveCount ≤ final.liveCount + (pairs.map Prod.snd).sum := by
  have run : ∀ {worklist rest : List Value} {state final : State},
      SynchronousRelease worklist state rest final → state.HeapBelowNext →
      ∀ pairs : List (Value × Nat), pairs.map Prod.fst = worklist →
        (∀ pair ∈ pairs, state.heap.TreeSizeAtMost pair.1 pair.2) →
        ∃ later : List (Value × Nat), later.map Prod.fst = rest ∧
          state.liveCount + (later.map Prod.snd).sum ≤
            final.liveCount + (pairs.map Prod.snd).sum := by
    intro worklist rest state final release
    induction release with
    | refl => exact fun _ pairs worklist_eq _ => ⟨pairs, worklist_eq, Nat.le_refl _⟩
    | tail step _ ih =>
      intro below pairs worklist_eq bounded
      obtain ⟨mid, mid_eq, midBounded, le⟩ :=
        step.treeSize_budget below pairs worklist_eq bounded
      obtain ⟨later, later_eq, le'⟩ :=
        ih (step.preserves_heapBelowNext below) mid mid_eq midBounded
      exact ⟨later, later_eq, by omega⟩
  obtain ⟨later, later_eq, le⟩ := run release below pairs worklist_eq bounded
  rw [List.map_eq_nil_iff.1 later_eq] at le
  simpa using le

end CertiLean.Runtime
