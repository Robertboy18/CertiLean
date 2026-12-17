/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Closure.OwnedApply

/-!
# Applications of calls that keep owned locals ready

The premises `ApplicationsKeepReady` and `ApplicationsKeepCounts` of the claims of bodies whose
owned head applies closures, at the matched applications `MatchedApplyClosure call`, from
premises on the calls of `call`, for every call relation:

* `MatchedApplyClosure.keepsReady`: calls that keep worklists ready (`CallsKeepReady`) and take no
  object whose count has stopped (`CallsTakeCounted`) meet `ApplicationsKeepReady`. An exclusive
  application moves the fixed arguments of the erased closure into the worklist
  (`MatchedApplyClosure.keepsReady_exclusive`); a shared one increments them, which the closure
  reaches (`ArgumentsReady.increments`), runs the call with the closure in the frame, and releases
  the closure (`MatchedApplyClosure.keepsReady_shared`). Both hold beside further values that
  meet a predicate `kept` that the increments keep (`CallsKeepReadyOn`,
  `MatchedApplyClosure.keepsReadyOn`); at big numbers (`State.BigAt`, kept by the increments,
  `Increments.keepsBigBelow`) this is `ApplicationsKeepReadyBig`
  (`MatchedApplyClosure.keepsReadyBig`), which tagged-word calls meet
  (`TaggedWordCalls.keepsReadyOn`).
* `MatchedApplyClosure.keepsCounts`: calls that consume their arguments (`CallsKeepCounts`) meet
  `ApplicationsKeepCounts`: the increments of a shared application take at most the room that the
  call gives back (`Increments.keepsRoom`), and its release takes none
  (`SynchronousRelease.keepsRoom`).
* `ReleasingWordCalls`: calls that release their arguments and return a tagged word, like the
  calls of a closure `List Nat → Bool` that consumes its argument; they meet the three premises on
  calls (`ReleasingWordCalls.keepsReady`, `ReleasingWordCalls.takesCounted` and
  `ReleasingWordCalls.keepsCounts`). From the state with an exclusive closure erased, the release
  takes the same steps (`SynchronousRelease.eraseObject_ready`). `TaggedWordCalls`, calls that
  keep the state, take tagged words and return a tagged word, like the calls of a closure
  `Bool → Bool`, are releasing calls (`TaggedWordCalls.releasing`).
* `MatchedApplyClosure.keepsUnreached`: calls that keep the objects their arguments and the
  caller's further values do not reach (`CallsKeepUnreached`) give applications that keep the
  objects their closure, arguments and further values do not reach, which the result and the
  further values do not reach after them either (`ApplicationsKeepUnreached`). A release keeps
  every object that its worklist does not reach (`SynchronousRelease.keepsUnreached`) and adds no
  path, so releasing calls meet the premise (`ReleasingWordCalls.keepsUnreached`). At owned
  locals, an application keeps every object they do not reach, and they do not reach it after it
  (`ApplicationsKeepUnreached.applyClosure`): a borrowed value apart from the owned locals stays
  the same object, so a constructor value of another local stays one, apart from the new owned
  locals (`TaggedApart.applyClosure`); the release or decrement of an owned local keeps that too
  (`TaggedApart.release`, `TaggedApart.decrement`), and so does every step that keeps the shapes
  of the heap (`TaggedApart.of_shapesOf`), such as the write of a local outside them
  (`TaggedApart.write`, `TaggedApart.writeOwned`). At the entry, binding gives it from the
  arguments (`TaggedApart.of_bindParams`).

The step lemmas on `ArgumentsReady` with closures (`ArgumentsReady.perm`, `ArgumentsReady.tagged`,
`ArgumentsReady.release`, `ArgumentsReady.increment` and `ArgumentsReady.increments`) hold for
every list of values and every state.
-/

namespace CertiLean.Runtime

/-- A lookup after a replacement is the replacement at its address and a lookup before
elsewhere. -/
theorem State.replaceObject_heap_some {state : State} {replaced address : Address}
    {replacement object : HeapObject}
    (lookup : (state.replaceObject replaced replacement).heap address = some object) :
    (address = replaced ∧ object = replacement) ∨
      (address ≠ replaced ∧ state.heap address = some object) := by
  by_cases same : address = replaced
  · subst same
    simp only [State.replaceObject, Heap.insert_self, Option.some.injEq] at lookup
    exact .inl ⟨rfl, lookup.symm⟩
  · exact .inr ⟨same, by simpa [State.replaceObject, Heap.insert, same] using lookup⟩

/-- `ArgumentsReady` holds of every permutation. -/
theorem ArgumentsReady.perm {closures : Bool} {arguments arguments' : List Value}
    {state : State} (ready : ArgumentsReady arguments state closures)
    (perm : arguments.Perm arguments') : ArgumentsReady arguments' state closures :=
  ⟨ready.1.perm perm, ready.2⟩

/-- A tagged word in place of values in front of a ready frame keeps it ready. -/
theorem ArgumentsReady.tagged {closures : Bool} {values frame : List Value} {state : State}
    (ready : ArgumentsReady (values ++ frame) state closures) (word : Nat) :
    ArgumentsReady (.tagged word :: frame) state closures :=
  ⟨ReleaseReady.append_unnamed (extra := [.tagged word])
      (ReleaseReady.sub ready.1 fun value =>
        (List.sublist_append_right values frame).count_le value)
      fun _ member => (nomatch List.mem_singleton.mp member), ready.2⟩

/-- A release of a ready worklist leaves a ready worklist. -/
theorem ArgumentsReady.release {closures : Bool} {worklist rest : List Value}
    {state later : State} (ready : ArgumentsReady worklist state closures)
    (release : SynchronousRelease worklist state rest later) :
    ArgumentsReady rest later closures :=
  ⟨ready.1.release ready.2.1 release, release.preserves_heapBelowNext ready.2.1,
    release.singleThreadedHeap ready.2.2.1, release.fieldsBelowNext ready.2.2.2⟩

/-- An increment by `count` with room of a value that the worklist reaches adds `count` copies
of it. -/
theorem ArgumentsReady.increment {closures : Bool} {worklist : List Value} {value : Value}
    {count : Nat} {check : Bool} {state later : State}
    (ready : ArgumentsReady worklist state closures)
    (reached : ∀ address, value = .heap address → Reaches state worklist address)
    (room : ∀ address object references, value = .heap address →
      state.heap address = some object →
        object.header.references = .singleThreaded references → references + count < 2 ^ 31)
    (step : Increment value count check false state later) :
    ArgumentsReady (List.replicate count value ++ worklist) later closures := by
  refine ⟨?_, ?_, step.singleThreadedHeap ready.2.2.1 room, step.fieldsBelowNext ready.2.2.2⟩
  · cases step with
    | taggedChecked =>
      exact ready.1.append_unnamed fun _ member => nomatch (List.eq_of_mem_replicate member)
    | heap lookup =>
      exact ready.1.increment (reached _ rfl) lookup fun references counted =>
        room _ _ references rfl lookup counted
  · cases step with
    | taggedChecked => exact ready.2.1
    | heap lookup => exact State.replaceObject_heapBelowNext _ _ _ _ ready.2.1 lookup

/-- A path survives an increment with room. -/
theorem Reaches.increment {worklist : List Value} {value : Value} {count : Nat} {check : Bool}
    {state later : State} {target : Address} (reaches : Reaches state worklist target)
    (room : ∀ address object references, value = .heap address →
      state.heap address = some object →
        object.header.references = .singleThreaded references → references + count < 2 ^ 31)
    (step : Increment value count check false state later) : Reaches later worklist target := by
  cases step with
  | taggedChecked => exact reaches
  | heap lookup =>
    exact reaches.replaceObject lookup rfl fun references counted =>
      ⟨references + count, by
        show RefCount.increment _ count = _
        rw [counted]
        exact RefCount.increment_singleThreaded_of_lt (room _ _ _ rfl lookup counted)⟩

/-- Increments keep every object, and an object whose count has stopped stays stopped. -/
theorem Increments.keeps {values : List Value} {state final : State}
    (steps : Increments values state final) {address : Address} {object : HeapObject}
    (lookup : state.heap address = some object) :
    ∃ object', final.heap address = some object' ∧
      (object.header.references = .stuck → object'.header.references = .stuck) := by
  induction steps generalizing object with
  | nil => exact ⟨object, lookup, id⟩
  | @cons value values state middle final first _ ih =>
    suffices ∃ middleObject, middle.heap address = some middleObject ∧
        (object.header.references = .stuck → middleObject.header.references = .stuck) by
      obtain ⟨middleObject, middleLookup, middleStuck⟩ := this
      obtain ⟨object', finalLookup, finalStuck⟩ := ih middleLookup
      exact ⟨object', finalLookup, fun stuck => finalStuck (middleStuck stuck)⟩
    cases value with
    | tagged => cases first; exact ⟨object, lookup, id⟩
    | heap holder =>
      cases first with
      | heap found =>
        by_cases same : address = holder
        · subst same
          rw [lookup] at found
          cases found
          exact ⟨_, Heap.insert_self _ _ _, fun stuck => by
            show RefCount.increment _ 1 = _
            rw [stuck]
            rfl⟩
        · exact ⟨object, by simpa [State.replaceObject, Heap.insert, same] using lookup, id⟩
    | scalar => cases first

/-- Increments of values that a ready worklist reaches, which stop no count, put the values in
front of the worklist. -/
theorem ArgumentsReady.increments {closures : Bool} {values worklist : List Value}
    {state final : State} (steps : Increments values state final)
    (ready : ArgumentsReady worklist state closures)
    (reached : ∀ address, Value.heap address ∈ values → Reaches state worklist address)
    (unstuck : ∀ address object, Value.heap address ∈ values → final.heap address = some object →
      object.header.references ≠ .stuck) :
    ArgumentsReady (values ++ worklist) final closures := by
  induction steps generalizing worklist with
  | nil => exact ready
  | @cons value values state middle final first rest ih =>
    have room : ∀ address object references, value = .heap address →
        state.heap address = some object →
          object.header.references = .singleThreaded references → references + 1 < 2 ^ 31 := by
      intro address object references same lookup single
      refine Nat.lt_of_not_le fun full => ?_
      subst same
      cases first with
      | heap found =>
        rw [lookup] at found
        cases found
        obtain ⟨object', lookup', stuck⟩ := rest.keeps (Heap.insert_self _ _ _)
        exact unstuck address object' (by simp) lookup' (stuck (by
          show RefCount.increment _ 1 = _
          rw [single]
          exact RefCount.increment_eq_stuck_of_not_incrementFits
            (show ¬ references + 1 < 2 ^ 31 by omega)))
    have middleReady : ArgumentsReady (value :: worklist) middle closures :=
      ready.increment (fun address same => reached address (by simp [same])) room first
    refine (ih middleReady (fun address member => ?_) fun address object member =>
      unstuck address object (List.mem_cons_of_mem _ member)).perm List.perm_middle
    exact ((reached address (List.mem_cons_of_mem _ member)).increment room first).mono
      fun _ inWorklist => List.mem_cons_of_mem _ inWorklist

/-- An increment by `count` of a count with room for `n` leaves room for `n - count`. -/
theorem RefCount.IncrementFits.increment_sub {references : RefCount} {n count : Nat}
    (fits : references.IncrementFits n) :
    (references.increment count).IncrementFits (n - count) := by
  by_cases le : count ≤ n
  · exact RefCount.IncrementFits.increment (by rw [Nat.add_sub_of_le le]; exact fits)
  · rw [show n - count = 0 by omega]
    cases references with
    | uncounted => trivial
    | singleThreaded current =>
      by_cases room : current + count < 2 ^ 31
      · rw [RefCount.increment_singleThreaded_of_lt room]
        show current + count + 0 < 2 ^ 31
        omega
      · rw [RefCount.increment_eq_stuck_of_not_incrementFits
          (references := .singleThreaded current) room]
        trivial
    | multiThreaded current =>
      by_cases room : current + count < 0x60000000
      · rw [RefCount.increment_multiThreaded_of_lt room]
        show current + count + 0 < 0x60000000
        omega
      · rw [RefCount.increment_eq_stuck_of_not_incrementFits
          (references := .multiThreaded current) room]
        trivial
    | stuck => trivial

/-- Every object after increments of `values` is an object before them, whose room for `n`
leaves room for `n` less the number of times `values` names it. -/
theorem Increments.keepsRoom {values : List Value} {state final : State}
    (steps : Increments values state final) {address : Address} {kept : HeapObject}
    (lookup : final.heap address = some kept) :
    ∃ object, state.heap address = some object ∧
      ∀ n, object.header.references.IncrementFits n →
        kept.header.references.IncrementFits (n - values.count (.heap address)) := by
  induction steps generalizing kept with
  | nil => exact ⟨kept, lookup, fun _ fits => fits⟩
  | @cons value values state middle final first _ ih =>
    obtain ⟨middleObject, middleLookup, middleRoom⟩ := ih lookup
    cases value with
    | tagged word =>
      cases first
      exact ⟨middleObject, middleLookup, fun n fits => by
        simpa [List.count_cons] using middleRoom n fits⟩
    | heap holder =>
      cases first with
      | heap found =>
        rcases State.replaceObject_heap_some middleLookup with ⟨same, rfl⟩ | ⟨different, before⟩
        · subst same
          refine ⟨_, found, fun n fits => ?_⟩
          rw [List.count_cons_self]
          exact (middleRoom (n - 1) (RefCount.IncrementFits.increment_sub fits)).mono (by omega)
        · refine ⟨middleObject, before, fun n fits => ?_⟩
          have skip : (Value.heap holder :: values).count (.heap address) =
              values.count (.heap address) := by
            simp [Ne.symm different]
          rw [skip]
          exact middleRoom n fits
    | scalar => cases first

/-- A non-final decrement of a count with room for `n` leaves room for `n + 1`. -/
theorem RefCount.IncrementFits.decrementNonfinal_succ {references next : RefCount} {n : Nat}
    (fits : references.IncrementFits n) (decrement : references.decrementNonfinal = some next) :
    next.IncrementFits (n + 1) := by
  cases references with
  | uncounted | stuck =>
    simp only [RefCount.decrementNonfinal, Option.some.injEq] at decrement
    subst decrement
    trivial
  | singleThreaded current | multiThreaded current =>
    rcases current with _ | _ | current
    · simp [RefCount.decrementNonfinal] at decrement
    · simp [RefCount.decrementNonfinal] at decrement
    · simp only [RefCount.decrementNonfinal, Option.some.injEq] at decrement
      subst decrement
      simp only [RefCount.IncrementFits] at fits ⊢
      omega

/-- Every object after a release is an object before it, and a single-threaded count one stays
one. The release decrements it some `decrements` times, at least as many as the names of it that
it takes off the worklist, and its room grows by `decrements`: no step raises a count. -/
theorem SynchronousRelease.keepsRoom {worklist worklist' : List Value} {state state' : State}
    (release : SynchronousRelease worklist state worklist' state') {address : Address}
    {kept : HeapObject} (lookup : state'.heap address = some kept) :
    ∃ object, state.heap address = some object ∧
      (∃ decrements,
        worklist.count (.heap address) ≤ worklist'.count (.heap address) + decrements ∧
        ∀ n, object.header.references.IncrementFits n →
          kept.header.references.IncrementFits (n + decrements)) ∧
      (object.header.references = .singleThreaded 1 →
        kept.header.references = .singleThreaded 1) := by
  induction release generalizing kept with
  | refl => exact ⟨kept, lookup, ⟨0, by omega, fun _ fits => fits⟩, id⟩
  | tail step _ ih =>
    obtain ⟨middle, middleLookup, ⟨decrements, below, middleRoom⟩, middleOne⟩ := ih lookup
    cases step with
    | tagged =>
      exact ⟨middle, middleLookup,
        ⟨decrements, by simpa [List.count_cons] using below, middleRoom⟩, middleOne⟩
    | @uncounted object holder _ _ found counted =>
      by_cases same : holder = address
      · subst same
        obtain rfl := Option.some.inj (middleLookup.symm.trans found)
        refine ⟨middle, middleLookup, ⟨decrements + 1, ?_, fun n _ => ?_⟩, middleOne⟩
        · rw [List.count_cons_self]
          omega
        · exact (middleRoom (n + 1) (by rw [counted]; trivial)).mono (by omega)
      · exact ⟨middle, middleLookup,
          ⟨decrements, by simpa [List.count_cons, same] using below, middleRoom⟩, middleOne⟩
    | @nonfinal object references holder _ _ found decrement =>
      rcases State.replaceObject_heap_some middleLookup with ⟨same, rfl⟩ | ⟨different, before⟩
      · subst same
        refine ⟨_, found, ⟨decrements + 1, ?_, fun n fits => ?_⟩, fun one => ?_⟩
        · rw [List.count_cons_self]
          omega
        · exact (middleRoom (n + 1) (fits.decrementNonfinal_succ decrement)).mono (by omega)
        · rw [one] at decrement
          simp [RefCount.decrementNonfinal] at decrement
      · exact ⟨middle, before, ⟨decrements, by
          simpa [List.count_cons, different, Ne.symm different] using below, middleRoom⟩,
          middleOne⟩
    | @final object children holder rest _ found final released =>
      obtain ⟨different, before⟩ := State.eraseObject_heap_some middleLookup
      have skip : (Value.heap holder :: rest).count (.heap address) =
          rest.count (.heap address) := by
        simp [Ne.symm different]
      refine ⟨middle, before, ⟨decrements, ?_, middleRoom⟩, middleOne⟩
      rw [skip]
      rw [List.count_append] at below
      omega

/-- A release from a state whose erasure at `address` is below its frontier and `ReleaseReady`
for the worklist is the same release from the erased state, and keeps the object at `address`:
every worklist of the run names objects of the erased state only, so never `address`. -/
theorem SynchronousRelease.eraseObject_ready {closures : Bool} {address : Address} :
    ∀ {worklist worklist' : List Value} {state state' : State},
      SynchronousRelease worklist state worklist' state' →
      ReleaseReady (state.eraseObject address) worklist closures →
      (state.eraseObject address).HeapBelowNext →
      SynchronousRelease worklist (state.eraseObject address) worklist'
          (state'.eraseObject address) ∧
        state'.heap address = state.heap address := by
  intro worklist worklist' state state' release
  induction release with
  | refl => exact fun _ _ => ⟨.refl _ _, rfl⟩
  | tail step _ next =>
    intro ready bounded
    obtain ⟨erasedStep, kept⟩ := step.eraseObject_away fun member => by
      obtain ⟨_, lookup, _⟩ := ready address (.root member)
      simp [State.eraseObject, Heap.erase] at lookup
    obtain ⟨run, laterKept⟩ :=
      next (ready.step bounded erasedStep) (erasedStep.preserves_heapBelowNext bounded)
    exact ⟨.tail erasedStep run, laterKept.trans kept⟩

/-- The release of tagged words takes no step on the heap. -/
theorem SynchronousRelease.of_tagged {state : State} :
    ∀ {words : List Value}, (∀ value ∈ words, ∃ word, value = .tagged word) →
      SynchronousRelease words state [] state
  | [], _ => .refl _ _
  | value :: rest, tagged => by
    obtain ⟨word, rfl⟩ := tagged value (List.mem_cons_self ..)
    exact .tail (.tagged word rest state) (SynchronousRelease.of_tagged fun other member =>
      tagged other (List.mem_cons_of_mem _ member))

/-- A release step from a `ReleaseReady` worklist keeps every object that the worklist does not
reach, and the worklist after the step reaches it neither: a non-final step changes the count of
the head only, a final one erases the head and puts its children, which the head reaches, on the
worklist. -/
theorem SynchronousReleaseStep.keepsUnreached {closures : Bool} {worklist worklist' : List Value}
    {state state' : State} (step : SynchronousReleaseStep worklist state worklist' state')
    (ready : ReleaseReady state worklist closures) {address : Address}
    (unreached : ¬ Reaches state worklist address) :
    state'.heap address = state.heap address ∧ ¬ Reaches state' worklist' address := by
  have shapes := step.shapesOf
  cases step with
  | tagged =>
    exact ⟨rfl, fun reaches => unreached ((reaches.of_shapesOf shapes).mono fun _ member =>
      List.mem_cons_of_mem _ member)⟩
  | uncounted =>
    exact ⟨rfl, fun reaches => unreached ((reaches.of_shapesOf shapes).mono fun _ member =>
      List.mem_cons_of_mem _ member)⟩
  | @nonfinal object references holder _ _ lookup decrement =>
    have different : address ≠ holder := fun same =>
      unreached (by subst same; exact .root (List.mem_cons_self ..))
    exact ⟨by simp [State.replaceObject, Heap.insert, different], fun reaches => unreached
      ((reaches.of_shapesOf shapes).mono fun _ member => List.mem_cons_of_mem _ member)⟩
  | @final object children holder _ _ lookup isFinal released =>
    have different : address ≠ holder := fun same =>
      unreached (by subst same; exact .root (List.mem_cons_self ..))
    refine ⟨Heap.erase_other _ _ _ different, fun reaches => unreached
      ((reaches.of_shapesOf shapes).of_roots fun child member => ?_)⟩
    rcases List.mem_append.mp member with inChildren | inRest
    · obtain ⟨found, foundLookup, counted⟩ := ready holder (.root (List.mem_cons_self ..))
      obtain rfl := Option.some.inj (lookup.symm.trans foundLookup)
      rcases counted with uncounted | ⟨references, single, cascades, -⟩
      · rw [uncounted] at isFinal
        cases isFinal
      · exact .child (.root (List.mem_cons_self ..)) lookup single cascades released inChildren
    · exact .root (List.mem_cons_of_mem _ inRest)

/-- A release from a `ReleaseReady` worklist on a heap below its frontier keeps every object that
the worklist does not reach: a value outside what the released values own, such as a borrowed
value that they do not reach, stays as it was. -/
theorem SynchronousRelease.keepsUnreached {closures : Bool} {worklist worklist' : List Value}
    {state state' : State} (release : SynchronousRelease worklist state worklist' state')
    (ready : ReleaseReady state worklist closures) (bounded : state.HeapBelowNext)
    {address : Address} (unreached : ¬ Reaches state worklist address) :
    state'.heap address = state.heap address ∧ ¬ Reaches state' worklist' address := by
  induction release with
  | refl => exact ⟨rfl, unreached⟩
  | tail step _ next =>
    obtain ⟨kept, far⟩ := step.keepsUnreached ready unreached
    obtain ⟨laterKept, laterFar⟩ :=
      next (ready.step bounded step) (step.preserves_heapBelowNext bounded) far
    exact ⟨laterKept.trans kept, laterFar⟩

/-- A release of one value whose object is still allocated where the release stops changes no
other object: its first step is a non-final decrement of that object, and nothing is left. -/
theorem SynchronousRelease.heap_of_kept {address target : Address} {state state' : State}
    (release : SynchronousRelease [.heap address] state [] state')
    (kept : (state'.heap address).isSome) (different : target ≠ address) :
    state'.heap target = state.heap target := by
  have empty : ∀ {worklist : List Value} {state state' : State},
      SynchronousRelease worklist state [] state' → worklist = [] → state' = state := by
    intro _ _ _ release nil
    cases release with
    | refl => rfl
    | tail step _ =>
      subst nil
      cases step
  cases release with
  | tail step later =>
    cases step with
    | uncounted => rw [empty later rfl]
    | nonfinal =>
      rw [empty later rfl]
      simp [State.replaceObject, Heap.insert, different]
    | final =>
      have free := later.heap_none (address := address) (by simp [State.eraseObject])
      simp [free] at kept

/-- What a worklist reaches after an increment it reached before: an increment keeps payloads,
and a count that is single-threaded after it was single-threaded before. -/
theorem Increment.reaches_of {value : Value} {count : Nat} {check : Bool} {state later : State}
    (step : Increment value count check false state later) {worklist : List Value}
    {target : Address} (reaches : Reaches later worklist target) :
    Reaches state worklist target := by
  cases step with
  | taggedChecked => exact reaches
  | heap lookup =>
    have before : ∀ {current : RefCount} {references : Nat},
        current.increment count = .singleThreaded references →
          ∃ references', current = .singleThreaded references' := by
      intro current references counted
      cases current with
      | singleThreaded current => exact ⟨current, rfl⟩
      | uncounted => simp [RefCount.increment] at counted
      | stuck => simp [RefCount.increment] at counted
      | multiThreaded current =>
        simp only [RefCount.increment] at counted
        split at counted <;> cases counted
    induction reaches with
    | root member => exact .root member
    | field _ found single payload member reached =>
      rcases State.replaceObject_heap_some found with ⟨rfl, rfl⟩ | ⟨_, unchanged⟩
      · obtain ⟨_, single'⟩ := before single
        exact .field reached lookup single' payload member
      · exact .field reached unchanged single payload member
    | closureField _ found single payload member reached =>
      rcases State.replaceObject_heap_some found with ⟨rfl, rfl⟩ | ⟨_, unchanged⟩
      · obtain ⟨_, single'⟩ := before single
        exact .closureField reached lookup single' payload member
      · exact .closureField reached unchanged single payload member

/-- What a worklist reaches after increments it reached before. -/
theorem Increments.reaches_of {values worklist : List Value} {state final : State}
    (steps : Increments values state final) {target : Address}
    (reaches : Reaches final worklist target) : Reaches state worklist target := by
  induction steps with
  | nil => exact reaches
  | cons first _ next => exact first.reaches_of (next reaches)

/-- Increments keep every object that they do not name. -/
theorem Increments.heap_of_not_mem {values : List Value} {state final : State}
    (steps : Increments values state final) {address : Address}
    (absent : Value.heap address ∉ values) : final.heap address = state.heap address := by
  induction steps with
  | nil => rfl
  | cons first _ next =>
    rw [next fun member => absent (List.mem_cons_of_mem _ member)]
    cases first with
    | taggedChecked => rfl
    | heap =>
      simp only [State.replaceObject]
      exact Heap.insert_other _ _ _ _ fun same =>
        absent (by subst same; exact List.mem_cons_self ..)

/-- The increments keep the heap below its frontier, the big numbers below it and the locals. -/
theorem Increments.keepsBigBelow {values : List Value} {state final : State}
    (steps : Increments values state final) : state.KeepsBigBelow final := by
  induction steps with
  | nil state => exact State.keepsBigBelow_refl state
  | cons first _ ih => exact first.keepsBigBelow.trans ih

end CertiLean.Runtime

namespace CertiLean.CompCert.V318.Concrete.Runtime

/-- `CallsTakeCounted call`: no call of `call` takes an object whose count has stopped
(`RefCount.stuck`) as an argument. -/
def CallsTakeCounted (call : Lean.Name → List CertiLean.Runtime.Value →
    CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) :
    Prop :=
  ∀ ⦃function arguments state returnState result⦄,
    call function arguments state returnState result →
    ∀ address object, CertiLean.Runtime.Value.heap address ∈ arguments →
      state.heap address = some object → object.header.references ≠ .stuck

/-- A shared application of calls that keep worklists ready beside values `big` that meet `kept`
and take no stopped count, where the increments keep `kept`, keeps its values ready beside them:
the increments put the fixed arguments of the closure, which the worklist reaches through it, in
front of the worklist, the call runs with the closure in its frame, and the release of the
closure drops it from the frame. -/
theorem MatchedApplyClosure.keepsReadyOn_shared
    {kept : CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    {call : Lean.Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (calls : CallsKeepReadyOn kept call) (counted : CallsTakeCounted call)
    (increments : ∀ ⦃values state later⦄, CertiLean.Runtime.Increments values state later →
      state.HeapBelowNext → ∀ value, kept state value → kept later value)
    {closure : CertiLean.Runtime.Value} {values : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (applied : CertiLean.Runtime.sharedApplyClosure call closure values state finalState result)
    (ready big frame : List CertiLean.Runtime.Value) (perm : values.Perm (ready ++ big))
    (bigs : ∀ value ∈ big, kept state value)
    (argumentsReady : CertiLean.Runtime.ArgumentsReady (closure :: ready ++ frame) state true) :
    CertiLean.Runtime.ArgumentsReady (result :: frame) finalState true := by
  obtain ⟨address, object, function, fixedArgs, incremented, returnState, rfl, lookup, _, payload,
    _, _, steps, called, decrement⟩ := applied
  obtain ⟨references, single⟩ := argumentsReady.2.2.1 address object lookup
  have incrementedReady := CertiLean.Runtime.ArgumentsReady.increments steps argumentsReady
    (fun _ member => .closureField (.root (by simp)) lookup single payload member)
    fun target found member lookup' =>
      counted called target found (List.mem_append_left _ member) lookup'
  have arranged : CertiLean.Runtime.ArgumentsReady
      (fixedArgs ++ ready ++ (.heap address :: frame)) incremented true := by
    refine incrementedReady.perm ?_
    rw [List.append_assoc]
    exact List.Perm.append_left fixedArgs List.perm_middle.symm
  have returned := calls called (fixedArgs ++ ready) big none (.heap address :: frame)
    (by rw [List.append_assoc]; exact perm.append_left fixedArgs)
    (fun value member => increments steps argumentsReady.2.1 value (bigs value member))
    (fun _ none => nomatch none) arranged
  cases decrement with
  | genericHeap _ release =>
    exact (returned.perm (List.Perm.swap _ _ _)).release (release.append (result :: frame))

/-- A shared application of calls that keep worklists ready and take no stopped count keeps its
values ready (`keepsReadyOn_shared` with no further values). -/
theorem MatchedApplyClosure.keepsReady_shared
    {call : Lean.Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (calls : CallsKeepReady call) (counted : CallsTakeCounted call)
    {closure : CertiLean.Runtime.Value} {values : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (applied : CertiLean.Runtime.sharedApplyClosure call closure values state finalState result)
    (frame : List CertiLean.Runtime.Value)
    (ready : CertiLean.Runtime.ArgumentsReady (closure :: values ++ frame) state true) :
    CertiLean.Runtime.ArgumentsReady (result :: frame) finalState true :=
  keepsReadyOn_shared calls.on counted (fun _ _ _ _ _ _ none => none) applied values [] frame
    (by rw [List.append_nil]) (fun _ member => nomatch member) ready

/-- **The matched applications of calls that keep worklists ready beside values that meet `kept`
keep owned locals ready beside them.** Every call relation whose calls keep worklists ready beside
values that meet `kept` (`CallsKeepReadyOn`) and take no stopped count (`CallsTakeCounted`), where
the increments keep `kept`, keeps the result ready at its matched applications, whose values are
the worklist values `ready` and the values `big` that meet `kept`. -/
theorem MatchedApplyClosure.keepsReadyOn
    {kept : CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    {call : Lean.Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (calls : CallsKeepReadyOn kept call) (counted : CallsTakeCounted call)
    (increments : ∀ ⦃values state later⦄, CertiLean.Runtime.Increments values state later →
      state.HeapBelowNext → ∀ value, kept state value → kept later value)
    {closure : CertiLean.Runtime.Value} {values : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (applied : MatchedApplyClosure call closure values state finalState result)
    (ready big frame : List CertiLean.Runtime.Value) (perm : values.Perm (ready ++ big))
    (bigs : ∀ value ∈ big, kept state value)
    (argumentsReady : CertiLean.Runtime.ArgumentsReady (closure :: ready ++ frame) state true) :
    CertiLean.Runtime.ArgumentsReady (result :: frame) finalState true := by
  rcases applied with ⟨exclusive, inPlace⟩ | ⟨shared, _⟩
  · exact keepsReadyOn_exclusive calls exclusive inPlace ready big frame perm bigs argumentsReady
  · exact keepsReadyOn_shared calls counted increments shared ready big frame perm bigs
      argumentsReady

/-- **The matched applications of calls that keep worklists ready keep owned locals ready.**
Every call relation whose calls keep worklists ready (`CallsKeepReady`) and take no stopped count
(`CallsTakeCounted`) meets `ApplicationsKeepReady` at its matched applications
(`keepsReadyOn` with no further values). -/
theorem MatchedApplyClosure.keepsReady
    {call : Lean.Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (calls : CallsKeepReady call) (counted : CallsTakeCounted call) :
    CertiLean.Runtime.ApplicationsKeepReady (MatchedApplyClosure call) :=
  fun _ values _ _ _ applied frame ready =>
    keepsReadyOn calls.on counted (fun _ _ _ _ _ _ none => none) applied values [] frame
      (by rw [List.append_nil]) (fun _ member => nomatch member) ready

/-- **The matched applications of calls that keep worklists ready beside big numbers keep owned
values ready beside big numbers** (`ApplicationsKeepReadyBig`): `keepsReadyOn` where `kept` says
that a heap value is a big number (`State.BigAt`), which the increments keep
(`Increments.keepsBigBelow`, `State.BigAt.kept`). -/
theorem MatchedApplyClosure.keepsReadyBig
    {call : Lean.Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (calls : CallsKeepReadyOn (fun state value => ∀ address, value = .heap address →
      state.BigAt address) call) (counted : CallsTakeCounted call) :
    CertiLean.Runtime.ApplicationsKeepReadyBig (MatchedApplyClosure call) :=
  fun _ _ _ _ _ applied =>
    keepsReadyOn calls counted (fun _ _ _ steps below _ big address named =>
      (big address named).kept (steps.keepsBigBelow below).2.1) applied

/-- `CallsKeepCounts call`: every call of `call` consumes its arguments. Every object of the
heap after the call is an object of the heap before it whose room grows by at least the number of
times the arguments name it, or a new object with the single-threaded count one. -/
def CallsKeepCounts (call : Lean.Name → List CertiLean.Runtime.Value →
    CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) :
    Prop :=
  ∀ ⦃function arguments state returnState result⦄,
    call function arguments state returnState result →
    ∀ address kept, returnState.heap address = some kept →
      (∃ object, state.heap address = some object ∧
        ∀ n, object.header.references.IncrementFits n →
          kept.header.references.IncrementFits (n + arguments.count (.heap address))) ∨
      (state.heap address = none ∧ kept.header.references = .singleThreaded 1)

/-- **The matched applications of calls that consume their arguments raise no count.** -/
theorem MatchedApplyClosure.keepsCounts
    {call : Lean.Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (calls : CallsKeepCounts call) : ApplicationsKeepCounts (MatchedApplyClosure call) := by
  intro _ _ state _ _ applied address kept lookup
  rcases applied with ⟨⟨_, _, _, _, _, rfl, _, _, _, _, _, called, rfl⟩, _⟩ |
    ⟨⟨_, _, _, fixedArgs, _, _, rfl, _, _, _, _, _, increments, called, decrement⟩, _⟩
  · rcases calls called address kept (CertiLean.Runtime.State.eraseObject_heap_some lookup).2
      with ⟨before, beforeLookup, room⟩ | fresh
    · exact .inl ⟨before, beforeLookup, fun n fits => (room n fits).mono (Nat.le_add_right _ _)⟩
    · exact .inr fresh
  · cases decrement with
    | genericHeap _ release =>
      obtain ⟨returned, returnedLookup, ⟨_, -, returnedRoom⟩, returnedOne⟩ :=
        release.keepsRoom lookup
      rcases calls called address returned returnedLookup with
        ⟨middle, middleLookup, middleRoom⟩ | ⟨fresh, one⟩
      · obtain ⟨before, beforeLookup, beforeRoom⟩ := increments.keepsRoom middleLookup
        refine .inl ⟨before, beforeLookup, fun n fits =>
          (returnedRoom n ((middleRoom _ (beforeRoom n fits)).mono ?_)).mono
            (Nat.le_add_right _ _)⟩
        simp only [List.count_append]
        omega
      · refine .inr ⟨?_, returnedOne one⟩
        cases before : state.heap address with
        | none => rfl
        | some _ =>
          obtain ⟨_, after, _⟩ := increments.keeps before
          rw [after] at fresh
          cases fresh

/-- `ReleasingWordCalls call`: every call of `call` takes no object whose count has stopped,
releases its arguments and returns a tagged word, like the calls of a closure `List Nat → Bool`
that consumes its argument. -/
def ReleasingWordCalls (call : Lean.Name → List CertiLean.Runtime.Value →
    CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) :
    Prop :=
  ∀ ⦃function arguments state returnState result⦄,
    call function arguments state returnState result →
    (∀ address object, CertiLean.Runtime.Value.heap address ∈ arguments →
      state.heap address = some object → object.header.references ≠ .stuck) ∧
    CertiLean.Runtime.SynchronousRelease arguments state [] returnState ∧
      ∃ word, result = .tagged word

/-- Releasing calls keep worklists ready: the release of the arguments keeps the frame ready,
also from the state with the applied closure erased, where it takes the same steps. -/
theorem ReleasingWordCalls.keepsReady
    {call : Lean.Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (releasing : ReleasingWordCalls call) : CallsKeepReady call := by
  intro _ _ state returnState _ called erased frame _ ready
  obtain ⟨-, release, word, rfl⟩ := releasing called
  cases erased with
  | none => exact (ready.release (release.append frame)).tagged (values := []) word
  | some address =>
    change CertiLean.Runtime.ArgumentsReady _ (state.eraseObject address) true at ready
    show CertiLean.Runtime.ArgumentsReady _ (returnState.eraseObject address) true
    obtain ⟨erasedRelease, -⟩ := (release.append frame).eraseObject_ready ready.1 ready.2.1
    exact (ready.release erasedRelease).tagged (values := []) word

/-- Releasing calls take no stopped count. -/
theorem ReleasingWordCalls.takesCounted
    {call : Lean.Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (releasing : ReleasingWordCalls call) : CallsTakeCounted call :=
  fun _ _ _ _ _ called => (releasing called).1

/-- Releasing calls consume their arguments: the release gives back the room of every name it
takes. -/
theorem ReleasingWordCalls.keepsCounts
    {call : Lean.Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (releasing : ReleasingWordCalls call) : CallsKeepCounts call := by
  intro _ _ _ _ _ called address kept lookup
  obtain ⟨-, release, -⟩ := releasing called
  obtain ⟨object, found, ⟨_, below, room⟩, -⟩ := release.keepsRoom lookup
  simp only [List.count_nil, Nat.zero_add] at below
  exact .inl ⟨object, found, fun n fits => (room n fits).mono (by omega)⟩

/-- `TaggedWordCalls call`: every call of `call` keeps the state, takes tagged words and returns a
tagged word, like the calls of a closure `Bool → Bool` or of `Nat.add` on small naturals. -/
def TaggedWordCalls (call : Lean.Name → List CertiLean.Runtime.Value →
    CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) :
    Prop :=
  ∀ ⦃function arguments state returnState result⦄,
    call function arguments state returnState result →
    returnState = state ∧ (∀ argument ∈ arguments, ∃ word, argument = .tagged word) ∧
      ∃ word, result = .tagged word

/-- Tagged-word calls are releasing calls: the release of tagged words keeps the state. -/
theorem TaggedWordCalls.releasing
    {call : Lean.Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (tagged : TaggedWordCalls call) : ReleasingWordCalls call := by
  intro _ _ _ _ _ called
  obtain ⟨rfl, words, result⟩ := tagged called
  refine ⟨fun _ _ member _ => ?_, CertiLean.Runtime.SynchronousRelease.of_tagged words, result⟩
  obtain ⟨_, named⟩ := words _ member
  cases named

/-- Tagged-word calls keep worklists ready. -/
theorem TaggedWordCalls.keepsReady
    {call : Lean.Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (tagged : TaggedWordCalls call) : CallsKeepReady call :=
  tagged.releasing.keepsReady

/-- Tagged-word calls keep worklists ready beside any further values: they keep the state and
return a tagged word. -/
theorem TaggedWordCalls.keepsReadyOn
    {kept : CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    {call : Lean.Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (tagged : TaggedWordCalls call) : CallsKeepReadyOn kept call := by
  intro _ _ _ _ _ called ready _ _ _ _ _ _ argumentsReady
  obtain ⟨rfl, -, word, rfl⟩ := tagged called
  exact argumentsReady.tagged word

/-- Tagged-word calls take no object, so no stopped count. -/
theorem TaggedWordCalls.takesCounted
    {call : Lean.Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (tagged : TaggedWordCalls call) : CallsTakeCounted call :=
  tagged.releasing.takesCounted

/-- Tagged-word calls keep every count. -/
theorem TaggedWordCalls.keepsCounts
    {call : Lean.Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (tagged : TaggedWordCalls call) : CallsKeepCounts call :=
  tagged.releasing.keepsCounts

/-- `CallsKeepUnreached call`: every call of `call` whose arguments, in front of the further values
`frame` of the caller, form an `ArgumentsReady` worklist keeps every object that this worklist does
not reach, and after it the result and `frame` do not reach it either; `erased` names the exclusive
closure being applied, which stays in place during the call and is erased on the side of the
worklists. -/
def CallsKeepUnreached (call : Lean.Name → List CertiLean.Runtime.Value →
    CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) :
    Prop :=
  ∀ ⦃function arguments state returnState result⦄,
    call function arguments state returnState result →
    ∀ erased : Option CertiLean.Runtime.Address,
      (∀ address, erased = some address → returnState.heap address = state.heap address) →
      ∀ frame : List CertiLean.Runtime.Value,
        CertiLean.Runtime.ArgumentsReady (arguments ++ frame)
          (erased.elim state state.eraseObject) true →
        ∀ address, ¬ CertiLean.Runtime.Reaches (erased.elim state state.eraseObject)
            (arguments ++ frame) address →
          returnState.heap address = state.heap address ∧
            ¬ CertiLean.Runtime.Reaches (erased.elim returnState returnState.eraseObject)
              (result :: frame) address

/-- `ApplicationsKeepUnreached applyClosure`: every application `applyClosure closure values state
finalState result` from a state where the closure and its arguments, in front of the further values
`frame` of the caller, form an `ArgumentsReady` worklist (at `closures := true`) keeps every object
that this worklist does not reach, such as a borrowed value of the caller apart from what the
caller owns, and after it the result and `frame` do not reach it either, so that the next
application keeps it too. -/
def ApplicationsKeepUnreached (applyClosure : CertiLean.Runtime.Value →
    List CertiLean.Runtime.Value → CertiLean.Runtime.State → CertiLean.Runtime.State →
    CertiLean.Runtime.Value → Prop) : Prop :=
  ∀ ⦃closure values state finalState result⦄, applyClosure closure values state finalState result →
    ∀ frame : List CertiLean.Runtime.Value,
      CertiLean.Runtime.ArgumentsReady (closure :: values ++ frame) state true →
      ∀ address, ¬ CertiLean.Runtime.Reaches state (closure :: values ++ frame) address →
        finalState.heap address = state.heap address ∧
          ¬ CertiLean.Runtime.Reaches finalState (result :: frame) address

/-- **The matched applications of calls that keep unreached objects keep them.** An exclusive
application runs the call on the fixed arguments of the erased closure, which the closure reaches,
and erases the closure; a shared one increments the fixed arguments, runs the call with the closure
among the other values and decrements the closure, which stays allocated, so that decrement changes
no other object and, like every release, adds no path. -/
theorem MatchedApplyClosure.keepsUnreached
    {call : Lean.Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (calls : CallsKeepUnreached call) (counted : CallsTakeCounted call) :
    ApplicationsKeepUnreached (MatchedApplyClosure call) := by
  intro _ values state _ result applied rest ready target unreached
  rcases applied with ⟨⟨address, object, function, fixedArgs, returnState, rfl, lookup, one,
      payload, _, _, called, rfl⟩, inPlace⟩ |
    ⟨⟨address, object, function, fixedArgs, incremented, returnState, rfl, lookup, _, payload, _,
      _, increments, called, decrement⟩, kept⟩
  · have different : target ≠ address := fun same =>
      unreached (by subst same; exact .root (List.mem_cons_self ..))
    have erasedReady : CertiLean.Runtime.ArgumentsReady ((fixedArgs ++ values) ++ rest)
        (state.eraseObject address) true := by
      rw [List.append_assoc]
      exact CertiLean.Runtime.ArgumentsReady.eraseExclusiveClosure lookup one payload ready
    obtain ⟨returned, far⟩ := calls called (some address)
      (fun _ same => by cases same; exact inPlace _ _ _ _ _ rfl called) rest erasedReady target
      fun reaches => by
        change CertiLean.Runtime.Reaches (state.eraseObject address) _ target at reaches
        rw [List.append_assoc] at reaches
        exact unreached (CertiLean.Runtime.Reaches.of_eraseClosure lookup one payload reaches)
    exact ⟨(CertiLean.Runtime.Heap.erase_other returnState.heap address target different).trans
      returned, far⟩
  · have different : target ≠ address := fun same =>
      unreached (by subst same; exact .root (List.mem_cons_self ..))
    obtain ⟨references, single⟩ := ready.2.2.1 address object lookup
    have reached : ∀ fixed, CertiLean.Runtime.Value.heap fixed ∈ fixedArgs →
        CertiLean.Runtime.Reaches state (.heap address :: values ++ rest) fixed :=
      fun _ member => .closureField (.root (List.mem_cons_self ..)) lookup single payload member
    have incrementedReady := CertiLean.Runtime.ArgumentsReady.increments increments ready
      reached fun fixed found member lookup' =>
        counted called fixed found (List.mem_append_left _ member) lookup'
    have frame : CertiLean.Runtime.ArgumentsReady
        ((fixedArgs ++ values) ++ (.heap address :: rest)) incremented true :=
      incrementedReady.perm (List.perm_iff_count.mpr fun _ => by
        simp only [List.count_append, List.count_cons]
        omega)
    obtain ⟨returned, far⟩ := calls called none (fun _ none => nomatch none) (.heap address :: rest)
      frame target fun reaches => unreached ((increments.reaches_of reaches).of_roots
        fun root member => by
          rcases List.mem_append.mp member with inFront | inBack
          · rcases List.mem_append.mp inFront with inFixed | inValues
            · exact reached _ inFixed
            · exact .root (List.mem_cons_of_mem _ (List.mem_append_left _ inValues))
          · exact .root (by
              rcases List.mem_cons.mp inBack with same | inRest
              · rw [same]
                exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ (List.mem_append_right _ inRest)))
    cases decrement with
    | genericHeap _ release =>
      refine ⟨((release.heap_of_kept (kept address rfl) different).trans returned).trans
        (increments.heap_of_not_mem fun member => unreached (reached _ member)),
        fun reaches => far ?_⟩
      exact (reaches.of_shapesOf release.shapesOf).mono fun _ member => by
        rcases List.mem_cons.mp member with same | inRest
        · rw [same]
          exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ inRest)

/-- Releasing calls keep the objects that their arguments and the other values do not reach,
also from the state with the applied closure erased; their tagged result reaches nothing, and a
release adds no path. -/
theorem ReleasingWordCalls.keepsUnreached
    {call : Lean.Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (releasing : ReleasingWordCalls call) : CallsKeepUnreached call := by
  intro _ arguments state returnState result called erased inPlace rest ready target unreached
  obtain ⟨-, release, word, rfl⟩ := releasing called
  have fewer : ∀ value, arguments.count value ≤ (arguments ++ rest).count value := fun _ => by
    rw [List.count_append]
    exact Nat.le_add_right _ _
  have front : ∀ {current : CertiLean.Runtime.State},
      ¬ CertiLean.Runtime.Reaches current (arguments ++ rest) target →
        ¬ CertiLean.Runtime.Reaches current arguments target :=
    fun far reaches => far (reaches.mono fun _ member => List.mem_append_left _ member)
  have names : ∀ address, CertiLean.Runtime.Value.heap address ∈
      (CertiLean.Runtime.Value.tagged word :: rest) →
        CertiLean.Runtime.Value.heap address ∈ arguments ++ rest := fun _ member => by
    rcases List.mem_cons.mp member with same | inRest
    · cases same
    · exact List.mem_append_right _ inRest
  have front' := fun {current : CertiLean.Runtime.State}
      (ready : CertiLean.Runtime.ArgumentsReady (arguments ++ rest) current true) =>
    CertiLean.Runtime.ReleaseReady.sub ready.1 fewer
  cases erased with
  | none =>
    exact ⟨(release.keepsUnreached (front' ready) ready.2.1 (front unreached)).1,
      fun reaches => unreached ((reaches.of_shapesOf release.shapesOf).mono names)⟩
  | some address =>
    change CertiLean.Runtime.ArgumentsReady _ (state.eraseObject address) true at ready
    change ¬ CertiLean.Runtime.Reaches (state.eraseObject address) _ target at unreached
    obtain ⟨erasedRelease, -⟩ := release.eraseObject_ready (front' ready) ready.2.1
    have erasedKept :=
      (erasedRelease.keepsUnreached (front' ready) ready.2.1 (front unreached)).1
    refine ⟨?_, fun reaches => unreached ((reaches.of_shapesOf erasedRelease.shapesOf).mono names)⟩
    by_cases same : target = address
    · subst same
      exact inPlace _ rfl
    · exact (CertiLean.Runtime.Heap.erase_other returnState.heap address target same).symm.trans
        (erasedKept.trans (CertiLean.Runtime.Heap.erase_other state.heap address target same))

/-- **An application of owned locals keeps what they do not reach.** When the owned locals
`owned` are `OwnedLocalsReady` and do not reach `address`, an application of an owned closure to
the values `values`, which are the reads of owned locals `consumed` and the erased values `extra`
up to order (`owned` is a permutation of `closure :: consumed ++ rest`), whose result is written
to a fresh local keeps the object at `address`, and the owned locals after it, the result and
`rest`, do not reach it either. -/
theorem ApplicationsKeepUnreached.applyClosure_erased
    {applyClosure : CertiLean.Runtime.Value → List CertiLean.Runtime.Value →
      CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    {owned borrowed consumed rest : List Lean.FVarId} {closure resultId : Lean.FVarId}
    {state finalState : CertiLean.Runtime.State}
    {closureValue result : CertiLean.Runtime.Value}
    {values extra : List CertiLean.Runtime.Value}
    (keeps : ApplicationsKeepUnreached applyClosure)
    (ready : CertiLean.Runtime.OwnedLocalsReady owned borrowed state true)
    (perm : owned.Perm (closure :: consumed ++ rest))
    (read : state.read closure = some closureValue)
    (reads : values.Perm (consumed.filterMap state.read ++ extra))
    (erased : ∀ value ∈ extra, value = .erased)
    (apply : applyClosure closureValue values state finalState result)
    (kept : ∀ fvarId, finalState.read fvarId = state.read fvarId)
    (fresh : ∀ other ∈ rest, other.name ≠ resultId.name)
    {address : CertiLean.Runtime.Address}
    (apart : ¬ CertiLean.Runtime.Reaches state (owned.filterMap state.read) address) :
    (finalState.write resultId result).heap address = state.heap address ∧
      ¬ CertiLean.Runtime.Reaches (finalState.write resultId result)
        ((resultId :: rest).filterMap (finalState.write resultId result).read) address := by
  have unnamed : ∀ address, CertiLean.Runtime.Value.heap address ∉ extra :=
    fun _ member => nomatch erased _ member
  have before : (extra ++ owned.filterMap state.read).Perm
      (closureValue :: values ++ rest.filterMap state.read) := by
    have moved := perm.filterMap state.read
    rw [List.filterMap_append, List.filterMap_cons_some read, List.cons_append] at moved
    rw [List.cons_append]
    refine (moved.append_left extra).trans (List.perm_middle.trans (List.Perm.cons _ ?_))
    rw [← List.append_assoc]
    exact (List.perm_append_comm.trans reads.symm).append_right _
  obtain ⟨same, far⟩ := keeps apply (rest.filterMap state.read)
    ⟨CertiLean.Runtime.ReleaseReady.perm (ready.1.append_unnamed unnamed) before, ready.2.1,
      ready.2.2.1, ready.2.2.2.1⟩
    address fun reaches => apart
      ((reaches.mono fun _ member => before.mem_iff.mpr member).of_roots fun target member =>
        .root ((List.mem_append.mp member).resolve_left (unnamed target)))
  have locals : finalState.read = state.read := funext kept
  have written : (resultId :: rest).filterMap (finalState.write resultId result).read =
      result :: rest.filterMap state.read := by
    rw [List.filterMap_cons_some (CertiLean.Runtime.State.read_write_self _ _ _),
      CertiLean.Runtime.State.filterMap_read_write fresh, locals]
  rw [written]
  exact ⟨same, fun reaches => far (CertiLean.Runtime.Reaches.of_heap_eq
    (CertiLean.Runtime.State.write_heap _ _ _) reaches)⟩

/-- `ApplicationsKeepUnreached.applyClosure_erased` without erased values: an application of an
owned closure to the reads of the owned locals `consumed`. -/
theorem ApplicationsKeepUnreached.applyClosure
    {applyClosure : CertiLean.Runtime.Value → List CertiLean.Runtime.Value →
      CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    {owned borrowed consumed rest : List Lean.FVarId} {closure resultId : Lean.FVarId}
    {state finalState : CertiLean.Runtime.State}
    {closureValue result : CertiLean.Runtime.Value} {values : List CertiLean.Runtime.Value}
    (keeps : ApplicationsKeepUnreached applyClosure)
    (ready : CertiLean.Runtime.OwnedLocalsReady owned borrowed state true)
    (perm : owned.Perm (closure :: consumed ++ rest))
    (read : state.read closure = some closureValue)
    (reads : consumed.filterMap state.read = values)
    (apply : applyClosure closureValue values state finalState result)
    (kept : ∀ fvarId, finalState.read fvarId = state.read fvarId)
    (fresh : ∀ other ∈ rest, other.name ≠ resultId.name)
    {address : CertiLean.Runtime.Address}
    (apart : ¬ CertiLean.Runtime.Reaches state (owned.filterMap state.read) address) :
    (finalState.write resultId result).heap address = state.heap address ∧
      ¬ CertiLean.Runtime.Reaches (finalState.write resultId result)
        ((resultId :: rest).filterMap (finalState.write resultId result).read) address :=
  keeps.applyClosure_erased (extra := []) ready perm read (by simp [reads]) nofun apply kept fresh
    apart

/-- `TaggedApart owned tagged state`: every local of `tagged` holds a constructor value whose object
the values of the owned locals `owned` do not reach. -/
def TaggedApart (owned tagged : List Lean.FVarId) (state : CertiLean.Runtime.State) : Prop :=
  ∀ x ∈ tagged, ∀ value, state.read x = some value →
    ObjectTagDiscriminant state value ∧ ∀ address, value = .heap address →
      ¬ CertiLean.Runtime.Reaches state (owned.filterMap state.read) address

/-- A constructor value whose object the given values do not reach stays one, and they still do
not reach it, in a state that keeps that object and adds no path from those values to it. -/
theorem TaggedApart.of_kept {value : CertiLean.Runtime.Value}
    {state later : CertiLean.Runtime.State} {before after : List CertiLean.Runtime.Value}
    (tagged : ObjectTagDiscriminant state value)
    (apart : ∀ address, value = .heap address → ¬ CertiLean.Runtime.Reaches state before address)
    (kept : ∀ address, ¬ CertiLean.Runtime.Reaches state before address →
      later.heap address = state.heap address ∧ ¬ CertiLean.Runtime.Reaches later after address) :
    ObjectTagDiscriminant later value ∧ ∀ address, value = .heap address →
      ¬ CertiLean.Runtime.Reaches later after address := by
  cases tagged with
  | tagged payload fits => exact ⟨.tagged payload fits, fun _ eq => nomatch eq⟩
  | heap address object lookup objectFields usizeFields scalarBytes constructor =>
      obtain ⟨same, far⟩ := kept address (apart address rfl)
      exact ⟨.heap address object (same.trans lookup) objectFields usizeFields scalarBytes
        constructor, fun _ eq => by cases eq; exact far⟩

/-- **Tagged locals stay apart over a step that keeps the shapes.** A step that keeps the tagged
locals, keeps the shapes of the heap (`State.ShapesOf`) and keeps an object with the same payload at
every address, such as a non-final decrement, an increment with room or the write of a local,
keeps `TaggedApart` for every new list of owned locals whose heap values after the step are among
those of the old list before it. -/
theorem TaggedApart.of_shapesOf {owned owned' tagged : List Lean.FVarId}
    {state later : CertiLean.Runtime.State} (shapes : later.ShapesOf state)
    (kept : ∀ address object, state.heap address = some object →
      ∃ object', later.heap address = some object' ∧ object'.payload = object.payload)
    (reads : ∀ x ∈ tagged, later.read x = state.read x)
    (names : ∀ address, CertiLean.Runtime.Value.heap address ∈ owned'.filterMap later.read →
      CertiLean.Runtime.Value.heap address ∈ owned.filterMap state.read)
    (apart : TaggedApart owned tagged state) : TaggedApart owned' tagged later := by
  intro x member value read
  rw [reads x member] at read
  obtain ⟨tag, far⟩ := apart x member value read
  refine ⟨?_, fun address eq reaches =>
    far address eq ((CertiLean.Runtime.Reaches.of_shapesOf shapes reaches).mono names)⟩
  cases tag with
  | tagged payload fits => exact .tagged payload fits
  | heap address object lookup objectFields usizeFields scalarBytes constructor =>
      obtain ⟨object', lookup', payload⟩ := kept address object lookup
      exact .heap address object' lookup' objectFields usizeFields scalarBytes
        (payload.trans constructor)

/-- **Tagged locals stay apart over the write of a local outside them**, for every new list of
owned locals whose heap values after the write are among those of the old list. -/
theorem TaggedApart.write {owned owned' tagged : List Lean.FVarId}
    {state : CertiLean.Runtime.State} {fvarId : Lean.FVarId} {value : CertiLean.Runtime.Value}
    (outside : ∀ other ∈ tagged, other.name ≠ fvarId.name)
    (names : ∀ address, CertiLean.Runtime.Value.heap address ∈
        owned'.filterMap (state.write fvarId value).read →
      CertiLean.Runtime.Value.heap address ∈ owned.filterMap state.read)
    (apart : TaggedApart owned tagged state) :
    TaggedApart owned' tagged (state.write fvarId value) :=
  apart.of_shapesOf (fun address object lookup =>
      CertiLean.Runtime.State.ShapesOf.refl state address object lookup)
    (fun _ object lookup => ⟨object, lookup, rfl⟩)
    (fun x member => CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _ (outside x member))
    names

/-- **A fresh owned local that holds no object keeps the tagged locals apart**, as after a scalar
literal or a boxed scalar. -/
theorem TaggedApart.writeOwned {owned tagged : List Lean.FVarId}
    {state : CertiLean.Runtime.State} {fvarId : Lean.FVarId} {value : CertiLean.Runtime.Value}
    (scalar : ∀ address, value ≠ .heap address)
    (fresh : ∀ other ∈ owned, other.name ≠ fvarId.name)
    (outside : ∀ other ∈ tagged, other.name ≠ fvarId.name)
    (apart : TaggedApart owned tagged state) :
    TaggedApart (fvarId :: owned) tagged (state.write fvarId value) :=
  apart.write outside fun address member => by
    rw [List.filterMap_cons_some (CertiLean.Runtime.State.read_write_self _ _ _),
      CertiLean.Runtime.State.filterMap_read_write fresh] at member
    exact (List.mem_cons.mp member).resolve_left fun same => scalar address same.symm

/-- **Tagged locals apart from the owned ones survive an application.** Under the premises of
`ApplicationsKeepUnreached.applyClosure_erased`, a local other than the result that holds a
constructor value whose object the owned locals do not reach still holds it after the application
and the write of the result, and the new owned locals (the result and `rest`) do not reach that
object. -/
theorem TaggedApart.applyClosure_erased {applyClosure : CertiLean.Runtime.Value →
      List CertiLean.Runtime.Value → CertiLean.Runtime.State → CertiLean.Runtime.State →
        CertiLean.Runtime.Value → Prop}
    {owned borrowed consumed rest tagged : List Lean.FVarId} {closure resultId : Lean.FVarId}
    {state finalState : CertiLean.Runtime.State}
    {closureValue result : CertiLean.Runtime.Value}
    {values extra : List CertiLean.Runtime.Value}
    (keeps : ApplicationsKeepUnreached applyClosure)
    (ready : CertiLean.Runtime.OwnedLocalsReady owned borrowed state true)
    (perm : owned.Perm (closure :: consumed ++ rest))
    (read : state.read closure = some closureValue)
    (reads : values.Perm (consumed.filterMap state.read ++ extra))
    (erased : ∀ value ∈ extra, value = .erased)
    (apply : applyClosure closureValue values state finalState result)
    (kept : ∀ fvarId, finalState.read fvarId = state.read fvarId)
    (fresh : ∀ other ∈ rest, other.name ≠ resultId.name)
    (outside : ∀ other ∈ tagged, other.name ≠ resultId.name)
    (apart : TaggedApart owned tagged state) :
    TaggedApart (resultId :: rest) tagged (finalState.write resultId result) := by
  intro x member value written
  rw [CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _ (outside x member), kept] at written
  obtain ⟨tag, far⟩ := apart x member value written
  exact TaggedApart.of_kept tag far fun _ unreached =>
    keeps.applyClosure_erased ready perm read reads erased apply kept fresh unreached

/-- `TaggedApart.applyClosure_erased` without erased values. -/
theorem TaggedApart.applyClosure {applyClosure : CertiLean.Runtime.Value →
      List CertiLean.Runtime.Value → CertiLean.Runtime.State → CertiLean.Runtime.State →
        CertiLean.Runtime.Value → Prop}
    {owned borrowed consumed rest tagged : List Lean.FVarId} {closure resultId : Lean.FVarId}
    {state finalState : CertiLean.Runtime.State}
    {closureValue result : CertiLean.Runtime.Value} {values : List CertiLean.Runtime.Value}
    (keeps : ApplicationsKeepUnreached applyClosure)
    (ready : CertiLean.Runtime.OwnedLocalsReady owned borrowed state true)
    (perm : owned.Perm (closure :: consumed ++ rest))
    (read : state.read closure = some closureValue)
    (reads : consumed.filterMap state.read = values)
    (apply : applyClosure closureValue values state finalState result)
    (kept : ∀ fvarId, finalState.read fvarId = state.read fvarId)
    (fresh : ∀ other ∈ rest, other.name ≠ resultId.name)
    (outside : ∀ other ∈ tagged, other.name ≠ resultId.name)
    (apart : TaggedApart owned tagged state) :
    TaggedApart (resultId :: rest) tagged (finalState.write resultId result) :=
  applyClosure_erased (extra := []) keeps ready perm read (by simp [reads]) nofun apply kept fresh
    outside apart

/-- **Tagged locals apart from the owned ones survive the release of an owned local**, whatever
values the release leaves on its worklist (`rest`), and the other owned locals do not reach their
objects after it. -/
theorem TaggedApart.release {closures : Bool} {owned borrowed tagged : List Lean.FVarId}
    {state later : CertiLean.Runtime.State} {objectId : Lean.FVarId}
    {value : CertiLean.Runtime.Value} {rest : List CertiLean.Runtime.Value}
    (ready : CertiLean.Runtime.OwnedLocalsReady owned borrowed state closures)
    (member : objectId ∈ owned) (read : state.read objectId = some value)
    (release : CertiLean.Runtime.SynchronousRelease [value] state rest later)
    (apart : TaggedApart owned tagged state) :
    TaggedApart (owned.erase objectId) tagged later := by
  have reads : later.read = state.read := funext release.preserves_read
  have values : (owned.filterMap state.read).Perm
      (value :: (owned.erase objectId).filterMap state.read) := by
    have moved := (List.perm_cons_erase member).filterMap state.read
    rwa [List.filterMap_cons_some read] at moved
  intro x xMember v xRead
  rw [reads] at xRead ⊢
  obtain ⟨tag, far⟩ := apart x xMember v xRead
  exact TaggedApart.of_kept tag far fun _ unreached =>
    have kept := (release.append ((owned.erase objectId).filterMap state.read)).keepsUnreached
      (CertiLean.Runtime.ReleaseReady.perm ready.1 values) ready.2.1
      fun reaches => unreached (reaches.mono fun _ inValues => values.mem_iff.mpr inValues)
    ⟨kept.1, fun reaches =>
      kept.2 (reaches.mono fun _ inOthers => List.mem_append_right _ inOthers)⟩

/-- **Tagged locals apart from the owned ones survive the decrement of an owned local.** -/
theorem TaggedApart.decrement {closures : Bool} {owned borrowed tagged : List Lean.FVarId}
    {state later : CertiLean.Runtime.State} {objectId : Lean.FVarId}
    {value : CertiLean.Runtime.Value} {check : Bool}
    (ready : CertiLean.Runtime.OwnedLocalsReady owned borrowed state closures)
    (member : objectId ∈ owned) (read : state.read objectId = some value)
    (step : CertiLean.Runtime.ReferenceDecrement value 1 check false none state later)
    (apart : TaggedApart owned tagged state) :
    TaggedApart (owned.erase objectId) tagged later := by
  cases step with
  | taggedChecked payload =>
      exact apart.release ready member read (.tail (.tagged payload [] _) (.refl [] _))
  | genericHeap _ release => exact apart.release ready member read release


/-- **Tagged parameters apart from the owned ones, after binding.** Binding parameters with
distinct names `params` to `arguments` from `state`, where every argument that `tagged` selects is
a constructor value whose object the arguments that `owned` selects do not reach, gives
`TaggedApart` of the parameters that `owned` and `tagged` select. -/
theorem TaggedApart.of_bindParams {primitives : CertiLean.Runtime.Primitives}
    (owned tagged : Lean.Compiler.LCNF.Param .impure → Bool)
    {params : List (Lean.Compiler.LCNF.Param .impure)}
    {arguments : List CertiLean.Runtime.Value} {state bound : CertiLean.Runtime.State}
    (nodup : (params.map fun param => param.fvarId.name).Nodup)
    (binding :
      bindParams (CertiLean.Runtime.model primitives) params arguments state = some bound)
    (entry : ∀ value ∈ keptArguments tagged params arguments,
      ObjectTagDiscriminant state value ∧ ∀ address, value = .heap address →
        ¬ CertiLean.Runtime.Reaches state (keptArguments owned params arguments) address) :
    TaggedApart ((params.filter owned).map Lean.Compiler.LCNF.Param.fvarId)
      ((params.filter tagged).map Lean.Compiler.LCNF.Param.fvarId) bound := by
  obtain ⟨ownedReads, heap, -, -⟩ := keptArguments_of_bindParams owned nodup binding
  obtain ⟨taggedReads, -, -, -⟩ := keptArguments_of_bindParams tagged nodup binding
  intro x member value read
  have kept : value ∈ keptArguments tagged params arguments := by
    rw [← taggedReads]
    exact List.mem_filterMap.mpr ⟨x, member, read⟩
  obtain ⟨tag, apart⟩ := entry value kept
  rw [ownedReads]
  exact TaggedApart.of_kept tag apart fun address unreached =>
    ⟨congrFun heap address, fun reaches =>
      unreached (CertiLean.Runtime.Reaches.of_heap_eq heap reaches)⟩

end CertiLean.CompCert.V318.Concrete.Runtime
