/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.RefCount.LastReference
import CertiLean.Runtime.RefCount.RunCalls

/-!
# Frames of counted runs

The steps of a counted run on `CountedArgumentsReady` values beside a frame of
`CountedArgumentsReady` values of the callers, for every list of values and every state:

* `CountedArgumentsReady.sub`: it holds of every list naming each value at most as often;
* `CountedArgumentsReady.returned`: the value of an owned local beside the frame, from the values
  of all owned locals beside the frame (a `return` that drops the other owned locals);
* `CountedArgumentsReady.perm`: a permutation of the owned locals;
* `CountedArgumentsReady.release`: the release of the head value keeps the rest;
* `CountedArgumentsReady.increment`: an increment with room of a value the list reaches adds its
  copies.
* `CountedArgumentsReady.allocateConstructor`: a constructor allocation whose object fields leave
  the list puts the fresh object in their place.

They are the frame halves of the step lemmas of `OwnedPersistentReady`, for a theorem that a
counted run keeps the values of its callers (`Runtime.RunCallsKeep`).
-/

namespace CertiLean.Runtime

/-- `CountedArgumentsReady` holds of every list of values that names each value at most as
often. -/
theorem CountedArgumentsReady.sub {arguments arguments' : List Value} {state : State}
    (ready : CountedArgumentsReady arguments state)
    (fewer : ∀ value, arguments'.count value ≤ arguments.count value) :
    CountedArgumentsReady arguments' state :=
  ⟨ready.1.sub fewer, ready.2.1, ready.2.2.1, ready.2.2.2.1, fun address reaches =>
    ready.2.2.2.2 address (reaches.mono fun _ member =>
      List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr member) (fewer _)))⟩

/-- The value of an owned local, beside the frame, from the values of all owned locals beside
the frame: the frame step of a `return` that drops the other owned locals. -/
theorem CountedArgumentsReady.returned {owned : List Lean.FVarId} {frame : List Value}
    {state : State} {fvarId : Lean.FVarId} {result : Value}
    (ready : CountedArgumentsReady (owned.filterMap state.read ++ frame) state)
    (member : fvarId ∈ owned) (read : state.read fvarId = some result) :
    CountedArgumentsReady (result :: frame) state :=
  ready.sub fun value => by
    have present : result ∈ owned.filterMap state.read := List.mem_filterMap.mpr ⟨_, member, read⟩
    rw [List.count_cons, List.count_append]
    by_cases same : result = value
    · subst same
      have := List.count_pos_iff.mpr present
      simp only [beq_self_eq_true, ite_true]
      omega
    · simp only [beq_iff_eq, same, ite_false]
      omega

/-- The frame step of a permutation of the owned locals. -/
theorem CountedArgumentsReady.perm {owned owned' : List Lean.FVarId} {frame : List Value}
    {state : State} (ready : CountedArgumentsReady (owned.filterMap state.read ++ frame) state)
    (perm : owned.Perm owned') :
    CountedArgumentsReady (owned'.filterMap state.read ++ frame) state :=
  ready.sub fun value =>
    Nat.le_of_eq (((perm.filterMap state.read).append_right frame).count_eq value).symm

/-- The frame step of a release of the head value: the rest stays `CountedArgumentsReady`. -/
theorem CountedArgumentsReady.release {value : Value} {rest : List Value} {state later : State}
    (ready : CountedArgumentsReady (value :: rest) state)
    (release : SynchronousRelease [value] state [] later) :
    CountedArgumentsReady rest later := by
  have released : ReleaseReady later rest := ready.1.release ready.2.1 (release.append rest)
  refine ⟨released, release.preserves_heapBelowNext ready.2.1,
    release.countedHeap ready.2.2.1, release.fieldsBelowNext ready.2.2.2.1,
    fun address reaches => ?_⟩
  have shapes := release.shapesOf
  obtain ⟨object', lookup', _⟩ := released address reaches
  obtain ⟨object, lookup, _, kind⟩ := shapes address object' lookup'
  obtain ⟨found, references, foundLookup, counted⟩ :=
    ready.2.2.2.2 address
      ((reaches.of_shapesOf shapes).mono fun _ member => List.mem_cons_of_mem _ member)
  obtain rfl : found = object := Option.some.inj (foundLookup.symm.trans lookup)
  obtain ⟨references', counted'⟩ := kind.mpr ⟨references, counted⟩
  exact ⟨object', references', lookup', counted'⟩

/-- The frame step of an increment by `count` with room of a value that the values reach: `count`
more copies of the value join them. -/
theorem CountedArgumentsReady.increment {values : List Value} {value : Value} {count : Nat}
    {check : Bool} {state later : State} (ready : CountedArgumentsReady values state)
    (reached : ∀ address, value = .heap address → Reaches state values address)
    (room : ∀ address object references, value = .heap address →
      state.heap address = some object →
        object.header.references = .singleThreaded references → references + count < 2 ^ 31)
    (step : Increment value count check false state later) :
    CountedArgumentsReady (List.replicate count value ++ values) later := by
  have released : ReleaseReady later (List.replicate count value ++ values) := by
    cases step with
    | taggedChecked =>
      exact ready.1.append_unnamed fun _ member =>
        nomatch (List.eq_of_mem_replicate member)
    | heap lookup =>
      exact ready.1.increment (reached _ rfl) lookup fun references counted =>
        room _ _ references rfl lookup counted
  have shapes := step.shapesOf room
  refine ⟨released, ?_, step.countedHeap ready.2.2.1 room, step.fieldsBelowNext ready.2.2.2.1,
    fun address reaches => ?_⟩
  · cases step with
    | taggedChecked => exact ready.2.1
    | heap lookup => exact State.replaceObject_heapBelowNext _ _ _ _ ready.2.1 lookup
  · obtain ⟨object', lookup', _⟩ := released address reaches
    obtain ⟨object, lookup, _, kind⟩ := shapes address object' lookup'
    obtain ⟨found, references, foundLookup, counted⟩ :=
      ready.2.2.2.2 address ((reaches.of_shapesOf shapes).of_roots fun target member => by
        rcases List.mem_append.mp member with copy | inValues
        · exact reached target (List.eq_of_mem_replicate copy).symm
        · exact .root inValues)
    obtain rfl : found = object := Option.some.inj (foundLookup.symm.trans lookup)
    obtain ⟨references', counted'⟩ := kind.mpr ⟨references, counted⟩
    exact ⟨object', references', lookup', counted'⟩

/-- The frame step of a constructor allocation whose object fields leave the values: the fresh
object joins the rest in their place. -/
theorem CountedArgumentsReady.allocateConstructor {objectFields values : List Value}
    {state : State} {info : Lean.Compiler.LCNF.CtorInfo}
    (ready : CountedArgumentsReady (objectFields ++ values) state) :
    CountedArgumentsReady (.heap state.next :: values)
      (state.allocateConstructor info objectFields).1 := by
  have roots : ∀ address, Value.heap address ∈ objectFields → address < state.next := by
    intro address member
    obtain ⟨object, lookup, _⟩ := ready.1 address (.root (List.mem_append_left _ member))
    exact ready.2.1 _ _ lookup
  have heap_eq :
      (state.allocateConstructor info objectFields).1.heap =
        state.heap.insert state.next (HeapObject.initialConstructor info objectFields) :=
    rfl
  refine ⟨ready.1.allocateConstructor ready.2.1 ready.2.2.2.1,
    State.allocate_heapBelowNext _ _ ready.2.1, fun address object lookup => ?_,
    State.FieldsBelowNext.allocateConstructor ready.2.2.2.1 roots, fun address reaches => ?_⟩
  · rw [heap_eq] at lookup
    by_cases same : address = state.next
    · subst same
      rw [Heap.insert_self, Option.some.injEq] at lookup
      subst lookup
      exact .inr ⟨1, rfl⟩
    · rw [Heap.insert_other _ _ _ _ same] at lookup
      exact ready.2.2.1 address object lookup
  · rcases ReachesWith.of_allocateConstructor reaches with same | reached
    · subst same
      exact ⟨_, 1, State.allocateConstructor_lookup .., rfl⟩
    · obtain ⟨object, references, lookup, counted⟩ := ready.2.2.2.2 address reached
      have different : address ≠ state.next := Nat.ne_of_lt (ready.2.1 _ _ lookup)
      exact ⟨object, references, by
        simpa [State.allocateConstructor, State.allocate, Heap.insert, different] using lookup,
        counted⟩

end CertiLean.Runtime
