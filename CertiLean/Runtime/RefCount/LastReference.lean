/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.Literal
import CertiLean.Runtime.RefCount.ReleaseReady

/-!
# The decrement of the last reference

`ReferenceDecrement` (`Runtime/Release.lean`) is the runtime model of a nonpersistent `dec x 1`
emitted as `lean_dec(x)` or `lean_dec_ref(x)` (the generic path, `knownObjects = none`): a heap
value runs the deletion worklist `SynchronousRelease [.heap address]` of `lean_dec_ref_cold`. This
module states, for every program, every heap and every object shape of the model (constructor
objects with object and scalar fields, closures, arrays, scalar arrays, strings, big numbers,
thunks and references), what that decrement does to the last reference and what a route that
takes such a `dec` keeps afterwards:

* `ReferenceDecrement.last_iff`: at an object whose count is final (`RefCount.Final`, count 1)
  and whose owned children are `children`, the decrement is exactly the erasure of the object
  followed by the release of `children`, each of them decremented and, at its last reference,
  freed in turn (the cascade of `lean_del_core`).
* `SynchronousReleaseStep.heap_none`, `SynchronousRelease.heap_none`: a release never
  reallocates a free address.
* `ReferenceDecrement.last_frees`: after the decrement of the last reference the object is free.
* `ReleaseReady.decrement`: the route invariant. When the value and the other owned values `rest`
  form a `ReleaseReady` worklist (every object they reach is uncounted, saturated, or a
  single-threaded constructor whose count covers the references of the worklist and of the heap:
  the sole reference of a count-1 object, `ReleaseReady.count_le_one`, and the counts of its
  fields), on a heap below its frontier, every generic decrement of the value, final or not,
  leaves `rest` `ReleaseReady`.
* `ReachesWith.of_cons_uncounted`, `ReleaseReady.cons_uncounted`: a value naming an uncounted
  (persistent) object, such as a closed term, joins every `ReleaseReady` worklist;
  `SynchronousReleaseStep.heap_uncounted`, `SynchronousRelease.heap_uncounted`: every release
  keeps it.
* `State.Persistent.release`: every release keeps a persistent value persistent;
  `PersistentLocals state borrowed`: the borrowed locals read persistent values;
  `PersistentLocals.release`, `.decrement`: it survives every release and every decrement of the
  generic path, so borrowed closed terms stay valid across a final `dec`;
  `PersistentLocals.write`: a write of a persistent value adds its local.
* `State.CountedHeap`: every object is uncounted, single-threaded or saturated
  (`SingleOrStuckHeap.countedHeap`);
  `SynchronousReleaseStep.countedHeap`, `SynchronousRelease.countedHeap`: every release keeps it.
* `OwnedPersistentReady owned borrowed persistent`: the owned locals of a counted run on a
  counted heap beside persistent locals (`of_ownedLocalsReady`); `OwnedPersistentReady.release`:
  the decrement of an owned local keeps the persistent locals; `OwnedPersistentReady.closedRead`:
  a write of a persistent value adds a persistent local.
* `CountedArgumentsReady`: the entry contract of such a run, `ArgumentsReady` on a counted heap
  whose objects reached from the arguments are single-threaded or saturated
  (`ArgumentsReady.counted`);
  `OwnedPersistentReady.of_countedArguments`: locals reading such arguments are ready.
* `lastPair_decrement`: an instance of every premise, a pair whose only field holds its last
  reference, so that the decrement frees both objects; `persistentCell_ready`: an instance of
  the premises of `ReleaseReady.cons_uncounted`, `SynchronousRelease.heap_uncounted`,
  `PersistentLocals.release` and `SynchronousRelease.countedHeap`;
  `persistentCell_ownedPersistentReady`: of `OwnedPersistentReady.of_countedArguments` on a heap
  that is not single-threaded, and of `OwnedPersistentReady.closedRead`.

These are statements of the runtime model, proved for all programs and heaps; the simulation of
the emitted C call `lean_dec_ref` at the last reference is in `Heap/CountedDecCascade.lean`.
-/

namespace CertiLean.Runtime

/-- The generic decrement of the last reference to an object (final count, owned children
`children`) erases the object and releases its children: the decrement runs exactly when the
release of `children` from the state without the object runs. -/
theorem ReferenceDecrement.last_iff {state final : State} {address : Address}
    {object : HeapObject} {children : List Value} {check : Bool}
    (lookup : state.heap address = some object) (last : object.header.references.Final)
    (released : object.payload.synchronousChildren? = some children) :
    ReferenceDecrement (.heap address) 1 check false none state final ↔
      SynchronousRelease children (state.eraseObject address) [] final := by
  constructor
  · intro decrement
    cases decrement with
    | genericHeap _ release =>
        cases release with
        | tail step rest =>
            cases step with
            | uncounted found references =>
                obtain rfl := Option.some.inj (lookup.symm.trans found)
                rw [references] at last
                cases last
            | nonfinal found decrement =>
                obtain rfl := Option.some.inj (lookup.symm.trans found)
                rw [last.decrementNonfinal_eq_none] at decrement
                cases decrement
            | final found _ children' =>
                obtain rfl := Option.some.inj (lookup.symm.trans found)
                obtain rfl := Option.some.inj (released.symm.trans children')
                simpa using rest
  · intro release
    exact .genericHeap rfl (.tail (.final lookup last released) (by simpa using release))

/-- A release step keeps a free address free. -/
theorem SynchronousReleaseStep.heap_none {worklist worklist' : List Value} {state state' : State}
    {address : Address} (step : SynchronousReleaseStep worklist state worklist' state')
    (free : state.heap address = none) : state'.heap address = none := by
  cases step with
  | tagged | uncounted => exact free
  | nonfinal found _ =>
      simp only [State.replaceObject, Heap.insert]
      split
      · next same =>
          subst same
          rw [free] at found
          cases found
      · exact free
  | final =>
      simp only [State.eraseObject, Heap.erase]
      split
      · rfl
      · exact free

/-- A release keeps a free address free. -/
theorem SynchronousRelease.heap_none {worklist worklist' : List Value} {state state' : State}
    {address : Address} (release : SynchronousRelease worklist state worklist' state')
    (free : state.heap address = none) : state'.heap address = none := by
  induction release with
  | refl => exact free
  | tail step _ next => exact next (step.heap_none free)

/-- After the generic decrement of the last reference to an object, the object is free. -/
theorem ReferenceDecrement.last_frees {state final : State} {address : Address}
    {object : HeapObject} {children : List Value} {check : Bool}
    (lookup : state.heap address = some object) (last : object.header.references.Final)
    (released : object.payload.synchronousChildren? = some children)
    (decrement : ReferenceDecrement (.heap address) 1 check false none state final) :
    final.heap address = none :=
  ((ReferenceDecrement.last_iff lookup last released).mp decrement).heap_none
    (Heap.erase_self _ _)

/-- The route invariant survives a generic decrement: when `.heap address :: rest` is a
`ReleaseReady` worklist on a heap below its frontier, every generic decrement of the value, at
its last reference or not, leaves `rest` `ReleaseReady`. -/
theorem ReleaseReady.decrement {state final : State} {address : Address} {rest : List Value}
    {check : Bool} (ready : ReleaseReady state (.heap address :: rest))
    (bounded : state.HeapBelowNext)
    (decrement : ReferenceDecrement (.heap address) 1 check false none state final) :
    ReleaseReady final rest := by
  cases decrement with
  | genericHeap _ release =>
      have appended := release.append rest
      simp only [List.singleton_append, List.nil_append] at appended
      exact ready.release bounded appended

/-- What a worklist with a value naming an uncounted object reaches: that object, or what the
rest of the worklist reaches (an uncounted object is neither single-threaded nor saturated, so
no field or fixed argument is followed from it). -/
theorem ReachesWith.of_cons_uncounted {state : State} {worklist : List Value}
    {address target : Address} {object : HeapObject}
    (lookup : state.heap address = some object)
    (uncounted : object.header.references = .uncounted)
    (reaches : Reaches state (.heap address :: worklist) target) :
    target = address ∨ Reaches state worklist target := by
  induction reaches with
  | root member =>
      rcases List.mem_cons.mp member with same | rest
      · exact .inl (Value.heap.inj same)
      · exact .inr (.root rest)
  | field _ holderLookup single payload member previous =>
      rcases previous with same | reached
      · subst same
        rw [lookup] at holderLookup
        cases holderLookup
        rw [uncounted] at single
        rcases single with h | ⟨_, h⟩ <;> cases h
      · exact .inr (.field reached holderLookup single payload member)
  | closureField _ holderLookup single payload member previous =>
      rcases previous with same | reached
      · subst same
        rw [lookup] at holderLookup
        cases holderLookup
        rw [uncounted] at single
        rcases single with h | ⟨_, h⟩ <;> cases h
      · exact .inr (.closureField reached holderLookup single payload member)
  | arrayElement flag => cases flag

/-- A value naming an uncounted (persistent) object, such as the value of a closed term, which
its initialization marks persistent, joins every `ReleaseReady` worklist: its release is the
`uncounted` step, which changes no state, and it reaches no other object. -/
theorem ReleaseReady.cons_uncounted {state : State} {worklist : List Value} {address : Address}
    {object : HeapObject} (ready : ReleaseReady state worklist)
    (lookup : state.heap address = some object)
    (uncounted : object.header.references = .uncounted) :
    ReleaseReady state (.heap address :: worklist) := by
  intro target reaches
  rcases reaches.of_cons_uncounted lookup uncounted with same | reached
  · subst same
    exact ⟨object, lookup, .inl uncounted⟩
  · obtain ⟨found, foundLookup, counted⟩ := ready target reached
    refine ⟨found, foundLookup, counted.imp id <| Or.imp id ?_⟩
    rintro ⟨references, single, cascades, bound⟩
    have different : address ≠ target := by
      rintro rfl
      rw [lookup] at foundLookup
      cases foundLookup
      rw [uncounted] at single
      cases single
    refine ⟨references, single, cascades, ?_⟩
    rw [List.count_cons]
    simpa [different] using bound

/-- A release step keeps every uncounted object: its decrement leaves it as it is and it is
never final. -/
theorem SynchronousReleaseStep.heap_uncounted {worklist worklist' : List Value}
    {state state' : State} {address : Address} {object : HeapObject}
    (step : SynchronousReleaseStep worklist state worklist' state')
    (lookup : state.heap address = some object)
    (uncounted : object.header.references = .uncounted) :
    state'.heap address = some object := by
  cases step with
  | tagged | uncounted => exact lookup
  | nonfinal found decrement =>
      simp only [State.replaceObject, Heap.insert]
      split
      · next same =>
          subst same
          rw [lookup] at found
          cases found
          rw [uncounted] at decrement
          simp only [RefCount.decrementNonfinal, Option.some.injEq] at decrement
          subst decrement
          rw [← uncounted]
          rfl
      · exact lookup
  | final found final _ =>
      simp only [State.eraseObject, Heap.erase]
      split
      · next same =>
          subst same
          rw [lookup] at found
          cases found
          rw [uncounted] at final
          cases final
      · exact lookup

/-- A release keeps every uncounted object, so a borrowed value naming one, such as a closed
term, stays valid across every decrement. -/
theorem SynchronousRelease.heap_uncounted {worklist worklist' : List Value}
    {state state' : State} {address : Address} {object : HeapObject}
    (release : SynchronousRelease worklist state worklist' state')
    (lookup : state.heap address = some object)
    (uncounted : object.header.references = .uncounted) :
    state'.heap address = some object := by
  induction release with
  | refl => exact lookup
  | tail step _ next => exact next (step.heap_uncounted lookup uncounted)

/-- A release keeps every persistent value persistent (`State.Persistent`: a value naming an
uncounted object, as the value of a closed term does). -/
theorem State.Persistent.release {state later : State} {value : Value}
    {worklist worklist' : List Value} (persistent : state.Persistent value)
    (release : SynchronousRelease worklist state worklist' later) : later.Persistent value := by
  intro address equal
  obtain ⟨object, lookup, uncounted⟩ := persistent address equal
  exact ⟨object, release.heap_uncounted lookup uncounted, uncounted⟩

/-- `PersistentLocals state borrowed`: every local of `borrowed` reads a persistent value. -/
def PersistentLocals (state : State) (borrowed : List Lean.FVarId) : Prop :=
  ∀ borrowedId ∈ borrowed, ∀ value, state.read borrowedId = some value → state.Persistent value

/-- `PersistentLocals` survives every release: a release keeps the locals and every persistent
value. -/
theorem PersistentLocals.release {state later : State} {borrowed : List Lean.FVarId}
    {worklist worklist' : List Value} (persistent : PersistentLocals state borrowed)
    (release : SynchronousRelease worklist state worklist' later) :
    PersistentLocals later borrowed := fun borrowedId member value read =>
  (persistent borrowedId member value (by rwa [release.preserves_read] at read)).release release

/-- `PersistentLocals` survives every decrement of the generic path (`lean_dec`, `lean_dec_ref`,
or a persistent `dec`, which emits nothing), at the last reference or not. -/
theorem PersistentLocals.decrement {state later : State} {borrowed : List Lean.FVarId}
    {value : Value} {count : Nat} {check isPersistent : Bool}
    (persistent : PersistentLocals state borrowed)
    (decrement : ReferenceDecrement value count check isPersistent none state later) :
    PersistentLocals later borrowed := by
  cases decrement with
  | persistent | taggedChecked => exact persistent
  | genericHeap _ release => exact persistent.release release

/-- Every allocated object is uncounted (persistent), single-threaded or saturated: the heap of a
counted run that may read closed terms. -/
def State.CountedHeap (state : State) : Prop :=
  ∀ address object, state.heap address = some object →
    object.header.references = .uncounted ∨ object.header.references.SingleOrStuck

/-- A heap of single-threaded or saturated objects is a counted heap. -/
theorem State.SingleOrStuckHeap.countedHeap {state : State} (single : state.SingleOrStuckHeap) :
    state.CountedHeap := fun address object lookup => .inr (single address object lookup)

/-- A single-threaded heap is a counted heap. -/
theorem State.SingleThreadedHeap.countedHeap {state : State} (single : state.SingleThreadedHeap) :
    state.CountedHeap := single.singleOrStuck.countedHeap

/-- Replacing an object by one whose count is uncounted, single-threaded or saturated keeps a
counted heap. -/
theorem State.CountedHeap.replaceObject {state : State} {address : Address}
    {replacement : HeapObject} (counted : state.CountedHeap)
    (replaced : replacement.header.references = .uncounted ∨
      replacement.header.references.SingleOrStuck) :
    (state.replaceObject address replacement).CountedHeap := by
  intro candidate found lookup
  by_cases same : candidate = address
  · subst same
    simp only [State.replaceObject, Heap.insert_self, Option.some.injEq] at lookup
    subst lookup
    exact replaced
  · exact counted candidate found (by simpa [State.replaceObject, Heap.insert, same] using lookup)

/-- Every release step keeps a counted heap: a non-final decrement keeps an uncounted or saturated
count and lowers a single-threaded one, a final one erases the object. -/
theorem SynchronousReleaseStep.countedHeap {worklist worklist' : List Value}
    {state state' : State} (step : SynchronousReleaseStep worklist state worklist' state')
    (counted : state.CountedHeap) : state'.CountedHeap := by
  cases step with
  | tagged | uncounted => exact counted
  | nonfinal lookup decrement =>
    rcases counted _ _ lookup with uncounted | stuck | ⟨current, single⟩
    · rw [uncounted] at decrement
      simp only [RefCount.decrementNonfinal, Option.some.injEq] at decrement
      subst decrement
      exact counted.replaceObject (.inl rfl)
    · rw [stuck] at decrement
      simp only [RefCount.decrementNonfinal, Option.some.injEq] at decrement
      subst decrement
      exact counted.replaceObject (.inr (.inl rfl))
    · rw [single] at decrement
      rcases current with _ | _ | current
      · simp [RefCount.decrementNonfinal] at decrement
      · simp [RefCount.decrementNonfinal] at decrement
      · simp only [RefCount.decrementNonfinal, Option.some.injEq] at decrement
        subst decrement
        exact counted.replaceObject (.inr (.inr ⟨current + 1, rfl⟩))
  | final lookup =>
    intro candidate found foundLookup
    exact counted candidate found (State.eraseObject_heap_some foundLookup).2

/-- Every release keeps a counted heap. -/
theorem SynchronousRelease.countedHeap {worklist worklist' : List Value} {state state' : State}
    (release : SynchronousRelease worklist state worklist' state')
    (counted : state.CountedHeap) : state'.CountedHeap := by
  induction release with
  | refl => exact counted
  | tail step _ rest => exact rest (step.countedHeap counted)

/-- A write of a persistent value adds its local to `PersistentLocals`. -/
theorem PersistentLocals.write {state : State} {persistent : List Lean.FVarId}
    {writtenId : Lean.FVarId} {value : Value} (ready : PersistentLocals state persistent)
    (written : state.Persistent value) :
    PersistentLocals (state.write writtenId value) (writtenId :: persistent) := by
  intro borrowedId member value' readValue
  rw [State.read_write] at readValue
  split at readValue
  · obtain rfl := Option.some.inj readValue
    exact written
  · next different =>
      rcases List.mem_cons.mp member with same | rest
      · subst same
        exact absurd rfl different
      · exact ready borrowedId rest value' readValue

/-! ## Owned locals that reach only single-threaded or saturated objects -/

/-- A non-final decrement leaves a count single-threaded exactly when it was. -/
theorem RefCount.decrementNonfinal_singleThreaded {current next : RefCount}
    (decrement : current.decrementNonfinal = some next) :
    (∃ references, next = .singleThreaded references) ↔
      ∃ references, current = .singleThreaded references := by
  rcases current with _ | (_ | _ | references) | (_ | _ | references) | _ <;>
    simp only [RefCount.decrementNonfinal, Option.some.injEq, reduceCtorEq] at decrement <;>
    subst decrement <;> simp

/-- A non-final decrement leaves a count single-threaded or saturated exactly when it was. -/
theorem RefCount.decrementNonfinal_singleOrStuck {current next : RefCount}
    (decrement : current.decrementNonfinal = some next) :
    next.SingleOrStuck ↔ current.SingleOrStuck := by
  rcases current with _ | (_ | _ | references) | (_ | _ | references) | _ <;>
    simp only [RefCount.decrementNonfinal, Option.some.injEq, reduceCtorEq] at decrement <;>
    subst decrement <;> simp [RefCount.SingleOrStuck]

/--
`later.ShapesWith counts state`: every object of `later` is, at the same address, an object of
`state` with the same payload whose count meets `counts` exactly when that one's does. A release
keeps them when a non-final decrement keeps `counts` (`SynchronousRelease.shapesWith`), an
increment when it keeps `counts` at the incremented object (`Increment.shapesWith`).
-/
def State.ShapesWith (counts : RefCount → Prop) (later state : State) : Prop :=
  ∀ address object', later.heap address = some object' →
    ∃ object, state.heap address = some object ∧ object'.payload = object.payload ∧
      (counts object'.header.references ↔ counts object.header.references)

/--
`later.ShapesOf state`: the shapes of single-threaded or saturated counts
(`State.ShapesWith RefCount.SingleOrStuck`): every object of `later` is, at the same address, an
object of `state` with the same payload that is single-threaded or saturated exactly when that one
is. Every release and every increment of an object whose count keeps its kind
(`RefCount.KeepsKind`) keeps the shapes (`SynchronousRelease.shapesOf`, `Increment.shapesOf`), so
the paths of `Reaches` in `later` are paths in `state` (`ReachesWith.of_shapesOf`).
-/
def State.ShapesOf (later state : State) : Prop :=
  later.ShapesWith RefCount.SingleOrStuck state

/-- Every state keeps its own shapes. -/
theorem State.ShapesWith.refl (counts : RefCount → Prop) (state : State) :
    state.ShapesWith counts state :=
  fun _ object lookup => ⟨object, lookup, rfl, Iff.rfl⟩

/-- Kept shapes compose. -/
theorem State.ShapesWith.trans {counts : RefCount → Prop} {first second third : State}
    (outer : third.ShapesWith counts second) (inner : second.ShapesWith counts first) :
    third.ShapesWith counts first := by
  intro address object'' lookup
  obtain ⟨object', lookup', payload', single'⟩ := outer address object'' lookup
  obtain ⟨object, lookup0, payload, single⟩ := inner address object' lookup'
  exact ⟨object, lookup0, payload'.trans payload, single'.trans single⟩

/-- Replacing an object by one with the same payload whose count meets `counts` exactly when the
old one's does keeps the shapes. -/
theorem State.ShapesWith.replaceObject {counts : RefCount → Prop} {state : State}
    {address : Address} {object replacement : HeapObject}
    (lookup : state.heap address = some object) (payload : replacement.payload = object.payload)
    (single : counts replacement.header.references ↔ counts object.header.references) :
    (state.replaceObject address replacement).ShapesWith counts state := by
  intro candidate found foundLookup
  by_cases same : candidate = address
  · subst same
    simp only [State.replaceObject, Heap.insert_self, Option.some.injEq] at foundLookup
    subst foundLookup
    exact ⟨object, lookup, payload, single⟩
  · exact ⟨found, by simpa [State.replaceObject, Heap.insert, same] using foundLookup, rfl,
      Iff.rfl⟩

/-- Every release step keeps the shapes of the counts that a non-final decrement keeps: a
non-final decrement keeps the payload, a final one erases the object. -/
theorem SynchronousReleaseStep.shapesWith {counts : RefCount → Prop}
    {worklist worklist' : List Value} {state state' : State}
    (step : SynchronousReleaseStep worklist state worklist' state')
    (kept : ∀ current next, current.decrementNonfinal = some next →
      (counts next ↔ counts current)) : state'.ShapesWith counts state := by
  cases step with
  | tagged | uncounted => exact .refl _ _
  | nonfinal lookup decrement =>
      exact State.ShapesWith.replaceObject lookup rfl (kept _ _ decrement)
  | final =>
      intro address object' lookup
      exact ⟨object', (State.eraseObject_heap_some lookup).2, rfl, Iff.rfl⟩

/-- Every release keeps the shapes of the counts that a non-final decrement keeps. -/
theorem SynchronousRelease.shapesWith {counts : RefCount → Prop}
    {worklist worklist' : List Value} {state state' : State}
    (release : SynchronousRelease worklist state worklist' state')
    (kept : ∀ current next, current.decrementNonfinal = some next →
      (counts next ↔ counts current)) : state'.ShapesWith counts state := by
  induction release with
  | refl => exact .refl _ _
  | tail step _ rest => exact rest.trans (step.shapesWith kept)

/-- Every state keeps its own shapes. -/
theorem State.ShapesOf.refl (state : State) : state.ShapesOf state :=
  State.ShapesWith.refl _ state

/-- Kept shapes compose. -/
theorem State.ShapesOf.trans {first second third : State} (outer : third.ShapesOf second)
    (inner : second.ShapesOf first) : third.ShapesOf first :=
  State.ShapesWith.trans outer inner

/-- Replacing an object by one with the same payload that is single-threaded or saturated exactly
when it was keeps the shapes. -/
theorem State.ShapesOf.replaceObject {state : State} {address : Address}
    {object replacement : HeapObject} (lookup : state.heap address = some object)
    (payload : replacement.payload = object.payload)
    (single : replacement.header.references.SingleOrStuck ↔
      object.header.references.SingleOrStuck) :
    (state.replaceObject address replacement).ShapesOf state :=
  State.ShapesWith.replaceObject lookup payload single

/-- Every release step keeps the shapes: a non-final decrement keeps the payload and the kind of
the count, a final one erases the object. -/
theorem SynchronousReleaseStep.shapesOf {worklist worklist' : List Value} {state state' : State}
    (step : SynchronousReleaseStep worklist state worklist' state') : state'.ShapesOf state :=
  step.shapesWith (counts := RefCount.SingleOrStuck) fun _ _ =>
    RefCount.decrementNonfinal_singleOrStuck

/-- Every release keeps the shapes. -/
theorem SynchronousRelease.shapesOf {worklist worklist' : List Value} {state state' : State}
    (release : SynchronousRelease worklist state worklist' state') : state'.ShapesOf state :=
  release.shapesWith (counts := RefCount.SingleOrStuck) fun _ _ =>
    RefCount.decrementNonfinal_singleOrStuck

/-- An increment with room below the saturation bound leaves a count single-threaded exactly
when it was. -/
theorem RefCount.increment_singleThreaded {current : RefCount} {count : Nat}
    (room : ∀ references, current = .singleThreaded references → references + count < 2 ^ 31) :
    (∃ references, current.increment count = .singleThreaded references) ↔
      ∃ references, current = .singleThreaded references := by
  rcases current with _ | current | current | _
  · simp [RefCount.increment]
  · simp [RefCount.increment, room current rfl]
  · simp only [RefCount.increment]
    split <;> simp
  · simp [RefCount.increment]

/-- `references.KeepsKind count`: an increment by `count` leaves `references` single-threaded or
saturated exactly when it was (`RefCount.increment_singleOrStuck`). The count is uncounted,
single-threaded or saturated, or multi-threaded with room for `count` below the saturation bound
`0x60000000`, so that it stays multi-threaded. -/
abbrev RefCount.KeepsKind (references : RefCount) (count : Nat) : Prop :=
  (references = .uncounted ∨ references.SingleOrStuck) ∨
    ∃ current, references = .multiThreaded current ∧ current + count < 0x60000000

/-- Room for a larger increment is room for a smaller one. -/
theorem RefCount.KeepsKind.mono {references : RefCount} {count more : Nat}
    (keeps : references.KeepsKind more) (le : count ≤ more) : references.KeepsKind count :=
  keeps.imp_right fun ⟨current, same, room⟩ => ⟨current, same, by omega⟩

/-- An increment by `count` of a count with room for `count + rest` leaves room for `rest`. -/
theorem RefCount.KeepsKind.increment {references : RefCount} {count rest : Nat}
    (keeps : references.KeepsKind (count + rest)) :
    (references.increment count).KeepsKind rest := by
  rcases keeps with (rfl | held) | ⟨current, rfl, room⟩
  · exact .inl (.inl rfl)
  · exact .inl (.inr (held.increment count))
  · refine .inr ⟨current + count, ?_, by omega⟩
    simp only [RefCount.increment, show current + count < 0x60000000 by omega, ↓reduceIte]

/-- An increment leaves a count single-threaded or saturated exactly when it was, at every count
that keeps its kind (`RefCount.KeepsKind`): a single-threaded count without room saturates, a
multi-threaded one with room stays multi-threaded. -/
theorem RefCount.increment_singleOrStuck {current : RefCount} {count : Nat}
    (counted : current.KeepsKind count) :
    (current.increment count).SingleOrStuck ↔ current.SingleOrStuck := by
  rcases counted with (rfl | held) | ⟨current, rfl, room⟩
  · simp [RefCount.increment, RefCount.SingleOrStuck]
  · exact iff_of_true (held.increment count) held
  · simp [RefCount.increment, room, RefCount.SingleOrStuck]

/-- A nonpersistent increment keeps the shapes of the counts that it keeps at the incremented
object. -/
theorem Increment.shapesWith {counts : RefCount → Prop} {value : Value} {count : Nat}
    {check : Bool} {state later : State} (step : Increment value count check false state later)
    (kept : ∀ address object, value = .heap address → state.heap address = some object →
      (counts (object.header.references.increment count) ↔ counts object.header.references)) :
    later.ShapesWith counts state := by
  cases step with
  | taggedChecked => exact .refl _ _
  | heap lookup => exact State.ShapesWith.replaceObject lookup rfl (kept _ _ rfl lookup)

/-- A nonpersistent increment of an object whose count keeps its kind keeps the shapes. -/
theorem Increment.shapesOf {value : Value} {count : Nat} {check : Bool} {state later : State}
    (step : Increment value count check false state later)
    (counted : ∀ address object, value = .heap address → state.heap address = some object →
      object.header.references.KeepsKind count) :
    later.ShapesOf state :=
  step.shapesWith (counts := RefCount.SingleOrStuck) fun address object same lookup =>
    RefCount.increment_singleOrStuck (counted address object same lookup)

/-- The shapes of single-threaded counts carry a heap of single-threaded objects over. -/
theorem State.SingleThreadedHeap.of_shapesWith {state later : State}
    (single : state.SingleThreadedHeap)
    (shapes : later.ShapesWith (∃ references, · = .singleThreaded references) state) :
    later.SingleThreadedHeap := fun address object' lookup' =>
  have ⟨_, lookup, _, kind⟩ := shapes address object' lookup'
  kind.mpr (single _ _ lookup)

/-- Every step of `SynchronousReleaseStep` keeps every object single-threaded: a non-final
decrement lowers a single-threaded count, a final one erases the object. -/
theorem SynchronousReleaseStep.singleThreadedHeap {worklist worklist' : List Value}
    {state state' : State} (step : SynchronousReleaseStep worklist state worklist' state')
    (single : state.SingleThreadedHeap) : state'.SingleThreadedHeap :=
  single.of_shapesWith (step.shapesWith fun _ _ => RefCount.decrementNonfinal_singleThreaded)

/-- Every `SynchronousRelease` keeps every object single-threaded. -/
theorem SynchronousRelease.singleThreadedHeap {worklist worklist' : List Value}
    {state state' : State} (release : SynchronousRelease worklist state worklist' state')
    (single : state.SingleThreadedHeap) : state'.SingleThreadedHeap :=
  single.of_shapesWith (release.shapesWith fun _ _ => RefCount.decrementNonfinal_singleThreaded)

/-- A nonpersistent increment with room below the saturation bound keeps every object
single-threaded. -/
theorem Increment.singleThreadedHeap {value : Value} {count : Nat} {check : Bool}
    {state later : State} (step : Increment value count check false state later)
    (single : state.SingleThreadedHeap)
    (room : ∀ address object references, value = .heap address →
      state.heap address = some object →
        object.header.references = .singleThreaded references → references + count < 2 ^ 31) :
    later.SingleThreadedHeap :=
  single.of_shapesWith (step.shapesWith fun address object same lookup =>
    RefCount.increment_singleThreaded (room address object · same lookup))

/-- A path in a state that keeps the shapes of `state` is a path in `state`. -/
theorem ReachesWith.of_shapesOf {arrays : Bool} {state later : State} {worklist : List Value}
    {address : Address} (shapes : later.ShapesOf state)
    (reaches : ReachesWith arrays later worklist address) :
    ReachesWith arrays state worklist address := by
  induction reaches with
  | root member => exact .root member
  | field _ lookup single payload member reaches =>
      obtain ⟨object, lookup0, payload0, single0⟩ := shapes _ _ lookup
      exact .field reaches lookup0 (single0.mp single) (payload0.symm.trans payload) member
  | closureField _ lookup single payload member reaches =>
      obtain ⟨object, lookup0, payload0, single0⟩ := shapes _ _ lookup
      exact .closureField reaches lookup0 (single0.mp single) (payload0.symm.trans payload) member
  | arrayElement flag _ lookup single payload member reaches =>
      obtain ⟨object, lookup0, payload0, single0⟩ := shapes _ _ lookup
      exact .arrayElement flag reaches lookup0 (single0.mp single) (payload0.symm.trans payload)
        member

/-- `OwnedCounts counts owned state`: every object that the owned locals reach is allocated and its
count meets `counts`. -/
def OwnedCounts (counts : RefCount → Prop) (owned : List Lean.FVarId) (state : State) : Prop :=
  ∀ address, Reaches state (owned.filterMap state.read) address →
    ∃ object, state.heap address = some object ∧ counts object.header.references

/-- `OwnedSingleOrStuck owned state`: every object that the owned locals reach is allocated and
single-threaded or saturated (`OwnedCounts RefCount.SingleOrStuck`), so that a projection or an
increment of an owned or borrowed local finds such an object, also on a heap with uncounted
objects. -/
def OwnedSingleOrStuck (owned : List Lean.FVarId) (state : State) : Prop :=
  OwnedCounts RefCount.SingleOrStuck owned state

/-- `OwnedSingleThreaded owned state`: every object that the owned locals reach is allocated and
single-threaded (`OwnedCounts`), so that a projection or an increment of an owned or borrowed local
finds a single-threaded object, also on a heap with uncounted objects. -/
def OwnedSingleThreaded (owned : List Lean.FVarId) (state : State) : Prop :=
  OwnedCounts (∃ references, · = .singleThreaded references) owned state

/-- The owned locals of `OwnedLocalsReady` reach only single-threaded or saturated objects. -/
theorem OwnedLocalsReady.ownedSingleOrStuck {owned borrowed : List Lean.FVarId} {state : State}
    (ready : OwnedLocalsReady owned borrowed state) : OwnedSingleOrStuck owned state := by
  intro address reaches
  obtain ⟨object, lookup, _⟩ := ready.1 address reaches
  exact ⟨object, lookup, ready.2.2.1 address object lookup⟩

/-- On a single-threaded heap the owned locals of `OwnedLocalsReady` reach only single-threaded
objects. -/
theorem OwnedLocalsReady.ownedSingleThreaded {owned borrowed : List Lean.FVarId} {state : State}
    (ready : OwnedLocalsReady owned borrowed state) (strict : state.SingleThreadedHeap) :
    OwnedSingleThreaded owned state := by
  intro address reaches
  obtain ⟨object, lookup, _⟩ := ready.1 address reaches
  exact ⟨object, lookup, strict address object lookup⟩

/-- `OwnedCounts` carries over to a state that keeps the shapes of `counts`, for counts that are
single-threaded or saturated and locals `owned'` that are `LocalsReady` there and whose heap values
the old owned locals reach: a path of `later` from `owned'` is a path of `state` from `owned`, since
each object it passes is one that the old owned locals reach, so one whose count meets `counts`. -/
theorem OwnedCounts.of_shapesOf {counts : RefCount → Prop}
    (kind : ∀ references, counts references → references.SingleOrStuck)
    {owned owned' : List Lean.FVarId} {state later : State}
    (single : OwnedCounts counts owned state) (shapes : later.ShapesWith counts state)
    (ready : LocalsReady later owned')
    (roots : ∀ address, Value.heap address ∈ owned'.filterMap later.read →
      Reaches state (owned.filterMap state.read) address) :
    OwnedCounts counts owned' later := by
  have counted : ∀ {holder object}, Reaches state (owned.filterMap state.read) holder →
      state.heap holder = some object → counts object.header.references := by
    intro holder object reaches lookup
    obtain ⟨found, foundLookup, counted⟩ := single holder reaches
    obtain rfl : found = object := Option.some.inj (foundLookup.symm.trans lookup)
    exact counted
  have paths : ∀ {address}, Reaches later (owned'.filterMap later.read) address →
      Reaches state (owned.filterMap state.read) address := by
    intro address reaches
    induction reaches with
    | root member => exact roots _ member
    | field _ lookup _ payload member reaches =>
        obtain ⟨object, lookup0, payload0, _⟩ := shapes _ _ lookup
        exact .field reaches lookup0 (kind _ (counted reaches lookup0))
          (payload0.symm.trans payload) member
    | closureField _ lookup _ payload member reaches =>
        obtain ⟨object, lookup0, payload0, _⟩ := shapes _ _ lookup
        exact .closureField reaches lookup0 (kind _ (counted reaches lookup0))
          (payload0.symm.trans payload) member
    | arrayElement flag => cases flag
  intro address reaches
  obtain ⟨object', lookup', _⟩ := ready address reaches
  obtain ⟨object, lookup, _, kept⟩ := shapes address object' lookup'
  exact ⟨object', lookup', kept.mpr (counted (paths reaches) lookup)⟩

/-- `OwnedSingleOrStuck` carries over to a state that keeps the shapes, for locals `owned'`
that are `LocalsReady` there and whose heap values the old owned locals reach. -/
theorem OwnedSingleOrStuck.of_shapesOf {owned owned' : List Lean.FVarId} {state later : State}
    (single : OwnedSingleOrStuck owned state) (shapes : later.ShapesOf state)
    (ready : LocalsReady later owned')
    (roots : ∀ address, Value.heap address ∈ owned'.filterMap later.read →
      Reaches state (owned.filterMap state.read) address) :
    OwnedSingleOrStuck owned' later :=
  OwnedCounts.of_shapesOf (fun _ => id) single shapes ready roots

/-- `OwnedSingleThreaded` carries over to a state that keeps the shapes of single-threaded counts,
for locals `owned'` that are `LocalsReady` there and whose heap values the old owned locals
reach. -/
theorem OwnedSingleThreaded.of_shapesOf {owned owned' : List Lean.FVarId} {state later : State}
    (single : OwnedSingleThreaded owned state)
    (shapes : later.ShapesWith (∃ references, · = .singleThreaded references) state)
    (ready : LocalsReady later owned')
    (roots : ∀ address, Value.heap address ∈ owned'.filterMap later.read →
      Reaches state (owned.filterMap state.read) address) :
    OwnedSingleThreaded owned' later :=
  OwnedCounts.of_shapesOf (fun _ held => .inr held) single shapes ready roots

/-- The release of the owned local heading the owned locals keeps the others reaching only
objects whose counts meet `counts`, for single-threaded or saturated counts that a non-final
decrement keeps. -/
theorem OwnedCounts.release {counts : RefCount → Prop}
    (kind : ∀ references, counts references → references.SingleOrStuck)
    (kept : ∀ current next, current.decrementNonfinal = some next →
      (counts next ↔ counts current))
    {owned : List Lean.FVarId} {state later : State} {objectId : Lean.FVarId} {value : Value}
    (single : OwnedCounts counts (objectId :: owned) state)
    (ready : LocalsReady state (objectId :: owned)) (bounded : state.HeapBelowNext)
    (read : state.read objectId = some value)
    (release : SynchronousRelease [value] state [] later) :
    OwnedCounts counts owned later :=
  OwnedCounts.of_shapesOf kind single (release.shapesWith kept)
    (ready.release bounded read release)
    fun address member => .root (by
      obtain ⟨local_, inOwned, localRead⟩ := List.mem_filterMap.mp member
      exact List.mem_filterMap.mpr ⟨local_, List.mem_cons_of_mem _ inOwned,
        by rwa [release.preserves_read] at localRead⟩)

/-- The release of the owned local heading the owned locals keeps the others reaching only
single-threaded or saturated objects. -/
theorem OwnedSingleOrStuck.release {owned : List Lean.FVarId} {state later : State}
    {objectId : Lean.FVarId} {value : Value}
    (single : OwnedSingleOrStuck (objectId :: owned) state)
    (ready : LocalsReady state (objectId :: owned)) (bounded : state.HeapBelowNext)
    (read : state.read objectId = some value)
    (release : SynchronousRelease [value] state [] later) :
    OwnedSingleOrStuck owned later :=
  OwnedCounts.release (fun _ => id) (fun _ _ => RefCount.decrementNonfinal_singleOrStuck) single
    ready bounded read release

/-- The release of the owned local heading the owned locals keeps the others reaching only
single-threaded objects. -/
theorem OwnedSingleThreaded.release {owned : List Lean.FVarId} {state later : State}
    {objectId : Lean.FVarId} {value : Value}
    (single : OwnedSingleThreaded (objectId :: owned) state)
    (ready : LocalsReady state (objectId :: owned)) (bounded : state.HeapBelowNext)
    (read : state.read objectId = some value)
    (release : SynchronousRelease [value] state [] later) :
    OwnedSingleThreaded owned later :=
  OwnedCounts.release (fun _ held => .inr held)
    (fun _ _ => RefCount.decrementNonfinal_singleThreaded) single ready bounded read release

/-- A write of a local that is not an owned local keeps `OwnedCounts`. -/
theorem OwnedCounts.write {counts : RefCount → Prop} {owned : List Lean.FVarId} {state : State}
    {writtenId : Lean.FVarId} {value : Value} (single : OwnedCounts counts owned state)
    (fresh : ∀ other ∈ owned, other.name ≠ writtenId.name) :
    OwnedCounts counts owned (state.write writtenId value) := by
  intro address reaches
  rw [State.filterMap_read_write fresh] at reaches
  exact single address (ReachesWith.of_heap_eq (state' := state.write writtenId value) rfl reaches)

/-- A write of a local that is not an owned local keeps `OwnedSingleOrStuck`. -/
theorem OwnedSingleOrStuck.write {owned : List Lean.FVarId} {state : State}
    {writtenId : Lean.FVarId} {value : Value} (single : OwnedSingleOrStuck owned state)
    (fresh : ∀ other ∈ owned, other.name ≠ writtenId.name) :
    OwnedSingleOrStuck owned (state.write writtenId value) :=
  OwnedCounts.write single fresh

/-- A write of a local that is not an owned local keeps `OwnedSingleThreaded`. -/
theorem OwnedSingleThreaded.write {owned : List Lean.FVarId} {state : State}
    {writtenId : Lean.FVarId} {value : Value} (single : OwnedSingleThreaded owned state)
    (fresh : ∀ other ∈ owned, other.name ≠ writtenId.name) :
    OwnedSingleThreaded owned (state.write writtenId value) :=
  OwnedCounts.write single fresh

/-- An increment of a value that the owned locals reach keeps `OwnedCounts`, with `count` more
occurrences of the incremented local, for counts that are single-threaded or saturated and that
the increment keeps at the incremented object. -/
theorem OwnedCounts.increment {counts : RefCount → Prop}
    (kind : ∀ references, counts references → references.SingleOrStuck)
    {owned : List Lean.FVarId} {state later : State}
    {objectId : Lean.FVarId} {value : Value} {count : Nat} {check : Bool}
    (kept : ∀ address object, value = .heap address → state.heap address = some object →
      counts object.header.references →
        (counts (object.header.references.increment count) ↔ counts object.header.references))
    (single : OwnedCounts counts owned state) (read : state.read objectId = some value)
    (reached : ∀ address, value = .heap address →
      Reaches state (owned.filterMap state.read) address)
    (step : Increment value count check false state later)
    (ready : LocalsReady later (List.replicate count objectId ++ owned)) :
    OwnedCounts counts (List.replicate count objectId ++ owned) later := by
  have reads : later.read = state.read :=
    funext (Increment.preserves_read _ _ _ _ _ _ step)
  have counted : ∀ address object, value = .heap address → state.heap address = some object →
      counts object.header.references := fun address object same lookup => by
    obtain ⟨found, foundLookup, counted⟩ := single address (reached address same)
    obtain rfl := Option.some.inj (foundLookup.symm.trans lookup)
    exact counted
  refine OwnedCounts.of_shapesOf kind single
    (step.shapesWith fun address object same lookup =>
      kept address object same lookup (counted address object same lookup))
    ready fun address member => ?_
  rw [reads, List.filterMap_append, List.filterMap_replicate_of_some read] at member
  rcases List.mem_append.mp member with copy | inOwned
  · exact reached address (List.mem_replicate.mp copy).2.symm
  · exact .root inOwned

/-- An increment of a value that the owned locals reach keeps `OwnedSingleOrStuck`, with `count`
more occurrences of the incremented local. -/
theorem OwnedSingleOrStuck.increment {owned : List Lean.FVarId} {state later : State}
    {objectId : Lean.FVarId} {value : Value} {count : Nat} {check : Bool}
    (single : OwnedSingleOrStuck owned state) (read : state.read objectId = some value)
    (reached : ∀ address, value = .heap address →
      Reaches state (owned.filterMap state.read) address)
    (step : Increment value count check false state later)
    (ready : LocalsReady later (List.replicate count objectId ++ owned)) :
    OwnedSingleOrStuck (List.replicate count objectId ++ owned) later :=
  OwnedCounts.increment (fun _ => id) (fun _ _ _ _ held => iff_of_true (held.increment count) held)
    single read reached step ready

/-- An increment with room of a value that the owned locals reach keeps `OwnedSingleThreaded`,
with `count` more occurrences of the incremented local. -/
theorem OwnedSingleThreaded.increment {owned : List Lean.FVarId} {state later : State}
    {objectId : Lean.FVarId} {value : Value} {count : Nat} {check : Bool}
    (single : OwnedSingleThreaded owned state) (read : state.read objectId = some value)
    (reached : ∀ address, value = .heap address →
      Reaches state (owned.filterMap state.read) address)
    (room : ∀ address object references, value = .heap address →
      state.heap address = some object →
        object.header.references = .singleThreaded references → references + count < 2 ^ 31)
    (step : Increment value count check false state later)
    (ready : LocalsReady later (List.replicate count objectId ++ owned)) :
    OwnedSingleThreaded (List.replicate count objectId ++ owned) later :=
  OwnedCounts.increment (fun _ held => .inr held)
    (fun address object same lookup _ =>
      RefCount.increment_singleThreaded (room address object · same lookup))
    single read reached step ready

/-- What a worklist headed by a new constructor reaches after its allocation: the new object, or
what its fields and the rest of the worklist reach before it. -/
theorem ReachesWith.of_allocateConstructor {state : State} {worklist objectFields : List Value}
    {info : Lean.Compiler.LCNF.CtorInfo} {target : Address}
    (reaches : Reaches (state.allocateConstructor info objectFields).1
      (.heap state.next :: worklist) target) :
    target = state.next ∨ Reaches state (objectFields ++ worklist) target := by
  induction reaches with
  | root member =>
      rcases List.mem_cons.mp member with same | rest
      · exact .inl (Value.heap.inj same)
      · exact .inr (.root (List.mem_append_right _ rest))
  | @field holder _ object _ _ _ _ lookup single payload member previous =>
      by_cases same : holder = state.next
      · subst same
        rw [State.allocateConstructor_lookup, Option.some.injEq] at lookup
        subst lookup
        simp only [HeapObject.initialConstructor, Payload.constructor.injEq] at payload
        rw [← payload.1] at member
        exact .inr (.root (List.mem_append_left _ member))
      · rcases previous with equal | reached
        · exact absurd equal same
        · have lookup0 : state.heap holder = some object := by
            simpa [State.allocateConstructor, State.allocate, Heap.insert, same] using lookup
          exact .inr (.field reached lookup0 single payload member)
  | @closureField holder _ object _ _ _ _ lookup single payload member previous =>
      by_cases same : holder = state.next
      · subst same
        rw [State.allocateConstructor_lookup, Option.some.injEq] at lookup
        subst lookup
        simp [HeapObject.initialConstructor] at payload
      · rcases previous with equal | reached
        · exact absurd equal same
        · have lookup0 : state.heap holder = some object := by
            simpa [State.allocateConstructor, State.allocate, Heap.insert, same] using lookup
          exact .inr (.closureField reached lookup0 single payload member)
  | arrayElement flag => cases flag

/-- A constructor allocation keeps `OwnedCounts` for counts that a count of 1 meets: the new
object has count 1 and the objects it reaches through its fields, the owned arguments, are
kept. -/
theorem OwnedCounts.allocateConstructor {counts : RefCount → Prop}
    (one : counts (.singleThreaded 1)) {arguments owned : List Lean.FVarId}
    {state : State} {objectFields : List Value} {info : Lean.Compiler.LCNF.CtorInfo}
    {objectId : Lean.FVarId} (single : OwnedCounts counts (arguments ++ owned) state)
    (bounded : state.HeapBelowNext)
    (values : arguments.filterMap state.read = objectFields)
    (fresh : ∀ other ∈ owned, other.name ≠ objectId.name) :
    OwnedCounts counts (objectId :: owned)
      ((state.allocateConstructor info objectFields).1.write objectId
        (state.allocateConstructor info objectFields).2) := by
  intro address reaches
  have head :
      ((state.allocateConstructor info objectFields).1.write objectId
          (state.allocateConstructor info objectFields).2).read objectId =
        some (.heap state.next) := by
    simp [State.read_write, State.allocateConstructor]
  have reads : (state.allocateConstructor info objectFields).1.read = state.read :=
    funext (State.read_allocateConstructor state info objectFields)
  rw [List.filterMap_cons_some head, State.filterMap_read_write fresh, reads] at reaches
  have before : Reaches (state.allocateConstructor info objectFields).1
      (.heap state.next :: owned.filterMap state.read) address :=
    ReachesWith.of_heap_eq (State.write_heap _ _ _) reaches
  rcases ReachesWith.of_allocateConstructor before with same | reached
  · subst same
    exact ⟨_, State.allocateConstructor_lookup .., one⟩
  · rw [← values, ← List.filterMap_append] at reached
    obtain ⟨object, lookup, counted⟩ := single address reached
    have different : address ≠ state.next := Nat.ne_of_lt (bounded _ _ lookup)
    exact ⟨object, by
      simpa [State.allocateConstructor, State.allocate, Heap.insert, different] using lookup,
      counted⟩

/-- A constructor allocation keeps `OwnedSingleOrStuck`: the new object has count 1 and the
objects it reaches through its fields, the owned arguments, are kept. -/
theorem OwnedSingleOrStuck.allocateConstructor {arguments owned : List Lean.FVarId}
    {state : State} {objectFields : List Value} {info : Lean.Compiler.LCNF.CtorInfo}
    {objectId : Lean.FVarId} (single : OwnedSingleOrStuck (arguments ++ owned) state)
    (bounded : state.HeapBelowNext)
    (values : arguments.filterMap state.read = objectFields)
    (fresh : ∀ other ∈ owned, other.name ≠ objectId.name) :
    OwnedSingleOrStuck (objectId :: owned)
      ((state.allocateConstructor info objectFields).1.write objectId
        (state.allocateConstructor info objectFields).2) :=
  OwnedCounts.allocateConstructor (counts := RefCount.SingleOrStuck) (.inr ⟨1, rfl⟩) single
    bounded values fresh

/-- A constructor allocation keeps `OwnedSingleThreaded`: the new object has count 1 and the
objects it reaches through its fields, the owned arguments, are kept. -/
theorem OwnedSingleThreaded.allocateConstructor {arguments owned : List Lean.FVarId}
    {state : State} {objectFields : List Value} {info : Lean.Compiler.LCNF.CtorInfo}
    {objectId : Lean.FVarId} (single : OwnedSingleThreaded (arguments ++ owned) state)
    (bounded : state.HeapBelowNext)
    (values : arguments.filterMap state.read = objectFields)
    (fresh : ∀ other ∈ owned, other.name ≠ objectId.name) :
    OwnedSingleThreaded (objectId :: owned)
      ((state.allocateConstructor info objectFields).1.write objectId
        (state.allocateConstructor info objectFields).2) :=
  OwnedCounts.allocateConstructor (counts := (∃ references, · = .singleThreaded references))
    ⟨1, rfl⟩ single bounded values fresh

/-! ## Owned locals beside persistent locals -/

/-- A persistent value stays persistent in a state that keeps every uncounted object
uncounted. -/
theorem State.Persistent.of_keeps {state later : State} {value : Value}
    (persistent : state.Persistent value)
    (keeps : ∀ address object, state.heap address = some object →
      object.header.references = .uncounted →
        ∃ object', later.heap address = some object' ∧ object'.header.references = .uncounted) :
    later.Persistent value := fun address equal =>
  have ⟨object, lookup, uncounted⟩ := persistent address equal
  keeps address object lookup uncounted

/-- The allocation of a constructor on a heap below its frontier keeps every uncounted object
uncounted: it writes only the frontier address. -/
theorem State.allocateConstructor_keepsUncounted {state : State}
    {info : Lean.Compiler.LCNF.CtorInfo} {objectFields : List Value}
    (bounded : state.HeapBelowNext) :
    ∀ address object, state.heap address = some object →
      object.header.references = .uncounted →
        ∃ object', (state.allocateConstructor info objectFields).1.heap address = some object' ∧
          object'.header.references = .uncounted := fun address object lookup uncounted =>
  ⟨object, by
    simpa [State.allocateConstructor, State.allocate, Heap.insert,
      Nat.ne_of_lt (bounded _ _ lookup)] using lookup, uncounted⟩

/-- `PersistentLocals` carries over to a state that reads the persistent locals as before and
keeps every uncounted object uncounted (`State.Persistent.of_keeps`). -/
theorem PersistentLocals.of_keeps {state later : State} {persistent : List Lean.FVarId}
    (ready : PersistentLocals state persistent)
    (reads : ∀ persistentId ∈ persistent, later.read persistentId = state.read persistentId)
    (keeps : ∀ address object, state.heap address = some object →
      object.header.references = .uncounted →
        ∃ object', later.heap address = some object' ∧ object'.header.references = .uncounted) :
    PersistentLocals later persistent := by
  intro persistentId member value read
  rw [reads persistentId member] at read
  exact (ready persistentId member value read).of_keeps keeps

/-- A write of a local that is not a persistent local keeps `PersistentLocals`. -/
theorem PersistentLocals.write_fresh {state : State} {persistent : List Lean.FVarId}
    {writtenId : Lean.FVarId} {value : Value} (ready : PersistentLocals state persistent)
    (fresh : ∀ other ∈ persistent, other.name ≠ writtenId.name) :
    PersistentLocals (state.write writtenId value) persistent :=
  ready.of_keeps (fun persistentId member => State.read_write_of_name_ne _ _ _ _
    (fresh persistentId member)) fun _ object lookup uncounted => ⟨object, lookup, uncounted⟩

/-- An increment keeps every uncounted object uncounted (`RefCount.increment` keeps
`.uncounted`). -/
theorem Increment.keepsUncounted {value : Value} {count : Nat} {check isPersistent : Bool}
    {state later : State} (step : Increment value count check isPersistent state later) :
    ∀ address object, state.heap address = some object →
      object.header.references = .uncounted →
        ∃ object', later.heap address = some object' ∧
          object'.header.references = .uncounted := by
  intro address object lookup uncounted
  cases step with
  | persistent | taggedChecked => exact ⟨object, lookup, uncounted⟩
  | @heap found incremented _ _ _ foundLookup =>
      by_cases same : address = incremented
      · subst same
        obtain rfl := Option.some.inj (foundLookup.symm.trans lookup)
        refine ⟨found.withReferences (found.header.references.increment count),
          by simp [State.replaceObject], ?_⟩
        simp [HeapObject.withReferences, uncounted, RefCount.increment]
      · exact ⟨object, by simpa [State.replaceObject, Heap.insert, same] using lookup,
          uncounted⟩

/-- A nonpersistent increment keeps a counted heap: without room it saturates the count. -/
theorem Increment.countedHeap {value : Value} {count : Nat} {check : Bool}
    {state later : State} (step : Increment value count check false state later)
    (counted : state.CountedHeap) : later.CountedHeap := by
  cases step with
  | taggedChecked => exact counted
  | heap lookup =>
      apply counted.replaceObject
      show RefCount.increment _ count = _ ∨ (RefCount.increment _ count).SingleOrStuck
      rcases counted _ _ lookup with uncounted | held
      · rw [uncounted]
        exact .inl rfl
      · exact .inr (held.increment count)

/--
`OwnedPersistentReady owned borrowed persistent state`: `OwnedLocalsReady owned borrowed state`
with `State.SingleOrStuckHeap` relaxed to `State.CountedHeap`, so that uncounted objects such as
closed terms may be allocated, the locals `persistent` reading persistent values
(`PersistentLocals`), and the objects that the owned locals reach single-threaded or saturated
(`OwnedSingleOrStuck`). An `OwnedLocalsReady` state is one with no persistent local
(`OwnedPersistentReady.of_ownedLocalsReady`). Every step of a counted run keeps it: `release`,
`closedRead`, `perm`, `increment`, `projection`, `write`, `allocateConstructor`.
-/
def OwnedPersistentReady (owned borrowed persistent : List Lean.FVarId) (state : State) : Prop :=
  LocalsReady state owned ∧ state.HeapBelowNext ∧ state.CountedHeap ∧ state.FieldsBelowNext ∧
    (∀ borrowedId ∈ borrowed, ∀ address, state.read borrowedId = some (.heap address) →
      Reaches state (owned.filterMap state.read) address) ∧
    PersistentLocals state persistent ∧ OwnedSingleOrStuck owned state

/-- An `OwnedLocalsReady` state is `OwnedPersistentReady` with no persistent local. -/
theorem OwnedPersistentReady.of_ownedLocalsReady {owned borrowed : List Lean.FVarId}
    {state : State} (ready : OwnedLocalsReady owned borrowed state) :
    OwnedPersistentReady owned borrowed [] state :=
  ⟨ready.1, ready.2.1, ready.2.2.1.countedHeap, ready.2.2.2.1, ready.2.2.2.2,
    (fun _ member => nomatch member), ready.ownedSingleOrStuck⟩

/--
`CountedArgumentsReady arguments state`: `ArgumentsReady` with the single-threaded heap relaxed to a
counted heap. The values `arguments` form a `ReleaseReady` worklist of `state`, on a heap below its
frontier whose objects are uncounted, single-threaded or saturated (`State.CountedHeap`) and name
only addresses below it, and every object the arguments reach is single-threaded or saturated.
Uncounted objects
(the persistent values of closed terms) may sit anywhere else in the heap. It is the caller-side
entry precondition of a counted run beside persistent values
(`OwnedPersistentReady.of_countedArguments`).
-/
def CountedArgumentsReady (arguments : List Value) (state : State) : Prop :=
  ReleaseReady state arguments ∧ state.HeapBelowNext ∧ state.CountedHeap ∧
    state.FieldsBelowNext ∧
    ∀ address, Reaches state arguments address →
      ∃ object, state.heap address = some object ∧ object.header.references.SingleOrStuck

/-- `ArgumentsReady` arguments are `CountedArgumentsReady`. -/
theorem ArgumentsReady.counted {arguments : List Value} {state : State}
    (ready : ArgumentsReady arguments state) : CountedArgumentsReady arguments state := by
  refine ⟨ready.1, ready.2.1, ready.2.2.1.countedHeap, ready.2.2.2, fun address reaches => ?_⟩
  obtain ⟨object, lookup, _⟩ := ready.1 address reaches
  exact ⟨object, lookup, ready.2.2.1 address object lookup⟩

/-- `CountedArgumentsReady` depends on the state only through its heap and its allocation
frontier. -/
theorem CountedArgumentsReady.of_heap_eq {arguments : List Value} {state state' : State}
    (ready : CountedArgumentsReady arguments state) (heap_eq : state'.heap = state.heap)
    (next_eq : state'.next = state.next) : CountedArgumentsReady arguments state' := by
  obtain ⟨release, below, counted, fields, single⟩ := ready
  refine ⟨release.of_heap_eq heap_eq next_eq, fun address object lookup => ?_,
    fun address object lookup => ?_, fun lookup named => ?_, fun address reaches => ?_⟩
  · rw [heap_eq] at lookup
    rw [next_eq]
    exact below address object lookup
  · rw [heap_eq] at lookup
    exact counted address object lookup
  · rw [heap_eq] at lookup
    rw [next_eq]
    exact fields lookup named
  · rw [heap_eq]
    exact single address (reaches.of_heap_eq heap_eq)

/-- Locals whose values are `CountedArgumentsReady` are `OwnedPersistentReady` with no borrowed and
no persistent local. -/
theorem OwnedPersistentReady.of_countedArguments {owned : List Lean.FVarId} {state : State}
    (ready : CountedArgumentsReady (owned.filterMap state.read) state) :
    OwnedPersistentReady owned [] [] state :=
  ⟨ready.1, ready.2.1, ready.2.2.1, ready.2.2.2.1, (fun _ member => nomatch member),
    (fun _ member => nomatch member), ready.2.2.2.2⟩

/-- An owned or borrowed local that holds a heap object holds one that the owned locals reach. -/
theorem OwnedPersistentReady.reached {owned borrowed persistent : List Lean.FVarId}
    {state : State} {objectId : Lean.FVarId} {address : Address}
    (ready : OwnedPersistentReady owned borrowed persistent state)
    (source : objectId ∈ owned ∨ objectId ∈ borrowed)
    (read : state.read objectId = some (.heap address)) :
    Reaches state (owned.filterMap state.read) address := by
  rcases source with member | member
  · exact .root (List.mem_filterMap.mpr ⟨objectId, member, read⟩)
  · exact ready.2.2.2.2.1 objectId member address read

/-- **The decrement step beside persistent locals.** The release of the owned local heading the
owned locals, for every count of its object, leaves the other owned locals ready, forgets the
borrowed locals, and keeps every persistent local (`LocalsReady.release`,
`SynchronousRelease.countedHeap`, `PersistentLocals.release`, `OwnedSingleOrStuck.release`). -/
theorem OwnedPersistentReady.release {owned borrowed persistent : List Lean.FVarId}
    {state later : State} {objectId : Lean.FVarId} {value : Value}
    (ready : OwnedPersistentReady (objectId :: owned) borrowed persistent state)
    (read : state.read objectId = some value)
    (release : SynchronousRelease [value] state [] later) :
    OwnedPersistentReady owned [] persistent later :=
  ⟨ready.1.release ready.2.1 read release, release.preserves_heapBelowNext ready.2.1,
    release.countedHeap ready.2.2.1, release.fieldsBelowNext ready.2.2.2.1,
    (fun _ member => nomatch member), ready.2.2.2.2.2.1.release release,
    ready.2.2.2.2.2.2.release ready.1 ready.2.1 read release⟩

/-- A state with persistent locals `persistent` is one with no persistent local: the facts on the
owned and borrowed locals and the heap do not depend on them. -/
theorem OwnedPersistentReady.forgetPersistent {owned borrowed persistent : List Lean.FVarId}
    {state : State} (ready : OwnedPersistentReady owned borrowed persistent state) :
    OwnedPersistentReady owned borrowed [] state :=
  ⟨ready.1, ready.2.1, ready.2.2.1, ready.2.2.2.1, ready.2.2.2.2.1,
    (fun _ member => nomatch member), ready.2.2.2.2.2.2⟩

/-- **The closed read beside owned locals.** A write of a persistent value, such as the object of
a closed term, to a local whose name is not that of an owned or borrowed local adds it to the
persistent locals and keeps the rest. -/
theorem OwnedPersistentReady.closedRead {owned borrowed persistent : List Lean.FVarId}
    {state : State} {writtenId : Lean.FVarId} {value : Value}
    (ready : OwnedPersistentReady owned borrowed persistent state)
    (fresh : ∀ other ∈ owned, other.name ≠ writtenId.name)
    (freshBorrowed : ∀ other ∈ borrowed, other.name ≠ writtenId.name)
    (written : state.Persistent value) :
    OwnedPersistentReady owned borrowed (writtenId :: persistent)
      (state.write writtenId value) := by
  refine ⟨ready.1.write fresh, ready.2.1, ready.2.2.1, ready.2.2.2.1,
    fun borrowedId member address borrowedRead => ?_, ready.2.2.2.2.2.1.write written,
    ready.2.2.2.2.2.2.write fresh⟩
  rw [State.filterMap_read_write fresh]
  rw [State.read_write] at borrowedRead
  split at borrowedRead
  · next same => exact absurd same (freshBorrowed borrowedId member)
  · exact ReachesWith.of_heap_eq (state' := state) rfl
      (ready.2.2.2.2.1 borrowedId member address borrowedRead)

/-- A permutation of the owned locals keeps `OwnedPersistentReady`. -/
theorem OwnedPersistentReady.perm {owned owned' borrowed persistent : List Lean.FVarId}
    {state : State} (ready : OwnedPersistentReady owned borrowed persistent state)
    (perm : owned.Perm owned') : OwnedPersistentReady owned' borrowed persistent state :=
  ⟨ready.1.perm perm, ready.2.1, ready.2.2.1, ready.2.2.2.1,
    (fun borrowedId member address read =>
      (ready.2.2.2.2.1 borrowedId member address read).mono fun _ inOwned =>
        (perm.filterMap _).subset inOwned),
    ready.2.2.2.2.2.1, fun address reaches =>
      ready.2.2.2.2.2.2 address (reaches.mono fun _ inOwned =>
        (perm.symm.filterMap _).subset inOwned)⟩

/-- **The increment step beside persistent locals.** `inc x n` of an owned or borrowed local `x`
adds `n` owned copies of `x` and keeps the borrowed and persistent locals. -/
theorem OwnedPersistentReady.increment {owned borrowed persistent : List Lean.FVarId}
    {state later : State} {objectId : Lean.FVarId} {value : Value} {count : Nat} {check : Bool}
    (ready : OwnedPersistentReady owned borrowed persistent state)
    (source : objectId ∈ owned ∨ objectId ∈ borrowed)
    (read : state.read objectId = some value)
    (step : Increment value count check false state later) :
    OwnedPersistentReady (List.replicate count objectId ++ owned) borrowed persistent later := by
  have reached : ∀ address, value = .heap address →
      Reaches state (owned.filterMap state.read) address := by
    intro address same
    subst same
    exact ready.reached source read
  have reads : later.read = state.read :=
    funext (Increment.preserves_read _ _ _ _ _ _ step)
  have localsReady := LocalsReady.increment ready.1 read reached step
  refine ⟨localsReady, ?_, step.countedHeap ready.2.2.1, step.fieldsBelowNext ready.2.2.2.1,
    fun borrowedId member address borrowedRead => ?_,
    ready.2.2.2.2.2.1.of_keeps (fun persistentId _ => by rw [reads]) step.keepsUncounted,
    ready.2.2.2.2.2.2.increment read reached step localsReady⟩
  · cases step with
    | taggedChecked => exact ready.2.1
    | heap lookup => exact State.replaceObject_heapBelowNext _ _ _ _ ready.2.1 lookup
  · rw [reads] at borrowedRead ⊢
    have reachedBefore := (ready.2.2.2.2.1 borrowedId member address borrowedRead).mono
      fun address member => by
        obtain ⟨local_, inOwned, localRead⟩ := List.mem_filterMap.mp member
        exact List.mem_filterMap.mpr
          ⟨local_, List.mem_append_right (List.replicate count objectId) inOwned, localRead⟩
    cases step with
    | taggedChecked => exact reachedBefore
    | heap lookup =>
      exact reachedBefore.replaceObject lookup rfl fun held => held.increment count

/-- **The projection step beside persistent locals.** `let y := x.i` (`oproj`) of an owned or
borrowed local `x`, where `y` is neither an owned nor a persistent local, keeps the owned and
persistent locals and adds `y` to the borrowed ones (`LocalsReady.projection`, whose
single-threaded or saturated object comes from `OwnedSingleOrStuck`). -/
theorem OwnedPersistentReady.projection {owned borrowed persistent : List Lean.FVarId}
    {state : State} {objectId resultId : Lean.FVarId} {index : Nat} {object result : Value}
    (ready : OwnedPersistentReady owned borrowed persistent state)
    (source : objectId ∈ owned ∨ objectId ∈ borrowed)
    (read : state.read objectId = some object)
    (projection : ObjectProjection index object state state result)
    (fresh : ∀ other ∈ owned, other.name ≠ resultId.name)
    (freshPersistent : ∀ other ∈ persistent, other.name ≠ resultId.name) :
    OwnedPersistentReady owned (resultId :: borrowed) persistent
      (state.write resultId result) := by
  obtain ⟨localsReady, reachedResult⟩ := LocalsReady.projection ready.1
    (fun address same => ready.reached source (same ▸ read))
    (fun address found same lookup => by
      obtain ⟨object', lookup', counted⟩ :=
        ready.2.2.2.2.2.2 address (ready.reached source (same ▸ read))
      obtain rfl := Option.some.inj (lookup'.symm.trans lookup)
      exact counted)
    projection fresh
  refine ⟨localsReady, ready.2.1, ready.2.2.1, ready.2.2.2.1,
    fun borrowedId member address borrowedRead => ?_,
    ready.2.2.2.2.2.1.write_fresh freshPersistent, ready.2.2.2.2.2.2.write fresh⟩
  rw [State.read_write] at borrowedRead
  split at borrowedRead
  · exact reachedResult address (Option.some.inj borrowedRead)
  · rename_i different
    have inBorrowed : borrowedId ∈ borrowed :=
      (List.mem_cons.mp member).resolve_left fun same => different (same ▸ rfl)
    rw [State.filterMap_read_write fresh]
    exact ReachesWith.of_heap_eq (state' := state) rfl
      (ready.2.2.2.2.1 borrowedId inBorrowed address borrowedRead)

/-- **A scalar write beside persistent locals.** A write of a value that is not a heap object to
a local that is neither an owned nor a persistent local keeps the owned, borrowed and persistent
locals. -/
theorem OwnedPersistentReady.write {owned borrowed persistent : List Lean.FVarId}
    {state : State} {writtenId : Lean.FVarId} {value : Value}
    (ready : OwnedPersistentReady owned borrowed persistent state)
    (fresh : ∀ other ∈ owned, other.name ≠ writtenId.name)
    (freshPersistent : ∀ other ∈ persistent, other.name ≠ writtenId.name)
    (scalar : ∀ address, value ≠ .heap address) :
    OwnedPersistentReady owned borrowed persistent (state.write writtenId value) := by
  refine ⟨ready.1.write fresh, ready.2.1, ready.2.2.1, ready.2.2.2.1,
    fun borrowedId member address borrowedRead => ?_,
    ready.2.2.2.2.2.1.write_fresh freshPersistent, ready.2.2.2.2.2.2.write fresh⟩
  rw [State.filterMap_read_write fresh]
  rw [State.read_write] at borrowedRead
  split at borrowedRead
  · exact absurd (Option.some.inj borrowedRead) (scalar address)
  · exact ReachesWith.of_heap_eq (state' := state) rfl
      (ready.2.2.2.2.1 borrowedId member address borrowedRead)

/-- **The constructor step beside persistent locals.** `let x := ctor ys` of owned locals `ys`
heading the owned locals, where `x` is neither one of the other owned locals nor a persistent
local, replaces `ys` by `x` and keeps the borrowed and persistent locals
(`OwnedLocalsReady.allocateConstructor_frame`, `OwnedSingleOrStuck.allocateConstructor`). -/
theorem OwnedPersistentReady.allocateConstructor
    {arguments owned borrowed persistent : List Lean.FVarId}
    {state : State} {objectFields : List Value} {info : Lean.Compiler.LCNF.CtorInfo}
    {objectId : Lean.FVarId}
    (ready : OwnedPersistentReady (arguments ++ owned) borrowed persistent state)
    (values : arguments.filterMap state.read = objectFields)
    (fresh : ∀ other ∈ owned, other.name ≠ objectId.name)
    (freshPersistent : ∀ other ∈ persistent, other.name ≠ objectId.name) :
    OwnedPersistentReady (objectId :: owned) borrowed persistent
      ((state.allocateConstructor info objectFields).1.write objectId
        (state.allocateConstructor info objectFields).2) := by
  obtain ⟨locals, bounded, fields, borrowedReached⟩ :=
    OwnedLocalsReady.allocateConstructor_frame ready.1 ready.2.1 ready.2.2.2.1 ready.2.2.2.2.1
      values fresh
  have heap_eq :
      ((state.allocateConstructor info objectFields).1.write objectId
          (state.allocateConstructor info objectFields).2).heap =
        state.heap.insert state.next (HeapObject.initialConstructor info objectFields) :=
    rfl
  refine ⟨locals, bounded, fun address object lookup => ?_, fields, borrowedReached,
    (ready.2.2.2.2.2.1.of_keeps (later := (state.allocateConstructor info objectFields).1)
      (fun persistentId _ => State.read_allocateConstructor state info objectFields persistentId)
      (State.allocateConstructor_keepsUncounted ready.2.1)).write_fresh
      freshPersistent,
    ready.2.2.2.2.2.2.allocateConstructor ready.2.1 values fresh⟩
  rw [heap_eq] at lookup
  by_cases same : address = state.next
  · subst same
    rw [Heap.insert_self, Option.some.injEq] at lookup
    subst lookup
    exact .inr (.inr ⟨1, rfl⟩)
  · rw [Heap.insert_other _ _ _ _ same] at lookup
    exact ready.2.2.1 address object lookup

/-! ## A cascade instance -/

/-- A heap of two constructors of count 1: the one at address 0 has the one at address 1, which
has no fields, as its only object field, and holds its last reference. -/
def lastPair : State where
  locals := fun _ => none
  heap := fun address =>
    if address = 0 then some ⟨⟨.singleThreaded 1, 0, 0⟩, .constructor [.heap 1] [] []⟩
    else if address = 1 then some ⟨⟨.singleThreaded 1, 0, 0⟩, .constructor [] [] []⟩
    else none
  next := 2

/-- The premises of `ReferenceDecrement.last_iff`, `last_frees` and `ReleaseReady.decrement`
hold at `lastPair`: the decrement of the reference to address 0 frees both objects, and the
worklist `[.heap 0]` is `ReleaseReady` on a heap below its frontier. -/
theorem lastPair_decrement :
    ReferenceDecrement (.heap 0) 1 true false none lastPair
      ((lastPair.eraseObject 0).eraseObject 1) ∧
    ((lastPair.eraseObject 0).eraseObject 1).heap 0 = none ∧
    ((lastPair.eraseObject 0).eraseObject 1).heap 1 = none ∧
    ReleaseReady lastPair [.heap 0] ∧ lastPair.HeapBelowNext := by
  have decrement : ReferenceDecrement (.heap 0) 1 true false none lastPair
      ((lastPair.eraseObject 0).eraseObject 1) :=
    (ReferenceDecrement.last_iff rfl .singleThreaded rfl).mpr
      (.tail (.final rfl .singleThreaded rfl) (by simpa using .refl [] _))
  refine ⟨decrement, decrement.last_frees rfl .singleThreaded rfl, rfl, ?_, ?_⟩
  · apply ReleaseReady.of_allocated
    · intro address member
      simp only [List.mem_singleton, Value.heap.injEq] at member
      subst member
      rfl
    · intro holder address object lookup named
      simp only [lastPair] at lookup
      split at lookup
      · cases lookup
        obtain ⟨_, ⟨⟩, member⟩ := Payload.refsTo_pos named
        simp only [List.mem_singleton, Value.heap.injEq] at member
        subst member
        rfl
      · split at lookup
        · cases lookup
          simp [Payload.refsTo] at named
        · cases lookup
    · intro address object lookup
      simp only [lastPair] at lookup
      split at lookup
      · next zero =>
          subst zero
          cases lookup
          exact .inr (.inr ⟨1, rfl, .inl ⟨_, _, _, rfl⟩, by decide⟩)
      · split at lookup
        · next one =>
            subst one
            cases lookup
            exact .inr (.inr ⟨1, rfl, .inl ⟨_, _, _, rfl⟩, by decide⟩)
        · cases lookup
  · intro address object lookup
    simp only [lastPair] at lookup
    split at lookup
    · next zero => subst zero; decide
    · split at lookup
      · next one => subst one; decide
      · cases lookup

/-- A heap with one uncounted constructor without fields, at address 0, which every local
reads. -/
def persistentCell : State where
  locals := fun _ => some (.heap 0)
  heap := fun address =>
    if address = 0 then some ⟨⟨.uncounted, 0, 0⟩, .constructor [] [] []⟩ else none
  next := 1

/-- The premises of `ReleaseReady.cons_uncounted`, `SynchronousRelease.heap_uncounted`,
`PersistentLocals.release` and `SynchronousRelease.countedHeap` hold at `persistentCell`: the value
naming its object joins the empty worklist, its release, the `uncounted` step, keeps the object,
every list of locals is `PersistentLocals`, and the heap is counted. -/
theorem persistentCell_ready :
    ReleaseReady persistentCell [.heap 0] ∧
      SynchronousRelease [.heap 0] persistentCell [] persistentCell ∧
      persistentCell.heap 0 = some ⟨⟨.uncounted, 0, 0⟩, .constructor [] [] []⟩ ∧
      (∀ borrowed, PersistentLocals persistentCell borrowed) ∧ persistentCell.CountedHeap := by
  have release : SynchronousRelease [.heap 0] persistentCell [] persistentCell :=
    .tail (.uncounted rfl rfl) (.refl _ _)
  refine ⟨ReleaseReady.cons_uncounted (fun target reaches => ?_) rfl rfl, release,
    release.heap_uncounted rfl rfl, fun borrowed borrowedId _ value read => ?_,
    fun address object lookup => ?_⟩
  · exfalso
    induction reaches with
    | root member => cases member
    | field _ _ _ _ _ previous | closureField _ _ _ _ _ previous => exact previous
    | arrayElement flag => cases flag
  · simp only [State.read, persistentCell, Option.some.injEq] at read
    subst read
    intro address equal
    cases equal
    exact ⟨_, rfl, rfl⟩
  · simp only [persistentCell] at lookup
    split at lookup
    · cases lookup
      exact .inl rfl
    · cases lookup

/-- The premises of `OwnedPersistentReady.of_countedArguments` and
`OwnedPersistentReady.closedRead` hold at `persistentCell`, a heap that is counted but not
single-threaded: no arguments are `CountedArgumentsReady` there, the state is
`OwnedPersistentReady` with no local, and the write of its cell to any local adds a persistent
local. -/
theorem persistentCell_ownedPersistentReady (writtenId : Lean.FVarId) :
    CountedArgumentsReady [] persistentCell ∧ ¬ persistentCell.SingleOrStuckHeap ∧
      OwnedPersistentReady [] [] [] persistentCell ∧
      OwnedPersistentReady [] [] [writtenId] (persistentCell.write writtenId (.heap 0)) := by
  have arguments : CountedArgumentsReady [] persistentCell := by
    refine ⟨show ReleaseReady persistentCell [] from fun target reaches => ?_,
      fun address object lookup => ?_, persistentCell_ready.2.2.2.2,
      fun lookup named => ?_, fun target reaches => ?_⟩
    · exfalso
      induction reaches with
      | root member => cases member
      | field _ _ _ _ _ previous | closureField _ _ _ _ _ previous => exact previous
      | arrayElement flag => cases flag
    · simp only [persistentCell] at lookup ⊢
      split at lookup
      · next equal =>
          subst equal
          exact Nat.zero_lt_one
      · cases lookup
    · simp only [persistentCell] at lookup
      split at lookup
      · cases lookup
        simp [Payload.refsTo] at named
      · cases lookup
    · exfalso
      induction reaches with
      | root member => cases member
      | field _ _ _ _ _ previous | closureField _ _ _ _ _ previous => exact previous
      | arrayElement flag => cases flag
  have ready : OwnedPersistentReady [] [] [] persistentCell :=
    OwnedPersistentReady.of_countedArguments (owned := []) arguments
  refine ⟨arguments, fun single => ?_, ready, ready.closedRead (fun _ member => nomatch member)
    (fun _ member => nomatch member) ?_⟩
  · rcases single 0 _ persistentCell_ready.2.2.1 with counted | ⟨_, counted⟩ <;> cases counted
  exact persistentCell_ready.2.2.2.1 [writtenId] writtenId (List.mem_singleton_self _) _
    (by simp [State.read, persistentCell])

end CertiLean.Runtime
