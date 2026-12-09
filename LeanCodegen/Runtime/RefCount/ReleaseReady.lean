/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Runtime.Ownership
import LeanCodegen.Runtime.ReleaseOrder
import LeanCodegen.Runtime.RefCount.Encoding
import LeanCodegen.Runtime.RefCount.KeptFields

/-!
# Sufficient counts for the deletion worklist

The release cascade of `lean_del_core` frees a field whose count reaches zero after its parent,
so the source run that matches it takes the items of the worklist in another order
(`SynchronousReleaseAny`). This module states the source invariant that makes the two agree.

* `State.heapRefs state address`: the number of times the object fields of the constructors of
  the heap name `address`; `State.liveCount`: the number of allocated objects.
* `Reaches state worklist address`: `address` is named by the worklist or by an object field of
  a single-threaded constructor that it reaches.
* `ReleaseReady state worklist`: every object that the worklist reaches is uncounted, or a
  single-threaded constructor whose count is at least the number of times the worklist and the
  constructors of the heap name it.
* `ReleaseReady.of_allocated`: `ReleaseReady` from a bound on every allocated object, on a heap
  whose constructors and worklist name only allocated objects (`Reaches.allocated`).
* `ReleaseReady.perm`, `.tail`, `.nonfinal` and `.final`: the invariant survives a permutation
  of the worklist and every step of `SynchronousReleaseStep` on its head; `.count_le_one`: an
  object of count 1 occurs at most once in the worklist, so no other item names it.
* `LocalsReady state locals`: the values of the locals `locals` form a `ReleaseReady` worklist,
  the heap invariant of a body that releases these locals; `LocalsReady.releaseReady`: the
  release of each of them is `ReleaseReady`.
* `ReleaseReady.step`, `.release`: on a heap below its frontier, the invariant survives every
  step of `SynchronousReleaseStep` and every `SynchronousRelease`, wherever the released item
  sits in the worklist (`SynchronousRelease.append`).
* `ReleaseReady.increment`, `.allocateConstructor`, `.append_unnamed`: an increment of a
  reached object by `count` with room below the saturation bound adds `count` copies of it; a
  new constructor takes over the items of its object fields; values that name no object can
  be added.
* `LocalsReady.release`, `.increment`, `.allocateConstructor`, `.projection`, `.write`,
  `.perm`, `.sublist`: the counted steps on owned locals. The source release of one owned local
  keeps the others `LocalsReady`; `inc x n` adds `n` copies of `x`; `let x := ctor ys` replaces
  the owned `ys` by `x`; `let y := x.i` on a reached single-threaded object keeps the locals and
  leaves `y` reached, ready for `inc y`; a write of a fresh local, a permutation and dropping
  locals keep the invariant.
* `State.SingleThreadedHeap`: every allocated object is single-threaded; it survives replacing
  an object by a single-threaded one, every release and every increment with room.
  `Reaches.replaceObject`: a path survives replacing an object by one with the same payload;
  `Reaches.allocateConstructor`: a path from the fields of a new constructor survives its
  allocation, from the new object.
* `State.FieldsBelowNext`: every object field of a constructor names an address below the
  frontier (`State.heapRefs_next`: nothing names the frontier); it survives every release and
  every increment (`SynchronousRelease.fieldsBelowNext`, `Increment.fieldsBelowNext`).
* `OwnedLocalsReady owned borrowed state`: the owned locals are `LocalsReady` on a single-threaded
  heap below its frontier whose fields name addresses below it, and every object of a borrowed
  local is reached from the owned ones. `OwnedLocalsReady.increment`, `.projection`, `.release`,
  `.allocateConstructor`, `.write`, `.perm`: `inc x n` of an owned or borrowed `x` adds `n`
  owned copies of `x`; `let y := x.i` borrows `y`; the release of the head owned local keeps the
  others owned and borrows nothing; `let x := ctor ys` of owned `ys` heading the owned locals
  replaces them by `x`; a write of a value that is not a heap object to a local that is not
  owned, and a permutation of the owned locals, keep the invariant. `.reached`, `.single`: an
  owned or borrowed object is reached, and an owned one is single-threaded.
* `State.parentChild locals`: a constructor of count 1 whose only field is a constructor of
  count 1, where the release of the parent frees the child (`State.parentChild_release`) and
  the local that holds the parent is `LocalsReady` (`State.parentChild_localsReady`).

All results hold for every state and every worklist.
-/

namespace LeanCodegen.Runtime

/-- The number of times the object fields of a constructor name `address`; zero for every other
kind of object. -/
def Payload.refsTo (address : Address) : Payload → Nat
  | .constructor objectFields _ _ => objectFields.count (.heap address)
  | _ => 0

/-- The number of times the object fields of the constructors of the heap name `address`. -/
def State.heapRefs (state : State) (address : Address) : Nat :=
  ((List.range state.next).map fun holder =>
    match state.heap holder with
    | some object => object.payload.refsTo address
    | none => 0).sum

/-- The number of allocated objects of the heap. -/
def State.liveCount (state : State) : Nat :=
  ((List.range state.next).map fun holder =>
    match state.heap holder with
    | some _ => 1
    | none => 0).sum

/-- Two sums over `List.range n` of terms that differ only at `point < n`. -/
theorem sum_range_update {f g : Nat → Nat} {point : Nat}
    (differ : ∀ index, index ≠ point → f index = g index) :
    ∀ {n : Nat}, point < n →
      ((List.range n).map f).sum + g point = ((List.range n).map g).sum + f point
  | 0, below => absurd below (Nat.not_lt_zero _)
  | n + 1, below => by
      rw [List.range_succ, List.map_append, List.map_append, List.sum_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      by_cases same : n = point
      · subst same
        have equal : (List.range n).map f = (List.range n).map g :=
          List.map_congr_left fun index member =>
            differ index (Nat.ne_of_lt (List.mem_range.mp member))
        rw [equal]
        omega
      · have previous := sum_range_update differ (n := n) (by omega)
        rw [differ n same]
        omega

/-- One term of a sum over `List.range n` is at most the sum. -/
theorem le_sum_range {f : Nat → Nat} {point n : Nat} (below : point < n) :
    f point ≤ ((List.range n).map f).sum := by
  have equation :=
    sum_range_update (f := f) (g := fun index => if index = point then 0 else f index)
      (point := point) (fun index different => by simp [different]) below
  simp only [↓reduceIte] at equation
  omega

/-- A constructor of the heap names `address` at most `heapRefs` times. -/
theorem State.refsTo_le_heapRefs {state : State} {holder address : Address}
    {object : HeapObject} (lookup : state.heap holder = some object)
    (below : holder < state.next) :
    object.payload.refsTo address ≤ state.heapRefs address := by
  have bound :=
    le_sum_range (f := fun holder =>
      match state.heap holder with
      | some object => object.payload.refsTo address
      | none => 0) below
  simp only [lookup] at bound
  exact bound

/-- Erasing an allocated object removes its own references from `heapRefs`. -/
theorem State.heapRefs_eraseObject {state : State} {erased address : Address}
    {object : HeapObject} (lookup : state.heap erased = some object)
    (below : erased < state.next) :
    (state.eraseObject erased).heapRefs address + object.payload.refsTo address =
      state.heapRefs address := by
  have equation :=
    sum_range_update
      (f := fun holder =>
        match (state.eraseObject erased).heap holder with
        | some object => object.payload.refsTo address
        | none => 0)
      (g := fun holder =>
        match state.heap holder with
        | some object => object.payload.refsTo address
        | none => 0)
      (point := erased)
      (fun index different => by
        simp [State.eraseObject, Heap.erase, different]) below
  simp only [State.eraseObject, Heap.erase_self, lookup] at equation
  unfold State.heapRefs
  simp only [State.eraseObject] at equation ⊢
  omega

/-- Erasing an allocated object lowers `liveCount` by one. -/
theorem State.liveCount_eraseObject {state : State} {erased : Address}
    {object : HeapObject} (lookup : state.heap erased = some object)
    (below : erased < state.next) :
    (state.eraseObject erased).liveCount + 1 = state.liveCount := by
  have equation :=
    sum_range_update
      (f := fun holder =>
        match (state.eraseObject erased).heap holder with
        | some _ => 1
        | none => 0)
      (g := fun holder =>
        match state.heap holder with
        | some _ => 1
        | none => 0)
      (point := erased)
      (fun index different => by
        simp [State.eraseObject, Heap.erase, different]) below
  simp only [State.eraseObject, Heap.erase_self, lookup] at equation
  unfold State.liveCount
  simp only [State.eraseObject] at equation ⊢
  omega

/-- A replacement that keeps the payload keeps `heapRefs`. -/
theorem State.heapRefs_replaceObject {state : State} {replaced address : Address}
    {object replacement : HeapObject} (lookup : state.heap replaced = some object)
    (payload : replacement.payload = object.payload) :
    (state.replaceObject replaced replacement).heapRefs address = state.heapRefs address := by
  unfold State.heapRefs
  simp only [State.replaceObject]
  congr 1
  apply List.map_congr_left
  intro holder _
  by_cases same : holder = replaced
  · subst same
    simp [Heap.insert, lookup, payload]
  · simp [Heap.insert, same]

/-- A replacement keeps `liveCount`. -/
theorem State.liveCount_replaceObject {state : State} {replaced : Address}
    {object replacement : HeapObject} (lookup : state.heap replaced = some object) :
    (state.replaceObject replaced replacement).liveCount = state.liveCount := by
  unfold State.liveCount
  simp only [State.replaceObject]
  congr 1
  apply List.map_congr_left
  intro holder _
  by_cases same : holder = replaced
  · subst same
    simp [Heap.insert, lookup]
  · simp [Heap.insert, same]

/--
`Reaches state worklist address`: the worklist names `address`, or an object field of a
single-threaded constructor that the worklist reaches names it. These are the objects that the
release of the worklist may free or decrement.
-/
inductive Reaches (state : State) (worklist : List Value) : Address → Prop
  | root {address : Address} (member : Value.heap address ∈ worklist) :
      Reaches state worklist address
  | field {holder address : Address} {object : HeapObject} {references : Nat}
      {objectFields : List Value} {usizeFields : List UInt64} {scalarBytes : List UInt8}
      (reaches : Reaches state worklist holder)
      (lookup : state.heap holder = some object)
      (single : object.header.references = .singleThreaded references)
      (payload : object.payload = .constructor objectFields usizeFields scalarBytes)
      (member : Value.heap address ∈ objectFields) :
      Reaches state worklist address

/--
`ReleaseReady state worklist`: every object that the worklist reaches is allocated and is
uncounted, or is a single-threaded constructor whose count is at least the number of times the
worklist and the object fields of the constructors of the heap name it. This is the premise
under which the release cascade of `lean_del_core` frees the same objects as the source
release: a field reaching count 1 is named nowhere else.
-/
def ReleaseReady (state : State) (worklist : List Value) : Prop :=
  ∀ address, Reaches state worklist address →
    ∃ object, state.heap address = some object ∧
      (object.header.references = .uncounted ∨
        ∃ references objectFields usizeFields scalarBytes,
          object.header.references = .singleThreaded references ∧
            object.payload = .constructor objectFields usizeFields scalarBytes ∧
            worklist.count (.heap address) + state.heapRefs address ≤ references)

/-- Every object that a worklist reaches is allocated, when every heap value of the worklist is
allocated and every object field of an allocated constructor names an allocated object. -/
theorem Reaches.allocated {state : State} {worklist : List Value} {address : Address}
    (roots : ∀ address, Value.heap address ∈ worklist → (state.heap address).isSome)
    (fields :
      ∀ {holder address : Address} {object : HeapObject} {objectFields : List Value}
        {usizeFields : List UInt64} {scalarBytes : List UInt8},
        state.heap holder = some object →
          object.payload = .constructor objectFields usizeFields scalarBytes →
            Value.heap address ∈ objectFields → (state.heap address).isSome)
    (reaches : Reaches state worklist address) : (state.heap address).isSome := by
  induction reaches with
  | root member => exact roots _ member
  | field _ lookup _ payload member _ => exact fields lookup payload member

/--
`ReleaseReady` from the heap alone: a worklist whose heap values are allocated, on a heap whose
constructors name only allocated objects, is `ReleaseReady` when every allocated object is
uncounted or a single-threaded constructor whose count is at least the number of times the
worklist and the constructors of the heap name it. It holds for every state and worklist.
-/
theorem ReleaseReady.of_allocated {state : State} {worklist : List Value}
    (roots : ∀ address, Value.heap address ∈ worklist → (state.heap address).isSome)
    (fields :
      ∀ {holder address : Address} {object : HeapObject} {objectFields : List Value}
        {usizeFields : List UInt64} {scalarBytes : List UInt8},
        state.heap holder = some object →
          object.payload = .constructor objectFields usizeFields scalarBytes →
            Value.heap address ∈ objectFields → (state.heap address).isSome)
    (bound :
      ∀ address object, state.heap address = some object →
        object.header.references = .uncounted ∨
          ∃ references objectFields usizeFields scalarBytes,
            object.header.references = .singleThreaded references ∧
              object.payload = .constructor objectFields usizeFields scalarBytes ∧
              worklist.count (.heap address) + state.heapRefs address ≤ references) :
    ReleaseReady state worklist := by
  intro address reaches
  obtain ⟨object, lookup⟩ := Option.isSome_iff_exists.mp (reaches.allocated roots fields)
  exact ⟨object, lookup, bound address object lookup⟩

/-- A worklist reaches what every worklist naming more heap values reaches. -/
theorem Reaches.mono {state : State} {worklist worklist' : List Value} {address : Address}
    (names : ∀ address, Value.heap address ∈ worklist' → Value.heap address ∈ worklist)
    (reaches : Reaches state worklist' address) : Reaches state worklist address := by
  induction reaches with
  | root member => exact .root (names _ member)
  | field _ lookup single payload member reaches =>
    exact .field reaches lookup single payload member

/-- `ReleaseReady` holds of every worklist that names each value at most as often. -/
theorem ReleaseReady.sub {state : State} {worklist worklist' : List Value}
    (ready : ReleaseReady state worklist)
    (fewer : ∀ value, worklist'.count value ≤ worklist.count value) :
    ReleaseReady state worklist' := by
  intro address reaches
  obtain ⟨object, lookup, counted⟩ :=
    ready address (reaches.mono fun address member =>
      List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr member)
        (fewer _)))
  refine ⟨object, lookup, counted.imp id fun ⟨references, objectFields, usizeFields,
    scalarBytes, single, payload, bound⟩ => ⟨references, objectFields, usizeFields, scalarBytes,
      single, payload, ?_⟩⟩
  have := fewer (.heap address)
  omega

/-- `ReleaseReady` depends on the worklist only up to permutation. -/
theorem ReleaseReady.perm {state : State} {worklist worklist' : List Value}
    (ready : ReleaseReady state worklist) (perm : worklist.Perm worklist') :
    ReleaseReady state worklist' :=
  ready.sub fun value => Nat.le_of_eq (perm.count_eq value).symm

/-- `ReleaseReady` survives dropping the head of the worklist. -/
theorem ReleaseReady.tail {state : State} {item : Value} {rest : List Value}
    (ready : ReleaseReady state (item :: rest)) : ReleaseReady state rest :=
  ready.sub fun value => by
    rw [List.count_cons]
    omega

/-- An object of count 1 that the worklist names occurs once in it and in no constructor field
of the heap. -/
theorem ReleaseReady.count_le_one {state : State} {worklist : List Value} {address : Address}
    {object : HeapObject} (ready : ReleaseReady state worklist)
    (member : Value.heap address ∈ worklist) (lookup : state.heap address = some object)
    (single : object.header.references = .singleThreaded 1) :
    worklist.count (.heap address) + state.heapRefs address ≤ 1 := by
  obtain ⟨found, foundLookup, counted⟩ := ready address (.root member)
  obtain rfl : found = object := Option.some.inj (foundLookup.symm.trans lookup)
  rcases counted with uncounted | ⟨references, _, _, _, single', _, bound⟩
  · rw [single] at uncounted
    cases uncounted
  · rw [single] at single'
    cases single'
    exact bound

/-- `ReleaseReady` after a non-final decrement of the head of the worklist. -/
theorem ReleaseReady.nonfinal {state : State} {address : Address} {rest : List Value}
    {object : HeapObject} {references : RefCount}
    (ready : ReleaseReady state (.heap address :: rest))
    (lookup : state.heap address = some object)
    (decrement : object.header.references.decrementNonfinal = some references) :
    ReleaseReady (state.replaceObject address (object.withReferences references)) rest := by
  obtain ⟨found, foundLookup, counted⟩ := ready address (.root (List.mem_cons_self ..))
  obtain rfl : object = found := Option.some.inj (lookup.symm.trans foundLookup)
  rcases counted with uncounted | ⟨count, objectFields, usizeFields, scalarBytes, single,
    payload, bound⟩
  · rw [uncounted] at decrement
    simp only [RefCount.decrementNonfinal, Option.some.injEq] at decrement
    subst decrement
    rw [← uncounted, State.replaceObject_withReferences_self lookup]
    exact ready.tail
  · rw [single] at decrement
    obtain ⟨smaller, rfl, rfl⟩ :
        ∃ smaller, count = smaller + 2 ∧ references = .singleThreaded (smaller + 1) := by
      match count, decrement with
      | smaller + 2, decrement =>
          simp only [RefCount.decrementNonfinal, Option.some.injEq] at decrement
          exact ⟨smaller, rfl, decrement.symm⟩
    have lookupOf :
        ∀ {holder : Address} {holderObject : HeapObject},
          (state.replaceObject address (object.withReferences (.singleThreaded (smaller + 1)))).heap
              holder = some holderObject →
            ∃ original, state.heap holder = some original ∧
              original.payload = holderObject.payload ∧
              (∀ count, holderObject.header.references = .singleThreaded count →
                ∃ count', original.header.references = .singleThreaded count') ∧
              (holder ≠ address → original = holderObject) := by
      intro holder holderObject holderLookup
      by_cases same : holder = address
      · subst same
        simp only [State.replaceObject, Heap.insert_self, Option.some.injEq] at holderLookup
        subst holderLookup
        exact ⟨object, lookup, rfl, fun _ _ => ⟨_, single⟩, fun different => absurd rfl different⟩
      · simp only [State.replaceObject, Heap.insert, same, ↓reduceIte] at holderLookup
        exact ⟨holderObject, holderLookup, rfl, fun count equal => ⟨count, equal⟩,
          fun _ => rfl⟩
    have reachesOf :
        ∀ {target : Address},
          Reaches (state.replaceObject address
              (object.withReferences (.singleThreaded (smaller + 1)))) rest target →
            Reaches state (.heap address :: rest) target := by
      intro target reaches
      induction reaches with
      | root member => exact .root (List.mem_cons_of_mem _ member)
      | field _ holderLookup holderSingle holderPayload member reaches =>
          obtain ⟨original, originalLookup, samePayload, singleOf, _⟩ := lookupOf holderLookup
          obtain ⟨_, originalSingle⟩ := singleOf _ holderSingle
          exact .field reaches originalLookup originalSingle (samePayload.trans holderPayload)
            member
    intro target reaches
    obtain ⟨targetObject, targetLookup, targetCounted⟩ := ready target (reachesOf reaches)
    have refs :
        (state.replaceObject address
            (object.withReferences (.singleThreaded (smaller + 1)))).heapRefs target =
          state.heapRefs target :=
      State.heapRefs_replaceObject lookup rfl
    by_cases same : target = address
    · subst same
      obtain rfl : object = targetObject := Option.some.inj (lookup.symm.trans targetLookup)
      refine ⟨object.withReferences (.singleThreaded (smaller + 1)), by
        simp [State.replaceObject], .inr ⟨smaller + 1, objectFields, usizeFields, scalarBytes,
          rfl, payload, ?_⟩⟩
      rw [refs]
      rw [List.count_cons] at bound
      simp only [beq_self_eq_true, ↓reduceIte] at bound
      omega
    · refine ⟨targetObject, by simpa [State.replaceObject, Heap.insert, same] using targetLookup,
        targetCounted.imp id fun ⟨count', fields', usize', bytes', single', payload', bound'⟩ =>
          ⟨count', fields', usize', bytes', single', payload', ?_⟩⟩
      rw [refs]
      rw [List.count_cons] at bound'
      omega

/-- `ReleaseReady` after the final release of the head of the worklist, an allocated
constructor of count 1 whose object fields join the worklist. -/
theorem ReleaseReady.final {state : State} {address : Address} {rest children : List Value}
    {object : HeapObject}
    (ready : ReleaseReady state (.heap address :: rest))
    (lookup : state.heap address = some object)
    (bounded : ∀ address object, state.heap address = some object → address < state.next)
    (final : object.header.references.Final)
    (released : object.payload.synchronousChildren? = some children) :
    ReleaseReady (state.eraseObject address) (children ++ rest) := by
  have below := bounded address object lookup
  obtain ⟨found, foundLookup, counted⟩ := ready address (.root (List.mem_cons_self ..))
  obtain rfl : object = found := Option.some.inj (lookup.symm.trans foundLookup)
  rcases counted with uncounted | ⟨count, objectFields, usizeFields, scalarBytes, single,
    payload, bound⟩
  · rw [uncounted] at final
    cases final
  · rw [single] at final
    cases final
    rw [payload] at released
    simp only [Payload.synchronousChildren?, Option.some.injEq] at released
    subst released
    have own := State.heapRefs_eraseObject (address := address) lookup below
    rw [payload] at own
    simp only [Payload.refsTo] at own
    rw [List.count_cons] at bound
    simp only [beq_self_eq_true, ↓reduceIte] at bound
    have notNamed : ∀ {holder : Address} {holderObject : HeapObject},
        (state.eraseObject address).heap holder = some holderObject →
          holderObject.payload.refsTo address = 0 := by
      intro holder holderObject holderLookup
      obtain ⟨_, original⟩ := State.eraseObject_heap_some holderLookup
      have := State.refsTo_le_heapRefs (address := address) holderLookup
        (by simpa [State.eraseObject] using bounded holder holderObject original)
      omega
    have reachesOf :
        ∀ {target : Address},
          Reaches (state.eraseObject address) (objectFields ++ rest) target →
            Reaches state (.heap address :: rest) target ∧ target ≠ address := by
      intro target reaches
      induction reaches with
      | root member =>
          rcases List.mem_append.mp member with inFields | inRest
          · refine ⟨.field (.root (List.mem_cons_self ..)) lookup single payload inFields, ?_⟩
            rintro rfl
            have := List.count_pos_iff.mpr inFields
            omega
          · refine ⟨.root (List.mem_cons_of_mem _ inRest), ?_⟩
            rintro rfl
            have := List.count_pos_iff.mpr inRest
            omega
      | @field holder target holderObject _ holderFields _ _ _ holderLookup holderSingle
          holderPayload member reaches =>
          obtain ⟨_, original⟩ := State.eraseObject_heap_some holderLookup
          refine ⟨.field reaches.1 original holderSingle holderPayload member, ?_⟩
          rintro rfl
          have zero := notNamed holderLookup
          rw [holderPayload] at zero
          simp only [Payload.refsTo] at zero
          exact absurd (List.count_pos_iff.mpr member) (by omega)
    intro target reaches
    obtain ⟨reachesBefore, different⟩ := reachesOf reaches
    obtain ⟨targetObject, targetLookup, targetCounted⟩ := ready target reachesBefore
    have targetOwn := State.heapRefs_eraseObject (address := target) lookup below
    rw [payload] at targetOwn
    simp only [Payload.refsTo] at targetOwn
    refine ⟨targetObject, by simpa [State.eraseObject, Heap.erase, different] using targetLookup,
      targetCounted.imp id fun ⟨count', fields', usize', bytes', single', payload', bound'⟩ =>
        ⟨count', fields', usize', bytes', single', payload', ?_⟩⟩
    rw [List.count_append]
    have restLe : rest.count (.heap target) ≤ (Value.heap address :: rest).count (.heap target) :=
      (List.sublist_cons_self _ _).count_le _
    omega

/--
`LocalsReady state locals`: the values of the locals `locals` form a `ReleaseReady` worklist:
every object that they reach is uncounted, or a single-threaded constructor whose count is at
least the number of these locals that read it plus the number of times the object fields of the
constructors of the heap name it. This is the heap invariant under which the final release of
each of these locals is `ReleaseReady` (`LocalsReady.releaseReady`).
-/
def LocalsReady (state : State) (locals : List Lean.FVarId) : Prop :=
  ReleaseReady state (locals.filterMap state.read)

/-- The release of a local of `locals` that reads a heap object is `ReleaseReady`. -/
theorem LocalsReady.releaseReady {state : State} {locals : List Lean.FVarId}
    {objectId : Lean.FVarId} {address : Address} (ready : LocalsReady state locals)
    (member : objectId ∈ locals) (read : state.read objectId = some (.heap address)) :
    ReleaseReady state [.heap address] :=
  ready.sub fun value => by
    by_cases same : value = .heap address
    · subst same
      rw [List.count_singleton_self]
      exact List.count_pos_iff.mpr (List.mem_filterMap.mpr ⟨objectId, member, read⟩)
    · rw [List.count_eq_zero.mpr (by simpa using same)]
      exact Nat.zero_le _

/-- A worklist reaches what every worklist whose heap values it reaches reaches. -/
theorem Reaches.of_roots {state : State} {worklist worklist' : List Value} {address : Address}
    (roots : ∀ target, Value.heap target ∈ worklist' → Reaches state worklist target)
    (reaches : Reaches state worklist' address) : Reaches state worklist address := by
  induction reaches with
  | root member => exact roots _ member
  | field _ lookup single payload member reaches =>
    exact .field reaches lookup single payload member

/-- `Reaches` depends on the state only through its heap. -/
theorem Reaches.of_heap_eq {state state' : State} {worklist : List Value} {address : Address}
    (heap_eq : state'.heap = state.heap) (reaches : Reaches state' worklist address) :
    Reaches state worklist address := by
  induction reaches with
  | root member => exact .root member
  | field _ lookup single payload member reaches =>
    exact .field reaches (by rw [← heap_eq]; exact lookup) single payload member

/-- `ReleaseReady` depends on the state only through its heap and its allocation frontier. -/
theorem ReleaseReady.of_heap_eq {state state' : State} {worklist : List Value}
    (ready : ReleaseReady state worklist) (heap_eq : state'.heap = state.heap)
    (next_eq : state'.next = state.next) : ReleaseReady state' worklist := by
  have refs : ∀ address, state'.heapRefs address = state.heapRefs address := by
    intro address
    unfold State.heapRefs
    rw [heap_eq, next_eq]
  intro address reaches
  obtain ⟨object, lookup, counted⟩ := ready address (reaches.of_heap_eq heap_eq)
  refine ⟨object, by rw [heap_eq]; exact lookup, ?_⟩
  rw [refs]
  exact counted

/-- `ReleaseReady` survives adding values that name no heap object to the worklist. -/
theorem ReleaseReady.append_unnamed {state : State} {worklist : List Value}
    (ready : ReleaseReady state worklist) {extra : List Value}
    (unnamed : ∀ address, Value.heap address ∉ extra) :
    ReleaseReady state (extra ++ worklist) := by
  intro address reaches
  obtain ⟨object, lookup, counted⟩ :=
    ready address (reaches.of_roots fun target member =>
      .root ((List.mem_append.mp member).resolve_left (unnamed target)))
  refine ⟨object, lookup, ?_⟩
  rw [List.count_append, List.count_eq_zero.mpr (unnamed address), Nat.zero_add]
  exact counted

/-- `ReleaseReady` survives every step of `SynchronousReleaseStep` on a heap below the
allocation frontier: the worklist after the step is `ReleaseReady` in the state after it. -/
theorem ReleaseReady.step {state state' : State} {worklist worklist' : List Value}
    (ready : ReleaseReady state worklist) (bounded : state.HeapBelowNext)
    (step : SynchronousReleaseStep worklist state worklist' state') :
    ReleaseReady state' worklist' := by
  cases step with
  | tagged => exact ready.tail
  | uncounted => exact ready.tail
  | nonfinal lookup decrement => exact ready.nonfinal lookup decrement
  | final lookup final children => exact ready.final lookup bounded final children

/-- `ReleaseReady` survives every run of `SynchronousRelease` from a heap below the allocation
frontier: the worklist where the run stops is `ReleaseReady` in the state where it stops. -/
theorem ReleaseReady.release {state state' : State} {worklist worklist' : List Value}
    (ready : ReleaseReady state worklist) (bounded : state.HeapBelowNext)
    (release : SynchronousRelease worklist state worklist' state') :
    ReleaseReady state' worklist' := by
  induction release with
  | refl => exact ready
  | tail step _ next => exact next (ready.step bounded step) (step.preserves_heapBelowNext bounded)

/-- A release step on a worklist is the same step on the worklist followed by `rest`. -/
theorem SynchronousReleaseStep.append {worklist worklist' : List Value} {state state' : State}
    (step : SynchronousReleaseStep worklist state worklist' state') (rest : List Value) :
    SynchronousReleaseStep (worklist ++ rest) state (worklist' ++ rest) state' := by
  cases step with
  | tagged => exact .tagged _ _ _
  | uncounted lookup references => exact .uncounted lookup references
  | nonfinal lookup decrement => exact .nonfinal lookup decrement
  | final lookup final children =>
    rw [List.cons_append, List.append_assoc]
    exact .final lookup final children

/-- A release run of a worklist is the same run of the worklist followed by `rest`, which it
leaves to the end. -/
theorem SynchronousRelease.append {worklist worklist' : List Value} {state state' : State}
    (release : SynchronousRelease worklist state worklist' state') (rest : List Value) :
    SynchronousRelease (worklist ++ rest) state (worklist' ++ rest) state' := by
  induction release with
  | refl => exact .refl _ _
  | tail step _ next => exact .tail (step.append rest) next

/-- `ReleaseReady` after the count of a reached single-threaded constructor is replaced by
`references'`, for a worklist `worklist'` whose heap values the old worklist reaches, that names
every other object at most as often as the old one, and whose occurrences of the object together
with the references of the heap to it are at most `references'`. -/
theorem ReleaseReady.replaceReferences {state : State} {worklist worklist' : List Value}
    {address : Address} {object : HeapObject} {references references' : Nat}
    (ready : ReleaseReady state worklist) (lookup : state.heap address = some object)
    (single : object.header.references = .singleThreaded references)
    (roots : ∀ target, Value.heap target ∈ worklist' → Reaches state worklist target)
    (others : ∀ target, target ≠ address →
      worklist'.count (.heap target) ≤ worklist.count (.heap target))
    (self : worklist'.count (.heap address) + state.heapRefs address ≤ references') :
    ReleaseReady
      (state.replaceObject address (object.withReferences (.singleThreaded references')))
      worklist' := by
  have reachesOf :
      ∀ {target : Address},
        Reaches (state.replaceObject address
            (object.withReferences (.singleThreaded references'))) worklist' target →
          Reaches state worklist target := by
    intro target reaches
    induction reaches with
    | root member => exact roots _ member
    | @field holder target holderObject _ holderFields _ _ _ holderLookup holderSingle
        holderPayload member reaches =>
      by_cases same : holder = address
      · subst same
        simp only [State.replaceObject, Heap.insert_self, Option.some.injEq] at holderLookup
        subst holderLookup
        exact .field reaches lookup single holderPayload member
      · simp only [State.replaceObject, Heap.insert, same, ↓reduceIte] at holderLookup
        exact .field reaches holderLookup holderSingle holderPayload member
  intro target reaches
  obtain ⟨targetObject, targetLookup, targetCounted⟩ := ready target (reachesOf reaches)
  have refs :
      (state.replaceObject address
          (object.withReferences (.singleThreaded references'))).heapRefs target =
        state.heapRefs target :=
    State.heapRefs_replaceObject lookup rfl
  by_cases same : target = address
  · subst same
    obtain rfl : object = targetObject := Option.some.inj (lookup.symm.trans targetLookup)
    obtain ⟨objectFields, usizeFields, scalarBytes, payload⟩ :
        ∃ objectFields usizeFields scalarBytes,
          object.payload = .constructor objectFields usizeFields scalarBytes := by
      rcases targetCounted with uncounted | ⟨_, objectFields, usizeFields, scalarBytes, _,
        payload, _⟩
      · rw [single] at uncounted
        cases uncounted
      · exact ⟨objectFields, usizeFields, scalarBytes, payload⟩
    refine ⟨object.withReferences (.singleThreaded references'), by
      simp [State.replaceObject], .inr ⟨references', objectFields, usizeFields, scalarBytes,
        rfl, payload, ?_⟩⟩
    rw [refs]
    exact self
  · refine ⟨targetObject, by simpa [State.replaceObject, Heap.insert, same] using targetLookup,
      targetCounted.imp id fun ⟨count', fields', usize', bytes', single', payload', bound'⟩ =>
        ⟨count', fields', usize', bytes', single', payload', ?_⟩⟩
    rw [refs]
    have := others target same
    omega

/-- `ReleaseReady` after an increment by `count` of an object that the worklist reaches, with
`count` more occurrences of the object in the worklist, when a single-threaded count has room
for `count` (otherwise it saturates to `RefCount.stuck`, which `ReleaseReady` excludes). -/
theorem ReleaseReady.increment {state : State} {worklist : List Value} {address : Address}
    {object : HeapObject} {count : Nat}
    (ready : ReleaseReady state worklist) (reached : Reaches state worklist address)
    (lookup : state.heap address = some object)
    (room : ∀ references, object.header.references = .singleThreaded references →
      references + count < 2 ^ 31) :
    ReleaseReady
      (state.replaceObject address
        (object.withReferences (object.header.references.increment count)))
      (List.replicate count (.heap address) ++ worklist) := by
  have roots : ∀ target, Value.heap target ∈ List.replicate count (.heap address) ++ worklist →
      Reaches state worklist target := by
    intro target member
    rcases List.mem_append.mp member with inReplicate | inWorklist
    · obtain rfl : target = address := Value.heap.inj (List.mem_replicate.mp inReplicate).2
      exact reached
    · exact .root inWorklist
  have others : ∀ target, target ≠ address →
      (List.replicate count (Value.heap address) ++ worklist).count (.heap target) =
        worklist.count (.heap target) := by
    intro target different
    rw [List.count_append, List.count_replicate]
    simp [Ne.symm different]
  obtain ⟨found, foundLookup, counted⟩ := ready address reached
  obtain rfl : found = object := Option.some.inj (foundLookup.symm.trans lookup)
  rcases counted with uncounted | ⟨references, objectFields, usizeFields, scalarBytes, single,
    payload, bound⟩
  · have same : found.header.references.increment count = found.header.references := by
      rw [uncounted]
      rfl
    rw [same, State.replaceObject_withReferences_self lookup]
    intro target reaches
    obtain ⟨targetObject, targetLookup, targetCounted⟩ := ready target (reaches.of_roots roots)
    refine ⟨targetObject, targetLookup, ?_⟩
    by_cases equal : target = address
    · subst equal
      obtain rfl : targetObject = found := Option.some.inj (targetLookup.symm.trans lookup)
      exact .inl uncounted
    · rw [others target equal]
      exact targetCounted
  · have increased :
        found.header.references.increment count = .singleThreaded (references + count) := by
      rw [single]
      simp only [RefCount.increment, room references single, ↓reduceIte]
    rw [increased]
    refine ready.replaceReferences lookup single roots
      (fun target different => Nat.le_of_eq (others target different)) ?_
    rw [List.count_append, List.count_replicate_self]
    omega

/-- Allocating an object adds the references of its payload to `heapRefs`. -/
theorem State.heapRefs_allocate {state : State} {object : HeapObject} (address : Address) :
    (state.allocate object).1.heapRefs address =
      state.heapRefs address + object.payload.refsTo address := by
  unfold State.heapRefs
  simp only [State.allocate, List.range_succ, List.map_append, List.sum_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Heap.insert_self]
  congr 1
  congr 1
  apply List.map_congr_left
  intro holder member
  have different : holder ≠ state.next := Nat.ne_of_lt (List.mem_range.mp member)
  simp [Heap.insert, different]

/-- Every object field of a constructor of the heap names an address below the frontier. -/
def State.FieldsBelowNext (state : State) : Prop :=
  ∀ {holder address : Address} {object : HeapObject} {objectFields : List Value}
    {usizeFields : List UInt64} {scalarBytes : List UInt8},
    state.heap holder = some object →
      object.payload = .constructor objectFields usizeFields scalarBytes →
        Value.heap address ∈ objectFields → address < state.next

/-- No constructor of a heap whose constructors name only addresses below its frontier names the
frontier. -/
theorem State.heapRefs_next {state : State} (fields : state.FieldsBelowNext) :
    state.heapRefs state.next = 0 := by
  have zero : ∀ terms : List Nat, (∀ term ∈ terms, term = 0) → terms.sum = 0 := by
    intro terms
    induction terms with
    | nil => intro _; rfl
    | cons term terms rest =>
      intro allZero
      rw [List.sum_cons, allZero term (List.mem_cons_self ..),
        rest fun other member => allZero other (List.mem_cons_of_mem _ member)]
  apply zero
  intro term member
  obtain ⟨holder, _, rfl⟩ := List.mem_map.mp member
  split
  · next object lookup =>
    unfold Payload.refsTo
    split
    · next objectFields usizeFields scalarBytes payload =>
      exact List.count_eq_zero.mpr fun named => Nat.lt_irrefl _ (fields lookup payload named)
    · rfl
  · rfl

/-- `ReleaseReady` after the allocation of a constructor whose object fields leave the
worklist: the fresh object, of count 1, joins the worklist in their place, on a heap below its
frontier whose constructors name only addresses below it. -/
theorem ReleaseReady.allocateConstructor {state : State} {worklist objectFields : List Value}
    {info : Lean.Compiler.LCNF.CtorInfo}
    (ready : ReleaseReady state (objectFields ++ worklist)) (bounded : state.HeapBelowNext)
    (fields : state.FieldsBelowNext) :
    ReleaseReady (state.allocateConstructor info objectFields).1
      (.heap state.next :: worklist) := by
  have notNamed : ∀ {values : List Value},
      (∀ address, Value.heap address ∈ values → Value.heap address ∈ objectFields ++ worklist) →
        Value.heap state.next ∉ values := by
    intro values names named
    obtain ⟨object, lookup, _⟩ := ready state.next (.root (names _ named))
    exact Nat.lt_irrefl _ (bounded _ object lookup)
  have reachesOf :
      ∀ {target : Address},
        Reaches (state.allocateConstructor info objectFields).1 (.heap state.next :: worklist)
            target →
          target = state.next ∨ Reaches state (objectFields ++ worklist) target := by
    intro target reaches
    induction reaches with
    | root member =>
      rcases List.mem_cons.mp member with same | inWorklist
      · exact .inl (Value.heap.inj same)
      · exact .inr (.root (List.mem_append_right _ inWorklist))
    | @field holder target holderObject _ holderFields _ _ _ holderLookup holderSingle
        holderPayload member reaches =>
      by_cases same : holder = state.next
      · subst same
        simp only [State.allocateConstructor_lookup, Option.some.injEq] at holderLookup
        subst holderLookup
        simp only [HeapObject.initialConstructor, Payload.constructor.injEq] at holderPayload
        obtain ⟨rfl, -, -⟩ := holderPayload
        exact .inr (.root (List.mem_append_left _ member))
      · have lookup : state.heap holder = some holderObject := by
          simpa [State.allocateConstructor, State.allocate, Heap.insert, same] using holderLookup
        rcases reaches with equal | reached
        · exact absurd equal same
        · exact .inr (.field reached lookup holderSingle holderPayload member)
  have refs : ∀ target,
      (state.allocateConstructor info objectFields).1.heapRefs target =
        state.heapRefs target + objectFields.count (.heap target) :=
    fun target => State.heapRefs_allocate target
  intro target reaches
  rcases reachesOf reaches with rfl | reached
  · refine ⟨HeapObject.initialConstructor info objectFields,
      State.allocateConstructor_lookup .., .inr ⟨1, objectFields, _, _, rfl, rfl, ?_⟩⟩
    have inWorklist := List.count_eq_zero.mpr
      (notNamed (values := worklist) fun _ member => List.mem_append_right _ member)
    have inFields := List.count_eq_zero.mpr
      (notNamed (values := objectFields) fun _ member => List.mem_append_left _ member)
    have nothing := State.heapRefs_next fields
    rw [refs, List.count_cons_self]
    omega
  · obtain ⟨object, lookup, counted⟩ := ready target reached
    have different : target ≠ state.next := Nat.ne_of_lt (bounded _ _ lookup)
    refine ⟨object, by simp [State.allocateConstructor, State.allocate, Heap.insert, different,
      lookup], counted.imp id fun ⟨references, fields', usize', bytes', single, payload,
        bound⟩ => ⟨references, fields', usize', bytes', single, payload, ?_⟩⟩
    have once : (Value.heap state.next :: worklist).count (.heap target) =
        worklist.count (.heap target) := by
      simp [Ne.symm different]
    rw [List.count_append] at bound
    rw [refs, once]
    omega

/-- `LocalsReady` depends on the order of the locals only up to permutation. -/
theorem LocalsReady.perm {state : State} {locals locals' : List Lean.FVarId}
    (ready : LocalsReady state locals) (perm : locals.Perm locals') :
    LocalsReady state locals' :=
  ReleaseReady.perm ready (perm.filterMap _)

/-- `LocalsReady` survives dropping locals. -/
theorem LocalsReady.sublist {state : State} {locals locals' : List Lean.FVarId}
    (ready : LocalsReady state locals) (sublist : locals'.Sublist locals) :
    LocalsReady state locals' :=
  ReleaseReady.sub ready fun value => (sublist.filterMap _).count_le value

/-- **The decrement keeps the other locals ready.** For every count of the object: when the
local `objectId` heads the locals and reads `value`, every release run
`SynchronousRelease [value] state [] later` of that value from a heap below its frontier (one
non-final step at a count above 1, the cascade at count 1, nothing for a tagged value) leaves
the other locals `LocalsReady` in `later`. -/
theorem LocalsReady.release {state later : State} {locals : List Lean.FVarId}
    {objectId : Lean.FVarId} {value : Value}
    (ready : LocalsReady state (objectId :: locals)) (bounded : state.HeapBelowNext)
    (read : state.read objectId = some value)
    (release : SynchronousRelease [value] state [] later) :
    LocalsReady later locals := by
  have values : (objectId :: locals).filterMap state.read =
      [value] ++ locals.filterMap state.read := by
    simp [read]
  unfold LocalsReady at ready ⊢
  rw [values] at ready
  have reads : later.read = state.read := funext release.preserves_read
  rw [reads]
  exact ready.release bounded (release.append _)

/-- A write of a local that is not one of `others` keeps the values of `others`. -/
theorem State.filterMap_read_write {state : State} {others : List Lean.FVarId}
    {writtenId : Lean.FVarId} {value : Value}
    (fresh : ∀ other ∈ others, other.name ≠ writtenId.name) :
    others.filterMap (state.write writtenId value).read = others.filterMap state.read := by
  induction others with
  | nil => rfl
  | cons other others rest =>
    rw [List.filterMap_cons, List.filterMap_cons,
      State.read_write_of_name_ne _ _ _ _ (fresh other (List.mem_cons_self ..)),
      rest fun other member => fresh other (List.mem_cons_of_mem _ member)]

/-- A write of a local that is not one of the locals keeps them `LocalsReady`. -/
theorem LocalsReady.write {state : State} {locals : List Lean.FVarId} {writtenId : Lean.FVarId}
    {value : Value} (ready : LocalsReady state locals)
    (fresh : ∀ other ∈ locals, other.name ≠ writtenId.name) :
    LocalsReady (state.write writtenId value) locals := by
  unfold LocalsReady
  rw [State.filterMap_read_write fresh]
  exact ReleaseReady.of_heap_eq ready rfl rfl

/-- **A projection keeps the locals ready and its result reached.** `let y := x.i` (`oproj`) on
a value that the locals reach, a single-threaded object, writes `y` with an object field of it.
When `y` is not one of the locals, the locals stay `LocalsReady`, and the field, if a heap object,
is reached by them, which is what `LocalsReady.increment` asks for the `inc y` that makes `y`
owned. `x` itself need not be one of the locals: a borrowed `x` whose value they reach is
enough. An uncounted (persistent) object is excluded by `single`. -/
theorem LocalsReady.projection {state : State} {locals : List Lean.FVarId}
    {resultId : Lean.FVarId} {index : Nat} {object result : Value}
    (ready : LocalsReady state locals)
    (reached : ∀ address, object = .heap address →
      Reaches state (locals.filterMap state.read) address)
    (single : ∀ address found, object = .heap address → state.heap address = some found →
      ∃ references, found.header.references = .singleThreaded references)
    (projection : ObjectProjection index object state state result)
    (fresh : ∀ other ∈ locals, other.name ≠ resultId.name) :
    LocalsReady (state.write resultId result) locals ∧
      ∀ address, result = .heap address →
        Reaches (state.write resultId result)
          (locals.filterMap (state.write resultId result).read) address := by
  refine ⟨ready.write fresh, fun address same => ?_⟩
  rw [State.filterMap_read_write fresh]
  cases projection with
  | constructor lookup payload field =>
    obtain ⟨references, counted⟩ := single _ _ rfl lookup
    subst same
    have reachesHolder := reached _ rfl
    refine Reaches.of_heap_eq (state := state.write resultId _) (state' := state) rfl ?_
    exact .field reachesHolder lookup counted payload (List.mem_of_getElem? field)

/-- **An increment keeps the locals ready**, with `count` more occurrences of the incremented
local: the value of `objectId` is tagged, or an object that the locals reach (an owned local, or
a borrowed field of one) whose single-threaded count has room for `count`. -/
theorem LocalsReady.increment {state later : State} {locals : List Lean.FVarId}
    {objectId : Lean.FVarId} {value : Value} {count : Nat} {check : Bool}
    (ready : LocalsReady state locals) (read : state.read objectId = some value)
    (reached : ∀ address, value = .heap address →
      Reaches state (locals.filterMap state.read) address)
    (room : ∀ address object references, value = .heap address →
      state.heap address = some object →
        object.header.references = .singleThreaded references → references + count < 2 ^ 31)
    (step : Increment value count check false state later) :
    LocalsReady later (List.replicate count objectId ++ locals) := by
  have values : (List.replicate count objectId ++ locals).filterMap state.read =
      List.replicate count value ++ locals.filterMap state.read := by
    rw [List.filterMap_append, List.filterMap_replicate_of_some read]
  unfold LocalsReady at ready ⊢
  cases step with
  | taggedChecked payload =>
    rw [values]
    exact ready.append_unnamed fun address member => by
      cases (List.mem_replicate.mp member).2
  | heap lookup =>
    change ReleaseReady _ ((List.replicate count objectId ++ locals).filterMap state.read)
    rw [values]
    exact ready.increment (reached _ rfl) lookup fun references single =>
      room _ _ references rfl lookup single

/-- **A constructor allocation keeps the locals ready**: when the locals `arguments`, which
read the object fields `objectFields`, precede the other locals, the fresh constructor written
to a local `objectId` that is not one of the other locals takes their place, on a heap below its
frontier whose constructors name only addresses below it. -/
theorem LocalsReady.allocateConstructor {state : State} {arguments locals : List Lean.FVarId}
    {objectFields : List Value} {info : Lean.Compiler.LCNF.CtorInfo} {objectId : Lean.FVarId}
    (ready : LocalsReady state (arguments ++ locals)) (bounded : state.HeapBelowNext)
    (fields : state.FieldsBelowNext)
    (values : arguments.filterMap state.read = objectFields)
    (fresh : ∀ other ∈ locals, other.name ≠ objectId.name) :
    LocalsReady
      ((state.allocateConstructor info objectFields).1.write objectId
        (state.allocateConstructor info objectFields).2)
      (objectId :: locals) := by
  unfold LocalsReady at ready ⊢
  rw [List.filterMap_append, values] at ready
  have head :
      ((state.allocateConstructor info objectFields).1.write objectId
          (state.allocateConstructor info objectFields).2).read objectId =
        some (.heap state.next) := by
    simp [State.read_write, State.allocateConstructor]
  rw [List.filterMap_cons_some head, State.filterMap_read_write fresh]
  exact ReleaseReady.of_heap_eq (ready.allocateConstructor bounded fields) rfl rfl

/-- A path of object fields survives replacing an object of the heap by one with the same payload
whose count is single-threaded when the old one was. -/
theorem Reaches.replaceObject {state : State} {worklist : List Value} {target address : Address}
    {object replacement : HeapObject}
    (reaches : Reaches state worklist target) (lookup : state.heap address = some object)
    (payload : replacement.payload = object.payload)
    (single : ∀ references, object.header.references = .singleThreaded references →
      ∃ references', replacement.header.references = .singleThreaded references') :
    Reaches (state.replaceObject address replacement) worklist target := by
  induction reaches with
  | root member => exact .root member
  | @field holder _ holderObject _ _ _ _ _ holderLookup holderSingle holderPayload member
      reaches =>
    by_cases same : holder = address
    · subst same
      obtain rfl : holderObject = object := Option.some.inj (holderLookup.symm.trans lookup)
      obtain ⟨references', single'⟩ := single _ holderSingle
      exact .field reaches (by simp [State.replaceObject]) single'
        (payload.trans holderPayload) member
    · exact .field reaches (by simpa [State.replaceObject, Heap.insert, same] using holderLookup)
        holderSingle holderPayload member

/-- Every object of the heap has a single-threaded count: none is uncounted (persistent),
thread-shared or saturated. -/
def State.SingleThreadedHeap (state : State) : Prop :=
  ∀ address object, state.heap address = some object →
    ∃ references, object.header.references = .singleThreaded references

/-- Replacing an object by a single-threaded one keeps every object single-threaded. -/
theorem State.SingleThreadedHeap.replaceObject {state : State} {address : Address}
    {replacement : HeapObject} (single : state.SingleThreadedHeap) (references : Nat)
    (counted : replacement.header.references = .singleThreaded references) :
    (state.replaceObject address replacement).SingleThreadedHeap := by
  intro candidate found lookup
  by_cases same : candidate = address
  · subst same
    simp only [State.replaceObject, Heap.insert_self, Option.some.injEq] at lookup
    subst lookup
    exact ⟨references, counted⟩
  · exact single candidate found (by simpa [State.replaceObject, Heap.insert, same] using lookup)

/-- Every step of `SynchronousReleaseStep` keeps every object single-threaded: a non-final
decrement lowers a single-threaded count, a final one erases the object. -/
theorem SynchronousReleaseStep.singleThreadedHeap {worklist worklist' : List Value}
    {state state' : State} (step : SynchronousReleaseStep worklist state worklist' state')
    (single : state.SingleThreadedHeap) : state'.SingleThreadedHeap := by
  cases step with
  | tagged => exact single
  | uncounted => exact single
  | nonfinal lookup decrement =>
    obtain ⟨current, counted⟩ := single _ _ lookup
    rw [counted] at decrement
    rcases current with _ | _ | current
    · simp [RefCount.decrementNonfinal] at decrement
    · simp [RefCount.decrementNonfinal] at decrement
    · simp only [RefCount.decrementNonfinal, Option.some.injEq] at decrement
      subst decrement
      exact single.replaceObject (current + 1) rfl
  | final lookup =>
    intro candidate found foundLookup
    exact single candidate found (State.eraseObject_heap_some foundLookup).2

/-- Every `SynchronousRelease` keeps every object single-threaded. -/
theorem SynchronousRelease.singleThreadedHeap {worklist worklist' : List Value}
    {state state' : State} (release : SynchronousRelease worklist state worklist' state')
    (single : state.SingleThreadedHeap) : state'.SingleThreadedHeap := by
  induction release with
  | refl => exact single
  | tail step _ rest => exact rest (step.singleThreadedHeap single)

/-- A nonpersistent increment with room below the saturation bound keeps every object
single-threaded. -/
theorem Increment.singleThreadedHeap {value : Value} {count : Nat} {check : Bool}
    {state later : State} (step : Increment value count check false state later)
    (single : state.SingleThreadedHeap)
    (room : ∀ address object references, value = .heap address →
      state.heap address = some object →
        object.header.references = .singleThreaded references → references + count < 2 ^ 31) :
    later.SingleThreadedHeap := by
  cases step with
  | taggedChecked => exact single
  | heap lookup =>
    obtain ⟨references, counted⟩ := single _ _ lookup
    refine single.replaceObject (references + count) ?_
    show RefCount.increment _ count = _
    rw [counted]
    simp only [RefCount.increment, room _ _ _ rfl lookup counted, ↓reduceIte]

/-- Replacing an object by one with the same payload keeps every field below the frontier. -/
theorem State.FieldsBelowNext.replaceObject {state : State} {address : Address}
    {object replacement : HeapObject} (fields : state.FieldsBelowNext)
    (lookup : state.heap address = some object) (payload : replacement.payload = object.payload) :
    (state.replaceObject address replacement).FieldsBelowNext := by
  intro holder target found objectFields usizeFields scalarBytes foundLookup foundPayload member
  by_cases same : holder = address
  · subst same
    simp only [State.replaceObject, Heap.insert_self, Option.some.injEq] at foundLookup
    subst foundLookup
    exact fields lookup (payload.symm.trans foundPayload) member
  · exact fields (by simpa [State.replaceObject, Heap.insert, same] using foundLookup)
      foundPayload member

/-- Every step of `SynchronousReleaseStep` keeps every field below the frontier: it changes a
count or erases an object, and keeps the frontier. -/
theorem SynchronousReleaseStep.fieldsBelowNext {worklist worklist' : List Value}
    {state state' : State} (step : SynchronousReleaseStep worklist state worklist' state')
    (fields : state.FieldsBelowNext) : state'.FieldsBelowNext := by
  cases step with
  | tagged => exact fields
  | uncounted => exact fields
  | nonfinal lookup => apply fields.replaceObject lookup; rfl
  | final lookup =>
    intro holder target found objectFields usizeFields scalarBytes foundLookup payload member
    exact fields (State.eraseObject_heap_some foundLookup).2 payload member

/-- Every `SynchronousRelease` keeps every field below the frontier. -/
theorem SynchronousRelease.fieldsBelowNext {worklist worklist' : List Value}
    {state state' : State} (release : SynchronousRelease worklist state worklist' state')
    (fields : state.FieldsBelowNext) : state'.FieldsBelowNext := by
  induction release with
  | refl => exact fields
  | tail step _ rest => exact rest (step.fieldsBelowNext fields)

/-- A nonpersistent increment keeps every field below the frontier. -/
theorem Increment.fieldsBelowNext {value : Value} {count : Nat} {check : Bool}
    {state later : State} (step : Increment value count check false state later)
    (fields : state.FieldsBelowNext) : later.FieldsBelowNext := by
  cases step with
  | taggedChecked => exact fields
  | heap lookup => apply fields.replaceObject lookup; rfl

/-- A path from the object fields of a new constructor or from the rest of the worklist survives
its allocation on a heap below its frontier, from the new object in place of its fields. -/
theorem Reaches.allocateConstructor {state : State} {worklist objectFields : List Value}
    {info : Lean.Compiler.LCNF.CtorInfo} {target : Address} (bounded : state.HeapBelowNext)
    (reaches : Reaches state (objectFields ++ worklist) target) :
    Reaches (state.allocateConstructor info objectFields).1 (.heap state.next :: worklist)
      target := by
  induction reaches with
  | root member =>
    rcases List.mem_append.mp member with inFields | inWorklist
    · exact .field (.root (List.mem_cons_self ..)) (State.allocateConstructor_lookup ..) rfl rfl
        inFields
    · exact .root (List.mem_cons_of_mem _ inWorklist)
  | field _ lookup single payload member reaches =>
    exact .field reaches (by simp [State.allocateConstructor, State.allocate, Heap.insert,
      Nat.ne_of_lt (bounded _ _ lookup), lookup]) single payload member

/--
`OwnedLocalsReady owned borrowed state`: the owned locals `owned` are `LocalsReady` on a heap
below its frontier whose objects are all single-threaded (`State.SingleThreadedHeap`) and name
only addresses below it (`State.FieldsBelowNext`), and every borrowed local of `borrowed` that
holds a heap object holds one that the owned locals reach. It is the source fact of a counted run
on owned locals: an increment of an owned or borrowed local adds an owned copy, a projection adds
a borrowed local, a constructor replaces its owned arguments, and a decrement of an owned local
drops it and forgets the borrowed ones.
-/
def OwnedLocalsReady (owned borrowed : List Lean.FVarId) (state : State) : Prop :=
  LocalsReady state owned ∧ state.HeapBelowNext ∧ state.SingleThreadedHeap ∧
    state.FieldsBelowNext ∧
      ∀ borrowedId ∈ borrowed, ∀ address, state.read borrowedId = some (.heap address) →
        Reaches state (owned.filterMap state.read) address

/--
`ArgumentsReady arguments state`: the values `arguments` form a `ReleaseReady` worklist of
`state`, on a heap below its frontier whose objects are all single-threaded
(`State.SingleThreadedHeap`) and name only addresses below it (`State.FieldsBelowNext`). It is
the caller-side entry precondition of a counted run on owned parameters: locals that read
`arguments` are `OwnedLocalsReady` with no borrowed local (`OwnedLocalsReady.of_arguments`). It
depends on the state only through its heap and its frontier (`ArgumentsReady.of_heap_eq`).
-/
def ArgumentsReady (arguments : List Value) (state : State) : Prop :=
  ReleaseReady state arguments ∧ state.HeapBelowNext ∧ state.SingleThreadedHeap ∧
    state.FieldsBelowNext

/-- `ArgumentsReady` depends on the state only through its heap and its allocation frontier. -/
theorem ArgumentsReady.of_heap_eq {arguments : List Value} {state state' : State}
    (ready : ArgumentsReady arguments state) (heap_eq : state'.heap = state.heap)
    (next_eq : state'.next = state.next) : ArgumentsReady arguments state' := by
  obtain ⟨release, below, single, fields⟩ := ready
  refine ⟨release.of_heap_eq heap_eq next_eq, fun address object lookup => ?_,
    fun address object lookup => ?_, fun lookup payload member => ?_⟩
  · rw [heap_eq] at lookup
    rw [next_eq]
    exact below address object lookup
  · rw [heap_eq] at lookup
    exact single address object lookup
  · rw [heap_eq] at lookup
    rw [next_eq]
    exact fields lookup payload member

/-- Locals whose values are `ArgumentsReady` are `OwnedLocalsReady` with no borrowed local. -/
theorem OwnedLocalsReady.of_arguments {owned : List Lean.FVarId} {state : State}
    (ready : ArgumentsReady (owned.filterMap state.read) state) :
    OwnedLocalsReady owned [] state :=
  ⟨ready.1, ready.2.1, ready.2.2.1, ready.2.2.2, fun _ member => nomatch member⟩

/-- An owned or borrowed local that holds a heap object holds one that the owned locals reach. -/
theorem OwnedLocalsReady.reached {owned borrowed : List Lean.FVarId} {state : State}
    {objectId : Lean.FVarId} {address : Address} (ready : OwnedLocalsReady owned borrowed state)
    (source : objectId ∈ owned ∨ objectId ∈ borrowed)
    (read : state.read objectId = some (.heap address)) :
    Reaches state (owned.filterMap state.read) address := by
  rcases source with member | member
  · exact .root (List.mem_filterMap.mpr ⟨objectId, member, read⟩)
  · exact ready.2.2.2.2 objectId member address read

/-- An owned local that holds a heap object holds an allocated single-threaded one. -/
theorem OwnedLocalsReady.single {owned borrowed : List Lean.FVarId} {state : State}
    {objectId : Lean.FVarId} {address : Address} (ready : OwnedLocalsReady owned borrowed state)
    (member : objectId ∈ owned) (read : state.read objectId = some (.heap address)) :
    ∃ object references, state.heap address = some object ∧
      object.header.references = .singleThreaded references := by
  obtain ⟨object, lookup, _⟩ := ready.1 address (ready.reached (.inl member) read)
  obtain ⟨references, counted⟩ := ready.2.2.1 address object lookup
  exact ⟨object, references, lookup, counted⟩

/-- A permutation of the owned locals keeps `OwnedLocalsReady`. -/
theorem OwnedLocalsReady.perm {owned owned' borrowed : List Lean.FVarId} {state : State}
    (ready : OwnedLocalsReady owned borrowed state) (perm : owned.Perm owned') :
    OwnedLocalsReady owned' borrowed state :=
  ⟨ready.1.perm perm, ready.2.1, ready.2.2.1, ready.2.2.2.1, fun borrowedId member address read =>
    (ready.2.2.2.2 borrowedId member address read).mono fun _ inOwned =>
      (perm.filterMap _).subset inOwned⟩

/-- **The increment step on owned locals.** `inc x n` of an owned or borrowed local `x`, with room
below the saturation bound, adds `n` owned copies of `x` and keeps the borrowed locals reached. -/
theorem OwnedLocalsReady.increment {owned borrowed : List Lean.FVarId} {state later : State}
    {objectId : Lean.FVarId} {value : Value} {count : Nat} {check : Bool}
    (ready : OwnedLocalsReady owned borrowed state)
    (source : objectId ∈ owned ∨ objectId ∈ borrowed)
    (read : state.read objectId = some value)
    (room : ∀ address object references, value = .heap address →
      state.heap address = some object →
        object.header.references = .singleThreaded references → references + count < 2 ^ 31)
    (step : Increment value count check false state later) :
    OwnedLocalsReady (List.replicate count objectId ++ owned) borrowed later := by
  have reached : ∀ address, value = .heap address →
      Reaches state (owned.filterMap state.read) address := by
    intro address same
    subst same
    exact ready.reached source read
  have reads : later.read = state.read :=
    funext (Increment.preserves_read _ _ _ _ _ _ step)
  have more : ∀ address, Value.heap address ∈ owned.filterMap state.read →
      Value.heap address ∈ (List.replicate count objectId ++ owned).filterMap state.read := by
    intro address member
    obtain ⟨local_, inOwned, localRead⟩ := List.mem_filterMap.mp member
    exact List.mem_filterMap.mpr ⟨local_, List.mem_append_right _ inOwned, localRead⟩
  refine ⟨LocalsReady.increment ready.1 read reached room step, ?_,
    step.singleThreadedHeap ready.2.2.1 room, step.fieldsBelowNext ready.2.2.2.1,
    fun borrowedId member address borrowedRead => ?_⟩
  · cases step with
    | taggedChecked => exact ready.2.1
    | heap lookup => exact State.replaceObject_heapBelowNext _ _ _ _ ready.2.1 lookup
  · rw [reads] at borrowedRead ⊢
    have reachedBefore := (ready.2.2.2.2 borrowedId member address borrowedRead).mono more
    cases step with
    | taggedChecked => exact reachedBefore
    | heap lookup =>
      exact reachedBefore.replaceObject lookup rfl fun references counted =>
        ⟨references + count, by
          show RefCount.increment _ count = _
          rw [counted]
          simp only [RefCount.increment, room _ _ _ rfl lookup counted, ↓reduceIte]⟩

/-- **The projection step on owned locals.** `let y := x.i` (`oproj`) of an owned or borrowed
local `x`, where `y` is not an owned local, keeps the owned locals and adds `y` to the borrowed
ones (`LocalsReady.projection`). -/
theorem OwnedLocalsReady.projection {owned borrowed : List Lean.FVarId} {state : State}
    {objectId resultId : Lean.FVarId} {index : Nat} {object result : Value}
    (ready : OwnedLocalsReady owned borrowed state)
    (source : objectId ∈ owned ∨ objectId ∈ borrowed)
    (read : state.read objectId = some object)
    (projection : ObjectProjection index object state state result)
    (fresh : ∀ other ∈ owned, other.name ≠ resultId.name) :
    OwnedLocalsReady owned (resultId :: borrowed) (state.write resultId result) := by
  obtain ⟨localsReady, reachedResult⟩ := LocalsReady.projection ready.1
    (fun address same => ready.reached source (same ▸ read))
    (fun address found _ lookup => ready.2.2.1 address found lookup) projection fresh
  refine ⟨localsReady, ready.2.1, ready.2.2.1, ready.2.2.2.1,
    fun borrowedId member address borrowedRead => ?_⟩
  rw [State.read_write] at borrowedRead
  split at borrowedRead
  · exact reachedResult address (Option.some.inj borrowedRead)
  · rename_i different
    have inBorrowed : borrowedId ∈ borrowed :=
      (List.mem_cons.mp member).resolve_left fun same => different (same ▸ rfl)
    rw [State.filterMap_read_write fresh]
    exact Reaches.of_heap_eq (state' := state) rfl
      (ready.2.2.2.2 borrowedId inBorrowed address borrowedRead)

/-- **A scalar write on owned locals.** A write of a value that is not a heap object to a local
that is not an owned local keeps the owned and borrowed locals (`LocalsReady.write`); a borrowed
local that it overwrites holds no heap object afterwards. -/
theorem OwnedLocalsReady.write {owned borrowed : List Lean.FVarId} {state : State}
    {writtenId : Lean.FVarId} {value : Value} (ready : OwnedLocalsReady owned borrowed state)
    (fresh : ∀ other ∈ owned, other.name ≠ writtenId.name)
    (scalar : ∀ address, value ≠ .heap address) :
    OwnedLocalsReady owned borrowed (state.write writtenId value) := by
  refine ⟨ready.1.write fresh, ready.2.1, ready.2.2.1, ready.2.2.2.1,
    fun borrowedId member address borrowedRead => ?_⟩
  rw [State.filterMap_read_write fresh]
  rw [State.read_write] at borrowedRead
  split at borrowedRead
  · exact absurd (Option.some.inj borrowedRead) (scalar address)
  · exact Reaches.of_heap_eq (state' := state) rfl
      (ready.2.2.2.2 borrowedId member address borrowedRead)

/-- **The decrement step on owned locals.** The source release of the owned local `x` heading the
owned locals leaves the others `OwnedLocalsReady` with no borrowed local, for every count of the
object (`LocalsReady.release`). -/
theorem OwnedLocalsReady.release {owned borrowed : List Lean.FVarId} {state later : State}
    {objectId : Lean.FVarId} {value : Value}
    (ready : OwnedLocalsReady (objectId :: owned) borrowed state)
    (read : state.read objectId = some value)
    (release : SynchronousRelease [value] state [] later) :
    OwnedLocalsReady owned [] later :=
  ⟨ready.1.release ready.2.1 read release, release.preserves_heapBelowNext ready.2.1,
    release.singleThreadedHeap ready.2.2.1, release.fieldsBelowNext ready.2.2.2.1,
    fun _ member => nomatch member⟩

/-- **The constructor step on owned locals.** `let x := ctor ys` of owned locals `ys` heading
the owned locals, where `x` is not one of the other owned locals, replaces `ys` by `x` and keeps
the borrowed locals reached, through the new object (`LocalsReady.allocateConstructor`). -/
theorem OwnedLocalsReady.allocateConstructor {arguments owned borrowed : List Lean.FVarId}
    {state : State} {objectFields : List Value} {info : Lean.Compiler.LCNF.CtorInfo}
    {objectId : Lean.FVarId}
    (ready : OwnedLocalsReady (arguments ++ owned) borrowed state)
    (values : arguments.filterMap state.read = objectFields)
    (fresh : ∀ other ∈ owned, other.name ≠ objectId.name) :
    OwnedLocalsReady (objectId :: owned) borrowed
      ((state.allocateConstructor info objectFields).1.write objectId
        (state.allocateConstructor info objectFields).2) := by
  have roots : ∀ address, Value.heap address ∈ objectFields → address < state.next := by
    intro address member
    obtain ⟨object, lookup, _⟩ := ready.1 address (.root (by
      rw [List.filterMap_append, values]
      exact List.mem_append_left _ member))
    exact ready.2.1 _ _ lookup
  have heap_eq :
      ((state.allocateConstructor info objectFields).1.write objectId
          (state.allocateConstructor info objectFields).2).heap =
        state.heap.insert state.next (HeapObject.initialConstructor info objectFields) :=
    rfl
  refine ⟨LocalsReady.allocateConstructor ready.1 ready.2.1 ready.2.2.2.1 values fresh,
    State.allocate_heapBelowNext _ _ ready.2.1, fun address object lookup => ?_,
    fun {holder} {address} {object} {_} {_} {_} lookup payload member => ?_,
    fun borrowedId member address borrowedRead => ?_⟩
  · rw [heap_eq] at lookup
    by_cases same : address = state.next
    · subst same
      rw [Heap.insert_self, Option.some.injEq] at lookup
      subst lookup
      exact ⟨1, rfl⟩
    · rw [Heap.insert_other _ _ _ _ same] at lookup
      exact ready.2.2.1 address object lookup
  · rw [heap_eq] at lookup
    show address < state.next + 1
    by_cases same : holder = state.next
    · subst same
      rw [Heap.insert_self, Option.some.injEq] at lookup
      subst lookup
      simp only [HeapObject.initialConstructor, Payload.constructor.injEq] at payload
      rw [← payload.1] at member
      exact Nat.lt_succ_of_lt (roots address member)
    · rw [Heap.insert_other _ _ _ _ same] at lookup
      exact Nat.lt_succ_of_lt (ready.2.2.2.1 lookup payload member)
  · have head :
        ((state.allocateConstructor info objectFields).1.write objectId
            (state.allocateConstructor info objectFields).2).read objectId =
          some (.heap state.next) := by
      simp [State.read_write, State.allocateConstructor]
    rw [List.filterMap_cons_some head, State.filterMap_read_write fresh]
    rw [State.read_write] at borrowedRead
    split at borrowedRead
    · cases Option.some.inj borrowedRead
      exact .root (List.mem_cons_self ..)
    · have reached := ready.2.2.2.2 borrowedId member address
        (by rw [State.read_allocateConstructor] at borrowedRead; exact borrowedRead)
      rw [List.filterMap_append, values] at reached
      exact Reaches.of_heap_eq (state' := (state.allocateConstructor info objectFields).1) rfl
        (reached.allocateConstructor ready.2.1)

/-- A constructor of count 1 whose only object field is a constructor of count 1, at
addresses 0 and 1, with the locals `locals`. -/
def State.parentChild (locals : Lean.FVarId → Option Value) : State where
  locals := locals
  heap := fun address =>
    if address = 0 then
      some ⟨⟨.singleThreaded 1, 0, 1⟩, .constructor [.heap 1] [] []⟩
    else if address = 1 then
      some ⟨⟨.singleThreaded 1, 0, 0⟩, .constructor [] [] []⟩
    else none
  next := 2

/-- `ReleaseReady` holds of the parent of `State.parentChild`: freeing it frees the child. -/
theorem State.parentChild_releaseReady (locals : Lean.FVarId → Option Value) :
    ReleaseReady (State.parentChild locals) [.heap 0] := by
  have reached : ∀ {address}, Reaches (State.parentChild locals) [.heap 0] address →
      address = 0 ∨ address = 1 := by
    intro address reaches
    induction reaches with
    | root member =>
        simp only [List.mem_singleton, Value.heap.injEq] at member
        exact .inl member
    | field _ lookup _ payload member reaches =>
        rcases reaches with rfl | rfl
        · simp only [State.parentChild, ↓reduceIte, Option.some.injEq] at lookup
          subst lookup
          cases payload
          simp only [List.mem_singleton, Value.heap.injEq] at member
          exact .inr member
        · simp only [State.parentChild, Nat.one_ne_zero, ↓reduceIte, Option.some.injEq] at lookup
          subst lookup
          cases payload
          cases member
  intro address reaches
  rcases reached reaches with rfl | rfl
  · exact ⟨_, rfl, .inr ⟨1, [.heap 1], [], [], rfl, rfl,
      show _ + (State.parentChild fun _ => none).heapRefs 0 ≤ 1 by decide⟩⟩
  · exact ⟨_, rfl, .inr ⟨1, [], [], [], rfl, rfl,
      show _ + (State.parentChild fun _ => none).heapRefs 1 ≤ 1 by decide⟩⟩

/-- The release of the parent of `State.parentChild` frees both objects, the child after the
parent. -/
theorem State.parentChild_release (locals : Lean.FVarId → Option Value) :
    SynchronousRelease [.heap 0] (State.parentChild locals) []
      (((State.parentChild locals).eraseObject 0).eraseObject 1) :=
  .tail (.final (object := ⟨⟨.singleThreaded 1, 0, 1⟩, .constructor [.heap 1] [] []⟩) rfl
      .singleThreaded rfl)
    (.tail (.final (object := ⟨⟨.singleThreaded 1, 0, 0⟩, .constructor [] [] []⟩) rfl
      .singleThreaded rfl) (.refl _ _))

/-- A local `objectId` that holds the parent of `State.parentChild` is `LocalsReady`: its
release frees the parent and the child. -/
theorem State.parentChild_localsReady {locals : Lean.FVarId → Option Value}
    {objectId : Lean.FVarId} (holds : locals objectId = some (.heap 0)) :
    LocalsReady (State.parentChild locals) [objectId] := by
  have values : [objectId].filterMap (State.parentChild locals).read = [.heap 0] := by
    simp [State.read, State.parentChild, holds]
  rw [LocalsReady, values]
  exact State.parentChild_releaseReady _

end LeanCodegen.Runtime
