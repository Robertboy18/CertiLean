/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.RefCount.OwnedRelease
public import CertiLean.Runtime.RefCount.ReleaseRun
public import CertiLean.Runtime.ReleaseOrder

/-!
# Releases of objects of the kinds that the cascade frees

`lean_del_core` frees every object whose count reaches zero, in its own order. The source release
does the same in depth-first order, and a release that ends does so in every order with the same
final state (`SynchronousReleaseAny`). So the C release needs no bound on the counts from the
heap: when the source release ends, it is enough that every object that it frees is of a kind that
the cascade frees.

* `HeapObject.Released closures bigs scalars arrays thunks`: when a release changes the count of the
  object and the source model releases its payload, the cascade frees that payload
  (`Payload.Cascades`).
* `Heap.counted`: the objects of a heap whose count a release changes, all but the persistent and
  the stuck ones.
* `ReleaseKinds state worklist closures bigs scalars arrays thunks`: every object that the worklist
  owns through counted objects (`OwnedReach` in `Heap.counted`) is `HeapObject.Released`.
  `ReleaseReady` gives it (`ReleaseReady.kinds`), and every release run keeps it
  (`ReleaseKinds.release`); it asks nothing of the counts.
* `ReleaseRuns state worklist closures bigs scalars arrays thunks`: `ReleaseKinds` of a worklist
  whose release ends. Every step of the release keeps it (`ReleaseRuns.step`), the objects of the
  worklist are allocated (`ReleaseRuns.allocated`), the cascade frees each one of a final count
  (`ReleaseRuns.cascades`), and such an object is on the worklist at most once
  (`ReleaseRuns.count_le_one`).
* `State.ReleasedHeap closures bigs scalars arrays thunks`: every allocated object is
  `HeapObject.Released`; then every worklist is `ReleaseKinds` (`State.ReleasedHeap.kinds`).

The source model has no release for a task, a promise and an external object whose finalizer may run
other code (`Payload.synchronousChildren?` is `none`), so no run that ends frees one, and each is
`HeapObject.Released` at every count (`HeapObject.Released.of_children_eq_none`).

All hold for every state and every worklist.
-/

@[expose] public section

namespace CertiLean.Runtime

/-- `object.Released closures bigs scalars arrays thunks`: when a release changes the count of
`object` (`RefCount.count?`: it is single-threaded or thread-shared) and the source model releases
its payload (`Payload.synchronousChildren?`), the release cascade frees that payload at the flags
(`Payload.Cascades`). It holds of every persistent and stuck object, and of every task, promise and
external object of a class that is not plain (`PlainClass`), which no source release frees. At a
flag that is `false` it excludes the counted objects of the kinds of that flag, a thunk or a
reference for `thunks`. -/
def HeapObject.Released (object : HeapObject) (closures : Bool := false) (bigs : Bool := false)
    (scalars : Bool := false) (arrays : Bool := false) (thunks : Bool := false) : Prop :=
  ∀ count children, object.header.references.count? = some count →
    object.payload.synchronousChildren? = some children →
      object.payload.Cascades closures bigs scalars arrays thunks

/-- The objects of a heap whose count a release changes (`RefCount.count?`): all but the persistent
and the stuck ones. -/
def Heap.counted (heap : Heap) : Heap := fun address =>
  (heap address).filter fun object => object.header.references.count?.isSome

/-- A counted object of the heap is an object of the heap whose count is a number. -/
theorem Heap.counted_eq_some {heap : Heap} {address : Address} {object : HeapObject} :
    heap.counted address = some object ↔
      heap address = some object ∧ ∃ count, object.header.references.count? = some count := by
  simp [Heap.counted, Option.filter_eq_some_iff, Option.isSome_iff_exists]

/-- `ReleaseKinds state worklist closures bigs scalars arrays thunks`: every allocated object of
`state` that the worklist owns through counted objects (`OwnedReach` in `Heap.counted`) is
`HeapObject.Released` at the flags. The objects that a release of the worklist may free are among
these. There can be more: an object with another reference keeps it, and the release then frees neither
the object nor its children. It asks nothing of the counts, so it does not say that the release of the
worklist ends. -/
def ReleaseKinds (state : State) (worklist : List Value) (closures : Bool := false)
    (bigs : Bool := false) (scalars : Bool := false) (arrays : Bool := false)
    (thunks : Bool := false) : Prop :=
  ∀ address object, OwnedReach state.heap.counted worklist address →
    state.heap address = some object → object.Released closures bigs scalars arrays thunks

/-- `state.ReleasedHeap closures bigs scalars arrays thunks`: every allocated object of `state` is
`HeapObject.Released` at the flags. -/
def State.ReleasedHeap (state : State) (closures : Bool := false) (bigs : Bool := false)
    (scalars : Bool := false) (arrays : Bool := false) (thunks : Bool := false) : Prop :=
  ∀ address object, state.heap address = some object →
    object.Released closures bigs scalars arrays thunks

variable {closures bigs scalars arrays thunks : Bool} {state : State} {worklist : List Value}

namespace HeapObject.Released

variable {object : HeapObject}

/-- An object whose payload the cascade frees is released, at every count. -/
theorem of_cascades (cascades : object.payload.Cascades closures bigs scalars arrays thunks) :
    object.Released closures bigs scalars arrays thunks := fun _ _ _ _ => cascades

/-- An object whose count no release changes, a persistent or a stuck one, is released, at every
payload. -/
theorem of_count?_eq_none (absent : object.header.references.count? = none) :
    object.Released closures bigs scalars arrays thunks :=
  fun _ _ counted _ => nomatch absent.symm.trans counted

/-- An object whose payload has no release in the source model (a task, a promise, an external
object of a class that is not plain) is released, at every count: no release that ends frees it. -/
theorem of_children_eq_none (absent : object.payload.synchronousChildren? = none) :
    object.Released closures bigs scalars arrays thunks :=
  fun _ _ _ released => nomatch absent.symm.trans released

/-- An external object is released at `scalars`, at every count and every class: the cascade frees
one of a plain class (`PlainClass`), and no source release frees another one. -/
theorem of_external {cls data : Nat} (payload : object.payload = .external cls data) :
    object.Released closures bigs true arrays thunks := by
  by_cases plain : PlainClass cls
  · exact of_cascades (.inr (.inr (.inr (.inl
      ⟨rfl, .external, .inr (.inr ⟨rfl, cls, data, payload, plain⟩)⟩))))
  · exact of_children_eq_none (by rw [payload]; simp [Payload.synchronousChildren?, plain])

/-- A released object stays so at a new count that a release changes only when it changes the old
one. -/
theorem withReferences {references : RefCount}
    (released : object.Released closures bigs scalars arrays thunks)
    (counted : ∀ count, references.count? = some count →
      ∃ before, object.header.references.count? = some before) :
    (object.withReferences references).Released closures bigs scalars arrays thunks :=
  fun count children found held =>
    let ⟨before, old⟩ := counted count found
    released before children old held

end HeapObject.Released

/-- On a heap of released kinds every worklist is `ReleaseKinds`. -/
theorem State.ReleasedHeap.kinds (heap : state.ReleasedHeap closures bigs scalars arrays thunks)
    (worklist : List Value) : ReleaseKinds state worklist closures bigs scalars arrays thunks :=
  fun address object _ lookup => heap address object lookup

/-- A `ReleaseReadyExcept` worklist is `ReleaseKinds`: it forgets the counts and the cells. A
counted object that a ready worklist reaches is single-threaded and the cascade frees it, so its
children are reached too (`ReachesWith.child`). -/
theorem ReleaseReadyExcept.kinds {cells : List Address}
    (ready : ReleaseReadyExcept cells state worklist closures bigs scalars arrays thunks) :
    ReleaseKinds state worklist closures bigs scalars arrays thunks := by
  have cascades : ∀ {address object count}, ReachesWith arrays thunks state worklist address →
      state.heap address = some object → object.header.references.count? = some count →
        ∃ references, object.header.references = .singleThreaded references ∧
          object.payload.Cascades closures bigs scalars arrays thunks := by
    intro address object count reaches lookup counted
    obtain ⟨_, _, found, held⟩ := ready address reaches
    obtain rfl := Option.some.inj (lookup.symm.trans found)
    rcases held with uncounted | stuck | ⟨references, single, cascades, _⟩
    · rw [uncounted] at counted
      cases counted
    · rw [stuck] at counted
      cases counted
    · exact ⟨references, single, cascades⟩
  intro address object owns lookup count children counted _
  refine (cascades (owns.within (held := ReachesWith arrays thunks state worklist)
    (fun _ member => .root member) ?_) lookup counted).elim fun _ held => held.2
  intro holder target holderObject values reaches found children member
  obtain ⟨found, _, counted⟩ := Heap.counted_eq_some.mp found
  obtain ⟨_, single, cascades⟩ := cascades reaches found counted
  exact .child reaches found single cascades children member

/-- A `ReleaseReady` worklist is `ReleaseKinds`: it forgets the counts. -/
theorem ReleaseReady.kinds
    (ready : ReleaseReady state worklist closures bigs scalars arrays thunks) :
    ReleaseKinds state worklist closures bigs scalars arrays thunks :=
  (ReleaseReadyExcept.nil_iff.mpr ready).kinds

/-- Every counted object after a step of a release has the children of a counted object before it,
at the same address: a step keeps the payloads, and an object that is persistent or stuck stays
so. -/
theorem SynchronousReleaseStep.countedWithin {later : List Value} {after : State}
    (step : SynchronousReleaseStep worklist state later after) :
    after.heap.counted.ChildrenWithin state.heap.counted := by
  intro address object lookup
  obtain ⟨found, count, counted⟩ := Heap.counted_eq_some.mp lookup
  cases step with
  | tagged | uncounted => exact ⟨object, lookup, rfl⟩
  | @nonfinal original references target _ _ before decrement =>
      by_cases same : address = target
      · subst same
        simp only [State.replaceObject, Heap.insert_self, Option.some.injEq] at found
        subst found
        exact ⟨original, Heap.counted_eq_some.mpr
          ⟨before, _, RefCount.count?_of_decrementNonfinal _ _ _ decrement counted⟩, rfl⟩
      · exact ⟨object, Heap.counted_eq_some.mpr
          ⟨by simpa [State.replaceObject, Heap.insert, same] using found, count, counted⟩, rfl⟩
  | final =>
      exact ⟨object, Heap.counted_eq_some.mpr
        ⟨(State.eraseObject_heap_some found).2, count, counted⟩, rfl⟩

/-- Every step of a release keeps `ReleaseKinds`. -/
theorem ReleaseKinds.step {later : List Value} {after : State}
    (kinds : ReleaseKinds state worklist closures bigs scalars arrays thunks)
    (step : SynchronousReleaseStep worklist state later after) :
    ReleaseKinds after later closures bigs scalars arrays thunks := by
  intro address object owns lookup
  have before : OwnedReach state.heap.counted worklist address := by
    refine OwnedReach.of_childrenWithin step.countedWithin (fun target member => ?_) owns
    cases step with
    | tagged | uncounted | nonfinal => exact .root (List.mem_cons_of_mem _ member)
    | final found final released =>
        rcases List.mem_append.mp member with child | rest
        · exact .child (.root (List.mem_cons_self ..))
            (Heap.counted_eq_some.mpr ⟨found, _, RefCount.Final_count? _ final⟩) released child
        · exact .root (List.mem_cons_of_mem _ rest)
  cases step with
  | tagged | uncounted => exact kinds address object before lookup
  | @nonfinal original references target _ _ found decrement =>
      by_cases same : address = target
      · subst same
        simp only [State.replaceObject, Heap.insert_self, Option.some.injEq] at lookup
        subst lookup
        exact (kinds address original before found).withReferences fun count counted =>
          ⟨_, RefCount.count?_of_decrementNonfinal _ _ _ decrement counted⟩
      · exact kinds address object before
          (by simpa [State.replaceObject, Heap.insert, same] using lookup)
  | final => exact kinds address object before (State.eraseObject_heap_some lookup).2

/-- Every release run keeps `ReleaseKinds`. -/
theorem ReleaseKinds.release {later : List Value} {after : State}
    (kinds : ReleaseKinds state worklist closures bigs scalars arrays thunks)
    (release : SynchronousRelease worklist state later after) :
    ReleaseKinds after later closures bigs scalars arrays thunks := by
  induction release with
  | refl => exact kinds
  | tail step _ next => exact next (kinds.step step)

/-- `ReleaseKinds` depends on the worklist only through the heap values that it names. -/
theorem ReleaseKinds.mono {worklist' : List Value}
    (kinds : ReleaseKinds state worklist closures bigs scalars arrays thunks)
    (names : ∀ address, Value.heap address ∈ worklist' → Value.heap address ∈ worklist) :
    ReleaseKinds state worklist' closures bigs scalars arrays thunks :=
  fun address object owns lookup => kinds address object
    (OwnedReach.of_childrenWithin (.refl _) (fun target member => .root (names target member)) owns)
    lookup

/-- A release that reaches a big number of a final count allows big numbers. -/
theorem ReleaseKinds.bigs_of_mpz {address : Address} {object : HeapObject} {value : Int}
    (kinds : ReleaseKinds state [.heap address] closures bigs scalars arrays thunks)
    (lookup : state.heap address = some object)
    (final : object.header.references.Final) (payload : object.payload = .mpz value) :
    bigs = true := by
  have cascades := kinds address object (.root (List.mem_cons_self ..)) lookup _ []
    (RefCount.Final_count? _ final) (by rw [payload]; rfl)
  rw [payload] at cascades
  cases arrays <;> cases thunks <;>
    simpa [Payload.Cascades, Payload.ScalarOf, Payload.elements?] using cascades

/-- `ReleaseRuns state worklist closures bigs scalars arrays thunks`: the worklist is `ReleaseKinds`
at the flags and its source release ends, in some order and so in every order. -/
structure ReleaseRuns (state : State) (worklist : List Value) (closures : Bool := false)
    (bigs : Bool := false) (scalars : Bool := false) (arrays : Bool := false)
    (thunks : Bool := false) : Prop where
  /-- Every object that the release of the worklist may free is of a kind that the cascade
  frees. -/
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

/-- Every heap value of a worklist whose release ends is allocated. -/
theorem ReleaseRuns.allocated {address : Address}
    (runs : ReleaseRuns state worklist closures bigs scalars arrays thunks)
    (member : .heap address ∈ worklist) : ∃ object, state.heap address = some object := by
  obtain ⟨_, run⟩ := runs.ends
  obtain ⟨_, _, step⟩ := run.enabled member []
  cases step with
  | uncounted lookup | nonfinal lookup | final lookup => exact ⟨_, lookup⟩

/-- The cascade frees every object of a final count on a worklist whose release ends: the source
release frees it, so its payload has synchronous children. -/
theorem ReleaseRuns.cascades {address : Address} {object : HeapObject}
    (runs : ReleaseRuns state worklist closures bigs scalars arrays thunks)
    (member : .heap address ∈ worklist) (lookup : state.heap address = some object)
    (final : object.header.references.Final) :
    ∃ children, object.payload.synchronousChildren? = some children ∧
      object.payload.Cascades closures bigs scalars arrays thunks := by
  obtain ⟨_, run⟩ := runs.ends
  obtain ⟨_, _, step⟩ := run.enabled member []
  cases step with
  | uncounted found references =>
      cases lookup.symm.trans found
      rw [references] at final
      cases final
  | nonfinal found decrement =>
      cases lookup.symm.trans found
      cases final.decrementNonfinal_eq_none.symm.trans decrement
  | final found _ released =>
      cases lookup.symm.trans found
      exact ⟨_, released, runs.kinds address _ (.root member) lookup _ _
        (RefCount.Final_count? _ final) released⟩

/-- An object of a final count is at most once on a worklist whose release ends: its first release
erases it. -/
theorem ReleaseRuns.count_le_one {address : Address} {object : HeapObject}
    (runs : ReleaseRuns state worklist closures bigs scalars arrays thunks)
    (lookup : state.heap address = some object) (final : object.header.references.Final) :
    worklist.count (.heap address) ≤ 1 := by
  refine Nat.le_of_not_lt fun more => ?_
  have member : Value.heap address ∈ worklist := List.count_pos_iff.mp (by omega)
  have again : Value.heap address ∈ worklist.erase (.heap address) := by
    refine List.count_pos_iff.mp ?_
    rw [List.count_erase_self]
    omega
  have front := runs.perm (List.perm_cons_erase member)
  obtain ⟨_, released, _⟩ := front.cascades (List.mem_cons_self ..) lookup final
  obtain ⟨_, erased⟩ :=
    (front.step (.final lookup final released)).allocated (List.mem_append_right _ again)
  exact (State.eraseObject_heap_some erased).1 rfl

end CertiLean.Runtime
