/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Contract.Drops

/-!
# Owned locals beside big numbers

The source fact of a counted run on owned locals, `OwnedLocalsReady owned borrowed state closures`,
next to the steps that create and drop big numbers. A big number is an `.mpz` object; it is not one
that the release cascade frees through its fields (`Payload.Cascades`), so on a heap of
single-threaded or saturated objects an owned local reaches it only when it is saturated
(`OwnedLocalsReady.not_reaches`), and a step that changes only big numbers, or objects that the
owned locals do not reach, keeps the owned locals ready. For every program, state and step:

* `OwnedLocalsReady.kept`: a step that keeps the owned and borrowed locals and every object the
  owned locals reach, and adds no name in the heap of a reached object, keeps `OwnedLocalsReady`.
* `OwnedLocalsReady.allocateUnnamed`: so does the allocation of a single-threaded object that names
  no heap object, and so every literal (`OwnedLocalsReady.literal`: a tagged number, a scalar, a
  fresh big number or a fresh string).
* `OwnedLocalsReady.writeFresh`: so does the write of any value to a local that is neither owned nor
  borrowed.
* `OwnedLocalsReady.releaseUnreached`: so does the release of an object that the owned locals reach
  only when it is saturated and whose release drops no child.
* `OwnedLocalsReady.decrementBig`: so does every decrement `dec x` (by one, not persistent) of a
  local `x` of `State.DropsBig bigs`, whatever its count: the tagged value stays, a big number goes
  down by one or is freed.
* `OwnedLocalsReady.decrementOwned`: every decrement `dec x` (by one, not persistent) of the owned
  local `x` heading the owned locals leaves the others ready with no borrowed local.

With `State.DropsBig.decrement`, `State.DropsBig.release`, `State.DropsBig.write` and
`State.DropsBig.allocate`, the pair `OwnedLocalsReady owned borrowed state closures ∧
state.DropsBig bigs` survives each of these steps (the last one with `owned` for `x :: owned` and
no borrowed local).
-/

@[expose] public section

namespace CertiLean.Runtime

open Lean Lean.Compiler.LCNF

/-- A path from a worklist survives every step that keeps each object on it: the same objects name
the same fields. -/
theorem ReachesWith.kept {state later : State} {worklist : List Value} {address : Address}
    (kept : ∀ {holder : Address} {object : HeapObject}, Reaches state worklist holder →
      state.heap holder = some object → later.heap holder = some object)
    (reaches : Reaches state worklist address) : Reaches later worklist address := by
  induction reaches with
  | root member => exact .root member
  | field reached lookup single payload member path =>
    exact .field path (kept reached lookup) single payload member
  | closureField reached lookup single payload member path =>
    exact .closureField path (kept reached lookup) single payload member
  | element _ _ _ held => cases held

/-- After a step that keeps each object that a `ReleaseReady` worklist reaches, the worklist
reaches only those objects: each holder on a later path is allocated before the step, so it is the
same object. -/
theorem ReleaseReady.reaches_kept {closures : Bool} {state later : State}
    {worklist : List Value} {address : Address} (ready : ReleaseReady state worklist closures)
    (kept : ∀ {holder : Address} {object : HeapObject}, Reaches state worklist holder →
      state.heap holder = some object → later.heap holder = some object)
    (reaches : Reaches later worklist address) : Reaches state worklist address := by
  induction reaches with
  | root member => exact .root member
  | field _ lookup single payload member reached =>
    obtain ⟨found, foundLookup, _⟩ := ready _ reached
    obtain rfl := Option.some.inj ((kept reached foundLookup).symm.trans lookup)
    exact .field reached foundLookup single payload member
  | closureField _ lookup single payload member reached =>
    obtain ⟨found, foundLookup, _⟩ := ready _ reached
    obtain rfl := Option.some.inj ((kept reached foundLookup).symm.trans lookup)
    exact .closureField reached foundLookup single payload member
  | element _ _ _ held => cases held

/-- `ReleaseReady` survives every step that keeps each object the worklist reaches and names each
of them in the heap (`State.heapRefs`) at most as often as before. -/
theorem ReleaseReady.kept {closures : Bool} {state later : State} {worklist : List Value}
    (ready : ReleaseReady state worklist closures)
    (kept : ∀ {holder : Address} {object : HeapObject}, Reaches state worklist holder →
      state.heap holder = some object → later.heap holder = some object)
    (refs : ∀ address, Reaches state worklist address →
      later.heapRefs address ≤ state.heapRefs address) :
    ReleaseReady later worklist closures := by
  intro address reaches
  have reached := ready.reaches_kept kept reaches
  obtain ⟨object, lookup, counted⟩ := ready address reached
  refine ⟨object, kept reached lookup, ?_⟩
  rcases counted with uncounted | stuck | ⟨references, single, cascades, bound⟩
  · exact .inl uncounted
  · exact .inr (.inl stuck)
  · exact .inr (.inr ⟨references, single, cascades,
      Nat.le_trans (Nat.add_le_add_left (refs address reached) _) bound⟩)

/-- **The frame of the owned locals.** A step that keeps the owned and borrowed locals and each
object that the owned locals reach, names each reached object in the heap at most as often as
before, and leaves a heap below its frontier of single-threaded objects that name only addresses
below it, keeps `OwnedLocalsReady`. -/
theorem OwnedLocalsReady.kept {closures : Bool} {owned borrowed : List FVarId}
    {state later : State} (ready : OwnedLocalsReady owned borrowed state closures)
    (reads : ∀ fvarId, fvarId ∈ owned ∨ fvarId ∈ borrowed → later.read fvarId = state.read fvarId)
    (kept : ∀ {holder : Address} {object : HeapObject},
      Reaches state (owned.filterMap state.read) holder →
        state.heap holder = some object → later.heap holder = some object)
    (refs : ∀ address, Reaches state (owned.filterMap state.read) address →
      later.heapRefs address ≤ state.heapRefs address)
    (bounded : later.HeapBelowNext) (single : later.SingleOrStuckHeap)
    (fields : later.FieldsBelowNext) :
    OwnedLocalsReady owned borrowed later closures := by
  have same : ∀ locals : List FVarId, (∀ fvarId ∈ locals, fvarId ∈ owned ∨ fvarId ∈ borrowed) →
      locals.filterMap later.read = locals.filterMap state.read := by
    intro locals
    induction locals with
    | nil => intro _; rfl
    | cons head tail rest =>
      intro inside
      rw [List.filterMap_cons, List.filterMap_cons,
        reads head (inside head (List.mem_cons_self ..)),
        rest fun fvarId member => inside fvarId (List.mem_cons_of_mem _ member)]
  have values := same owned fun _ member => .inl member
  refine ⟨?_, bounded, single, fields, fun borrowedId member address read => ?_⟩
  · unfold LocalsReady
    rw [values]
    exact ReleaseReady.kept ready.1 kept refs
  · rw [values]
    rw [reads borrowedId (.inr member)] at read
    exact (ready.2.2.2.2 borrowedId member address read).kept kept

/-- **An allocation that names nothing keeps the owned locals.** The allocation of a single-threaded
object that names no heap object (`Payload.refsTo` is zero) keeps `OwnedLocalsReady`: it keeps the
locals and every object below the frontier, and adds no name in the heap. -/
theorem OwnedLocalsReady.allocateUnnamed {closures : Bool} {owned borrowed : List FVarId}
    {state : State} {object : HeapObject} (ready : OwnedLocalsReady owned borrowed state closures)
    (unnamed : ∀ address, object.payload.refsTo address = 0)
    (counted : ∃ references, object.header.references = .singleThreaded references) :
    OwnedLocalsReady owned borrowed (state.allocate object).1 closures := by
  have old : ∀ {holder : Address} {found : HeapObject}, state.heap holder = some found →
      (state.allocate object).1.heap holder = some found := fun lookup =>
    (state.allocate_preserves_lookup object _ (Nat.ne_of_lt (ready.2.1 _ _ lookup))).trans lookup
  refine ready.kept (fun _ _ => rfl) (fun _ lookup => old lookup)
    (fun address _ => Nat.le_of_eq (by rw [State.heapRefs_allocate, unnamed, Nat.add_zero]))
    (state.allocate_heapBelowNext object ready.2.1) (fun address found lookup => ?_)
    (fun {holder target found} lookup named => ?_)
  · by_cases same : address = state.next
    · subst same
      rw [State.allocate_lookup] at lookup
      cases lookup
      exact .inr counted
    · rw [state.allocate_preserves_lookup object _ same] at lookup
      exact ready.2.2.1 address found lookup
  · by_cases same : holder = state.next
    · subst same
      rw [State.allocate_lookup] at lookup
      cases lookup
      rw [unnamed] at named
      exact absurd named (Nat.lt_irrefl 0)
    · rw [state.allocate_preserves_lookup object _ same] at lookup
      exact Nat.lt_succ_of_lt (ready.2.2.2.1 lookup named)

/-- **Every literal keeps the owned locals.** A tagged number or a scalar keeps the state, and a big
number or a string is a fresh single-threaded object that names nothing
(`OwnedLocalsReady.allocateUnnamed`). -/
theorem OwnedLocalsReady.literal {closures : Bool} {owned borrowed : List FVarId}
    {state later : State} {limits : RuntimeLimits} {literal : LitValue} {value : Value}
    (ready : OwnedLocalsReady owned borrowed state closures)
    (evaluation : LiteralEvaluation limits literal state later value) :
    OwnedLocalsReady owned borrowed later closures := by
  cases evaluation with
  | natMPZ | string => exact ready.allocateUnnamed (fun _ => rfl) ⟨1, rfl⟩
  | _ => exact ready

/-- **A fresh write keeps the owned locals.** A write of any value to a local whose name is that of
no owned and no borrowed local keeps `OwnedLocalsReady`. -/
theorem OwnedLocalsReady.writeFresh {closures : Bool} {owned borrowed : List FVarId}
    {state : State} {writtenId : FVarId} {value : Value}
    (ready : OwnedLocalsReady owned borrowed state closures)
    (fresh : ∀ other ∈ owned, other.name ≠ writtenId.name)
    (freshBorrowed : ∀ other ∈ borrowed, other.name ≠ writtenId.name) :
    OwnedLocalsReady owned borrowed (state.write writtenId value) closures :=
  ready.kept
    (fun fvarId member =>
      State.read_write_of_name_ne _ _ _ _ (member.elim (fresh fvarId) (freshBorrowed fvarId)))
    (fun _ lookup => lookup) (fun _ _ => Nat.le_refl _) ready.2.1 ready.2.2.1 ready.2.2.2.1

/-- On a heap of single-threaded or saturated objects, the owned locals reach an object that the
release cascade does not free through its fields (`Payload.Cascades`), such as a big number or a
string, only when it is saturated: a reached object is uncounted, which the heap excludes,
saturated, or one that the cascade frees. -/
theorem OwnedLocalsReady.not_reaches {closures : Bool} {owned borrowed : List FVarId}
    {state : State} {address : Address} (ready : OwnedLocalsReady owned borrowed state closures)
    (other : ∀ object, state.heap address = some object → ¬ object.payload.Cascades closures)
    (reaches : Reaches state (owned.filterMap state.read) address) :
    ∀ object, state.heap address = some object → object.header.references = .stuck := by
  intro object lookup
  obtain ⟨found, foundLookup, counted⟩ := ready.1 address reaches
  obtain rfl := Option.some.inj (foundLookup.symm.trans lookup)
  rcases counted with uncounted | stuck | ⟨_, _, cascades, _⟩
  · rcases ready.2.2.1 address found lookup with stuck | ⟨_, single⟩
    · cases uncounted.symm.trans stuck
    · cases uncounted.symm.trans single
  · exact stuck
  · exact absurd cascades (other found lookup)

/-- **The release of an unreached childless object keeps the owned locals.** The synchronous release
of an object that the owned locals reach only when it is saturated and whose release drops no child
(`Payload.synchronousChildren?` is empty) keeps `OwnedLocalsReady`, whatever its count: it keeps the
object, lowers its count (same payload) or frees it, and changes no other object. -/
theorem OwnedLocalsReady.releaseUnreached {closures : Bool} {owned borrowed : List FVarId}
    {state later : State} {address : Address}
    (ready : OwnedLocalsReady owned borrowed state closures)
    (unreached : Reaches state (owned.filterMap state.read) address →
      ∀ object, state.heap address = some object → object.header.references = .stuck)
    (childless : ∀ object, state.heap address = some object →
      object.payload.synchronousChildren? = some [])
    (release : SynchronousRelease [.heap address] state [] later) :
    OwnedLocalsReady owned borrowed later closures := by
  by_cases reached : Reaches state (owned.filterMap state.read) address
  · obtain ⟨object, lookup, _⟩ := ready.1 address reached
    have stuck := unreached reached object lookup
    rw [release.eq_of_decrementNonfinal_self lookup (by rw [stuck]; rfl) (by rw [stuck]; nofun)]
    exact ready
  have stays : ∀ {middle : State}, SynchronousRelease [] middle [] later → later = middle := by
    intro middle rest
    cases rest with
    | refl => rfl
    | tail step _ => cases step
  have frame : (∀ holder, holder ≠ address → later.heap holder = state.heap holder) ∧
      ∀ target, later.heapRefs target ≤ state.heapRefs target := by
    cases release with
    | tail step rest =>
      cases step with
      | uncounted =>
        rw [stays rest]
        exact ⟨fun _ _ => rfl, fun _ => Nat.le_refl _⟩
      | nonfinal lookup _ =>
        rw [stays rest]
        exact ⟨fun holder different => by simp [State.replaceObject, Heap.insert, different],
          fun _ => Nat.le_of_eq (State.heapRefs_replaceObject lookup rfl)⟩
      | final lookup _ children =>
        obtain rfl := Option.some.inj (children.symm.trans (childless _ lookup))
        rw [stays rest]
        exact ⟨fun holder different => Heap.erase_other _ _ _ different, fun _ =>
          Nat.le_trans (Nat.le_add_right _ _)
            (Nat.le_of_eq (State.heapRefs_eraseObject lookup (ready.2.1 _ _ lookup)))⟩
  exact ready.kept (fun fvarId _ => release.preserves_read fvarId)
    (fun reached' lookup =>
      (frame.1 _ fun same => reached (same ▸ reached')).trans lookup)
    (fun target _ => frame.2 target) (release.preserves_heapBelowNext ready.2.1)
    (release.singleOrStuckHeap ready.2.2.1) (release.fieldsBelowNext ready.2.2.2.1)

/-- **A decrement of a big number keeps the owned locals.** Every decrement `dec x` (by one, not
persistent) of a local `x` of `bigs` in a state of `State.DropsBig bigs` keeps `OwnedLocalsReady`,
for every count: a tagged value keeps the state, and the release of a big number
(`OwnedLocalsReady.releaseUnreached`) frees no child, and an owned local reaches it only when it
is saturated (`OwnedLocalsReady.not_reaches`). -/
theorem OwnedLocalsReady.decrementBig {closures : Bool} {owned borrowed bigs : List FVarId}
    {state later : State} {objectId : FVarId} {value : Value} {check : Bool}
    (ready : OwnedLocalsReady owned borrowed state closures) (big : state.DropsBig bigs)
    (member : objectId ∈ bigs) (read : state.read objectId = some value)
    (decrement : ReferenceDecrement value 1 check false none state later) :
    OwnedLocalsReady owned borrowed later closures := by
  cases decrement with
  | taggedChecked => exact ready
  | genericHeap _ release =>
    have number := (big member read).2
    refine ready.releaseUnreached (ready.not_reaches fun _ lookup => ?_) (fun _ lookup => ?_)
      release
    · obtain ⟨_, payload⟩ := number lookup
      rw [payload]
      unfold Payload.Cascades
      rintro (⟨_, _, _, same⟩ | ⟨_, _, _, _, same, _⟩ | ⟨⟨⟩, _⟩ | ⟨⟨⟩, _⟩ | ⟨_, same, _⟩) <;>
        cases same
    · obtain ⟨_, payload⟩ := number lookup
      rw [payload]
      rfl

/-- **A decrement of the owned local heading the owned locals keeps the others.** Every decrement
`dec x` (by one, not persistent) of the owned local `x` heading the owned locals leaves the other
owned locals `OwnedLocalsReady` with no borrowed local, for every count and check flag: a tagged
value is released at once, and the object of a heap value by its synchronous release
(`OwnedLocalsReady.release`). -/
theorem OwnedLocalsReady.decrementOwned {closures : Bool} {owned borrowed : List FVarId}
    {state later : State} {objectId : FVarId} {value : Value} {check : Bool}
    (ready : OwnedLocalsReady (objectId :: owned) borrowed state closures)
    (read : state.read objectId = some value)
    (decrement : ReferenceDecrement value 1 check false none state later) :
    OwnedLocalsReady owned [] later closures := by
  cases decrement with
  | taggedChecked payload => exact ready.release read (.tail (.tagged payload [] _) (.refl [] _))
  | genericHeap _ release => exact ready.release read release

end CertiLean.Runtime
