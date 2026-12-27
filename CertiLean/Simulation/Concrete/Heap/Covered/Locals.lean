/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.Decrement.Call
public import CertiLean.Source.Ownership.Holds

/-!
# Owned locals covered by their counts, across a call, an increment and a decrement

`OwnedLocalsReady` (Runtime/RefCount/ReleaseReady.lean), the source fact of a counted run on owned
locals, needs a heap of single-threaded objects whose reachable objects are constructors, and no
theorem keeps it across a call. This module states a fact without those restrictions, on the
counted state alone: the ownership invariant `Source.Ownership.Invariant.Entry` at the counted
state itself (its logical state is the counted one, as in `Entry.refl`), whose tokens are the
values of the owned locals and a frame.

* `OwnedLocalsCovered frame owned state`: `Entry` at `state` for the values of the owned locals
  and `frame`. It has no condition on the borrowed locals: `Entry.increment` keeps `Entry` for an
  `inc` of any value.
* `OwnedLocalsCovered.increment`: a nonpersistent `inc` of a local by `count` adds `count` copies of
  it to the owned locals (`Entry.increment`).
* `OwnedLocalsCovered.decrement`: a nonpersistent `dec` of the first owned local, at every known
  object count, keeps `OwnedLocalsCovered` for the other owned locals (`Entry.decrement`).
* `OwnedLocalsCovered.write`: binding a local that no owned local names, without changing the
  heap (a projection, a scalar, a borrowed alias), keeps `OwnedLocalsCovered` (`Entry.write`).
* `OwnedLocalsCovered.allocateConstructor`: allocating a constructor cell whose object fields are
  the values of consumed owned locals, bound to a new local, keeps `OwnedLocalsCovered` for the
  result and the other owned locals when the objects of the heap have present synchronous
  children (`Source.Ownership.Invariant.Entry.allocateConstructor`). The allocation keeps
  `ChildrenPresent` for present fields (`ChildrenPresent.allocateConstructor`) and
  `State.CascadeHeap` (`State.CascadeHeap.allocateConstructor`).
* `State.heapRefsExcept_le_heapOwnedCountExcept`: the references from the constructor fields of
  the objects outside a list `cells` (`State.heapRefsExcept`) are among the synchronous heap edges
  of those objects (`State.heapOwnedCountExcept`); `State.heapRefs_le_heapOwnedCount` is its
  instance at `cells := []`.
* `State.forall_replaceObject`, `State.forall_eraseObject`, `State.forall_allocate`: replacing an
  object, freeing one and allocating one keep every object of the heap satisfying a predicate
  `kind`, when the new object satisfies `kind`, for every predicate `kind` of heap objects.
* `SynchronousRelease.keeps`: every synchronous release keeps a property of the state that a
  non-final count decrement of one object and the freeing of one object keep.
* `State.CascadeHeap`: every object of the heap is uncounted or a single-threaded constructor, the
  objects whose release the release cascade of the target simulates. A nonpersistent `dec` with no
  known object count keeps it (`State.CascadeHeap.decrement`, through every synchronous release,
  `State.CascadeHeap.release`), and so does an `inc` below the saturation bound
  (`State.CascadeHeap.increment`).
* `State.KindHeap kind`: every object of the heap is uncounted or single-threaded with a payload of
  kind `kind`, for every predicate `kind` on payloads; `State.CascadeHeap` is it at constructor
  payloads (`Payload.Constructor`, `State.CascadeHeap.kindHeap`, `State.KindHeap.cascadeHeap`).
  Its keep lemmas are proved once, at every `kind`: a replacement by an object of that kind, a
  freed object, every synchronous release, a nonpersistent `dec` with no known object count, an
  `inc` below the saturation bound and a local write; a constructor allocation when `kind` holds
  of every constructor payload. The `State.CascadeHeap` lemmas are their instances.
* `Source.Ownership.Invariant.Entry.releasable_of_decrement`: a nonpersistent `dec` with no known
  object count of the first token of an `Entry` leaves a state that is `ReleasableExcept` with no
  reuse cells (every synchronous release keeps it, `ReleasableExcept.release`), whose objects have
  present synchronous children (`ChildrenPresent`).
* `DecrementReady.of_ownedLocalsCovered`: an owned local of `OwnedLocalsCovered` is
  `DecrementReady` when every object the owned locals reach is uncounted or a single-threaded
  constructor; `DecrementReady.of_cascadeHeap` gives that premise from `ChildrenPresent` and
  `State.CascadeHeap`, which the steps above keep.

The call step and the counted body recursion on these facts are in `Heap/CoveredRun.lean`.

Not proved here: the release of objects other than constructors and of thread-shared counts,
which `State.CascadeHeap` excludes.
-/

@[expose] public section

namespace CertiLean.Runtime

open Lean

/-- `OwnedLocalsCovered frame owned state`: `state` is at `Source.Ownership.Invariant.Entry` (at
the state itself) for the values of the owned locals `owned` and the values `frame` held outside
them: its heap is below its frontier, the counts cover these values (`State.Covers`), and they are
allocated. -/
def OwnedLocalsCovered (frame : List Value) (owned : List FVarId) (state : State) : Prop :=
  Source.Ownership.Invariant.Entry (owned.filterMap state.read ++ frame) state state

/-- An increment on `OwnedLocalsCovered`: a nonpersistent `inc` by `count` of the value of the
local `objectId` adds `count` copies of `objectId` in front of the owned locals, with the same
frame (`Source.Ownership.Invariant.Entry.increment`). -/
theorem OwnedLocalsCovered.increment {frame : List Value} {owned : List FVarId}
    {objectId : FVarId} {state later : State} {value : Value} {count : Nat} {check : Bool}
    (ready : OwnedLocalsCovered frame owned state)
    (read : state.read objectId = some value)
    (step : Increment value count check false state later) :
    OwnedLocalsCovered frame (List.replicate count objectId ++ owned) later := by
  have same : later.read = state.read :=
    funext (Increment.preserves_read value count check false state later step)
  have values : (List.replicate count objectId ++ owned).filterMap later.read =
      List.replicate count value ++ owned.filterMap state.read := by
    rw [same, List.filterMap_append, List.filterMap_replicate_of_some read]
  have entry' := Source.Ownership.Invariant.Entry.increment ready step
  show Source.Ownership.Invariant.Entry (_ ++ frame) _ _
  rw [values, List.append_assoc]
  exact ⟨Source.Ownership.Invariant.Rel.refl later, entry'.below, entry'.covers, entry'.live⟩

/-- A decrement on `OwnedLocalsCovered`: a nonpersistent `dec` of the value of the first owned
local `objectId`, at every known object count, keeps `OwnedLocalsCovered` for the other owned
locals `kept`, with the same frame (`Source.Ownership.Invariant.Entry.decrement`). -/
theorem OwnedLocalsCovered.decrement {frame : List Value} {objectId : FVarId}
    {kept : List FVarId} {state later : State} {value : Value} {count : Nat} {check : Bool}
    {knownObjects : Option Nat} (ready : OwnedLocalsCovered frame (objectId :: kept) state)
    (read : state.read objectId = some value)
    (step : ReferenceDecrement value count check false knownObjects state later) :
    OwnedLocalsCovered frame kept later := by
  have entry : Source.Ownership.Invariant.Entry _ state state := ready
  rw [List.filterMap_cons_some read, List.cons_append] at entry
  have entry' := entry.decrement step
  have same : later.read = state.read := funext (ReferenceDecrement.preserves_read step)
  show Source.Ownership.Invariant.Entry (_ ++ frame) _ _
  rw [same]
  exact ⟨Source.Ownership.Invariant.Rel.refl later, entry'.below, entry'.covers, entry'.live⟩

/-- A local binding on `OwnedLocalsCovered` that keeps the heap (a projection, a scalar, a
borrowed alias): writing a local whose name no owned local has keeps `OwnedLocalsCovered` for the
same owned locals and frame (`Source.Ownership.Invariant.Entry.write`). -/
theorem OwnedLocalsCovered.write {frame : List Value} {owned : List FVarId} {state : State}
    {localId : FVarId} {value : Value} (ready : OwnedLocalsCovered frame owned state)
    (fresh : ∀ other ∈ owned, other.name ≠ localId.name) :
    OwnedLocalsCovered frame owned (state.write localId value) := by
  show Source.Ownership.Invariant.Entry (_ ++ frame) _ _
  rw [Source.Ownership.Invariant.filterMap_read_write fresh]
  exact Source.Ownership.Invariant.Entry.write ready localId value

/-- `OwnedLocalsCovered` does not depend on the order of the owned locals
(`Source.Ownership.Invariant.Entry.perm`), so the steps that take owned locals at the head of the
list (`decrement`, `allocateConstructor`, `call_frame`) apply to owned locals at any position. -/
theorem OwnedLocalsCovered.perm {frame : List Value} {owned owned' : List FVarId} {state : State}
    (ready : OwnedLocalsCovered frame owned state) (reorder : owned.Perm owned') :
    OwnedLocalsCovered frame owned' state :=
  Source.Ownership.Invariant.Entry.perm ready
    ((reorder.filterMap state.read).append (List.Perm.refl frame))

/-- The occurrences of `.heap address` in `values` are its owning occurrences. -/
theorem count_heap_le_ownedAddressCount (address : Address) (values : List Value) :
    values.count (.heap address) ≤ ownedAddressCount address values := by
  induction values with
  | nil => simp
  | cons value values ih =>
      rw [List.count_cons, ownedAddressCount_cons]
      cases value with
      | heap candidate =>
          by_cases same : candidate = address
          · subst same
            simp [Value.ownedAddressCount]
            omega
          · simp [Value.ownedAddressCount, same]
            omega
      | tagged _ => simp; omega
      | scalar _ => simp; omega

/-- The references from the object fields of the constructors of the heap outside `cells`
(`State.heapRefsExcept`) are among the synchronous heap edges of the objects outside `cells`
(`State.heapOwnedCountExcept`), for every list `cells`. -/
theorem State.heapRefsExcept_le_heapOwnedCountExcept (state : State) (cells : List Address)
    (address : Address) :
    state.heapRefsExcept cells address ≤ state.heapOwnedCountExcept cells address := by
  unfold State.heapRefsExcept State.heapOwnedCountExcept
  generalize state.next = bound
  induction bound with
  | zero => simp
  | succ bound ih =>
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [Heap.ownedCountUpToExcept]
      refine Nat.add_le_add ih ?_
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      by_cases member : bound ∈ cells
      · simp only [member, ↓reduceIte, Nat.le_refl]
      · simp only [member, ↓reduceIte, Heap.ownedContribution]
        cases state.heap bound with
        | none => simp
        | some object =>
            simp only [HeapObject.synchronousOwnedCount]
            cases payload : object.payload <;>
              simp [Payload.refsTo, Payload.synchronousChildren?, count_heap_le_ownedAddressCount]

/-- The references from the object fields of the constructors of the heap (`State.heapRefs`) are
among its synchronous heap edges (`State.heapOwnedCount`): the instance of
`State.heapRefsExcept_le_heapOwnedCountExcept` at `cells := []`. -/
theorem State.heapRefs_le_heapOwnedCount (state : State) (address : Address) :
    state.heapRefs address ≤ state.heapOwnedCount address := by
  simpa only [State.heapRefsExcept_nil, State.heapOwnedCountExcept,
    Heap.ownedCountUpToExcept_nil, State.heapOwnedCount] using
    state.heapRefsExcept_le_heapOwnedCountExcept [] address

/-- Replacing an object by one that satisfies `kind` keeps every object of the heap satisfying
`kind`, for every predicate `kind` of heap objects. -/
theorem State.forall_replaceObject {kind : HeapObject → Prop} {state : State}
    {address : Address} {replacement : HeapObject}
    (all : ∀ address object, state.heap address = some object → kind object)
    (replaced : kind replacement) :
    ∀ candidate object, (state.replaceObject address replacement).heap candidate = some object →
      kind object := by
  intro candidate found lookup
  by_cases same : candidate = address
  · subst same
    simp only [State.replaceObject, Heap.insert_self, Option.some.injEq] at lookup
    subst lookup
    exact replaced
  · simp only [State.replaceObject, Heap.insert_other _ _ _ _ same] at lookup
    exact all candidate found lookup

/-- Freeing an object keeps every object of the heap satisfying `kind`, for every predicate
`kind` of heap objects. -/
theorem State.forall_eraseObject {kind : HeapObject → Prop} {state : State}
    (all : ∀ address object, state.heap address = some object → kind object) (address : Address) :
    ∀ candidate object, (state.eraseObject address).heap candidate = some object →
      kind object := by
  intro candidate found lookup
  by_cases same : candidate = address
  · subst same
    simp [State.eraseObject, Heap.erase_self] at lookup
  · simp only [State.eraseObject, Heap.erase_other _ _ _ same] at lookup
    exact all candidate found lookup

/-- Allocating an object that satisfies `kind` keeps every object of the heap satisfying `kind`,
for every predicate `kind` of heap objects. -/
theorem State.forall_allocate {kind : HeapObject → Prop} {state : State} {object : HeapObject}
    (all : ∀ address object, state.heap address = some object → kind object)
    (allocated : kind object) :
    ∀ address found, (state.allocate object).1.heap address = some found → kind found := by
  intro address found lookup
  by_cases same : address = state.next
  · subst same
    simp only [State.allocate, Heap.insert_self, Option.some.injEq] at lookup
    subst lookup
    exact allocated
  · exact all address found (by simpa [State.allocate, Heap.insert_other _ _ _ _ same] using lookup)

/-- Every object of the heap is uncounted (persistent), or a single-threaded constructor: the
objects whose release the release cascade of the target simulates (`ConstructorRelease`). -/
def State.CascadeHeap (state : State) : Prop :=
  ∀ address object, state.heap address = some object →
    object.header.references = .uncounted ∨
      ∃ references objectFields usizeFields scalarBytes,
        object.header.references = .singleThreaded references ∧
          object.payload = .constructor objectFields usizeFields scalarBytes

/-- Every object of the heap is uncounted (persistent), or single-threaded with a payload of kind
`kind`. `State.CascadeHeap` is the instance at constructor payloads (`Payload.Constructor`,
`State.CascadeHeap.kindHeap` and `State.KindHeap.cascadeHeap`). -/
def State.KindHeap (kind : Payload → Prop) (state : State) : Prop :=
  ∀ address object, state.heap address = some object →
    object.header.references = .uncounted ∨
      ∃ references, object.header.references = .singleThreaded references ∧ kind object.payload

/-- A constructor payload. -/
def Payload.Constructor (payload : Payload) : Prop :=
  ∃ objectFields usizeFields scalarBytes, payload = .constructor objectFields usizeFields scalarBytes

/-- `State.CascadeHeap` gives `State.KindHeap` at constructor payloads. -/
theorem State.CascadeHeap.kindHeap {state : State} (cascade : state.CascadeHeap) :
    state.KindHeap Payload.Constructor := fun address object lookup =>
  (cascade address object lookup).imp id
    fun ⟨references, objectFields, usizeFields, scalarBytes, single, payload⟩ =>
      ⟨references, single, objectFields, usizeFields, scalarBytes, payload⟩

/-- `State.KindHeap` at constructor payloads gives `State.CascadeHeap`. -/
theorem State.KindHeap.cascadeHeap {state : State} (heap : state.KindHeap Payload.Constructor) :
    state.CascadeHeap := fun address object lookup =>
  (heap address object lookup).imp id
    fun ⟨references, single, objectFields, usizeFields, scalarBytes, payload⟩ =>
      ⟨references, objectFields, usizeFields, scalarBytes, single, payload⟩

/-- `State.KindHeap kind` gives `State.KindHeap kind'` at every `kind'` that every payload of
kind `kind` has. -/
theorem State.KindHeap.mono {kind kind' : Payload → Prop} {state : State}
    (heap : state.KindHeap kind) (implies : ∀ payload, kind payload → kind' payload) :
    state.KindHeap kind' := fun address object lookup =>
  (heap address object lookup).imp id
    fun ⟨references, single, payload⟩ => ⟨references, single, implies _ payload⟩

/-- Replacing an object by one that is uncounted or single-threaded of kind `kind` keeps
`State.KindHeap kind`. -/
theorem State.KindHeap.replaceObject {kind : Payload → Prop} {state : State} {address : Address}
    {replacement : HeapObject} (heap : state.KindHeap kind)
    (fits : replacement.header.references = .uncounted ∨
      ∃ references, replacement.header.references = .singleThreaded references ∧
        kind replacement.payload) :
    (state.replaceObject address replacement).KindHeap kind :=
  State.forall_replaceObject heap fits

/-- Replacing an object by one that is uncounted or a single-threaded constructor keeps
`State.CascadeHeap`. -/
theorem State.CascadeHeap.replaceObject {state : State} {address : Address}
    {replacement : HeapObject} (cascade : state.CascadeHeap)
    (kind : replacement.header.references = .uncounted ∨
      ∃ references objectFields usizeFields scalarBytes,
        replacement.header.references = .singleThreaded references ∧
          replacement.payload = .constructor objectFields usizeFields scalarBytes) :
    (state.replaceObject address replacement).CascadeHeap :=
  State.forall_replaceObject cascade kind

/-- Freeing an object keeps `State.KindHeap kind`. -/
theorem State.KindHeap.eraseObject {kind : Payload → Prop} {state : State}
    (heap : state.KindHeap kind) (address : Address) : (state.eraseObject address).KindHeap kind :=
  State.forall_eraseObject heap address

/-- Freeing an object keeps `State.CascadeHeap`. -/
theorem State.CascadeHeap.eraseObject {state : State} (cascade : state.CascadeHeap)
    (address : Address) : (state.eraseObject address).CascadeHeap :=
  State.forall_eraseObject cascade address

/-- Every synchronous release keeps a property of the state that a non-final count decrement of one
object and the freeing of one object keep. -/
theorem SynchronousRelease.keeps {keep : State → Prop} {worklist worklist' : List Value}
    {state state' : State} (hrelease : SynchronousRelease worklist state worklist' state')
    (lower : ∀ {state : State} {address : Address} {object : HeapObject} {references : RefCount},
      keep state → state.heap address = some object →
        object.header.references.decrementNonfinal = some references →
          keep (state.replaceObject address (object.withReferences references)))
    (free : ∀ {state : State} (address : Address), keep state → keep (state.eraseObject address))
    (holds : keep state) : keep state' := by
  induction hrelease with
  | refl => exact holds
  | tail hstep _ ih =>
      apply ih
      cases hstep with
      | tagged => exact holds
      | uncounted => exact holds
      | nonfinal hlookup hdecrement => exact lower holds hlookup hdecrement
      | final => exact free _ holds

/-- Every synchronous release keeps `State.KindHeap kind`, at every `kind`: it lowers
single-threaded counts above `1`, keeping the payload, and frees objects. -/
theorem State.KindHeap.release {kind : Payload → Prop} {worklist worklist' : List Value}
    {state state' : State} (hrelease : SynchronousRelease worklist state worklist' state')
    (heap : state.KindHeap kind) : state'.KindHeap kind := by
  refine hrelease.keeps (keep := State.KindHeap kind)
    (fun heap hlookup hdecrement => heap.replaceObject ?_) (fun _ heap => heap.eraseObject _) heap
  rcases heap _ _ hlookup with uncounted | ⟨references, single, payload⟩
  · rw [uncounted] at hdecrement
    cases hdecrement
    exact .inl rfl
  · rw [single] at hdecrement
    match references, hdecrement with
    | current + 2, hdecrement => cases hdecrement; exact .inr ⟨current + 1, rfl, payload⟩

/-- Every synchronous release keeps `State.CascadeHeap`: it lowers single-threaded counts above
`1` and frees objects. -/
theorem State.CascadeHeap.release {worklist worklist' : List Value} {state state' : State}
    (hrelease : SynchronousRelease worklist state worklist' state')
    (cascade : state.CascadeHeap) : state'.CascadeHeap :=
  (cascade.kindHeap.release hrelease).cascadeHeap

/-- A nonpersistent `dec` with no known object count keeps `State.KindHeap kind`, at every
`kind`. -/
theorem State.KindHeap.decrement {kind : Payload → Prop} {value : Value} {count : Nat}
    {check : Bool} {state later : State} (heap : state.KindHeap kind)
    (step : ReferenceDecrement value count check false none state later) : later.KindHeap kind := by
  cases step with
  | taggedChecked => exact heap
  | genericHeap _ hrelease => exact heap.release hrelease

/-- A nonpersistent `dec` with no known object count keeps `State.CascadeHeap`. -/
theorem State.CascadeHeap.decrement {value : Value} {count : Nat} {check : Bool}
    {state later : State} (cascade : state.CascadeHeap)
    (step : ReferenceDecrement value count check false none state later) : later.CascadeHeap :=
  (cascade.kindHeap.decrement step).cascadeHeap

/-- A nonpersistent `inc` by `count` keeps `State.KindHeap kind`, at every `kind`, when the
single-threaded count of the object stays below the saturation bound `2 ^ 31` (`room`): it keeps
the payload. -/
theorem State.KindHeap.increment {kind : Payload → Prop} {value : Value} {count : Nat}
    {check : Bool} {state later : State} (heap : state.KindHeap kind)
    (step : Increment value count check false state later)
    (room : ∀ address object references, value = .heap address →
      state.heap address = some object →
        object.header.references = .singleThreaded references → references + count < 2 ^ 31) :
    later.KindHeap kind := by
  cases step with
  | taggedChecked => exact heap
  | heap hlookup =>
      refine heap.replaceObject ?_
      rcases heap _ _ hlookup with uncounted | ⟨references, single, payload⟩
      · exact .inl (by simp [HeapObject.withReferences, uncounted, RefCount.increment])
      · refine .inr ⟨references + count, ?_, payload⟩
        show RefCount.increment _ count = _
        rw [single]
        simp only [RefCount.increment, room _ _ _ rfl hlookup single, ↓reduceIte]

/-- A nonpersistent `inc` by `count` keeps `State.CascadeHeap` when the single-threaded count of
the object stays below the saturation bound `2 ^ 31` (`room`). -/
theorem State.CascadeHeap.increment {value : Value} {count : Nat} {check : Bool}
    {state later : State} (cascade : state.CascadeHeap)
    (step : Increment value count check false state later)
    (room : ∀ address object references, value = .heap address →
      state.heap address = some object →
        object.header.references = .singleThreaded references → references + count < 2 ^ 31) :
    later.CascadeHeap :=
  (cascade.kindHeap.increment step room).cascadeHeap

/-- Writing a local keeps `State.KindHeap kind`. -/
theorem State.KindHeap.write {kind : Payload → Prop} {state : State} (heap : state.KindHeap kind)
    (fvarId : FVarId) (value : Value) : (state.write fvarId value).KindHeap kind :=
  heap

/-- Writing a local keeps `State.CascadeHeap`. -/
theorem State.CascadeHeap.write {state : State} (cascade : state.CascadeHeap) (fvarId : FVarId)
    (value : Value) : (state.write fvarId value).CascadeHeap :=
  cascade

/-- Allocating a constructor keeps every allocated object allocated. -/
theorem State.allocateConstructor_isSome (state : State) (info : Lean.Compiler.LCNF.CtorInfo)
    (objectFields : List Value) {address : Address} (present : (state.heap address).isSome) :
    ((state.allocateConstructor info objectFields).1.heap address).isSome := by
  by_cases same : address = state.next
  · subst same
    rw [State.allocateConstructor_lookup]
    rfl
  · simpa [State.allocateConstructor, State.allocate, Heap.insert_other _ _ _ _ same] using present

/-- Allocating a constructor keeps `State.KindHeap kind` at every `kind` that holds of every
constructor payload: the new object is a single-threaded constructor of count 1. -/
theorem State.KindHeap.allocateConstructor {kind : Payload → Prop} {state : State}
    (heap : state.KindHeap kind)
    (constructor : ∀ objectFields usizeFields scalarBytes,
      kind (.constructor objectFields usizeFields scalarBytes))
    (info : Lean.Compiler.LCNF.CtorInfo) (objectFields : List Value) :
    (state.allocateConstructor info objectFields).1.KindHeap kind := by
  intro address object lookup
  by_cases same : address = state.next
  · subst same
    rw [State.allocateConstructor_lookup] at lookup
    cases lookup
    exact .inr ⟨1, rfl, constructor _ _ _⟩
  · exact heap address object (by
      simpa [State.allocateConstructor, State.allocate, Heap.insert_other _ _ _ _ same]
        using lookup)

/-- Allocating a constructor keeps `State.CascadeHeap`: the new object is a single-threaded
constructor of count 1. -/
theorem State.CascadeHeap.allocateConstructor {state : State} (cascade : state.CascadeHeap)
    (info : Lean.Compiler.LCNF.CtorInfo) (objectFields : List Value) :
    (state.allocateConstructor info objectFields).1.CascadeHeap :=
  (cascade.kindHeap.allocateConstructor (fun _ _ _ => ⟨_, _, _, rfl⟩) info objectFields).cascadeHeap

end CertiLean.Runtime

namespace CertiLean.Source.Ownership.Invariant

open CertiLean.Runtime

/-- A nonpersistent `dec` with no known object count of the first token of an `Entry`, in a heap
whose objects have present synchronous children (`ChildrenPresent`), leaves a state that is
`ReleasableExcept` with no reuse cells for the remaining tokens and the empty worklist: unlike
`Entry.exists_decrement`,
for every such decrement. -/
theorem Entry.releasable_of_decrement {value : Runtime.Value} {tokens : List Runtime.Value}
    {logical counted counted' : Runtime.State} {count : Nat} {check : Bool}
    (hentry : Entry (value :: tokens) logical counted) (hchildren : ChildrenPresent counted)
    (hdecrement : ReferenceDecrement value count check false none counted counted') :
    ReleasableExcept counted' [] tokens [] := by
  cases hdecrement with
  | taggedChecked =>
      refine .of_covers hentry.below (fun address object references hlookup hreferences => ?_)
        hchildren fun _ hmem => by cases hmem
      have h := hentry.covers address object references hlookup hreferences
      simp only [ownedAddressCount_cons, ownedAddressCount_nil] at h ⊢
      omega
  | genericHeap _ hrelease =>
      refine ReleasableExcept.release
        (.of_covers hentry.below (fun address' object references hlookup hreferences => ?_)
          hchildren fun value hmem => ?_) hrelease
      · have h := hentry.covers address' object references hlookup hreferences
        simp only [ownedAddressCount_cons, ownedAddressCount_nil] at h ⊢
        omega
      · rw [List.mem_singleton.mp hmem]
        exact hentry.live _ List.mem_cons_self

/-- Allocating a constructor whose object fields are tagged values or present objects keeps
`ChildrenPresent`. -/
theorem ChildrenPresent.allocateConstructor {state : Runtime.State} {fields : List Runtime.Value}
    (hchildren : ChildrenPresent state) (hfields : ∀ value ∈ fields, PresentValue state value)
    (info : Lean.Compiler.LCNF.CtorInfo) :
    ChildrenPresent (state.allocateConstructor info fields).1 := by
  intro address object hlookup
  by_cases haddress : address = state.next
  · subst haddress
    rw [State.allocateConstructor_lookup] at hlookup
    cases hlookup
    exact ⟨fields, rfl, fun value hmem =>
      (hfields value hmem).mono fun _ => state.allocateConstructor_isSome info fields⟩
  · have hold : state.heap address = some object := by
      simpa [State.allocateConstructor, State.allocate, Heap.insert_other _ _ _ _ haddress]
        using hlookup
    obtain ⟨children, hsynchronous, hpresent⟩ := hchildren address object hold
    exact ⟨children, hsynchronous, fun value hmem =>
      (hpresent value hmem).mono fun _ => state.allocateConstructor_isSome info fields⟩

/-- Allocating a constructor cell whose object fields `fields` are moved out of the tokens of an
`Entry` at the state itself, in a heap whose objects have present synchronous children: the new
cell, of count 1, replaces `fields` among the tokens (`front ++ fields ++ back` becomes
`.heap state.next :: (front ++ back)`). No object has an edge into the new address
(`ChildrenPresent.heapOwnedCountExcept_next`) and no token names it. -/
theorem Entry.allocateConstructor {front fields back : List Runtime.Value} {state : Runtime.State}
    (hentry : Entry (front ++ fields ++ back) state state) (hchildren : ChildrenPresent state)
    (info : Lean.Compiler.LCNF.CtorInfo) :
    Entry (.heap state.next :: (front ++ back)) (state.allocateConstructor info fields).1
      (state.allocateConstructor info fields).1 := by
  have hnot : Runtime.Value.heap state.next ∉ front ++ fields ++ back ++ [] := fun hmem => by
    rw [List.append_nil] at hmem
    obtain ⟨object, hobject⟩ := Option.isSome_iff_exists.mp (hentry.live _ hmem)
    exact Nat.lt_irrefl _ (hentry.below _ object hobject)
  refine ⟨Rel.refl _, state.allocate_heapBelowNext _ hentry.below,
    (State.CoversExcept.allocateConstructor (hentry.covers.coversExcept []) (by simp)
      (ownedAddressCount_eq_zero hnot)
      (hchildren.heapOwnedCountExcept_next hentry.below [])).covers_of_nil, ?_⟩
  intro address hmem
  rcases List.mem_cons.mp hmem with hsame | hrest
  · cases hsame
    show ((state.allocateConstructor info fields).1.heap state.next).isSome = true
    rw [State.allocateConstructor_lookup]
    rfl
  · apply state.allocateConstructor_isSome info fields
    apply hentry.live
    rcases List.mem_append.mp hrest with hfront | hback
    · exact List.mem_append_left _ (List.mem_append_left _ hfront)
    · exact List.mem_append_right _ hback

end CertiLean.Source.Ownership.Invariant

namespace CertiLean.Runtime

open Lean

/-- A constructor on `OwnedLocalsCovered`: allocating a constructor cell whose object fields are
the values of the owned locals `consumed`, moved into the cell, and binding it to a new local
`resultId` keeps `OwnedLocalsCovered` for the result and the locals `kept`, with the same frame,
in a heap whose objects have present synchronous children
(`Source.Ownership.Invariant.Entry.allocateConstructor`). -/
theorem OwnedLocalsCovered.allocateConstructor {frame : List Value}
    {consumed kept : List FVarId} {state : State} {resultId : FVarId}
    (ready : OwnedLocalsCovered frame (consumed ++ kept) state)
    (children : Source.Ownership.Invariant.ChildrenPresent state)
    (info : Lean.Compiler.LCNF.CtorInfo) (fresh : ∀ other ∈ kept, other.name ≠ resultId.name) :
    OwnedLocalsCovered frame (resultId :: kept)
      ((state.allocateConstructor info (consumed.filterMap state.read)).1.write resultId
        (.heap state.next)) := by
  have entry : Source.Ownership.Invariant.Entry
      ([] ++ consumed.filterMap state.read ++ (kept.filterMap state.read ++ frame)) state
      state := by
    have h : Source.Ownership.Invariant.Entry _ state state := ready
    rwa [List.filterMap_append, List.append_assoc] at h
  have entry' := (Source.Ownership.Invariant.Entry.allocateConstructor entry children info).write
    resultId (.heap state.next)
  have head : ((state.allocateConstructor info (consumed.filterMap state.read)).1.write resultId
      (.heap state.next)).read resultId = some (.heap state.next) := by
    rw [State.read_write]
    simp
  show Source.Ownership.Invariant.Entry (_ ++ frame) _ _
  rw [List.filterMap_cons, head, Source.Ownership.Invariant.filterMap_read_write fresh]
  exact entry'

end CertiLean.Runtime

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean

/-- An owned local of `OwnedLocalsCovered` is `DecrementReady` when every object that the owned
locals reach is uncounted or a single-threaded constructor: at a final count its object has the
single-threaded count `1`, and its worklist is `ReleaseReady`, since the counts cover the owned
values and the synchronous heap edges, among which are the references from constructor fields
(`State.heapRefs_le_heapOwnedCount`). -/
theorem DecrementReady.of_ownedLocalsCovered {frame : List CertiLean.Runtime.Value}
    {owned : List FVarId} {objectId : FVarId} {source : CertiLean.Runtime.State}
    (ready : CertiLean.Runtime.OwnedLocalsCovered frame owned source)
    (member : objectId ∈ owned)
    (scope : ∀ address,
      CertiLean.Runtime.Reaches source (owned.filterMap source.read) address →
        ∃ object, source.heap address = some object ∧
          (object.header.references = .uncounted ∨
            ∃ references objectFields usizeFields scalarBytes,
              object.header.references = .singleThreaded references ∧
                object.payload = .constructor objectFields usizeFields scalarBytes)) :
    DecrementReady objectId source := by
  intro address object read lookup final
  have root : CertiLean.Runtime.Value.heap address ∈ owned.filterMap source.read :=
    List.mem_filterMap.mpr ⟨objectId, member, read⟩
  obtain ⟨found, foundLookup, kind⟩ := scope address (.root root)
  obtain rfl := Option.some.inj (foundLookup.symm.trans lookup)
  rcases kind with uncounted | ⟨references, objectFields, usizeFields, scalarBytes, single, _⟩
  · rw [uncounted] at final
    cases final
  · rw [single] at final
    cases final
    refine .inr ⟨single, CertiLean.Runtime.ReleaseReadyExcept.nil_iff.mpr ?_⟩
    intro reached reaches
    have reaches' : CertiLean.Runtime.Reaches source (owned.filterMap source.read) reached :=
      reaches.mono fun named named_member => by
        rw [List.mem_singleton] at named_member
        rw [named_member]
        exact root
    obtain ⟨object', lookup', kind'⟩ := scope reached reaches'
    refine ⟨object', lookup', ?_⟩
    rcases kind' with uncounted' | ⟨references', objectFields', usizeFields', scalarBytes',
      single', payload'⟩
    · exact .inl uncounted'
    · refine .inr (.inr
        ⟨references', single', .inl ⟨objectFields', usizeFields', scalarBytes', payload'⟩, ?_⟩)
      have cover := ready.covers reached object' references' lookup' (by rw [single']; rfl)
      have edges := source.heapRefs_le_heapOwnedCount reached
      have roots : [CertiLean.Runtime.Value.heap address].count (.heap reached) ≤
          CertiLean.Runtime.ownedAddressCount reached (owned.filterMap source.read ++ frame) := by
        by_cases same : address = reached
        · subst same
          simp only [List.count_singleton_self]
          exact CertiLean.Runtime.ownedAddressCount_pos_of_mem (List.mem_append_left _ root)
        · simp [same]
      simp only [CertiLean.Runtime.ownedAddressCount_nil, Nat.add_zero] at cover
      omega

/-- An owned local of `OwnedLocalsCovered` is `DecrementReady` in a heap whose objects have
present synchronous children (`Source.Ownership.Invariant.ChildrenPresent`) and are uncounted or
single-threaded constructors (`State.CascadeHeap`): every object that the owned locals reach is
allocated, so `DecrementReady.of_ownedLocalsCovered` applies. -/
theorem DecrementReady.of_cascadeHeap {frame : List CertiLean.Runtime.Value}
    {owned : List FVarId} {objectId : FVarId} {source : CertiLean.Runtime.State}
    (ready : CertiLean.Runtime.OwnedLocalsCovered frame owned source)
    (member : objectId ∈ owned)
    (children : CertiLean.Source.Ownership.Invariant.ChildrenPresent source)
    (cascade : source.CascadeHeap) : DecrementReady objectId source :=
  DecrementReady.of_ownedLocalsCovered ready member fun address reaches => by
    have present : (source.heap address).isSome :=
      reaches.allocated (fun _ root => ready.live _ (List.mem_append_left _ root))
        fun lookup named => by
          obtain ⟨_, synchronous, field⟩ := CertiLean.Runtime.Payload.refsTo_pos named
          obtain ⟨_, synchronous', present⟩ := children _ _ lookup
          rw [synchronous] at synchronous'
          cases synchronous'
          exact present _ field
    obtain ⟨object, lookup⟩ := Option.isSome_iff_exists.mp present
    exact ⟨object, lookup, cascade address object lookup⟩

end CertiLean.CompCert.V318.Concrete.Runtime
