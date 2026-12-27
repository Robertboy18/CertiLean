/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.RefCount.RunKeeps
public import CertiLean.Simulation.Contract.Increment
public import CertiLean.Source.Claim.ArrayCall

/-!
# Big numbers at the decremented locals

`state.DropsBig drops`: every local of `drops` that `state` binds to a heap address reads an
address below the allocation frontier `state.next` at which every heap object of `state` is a big
number (`State.BigAt`). The invariant says nothing of an address whose object is gone, so a
decrement that frees the object of a local keeps it, and the frontier bound keeps it across
allocations, which never use an address below the frontier. This module proves, for every program,
state and run (not one example):

* `MpzKeptBelow state later`: a source step does not lower the frontier and keeps every big number
  below the frontier of `state`. `MpzKeptBelow.refl` and `MpzKeptBelow.trans` chain steps;
  `MpzKept.below` turns a step that keeps the big numbers (`MpzKept`) and the frontier into one;
  `State.allocate_mpzKeptBelow`: an allocation keeps them; `ReferenceDecrement.mpzKept` and
  `ReferenceDecrement.preserves_next`: every reference decrement, persistent or not and of every
  known layout, keeps the big numbers and the frontier (a release keeps the payloads, the release
  of the fields of an exclusive constructor replaces constructor objects
  (`ConstructorReleaseFields.mpzKept`), and a freed object is gone
  (`State.eraseObject_mpzKept`)).
* `State.BigAt.kept`: a step with `MpzKeptBelow` keeps `State.BigAt`; `State.allocate_bigAt`: an
  object with a big-number payload allocated at the frontier is `State.BigAt` there.
* `State.DropsBig.of_kept`: a step that keeps the locals of `drops` and `MpzKeptBelow` keeps
  `State.DropsBig drops`; so do a local write whose value is `State.BigAt` whenever its name is that
  of a local of `drops` (`State.DropsBig.write`), an allocation (`State.DropsBig.allocate`) and
  every reference decrement (`State.DropsBig.decrement`) and every synchronous release
  (`State.DropsBig.release`).
* `State.KeepsBigBelow state later`: from a state below its heap frontier, `later` is below its
  heap frontier, `MpzKeptBelow state later`, and `later` reads every local as `state` does; then
  it keeps `State.HeapBelowNext ∧ State.DropsBig drops` (`State.KeepsBigBelow.dropsBig`).
  `Primitives.KeepsBig`: every primitive step other than a deletion keeps it.
  `CertiLean.EvalLet.keepsBigBelow`: then so does every `let` evaluation, and
  `CertiLean.Exec.keepsBig`: every run of `del`-free code keeps the heap below its frontier and
  `MpzKeptBelow` (`CertiLean.Exec.keeps`): writes and projections keep the heap, a constructor
  allocation writes only the frontier, field and tag updates replace constructor objects
  (`State.replaceObject_keepsBigBelow`) and an increment changes one count
  (`Increment.keepsBigBelow`, likewise a non-final decrement, `DecrementNonfinal.keepsBigBelow`);
  `State.KeepsBigBelow.trans` chains two steps.
* `Primitives.KeepsBig.closedCall`: the calls that are closed calls of a module without `del` over
  calls that keep the big numbers keep them (`Source.closedCall_induction`): a call binds its
  parameters on the caller's heap, runs a body, whose calls keep them by induction, and returns to
  the caller's locals.
* `CertiLean.Source.Model.ArrayOp.Step.keepsBigBelow`, `Primitives.KeepsBig.withArrayCalls`:
  the operations of the `Array` table keep the state, allocate at the frontier or replace an array
  object, so primitives that keep the big numbers keep them with the `Array` calls, the calls of
  the source claim.
* `BigLet primitives drops declaration`: every value that a `let` evaluates to from a state below
  its heap frontier with `State.DropsBig drops` is a big number at each of its heap addresses
  (`State.BigAt`) when the destination has the name of a local of `drops`; `BigLet.of_fresh`: a
  `let` whose destination has a name that no local of `drops` has is one.
* `State.DropsBig.letPreserves_bigLet`: over such primitives every `BigLet` keeps
  `State.HeapBelowNext ∧ State.DropsBig drops` (`LetPreserves`, the invariant of the step lemmas
  of a located body); `State.DropsBig.letPreserves`: so does every `let` whose destination has a
  name that no local of `drops` has.
* `State.BigParams drops parameters arguments`: the arguments of the parameters with the names of
  locals of `drops` are big numbers at each of their heap addresses; `State.BigParams.of_all`: so
  are arguments that are all big numbers.
* `State.DropsBig.of_bindParams`, `State.DropsBig.of_enter_bindParams`: binding parameters to
  arguments that are `State.BigParams drops` keeps `State.DropsBig drops`, so the entry of a callee
  in the fresh frame of a caller state below its heap frontier has
  `State.HeapBelowNext ∧ State.DropsBig drops`.
* `CertiLean.Source.Model.Prim.keepsBigBelow`, `CertiLean.Source.Model.prims_keepsBig`: the
  modeled externs keep the state, allocate their result at the frontier or increment a retained
  argument, so they and the other primitives of the source model keep the big numbers.
* `CertiLean.Source.Model.NatRep.bigAt`, `CertiLean.Source.Model.IntRep.bigAt`: a big natural
  or integer that a heap address represents in a state below its heap frontier is
  `State.BigAt` there.

On the counted route, `State.DropsBig drops` is a fact that the checked decrement
`dec x 1 true false` of a local `x` of `drops` keeps at the same `drops`: at the fact
`State.DropsBig drops` before and after, the premise `bigCells` of
`LocatedEntryRelation.countedCheckedDecMpzRecursiveWith` is the second half of `State.BigAt` and
its premise `transport` is `State.DropsBig.decrement`. Every state has `State.DropsBig []`, and a
state at which every local of `drops` is tagged or unbound has `State.DropsBig drops`.
-/

@[expose] public section

namespace CertiLean.Runtime

open Lean Lean.Compiler.LCNF

/-! ## The big numbers below the frontier -/

/-- `MpzKeptBelow state later`: the source step from `state` to `later` does not lower the
allocation frontier and keeps the big numbers below the frontier of `state`: every heap object of
`later` at an address below `state.next` is at an address whose object in `state` exists, and is
the big number `.mpz number` when that one is. -/
def MpzKeptBelow (state later : State) : Prop :=
  state.next ≤ later.next ∧
    ∀ ⦃candidate : Address⦄, candidate < state.next → ∀ ⦃found : HeapObject⦄,
      later.heap candidate = some found →
        ∃ before, state.heap candidate = some before ∧
          ∀ ⦃number : Int⦄, before.payload = .mpz number → found.payload = .mpz number

/-- Every state keeps its own frontier and big numbers. -/
theorem MpzKeptBelow.refl (state : State) : MpzKeptBelow state state :=
  ⟨Nat.le_refl _, fun _ _ found lookup => ⟨found, lookup, fun _ mpz => mpz⟩⟩

/-- Two source steps that keep the frontier and the big numbers below it, one after the other,
keep them. -/
theorem MpzKeptBelow.trans {state middle later : State} (first : MpzKeptBelow state middle)
    (second : MpzKeptBelow middle later) : MpzKeptBelow state later :=
  ⟨Nat.le_trans first.1 second.1, fun _ below _ lookup =>
    let ⟨_, middleLookup, secondKeeps⟩ := second.2 (Nat.lt_of_lt_of_le below first.1) lookup
    let ⟨before, beforeLookup, firstKeeps⟩ := first.2 below middleLookup
    ⟨before, beforeLookup, fun _ mpz => secondKeeps (firstKeeps mpz)⟩⟩

/-- A source step that keeps the big numbers (`MpzKept`) and does not lower the frontier keeps the
big numbers below the frontier. -/
theorem MpzKept.below {state later : State} (kept : MpzKept state later)
    (frontier : state.next ≤ later.next) : MpzKeptBelow state later :=
  ⟨frontier, fun _ _ _ lookup => kept lookup⟩

/-- An allocation keeps the big numbers below the frontier: it raises the frontier and puts its
object at the old frontier. -/
theorem State.allocate_mpzKeptBelow (state : State) (object : HeapObject) :
    MpzKeptBelow state (state.allocate object).1 :=
  ⟨Nat.le_succ _, fun address below found lookup =>
    ⟨found,
      (state.allocate_preserves_lookup object address (Nat.ne_of_lt below)).symm.trans lookup,
      fun _ mpz => mpz⟩⟩

/-- The erasure of a heap object keeps the big numbers: every other object stays. -/
theorem State.eraseObject_mpzKept (state : State) (address : Address) :
    MpzKept state (state.eraseObject address) := by
  intro candidate found lookup
  by_cases same : candidate = address
  · subst same
    simp [State.eraseObject] at lookup
  · exact ⟨found, by simpa only [State.eraseObject, Heap.erase_other _ _ _ same] using lookup,
      fun _ mpz => mpz⟩

/-- The release of one constructor field keeps the big numbers: the release of the child keeps the
payload of every object it leaves (`SynchronousRelease.payloads`), and the field update replaces a
constructor object (`MpzKept.replaceObject`). -/
theorem ConstructorReleaseField.mpzKept {address : Address} {index : Nat} {state later : State}
    (field : ConstructorReleaseField address index state later) : MpzKept state later := by
  cases field with
  | intro _ _ _ release releasedLookup releasedPayload _ =>
      exact (MpzKept.of_payloads release.payloads).trans
        (MpzKept.replaceObject releasedLookup fun _ mpz => by cases releasedPayload ▸ mpz)

/-- The release of a prefix of constructor fields keeps the big numbers. -/
theorem ConstructorReleaseFields.mpzKept {address : Address} {start count : Nat}
    {state later : State} (fields : ConstructorReleaseFields address start count state later) :
    MpzKept state later := by
  induction fields with
  | zero => exact MpzKept.refl _
  | succ field _ next => exact field.mpzKept.trans next

/-- **Every reference decrement keeps the big numbers**, persistent or not and of every known
layout: a persistent or tagged decrement keeps the state, a release keeps the payloads
(`SynchronousRelease.payloads`), and the decrement of an exclusive constructor of known layout
releases its fields (`ConstructorReleaseFields.mpzKept`) and frees it
(`State.eraseObject_mpzKept`). -/
theorem ReferenceDecrement.mpzKept {value : Value} {count : Nat} {check persistent : Bool}
    {objects : Option Nat} {state later : State}
    (decrement : ReferenceDecrement value count check persistent objects state later) :
    MpzKept state later := by
  cases decrement with
  | persistent | taggedChecked => exact MpzKept.refl _
  | genericHeap _ release | knownShared _ _ _ release =>
      exact MpzKept.of_payloads release.payloads
  | knownExclusive _ _ _ _ _ fields =>
      exact fields.mpzKept.trans (State.eraseObject_mpzKept _ _)

/-- Every reference decrement keeps the allocation frontier. -/
theorem ReferenceDecrement.preserves_next {value : Value} {count : Nat}
    {check persistent : Bool} {objects : Option Nat} {state later : State}
    (decrement : ReferenceDecrement value count check persistent objects state later) :
    later.next = state.next := by
  cases decrement with
  | persistent | taggedChecked => rfl
  | genericHeap _ release | knownShared _ _ _ release => exact release.preserves_next
  | knownExclusive _ _ _ _ _ fields => exact fields.preserves_next

/-! ## The big numbers at the decremented locals -/

/-- `state.BigAt address`: `address` lies below the allocation frontier `state.next`, and every
heap object of `state` at `address` is a big number `.mpz number`. -/
def State.BigAt (state : State) (address : Address) : Prop :=
  address < state.next ∧
    ∀ ⦃object : HeapObject⦄, state.heap address = some object →
      ∃ number, object.payload = .mpz number

/-- `state.DropsBig drops`: every local of `drops` that `state` binds to a heap address reads an
address `address` with `state.BigAt address`. -/
def State.DropsBig (state : State) (drops : List FVarId) : Prop :=
  ∀ ⦃objectId : FVarId⦄, objectId ∈ drops → ∀ ⦃address : Address⦄,
    state.read objectId = some (.heap address) → state.BigAt address

/-- `state.BigParams drops parameters arguments`: every argument of `arguments` that binds a
parameter of `parameters` with the name of a local of `drops` (in the order of `List.zip`) is a big
number at each of its heap addresses (`State.BigAt` in `state`). -/
def State.BigParams (state : State) (drops : List FVarId) (parameters : List (Param .impure))
    (arguments : List Value) : Prop :=
  ∀ pair ∈ parameters.zip arguments, (∃ objectId ∈ drops, objectId.name = pair.1.fvarId.name) →
    ∀ ⦃address : Address⦄, pair.2 = .heap address → state.BigAt address

/-- Arguments each heap address of which is `State.BigAt` are `State.BigParams` at every list of
locals and every parameter list. -/
theorem State.BigParams.of_all {state : State} {drops : List FVarId}
    {parameters : List (Param .impure)} {arguments : List Value}
    (big :
      ∀ value ∈ arguments, ∀ ⦃address : Address⦄, value = .heap address → state.BigAt address) :
    state.BigParams drops parameters arguments :=
  fun _ member _ _ heap => big _ (List.of_mem_zip member).2 heap

/-- A source step from `state` to `later` that keeps the big numbers below the frontier of `state`
(`MpzKeptBelow`) keeps `State.BigAt address`. -/
theorem State.BigAt.kept {state later : State} {address : Address} (big : state.BigAt address)
    (kept : MpzKeptBelow state later) : later.BigAt address := by
  obtain ⟨below, objects⟩ := big
  refine ⟨Nat.lt_of_lt_of_le below kept.1, fun object lookup => ?_⟩
  obtain ⟨before, beforeLookup, keeps⟩ := kept.2 below lookup
  obtain ⟨number, payload⟩ := objects beforeLookup
  exact ⟨number, keeps payload⟩

/-- An object with a big-number payload allocated at the frontier is `State.BigAt` there. -/
theorem State.allocate_bigAt (state : State) {object : HeapObject} {number : Int}
    (payload : object.payload = .mpz number) :
    (state.allocate object).1.BigAt state.next := by
  refine ⟨by simp [State.allocate], fun found lookup => ⟨number, ?_⟩⟩
  rw [State.allocate_lookup] at lookup
  cases lookup
  exact payload

/-- A source step from `state` to `later` that keeps the locals of `drops` and the big numbers
below the frontier of `state` (`MpzKeptBelow`) keeps `State.DropsBig drops`
(`State.BigAt.kept`). -/
theorem State.DropsBig.of_kept {drops : List FVarId} {state later : State}
    (big : state.DropsBig drops)
    (reads :
      ∀ ⦃objectId : FVarId⦄, objectId ∈ drops → later.read objectId = state.read objectId)
    (kept : MpzKeptBelow state later) :
    later.DropsBig drops := fun _ member _ read =>
  (big member ((reads member).symm.trans read)).kept kept

/-- Every synchronous release keeps `State.DropsBig drops`: it keeps every local, the frontier and
the payload of every object it leaves (`SynchronousRelease.payloads`), so it keeps the big numbers
below the frontier, for every worklist, whether or not the released objects reach big numbers. -/
theorem State.DropsBig.release {drops : List FVarId} {worklist laterWorklist : List Value}
    {state later : State} (big : state.DropsBig drops)
    (release : SynchronousRelease worklist state laterWorklist later) :
    later.DropsBig drops :=
  big.of_kept (fun objectId _ => release.preserves_read objectId)
    ⟨Nat.le_of_eq release.preserves_next.symm, fun _ _ _ lookup =>
      let ⟨before, beforeLookup, same⟩ := release.payloads lookup
      ⟨before, beforeLookup, fun _ mpz => same.symm.trans mpz⟩⟩

/-- A local write `fvarId := value` keeps `State.DropsBig drops` when `value` is `State.BigAt`
whenever the written name is that of a local of `drops` (always, at a name no local of `drops`
has): the write keeps the heap and the frontier. -/
theorem State.DropsBig.write {drops : List FVarId} {state : State}
    (big : state.DropsBig drops) {fvarId : FVarId} {value : Value}
    (written :
      ∀ ⦃objectId : FVarId⦄, objectId ∈ drops → objectId.name = fvarId.name →
        ∀ ⦃address : Address⦄, value = .heap address → state.BigAt address) :
    (state.write fvarId value).DropsBig drops := by
  intro objectId member address read
  rw [State.read_write] at read
  split at read
  · next same => exact written member same (Option.some.inj read)
  · exact big member read

/-- An allocation keeps `State.DropsBig drops`: it keeps the locals, raises the frontier and puts
its object at the old frontier, above every address of `State.BigAt`. -/
theorem State.DropsBig.allocate {drops : List FVarId} {state : State}
    (big : state.DropsBig drops) (object : HeapObject) :
    (state.allocate object).1.DropsBig drops :=
  big.of_kept (fun _ _ => rfl) (state.allocate_mpzKeptBelow object)

/-- Every reference decrement keeps `State.DropsBig drops`: it keeps the locals, the frontier and
the big numbers (`ReferenceDecrement.mpzKept`), and an address whose object it frees stays
`State.BigAt`. -/
theorem State.DropsBig.decrement {drops : List FVarId} {state later : State}
    (big : state.DropsBig drops) {value : Value} {count : Nat} {check persistent : Bool}
    {objects : Option Nat}
    (decrement : ReferenceDecrement value count check persistent objects state later) :
    later.DropsBig drops :=
  big.of_kept (fun objectId _ => decrement.preserves_read objectId)
    (decrement.mpzKept.below (Nat.le_of_eq decrement.preserves_next.symm))

/-! ## Runs and closed calls keep the big numbers -/

/-- `state.KeepsBigBelow later`: from a state below its heap frontier, `later` is below its heap
frontier, keeps the big numbers below the frontier of `state` (`MpzKeptBelow`) and reads every
local as `state` does. -/
def State.KeepsBigBelow (state later : State) : Prop :=
  state.HeapBelowNext →
    later.HeapBelowNext ∧ MpzKeptBelow state later ∧ ∀ fvarId, later.read fvarId = state.read fvarId

/-- A step that keeps the big numbers below the frontier and the locals keeps the heap below its
frontier and `State.DropsBig drops` (`State.DropsBig.of_kept`). -/
theorem State.KeepsBigBelow.dropsBig {state later : State} (keeps : state.KeepsBigBelow later)
    {drops : List FVarId} (fact : state.HeapBelowNext ∧ state.DropsBig drops) :
    later.HeapBelowNext ∧ later.DropsBig drops :=
  have kept := keeps fact.1
  ⟨kept.1, fact.2.of_kept (fun objectId _ => kept.2.2 objectId) kept.2.1⟩

/-- Every state keeps its own heap frontier, big numbers and locals. -/
theorem State.keepsBigBelow_refl (state : State) : state.KeepsBigBelow state := fun bounded =>
  ⟨bounded, MpzKeptBelow.refl state, fun _ => rfl⟩

/-- Two steps that keep the heap frontier, the big numbers below it and the locals keep them in
sequence. -/
theorem State.KeepsBigBelow.trans {state middle later : State} (first : state.KeepsBigBelow middle)
    (second : middle.KeepsBigBelow later) : state.KeepsBigBelow later := fun bounded =>
  have kept := first bounded
  have next := second kept.1
  ⟨next.1, kept.2.1.trans next.2.1, fun fvarId => (next.2.2 fvarId).trans (kept.2.2 fvarId)⟩

/-- An allocation keeps the heap below its frontier, the big numbers below the frontier and the
locals. -/
theorem State.allocate_keepsBigBelow (state : State) (object : HeapObject) :
    state.KeepsBigBelow (state.allocate object).1 := fun bounded =>
  ⟨state.allocate_heapBelowNext object bounded, state.allocate_mpzKeptBelow object, fun _ => rfl⟩

/-- The replacement of a heap object by one that is the big number `.mpz number` whenever the
replaced object is keeps the heap below its frontier, the big numbers below the frontier and the
locals. -/
theorem State.replaceObject_keepsBigBelow {state : State} {address : Address}
    {object replacement : HeapObject} (lookup : state.heap address = some object)
    (keeps :
      ∀ ⦃number : Int⦄, object.payload = .mpz number → replacement.payload = .mpz number) :
    state.KeepsBigBelow (state.replaceObject address replacement) := fun bounded =>
  ⟨state.replaceObject_heapBelowNext address object replacement bounded lookup,
    (MpzKept.replaceObject lookup keeps).below (Nat.le_refl _), fun _ => rfl⟩

/-- Every source increment keeps the heap below its frontier and the big numbers: it changes the
count of one object at most. -/
theorem Increment.keepsBigBelow {value : Value} {count : Nat} {check persistent : Bool}
    {state later : State} (increment : Increment value count check persistent state later) :
    state.KeepsBigBelow later := by
  cases increment with
  | persistent | taggedChecked => exact State.keepsBigBelow_refl _
  | heap lookup => exact State.replaceObject_keepsBigBelow lookup fun _ mpz => mpz

/-- Every source non-final decrement keeps the heap below its frontier and the big numbers: it
changes the count of one object at most. -/
theorem DecrementNonfinal.keepsBigBelow {value : Value} {check persistent : Bool}
    {objects : Option Nat} {state later : State}
    (decrement : DecrementNonfinal value check persistent objects state later) :
    state.KeepsBigBelow later := by
  cases decrement with
  | persistent | taggedChecked => exact State.keepsBigBelow_refl _
  | heap lookup _ => exact State.replaceObject_keepsBigBelow lookup fun _ mpz => mpz

/-- Every object field store keeps the heap below its frontier, the big numbers and the locals: it
replaces a constructor object, which is no big number. -/
theorem ObjectSet.keepsBigBelow {object value : Value} {index : Nat} {state later : State}
    (set : ObjectSet object index value state later) : state.KeepsBigBelow later := by
  cases set with
  | constructor lookup payload =>
      exact State.replaceObject_keepsBigBelow lookup fun _ mpz => by cases payload ▸ mpz

/-- Every tag store keeps the heap below its frontier, the big numbers and the locals: it replaces
a constructor object, which is no big number. -/
theorem SetTag.keepsBigBelow {object : Value} {tag : Nat} {state later : State}
    (set : SetTag object tag state later) : state.KeepsBigBelow later := by
  cases set with
  | constructor lookup payload =>
      exact State.replaceObject_keepsBigBelow lookup fun _ mpz => by cases payload ▸ mpz

/-- Every `size_t` field store keeps the heap below its frontier, the big numbers and the locals:
it replaces a constructor object, which is no big number. -/
theorem USizeSet.keepsBigBelow {object value : Value} {index : Nat} {state later : State}
    (set : USizeSet object index value state later) : state.KeepsBigBelow later := by
  cases set with
  | constructor lookup payload =>
      exact State.replaceObject_keepsBigBelow lookup fun _ mpz => by cases payload ▸ mpz

/-- Every scalar store keeps the heap below its frontier, the big numbers and the locals: it
replaces a constructor object, which is no big number. -/
theorem ScalarSet.keepsBigBelow {byteOrder : ByteOrder} {object value : Value}
    {wordIndex offset : Nat} {type : Expr} {state later : State}
    (set : ScalarSet byteOrder object wordIndex offset value type state later) :
    state.KeepsBigBelow later := by
  cases set with
  | constructor lookup payload =>
      exact State.replaceObject_keepsBigBelow lookup fun _ mpz => by cases payload ▸ mpz

/-- Every reference decrement keeps the heap below its frontier, the big numbers
(`ReferenceDecrement.mpzKept`) and the locals. -/
theorem ReferenceDecrement.keepsBigBelow {value : Value} {count : Nat}
    {check persistent : Bool} {objects : Option Nat} {state later : State}
    (decrement : ReferenceDecrement value count check persistent objects state later) :
    state.KeepsBigBelow later := fun bounded =>
  ⟨decrement.preserves_heapBelowNext bounded,
    decrement.mpzKept.below (Nat.le_of_eq decrement.preserves_next.symm),
    decrement.preserves_read⟩

/-- Every literal evaluation keeps the heap below its frontier and the big numbers: a large
natural and a string allocate at the frontier, the other literals keep the state. -/
theorem LiteralEvaluation.keepsBigBelow {limits : RuntimeLimits} {literal : LitValue}
    {state later : State} {value : Value}
    (evaluation : LiteralEvaluation limits literal state later value) :
    state.KeepsBigBelow later := by
  cases evaluation with
  | natMPZ | string => exact State.allocate_keepsBigBelow _ _
  | _ => exact State.keepsBigBelow_refl _

/-- `primitives.KeepsBig`: every step of the primitives `primitives` other than a deletion, from a
state below its heap frontier, keeps the heap below its frontier and the big numbers below the
frontier (`State.KeepsBigBelow`). -/
structure Primitives.KeepsBig (primitives : Primitives) : Prop where
  /-- Literals keep the big numbers. -/
  literal : ∀ {literal state state' value}, primitives.literal literal state state' value →
    state.KeepsBigBelow state'
  /-- Calls keep the big numbers. -/
  call : ∀ {name arguments state state' result},
    primitives.call name arguments state state' result → state.KeepsBigBelow state'
  /-- Partial applications keep the big numbers. -/
  partialApply : ∀ {name arguments state state' result},
    primitives.partialApply name arguments state state' result → state.KeepsBigBelow state'
  /-- Closure applications keep the big numbers. -/
  applyClosure : ∀ {closure arguments state state' result},
    primitives.applyClosure closure arguments state state' result → state.KeepsBigBelow state'
  /-- Resets keep the big numbers. -/
  reset : ∀ {fields object state state' result},
    primitives.reset fields object state state' result → state.KeepsBigBelow state'
  /-- Reuses keep the big numbers. -/
  reuse : ∀ {object info updateHeader arguments state state' result},
    primitives.reuse object info updateHeader arguments state state' result →
      state.KeepsBigBelow state'
  /-- Boxing keeps the big numbers. -/
  box : ∀ {type value state state' result}, primitives.box type value state state' result →
    state.KeepsBigBelow state'
  /-- Unboxing keeps the big numbers. -/
  unbox : ∀ {type value state state' result}, primitives.unbox type value state state' result →
    state.KeepsBigBelow state'
  /-- Decrements keep the big numbers. -/
  decrement : ∀ {value count check persistent objects state state'},
    primitives.decrement value count check persistent objects state state' →
      state.KeepsBigBelow state'

/-- **A `let` evaluation keeps the big numbers.** Every evaluation of a `let` value in the counted
runtime model whose primitives keep the big numbers (`Primitives.KeepsBig`) keeps them
(`State.KeepsBigBelow`): a constructor allocates at the frontier (`State.allocate_keepsBigBelow`),
erased values, projections and sharing tests keep the state, and the other values are steps of the
primitives. -/
theorem _root_.CertiLean.EvalLet.keepsBigBelow {primitives : Primitives}
    (primitivesKeep : primitives.KeepsBig) {state state' : (model primitives).State} {type : Expr}
    {value : LetValue .impure} {result : (model primitives).Value}
    (evaluated : EvalLet (model primitives) state type value state' result) :
    State.KeepsBigBelow state state' := by
  cases evaluated with
  | literal step => exact primitivesKeep.literal step
  | erased => exact State.keepsBigBelow_refl _
  | closureApply _ _ step => exact primitivesKeep.applyClosure step
  | constructor _ allocation =>
      change ConstructorAllocation _ _ _ _ _ at allocation
      unfold ConstructorAllocation at allocation
      split at allocation
      · rw [allocation.1]
        exact State.keepsBigBelow_refl _
      · have equal : (state.allocateConstructor _ _).1 = state' := congrArg Prod.fst allocation
        rw [← equal]
        exact State.allocate_keepsBigBelow _ _
  | objectProjection _ projection =>
      rw [ObjectProjection.preservesState projection]
      exact State.keepsBigBelow_refl _
  | usizeProjection _ projection =>
      rw [USizeProjection.preservesState projection]
      exact State.keepsBigBelow_refl _
  | scalarProjection _ projection =>
      rw [ScalarProjection.preservesState projection]
      exact State.keepsBigBelow_refl _
  | fullApply _ step => exact primitivesKeep.call step
  | partialApply _ step => exact primitivesKeep.partialApply step
  | reset _ step => exact primitivesKeep.reset step
  | reuse _ _ step => exact primitivesKeep.reuse step
  | box _ step => exact primitivesKeep.box step
  | unbox _ step => exact primitivesKeep.unbox step
  | isShared _ step =>
      rw [IsShared.preservesState step]
      exact State.keepsBigBelow_refl _

/-- **A run keeps the big numbers.** Every run of the counted runtime model whose primitives keep
the big numbers (`Primitives.KeepsBig`), of `DelFree` code in a `DelFree` join environment from a
state below its heap frontier, ends in a state below its heap frontier that keeps the big numbers
below the frontier of the first state (`MpzKeptBelow`), and it is a run under every call relation
that contains the calls of the primitives from the states below their heap frontier that keep the
big numbers of the first state. Writes and projections keep the heap, a constructor allocation
writes only the frontier (`State.allocate_keepsBigBelow`), field and tag updates replace
constructor objects (`ObjectSet.keepsBigBelow`, `USizeSet.keepsBigBelow`,
`ScalarSet.keepsBigBelow`, `SetTag.keepsBigBelow`), an increment changes one count
(`Increment.keepsBigBelow`) and a `let` evaluation keeps them (`CertiLean.EvalLet.keepsBigBelow`).
It holds for every program and run (`CertiLean.Exec.keeps`). -/
theorem _root_.CertiLean.Exec.keepsBig {primitives : Primitives}
    (primitivesKeep : primitives.KeepsBig)
    {joins : JoinEnv} {state : State} {code : Code .impure} {result : ExecResult (model primitives)}
    (execution : Exec (model primitives) joins state code result) (free : DelFree code)
    (joinsFree : joins.DelFree) (bounded : state.HeapBelowNext) :
    (State.HeapBelowNext result.state ∧ MpzKeptBelow state result.state) ∧
      ∀ calls : Source.CallRel (model primitives),
        (∀ name values later after value, later.HeapBelowNext → MpzKeptBelow state later →
          primitives.call name values later after value → calls name values later after value) →
        Exec (Source.withCall (model primitives) calls) joins state code
          (Source.ExecResult.withCall (model primitives) calls result) := by
  have below : ∀ {first second : State}, first.KeepsBigBelow second → first.HeapBelowNext →
      second.HeapBelowNext ∧ MpzKeptBelow first second := fun keeps bounded =>
    ⟨(keeps bounded).1, (keeps bounded).2.1⟩
  exact CertiLean.Exec.keeps (rt := model primitives) State.HeapBelowNext MpzKeptBelow
    MpzKeptBelow.refl (fun first second => first.trans second)
    (fun fvarId value bounded =>
      ⟨bounded, (State.write_mpzKept _ fvarId value).below (Nat.le_refl _)⟩)
    (fun evaluated => below (evaluated.keepsBigBelow primitivesKeep))
    (fun set => below (ObjectSet.keepsBigBelow set)) (fun set => below (USizeSet.keepsBigBelow set))
    (fun set => below (ScalarSet.keepsBigBelow set)) (fun set => below (SetTag.keepsBigBelow set))
    (fun step => below (Increment.keepsBigBelow step))
    (fun step => below (primitivesKeep.decrement step)) execution (.inr ⟨free, joinsFree⟩)
    bounded

/-- **Closed calls keep the big numbers.** When the primitives keep the big numbers, the calls
`prim` keep them and no body of a module `P` has a `del` (`DelFree`), the primitives whose calls
`calls` are closed calls of `P` over `prim` keep the big numbers: a call of a declaration of `P`
binds its parameters on the caller's heap and runs the body, whose calls keep the big numbers by
induction (`Source.closedCall_induction`, `CertiLean.Exec.keepsBig`), and it ends at the heap and
frontier of the body and the locals of the caller. -/
theorem Primitives.KeepsBig.closedCall {primitives : Primitives}
    (primitivesKeep : primitives.KeepsBig) {prim : Source.CallRel (model primitives)}
    (primKeep :
      ∀ {name arguments} {state state' : State} {result},
        prim name arguments state state' result → state.KeepsBigBelow state')
    {P : List (Decl .impure)}
    (free : ∀ d ∈ P, ∀ body, d.value = .code body → CertiLean.DelFree body)
    {calls : Source.CallRel (model primitives)}
    (closed :
      ∀ name arguments state finalState result, calls name arguments state finalState result →
        Source.closedCall (rt := model primitives) P prim Source.Model.enter Source.Model.leave
          name arguments state finalState result) :
    Primitives.KeepsBig { primitives with call := calls } :=
  { primitivesKeep with
    call := fun called => by
      refine Source.closedCall_induction (rt := model primitives)
        (T := fun _ _ state state' _ => State.KeepsBigBelow state state') ?_ ?_
        (closed _ _ _ _ _ called)
      · intro _ _ _ _ _ primitive
        exact primKeep primitive
      · intro inner _ innerKeep d member body valueEq _ state entryState _ bodyState binding
          execution bounded
        have entry :=
          (CertiLean.bindParams_keeps (holds := fun _ => True)
            (keeps := fun (first second : State) =>
              second.heap = first.heap ∧ second.next = first.next)
            (fun _ => ⟨rfl, rfl⟩)
            (fun first second => ⟨second.1.trans first.1, second.2.trans first.2⟩)
            (fun _ _ _ => ⟨trivial, rfl, rfl⟩) binding trivial).2
        have entryBounded : State.HeapBelowNext entryState := fun address object lookup => by
          rw [entry.1] at lookup
          rw [entry.2]
          exact bounded address object lookup
        have bodyKeeps : Primitives.KeepsBig { primitives with call := inner } :=
          { primitivesKeep with call := fun call => innerKeep _ _ _ _ _ call }
        obtain ⟨⟨below, keeps⟩, -⟩ :=
          CertiLean.Exec.keepsBig bodyKeeps execution (free d member body valueEq)
            CertiLean.JoinEnv.empty_delFree entryBounded
        refine ⟨below, ⟨Nat.le_trans (Nat.le_of_eq entry.2.symm) keeps.1,
          fun candidate under found lookup => ?_⟩, fun _ => rfl⟩
        have entryUnder : candidate < entryState.next := by
          rw [entry.2]
          exact under
        obtain ⟨before, beforeLookup, keep⟩ := keeps.2 entryUnder lookup
        rw [entry.1] at beforeLookup
        exact ⟨before, beforeLookup, keep⟩ }

/-- **The `Array` calls keep the big numbers.** Every step of an operation of the `Array` table
keeps the state, allocates its result at the frontier (and increments its element), replaces an
array object or increments the element it reads, so it keeps the heap below its frontier, the big
numbers below the frontier and the locals. -/
theorem _root_.CertiLean.Source.Model.ArrayOp.Step.keepsBigBelow {op : Source.Model.ArrayOp}
    {values : List Value} {state later : State} {result : Value}
    (step : op.Step values state later result) : state.KeepsBigBelow later := by
  cases op with
  | mkEmpty | emptyWithCapacity =>
      obtain ⟨_, _, _, _, allocated⟩ := step
      obtain ⟨rfl, -⟩ := Prod.mk.inj allocated
      exact State.allocate_keepsBigBelow _ _
  | replicate =>
      obtain ⟨_, _, _, _, _, _, _, _, allocated, increment⟩ := step
      obtain ⟨rfl, -⟩ := Prod.mk.inj allocated
      exact (State.allocate_keepsBigBelow _ _).trans increment.keepsBigBelow
  | extract | rawExtract | internalExtract =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, allocated⟩ := step
      obtain ⟨rfl, -⟩ := Prod.mk.inj allocated
      exact State.allocate_keepsBigBelow _ _
  | push =>
      obtain ⟨_, _, _, _, _, _, _, _, lookup, _, payload, _, _, rfl, _⟩ := step
      exact State.replaceObject_keepsBigBelow lookup fun _ mpz => by cases payload ▸ mpz
  | set | uset =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, lookup, _, payload, _, _, _, rfl, _⟩ := step
      exact State.replaceObject_keepsBigBelow lookup fun _ mpz => by cases payload ▸ mpz
  | size | usize | utf8ByteSize =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl, _⟩ := step
      exact State.keepsBigBelow_refl _
  | decEq =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := step
      exact State.keepsBigBelow_refl _
  | utf8Get | utf8Next | utf8Prev | internalGet | internalNext =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := step
      exact State.keepsBigBelow_refl _
  | utf8Byte | decodeChar | internalByte =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := step
      exact State.keepsBigBelow_refl _
  | getBorrowed | ugetBorrowed | getBangBorrowed =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := step
      exact State.keepsBigBelow_refl _
  | getInternal | uget | getBang =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, increment⟩ := step
      exact increment.keepsBigBelow
  | posNext =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := step
      exact State.keepsBigBelow_refl _
  | atEnd | internalAtEnd =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := step
      exact State.keepsBigBelow_refl _
  | length | internalLength =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := step
      exact State.keepsBigBelow_refl _
  | rawNextFast | rawGetFast =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := step
      exact State.keepsBigBelow_refl _
  | pop =>
      obtain ⟨_, _, _, _, _, _, _, lookup, _, payload, _, rfl, _⟩ := step
      exact State.replaceObject_keepsBigBelow lookup fun _ mpz => by cases payload ▸ mpz
  | swap =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, lookup, _, payload, _, _, rfl, _⟩ := step
      exact State.replaceObject_keepsBigBelow lookup fun _ mpz => by cases payload ▸ mpz
  | thunkGet =>
      obtain ⟨_, _, _, _, _, _, _, _, increment⟩ := step
      exact increment.keepsBigBelow
  | swapIfInBounds =>
      obtain ⟨_, _, _, _, _, _, _, _, _, lookup, payload, _, ⟨_, _, _, _, _, rfl⟩ | ⟨_, rfl⟩⟩ :=
        step
      · exact State.replaceObject_keepsBigBelow lookup fun _ mpz => by cases payload ▸ mpz
      · exact State.keepsBigBelow_refl _
  | memcmp | memcmpLt | memcmpCompare =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, rfl, _⟩ := step
      exact State.keepsBigBelow_refl _

/-- Primitives that keep the big numbers keep them with the calls of the `Array` table added
(`CertiLean.Source.Model.ArrayOp.Step.keepsBigBelow`). -/
theorem Primitives.KeepsBig.withArrayCalls {primitives : Primitives}
    (primitivesKeep : primitives.KeepsBig) : primitives.withArrayCalls.KeepsBig :=
  { primitivesKeep with
    call := fun called => called.elim primitivesKeep.call fun ⟨_, _, step⟩ => step.keepsBigBelow }

/-- `BigLet primitives drops declaration`: when the destination of the `let` `declaration` has the
name of a local of `drops`, every value that it evaluates to over `primitives` from a state below
its heap frontier with `State.DropsBig drops`, in an evaluated state below its heap frontier, is a
big number there at each of its heap addresses (`State.BigAt`). -/
def BigLet (primitives : Primitives) (drops : List FVarId) (declaration : LetDecl .impure) : Prop :=
  ∀ ⦃objectId : FVarId⦄, objectId ∈ drops → objectId.name = declaration.fvarId.name →
    ∀ ⦃state evaluatedState : State⦄ ⦃value : Value⦄,
      state.HeapBelowNext ∧ state.DropsBig drops →
        EvalLet (model primitives) state declaration.type declaration.value evaluatedState value →
          evaluatedState.HeapBelowNext →
            ∀ ⦃address : Address⦄, value = .heap address → evaluatedState.BigAt address

/-- A `let` whose destination has a name that no local of `drops` has is a `BigLet`. -/
theorem BigLet.of_fresh {primitives : Primitives} {drops : List FVarId}
    {declaration : LetDecl .impure}
    (fresh : ∀ objectId ∈ drops, objectId.name ≠ declaration.fvarId.name) :
    BigLet primitives drops declaration :=
  fun objectId member same => absurd same (fresh objectId member)

/-- **A `let` keeps the big numbers at the decremented locals.** Over primitives that keep the big
numbers, every `BigLet` keeps the heap below its frontier and `State.DropsBig drops`: its
evaluation keeps the locals and the big numbers below the frontier
(`CertiLean.EvalLet.keepsBigBelow`), and the write of the destination keeps the locals of
`drops` (`State.DropsBig.write`), at a local of `drops` by `big`. -/
theorem State.DropsBig.letPreserves_bigLet {primitives : Primitives}
    (primitivesKeep : primitives.KeepsBig) {drops : List FVarId} {declaration : LetDecl .impure}
    (big : BigLet primitives drops declaration) :
    CertiLean.CompCert.V318.Concrete.Runtime.LetPreserves
      (fun state => state.HeapBelowNext ∧ state.DropsBig drops) primitives declaration := by
  intro state evaluatedState value holds evaluation
  obtain ⟨bounded, dropsBig⟩ := (evaluation.keepsBigBelow primitivesKeep).dropsBig holds
  exact ⟨bounded, dropsBig.write fun objectId member same =>
    big member same holds evaluation bounded⟩

/-- Over primitives that keep the big numbers, every `let` whose destination has a name that no
local of `drops` has (`fresh`) keeps the heap below its frontier and `State.DropsBig drops`
(`State.DropsBig.letPreserves_bigLet` at `BigLet.of_fresh`). -/
theorem State.DropsBig.letPreserves {primitives : Primitives}
    (primitivesKeep : primitives.KeepsBig) {drops : List FVarId} {declaration : LetDecl .impure}
    (fresh : ∀ objectId ∈ drops, objectId.name ≠ declaration.fvarId.name) :
    CertiLean.CompCert.V318.Concrete.Runtime.LetPreserves
      (fun state => state.HeapBelowNext ∧ state.DropsBig drops) primitives declaration :=
  State.DropsBig.letPreserves_bigLet primitivesKeep (BigLet.of_fresh fresh)

/-- **Binding parameters keeps the big numbers at the decremented locals.** Binding parameters to
arguments that are `State.BigParams drops` in `state` (a big number at each heap address of an
argument whose parameter has the name of a local of `drops`) keeps `State.DropsBig drops`: each
write binds an argument (`State.DropsBig.write`) and keeps the heap and the frontier. -/
theorem State.DropsBig.of_bindParams {primitives : Primitives} {drops : List FVarId} :
    ∀ {parameters : List (Param .impure)} {arguments : List Value} {state bound : State},
      CertiLean.bindParams (model primitives) parameters arguments state = some bound →
      state.DropsBig drops → state.BigParams drops parameters arguments → bound.DropsBig drops
  | [], [], _, _, binding, big, _ => by
      cases Option.some.inj binding
      exact big
  | [], _ :: _, _, _, binding, _, _ => by simp [CertiLean.bindParams] at binding
  | _ :: _, [], _, _, binding, _, _ => by simp [CertiLean.bindParams] at binding
  | _ :: _, value :: _, _, _, binding, big, arguments => by
      simp only [CertiLean.bindParams] at binding
      exact State.DropsBig.of_bindParams binding
        (big.write fun _ member same _ heap =>
          arguments _ List.mem_cons_self ⟨_, member, same⟩ heap)
        fun other member named _ heap => arguments other (List.mem_cons_of_mem _ member) named heap

/-- **The entry of a callee has the invariant of the checked drops.** Binding parameters to
arguments that are `State.BigParams drops` in a state `state` below its heap frontier (a big
number at each heap address of an argument whose parameter has the name of a local of `drops`;
`State.BigParams.of_all` for arguments that are all big numbers), in the fresh frame
`Source.Model.enter state` (no local), gives `State.HeapBelowNext` and `State.DropsBig drops`: the
binding keeps the heap and the frontier (`CertiLean.bindParams_keeps`) and the big numbers at
the parameters (`State.DropsBig.of_bindParams`). -/
theorem State.DropsBig.of_enter_bindParams {primitives : Primitives} {drops : List FVarId}
    {parameters : List (Param .impure)} {arguments : List Value} {state bound : State}
    (binding :
      CertiLean.bindParams (model primitives) parameters arguments
        (Source.Model.enter state) = some bound)
    (bounded : state.HeapBelowNext) (big : state.BigParams drops parameters arguments) :
    bound.HeapBelowNext ∧ bound.DropsBig drops := by
  have entry :=
    (CertiLean.bindParams_keeps (holds := fun _ => True)
      (keeps := fun (first second : State) => second.heap = first.heap ∧ second.next = first.next)
      (fun _ => ⟨rfl, rfl⟩)
      (fun first second => ⟨second.1.trans first.1, second.2.trans first.2⟩)
      (fun _ _ _ => ⟨trivial, rfl, rfl⟩) binding trivial).2
  refine ⟨fun address object lookup => ?_,
    State.DropsBig.of_bindParams binding (fun _ _ _ read => by
      simp [Source.Model.enter, State.read] at read) big⟩
  rw [entry.1] at lookup
  rw [entry.2]
  exact bounded address object lookup

/-- **The modeled externs keep the big numbers.** Every step of `Source.Model.Prim` keeps the heap
below its frontier and the big numbers: it keeps the state, evaluates a `Nat` or `Int` result that
is tagged or allocated at the frontier, or increments a retained argument; `Int.natAbs` first
increments and drops its argument (`Source.Model.NatAbsKept`, `Increment.keepsBigBelow`,
`DecrementNonfinal.keepsBigBelow`, `State.KeepsBigBelow.trans`). -/
theorem _root_.CertiLean.Source.Model.Prim.keepsBigBelow {name : Name} {values : List Value}
    {state later : State} {result : Value}
    (step : Source.Model.Prim name values state later result) : state.KeepsBigBelow later := by
  induction step with
  | natAdd _ _ literal | natSub _ _ literal | natMul _ _ literal | natDiv _ _ literal
    | natLand _ _ literal | natLor _ _ literal | natXor _ _ literal
    | natShiftRight _ _ _ literal =>
      exact literal.keepsBigBelow
  | intOfNat _ evaluated =>
      rcases evaluated with ⟨_, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩
      · exact State.keepsBigBelow_refl _
      · exact State.allocate_keepsBigBelow _ _
  | intArith _ _ evaluated =>
      unfold Source.Model.IntOp.Result at evaluated
      split at evaluated
      · exact evaluated.2.keepsBigBelow
      · rcases evaluated with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
        · exact State.keepsBigBelow_refl _
        · exact State.allocate_keepsBigBelow _ _
  | natMod _ _ evaluated =>
      unfold Source.Model.NatModResult at evaluated
      split at evaluated
      · exact evaluated.2.keepsBigBelow
      · exact evaluated.keepsBigBelow
  | intNatAbs _ kept literal =>
      refine State.KeepsBigBelow.trans ?_ literal.keepsBigBelow
      unfold Source.Model.NatAbsKept at kept
      split at kept
      · split at kept
        · obtain ⟨_, increment, drop⟩ := kept
          exact increment.keepsBigBelow.trans drop.keepsBigBelow
        · subst kept
          exact State.keepsBigBelow_refl _
      · subst kept
        exact State.keepsBigBelow_refl _
  | cAlias _ _ _ inner => exact inner
  | _ => exact State.keepsBigBelow_refl _

/-- **The source primitives keep the big numbers.** Every step of `Source.Model.prims` other than a
deletion, from a state below its heap frontier, keeps the heap below its frontier and the big
numbers below the frontier: literals and modeled externs (`LiteralEvaluation.keepsBigBelow`,
`CertiLean.Source.Model.Prim.keepsBigBelow`), boxes (a tagged box keeps the state, the others
allocate at the frontier), unboxing (it keeps the state) and every reference decrement
(`ReferenceDecrement.keepsBigBelow`); its partial applications, closure applications, `reset` and
`reuse` are empty. -/
theorem _root_.CertiLean.Source.Model.prims_keepsBig : Source.Model.prims.KeepsBig where
  literal step := LiteralEvaluation.keepsBigBelow step
  call step := Source.Model.Prim.keepsBigBelow step
  partialApply step := False.elim step
  applyClosure step := False.elim step
  reset step := False.elim step
  reuse step := False.elim step
  box step := by
    cases step with
    | uint8 | uint16 | uint32 => exact State.keepsBigBelow_refl _
    | _ => exact State.allocate_keepsBigBelow _ _
  unbox step := by
    rw [UnboxEvaluation.preservesState step]
    exact State.keepsBigBelow_refl _
  decrement step := ReferenceDecrement.keepsBigBelow step

/-- A big natural number at a heap address of a state below its heap frontier is `State.BigAt`
there. -/
theorem _root_.CertiLean.Source.Model.NatRep.bigAt {state : State} {number : Nat}
    {address : Address} (bounded : state.HeapBelowNext)
    (rep : Source.Model.NatRep state number (.heap address)) : state.BigAt address := by
  rcases rep with ⟨_, tagged⟩ | ⟨_, _, object, same, lookup, payload⟩
  · cases tagged
  · cases same
    refine ⟨bounded _ _ lookup, fun other found => ?_⟩
    obtain rfl := Option.some.inj (lookup.symm.trans found)
    exact ⟨_, payload⟩

/-- A big integer at a heap address of a state below its heap frontier is `State.BigAt` there. -/
theorem _root_.CertiLean.Source.Model.IntRep.bigAt {state : State} {number : Int}
    {address : Address} (bounded : state.HeapBelowNext)
    (rep : Source.Model.IntRep state number (.heap address)) : state.BigAt address := by
  rcases rep with ⟨_, tagged⟩ | ⟨_, _, object, same, lookup, payload⟩
  · cases tagged
  · cases same
    refine ⟨bounded _ _ lookup, fun other found => ?_⟩
    obtain rfl := Option.some.inj (lookup.symm.trans found)
    exact ⟨_, payload⟩

end CertiLean.Runtime
