/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Contract.Drops

/-!
# Big numbers in the fields of constructor objects

A body with checked drops may drop, or pass to a call of its module, a local that a projection
binds to a field of a constructor object. This module proves, for every program, state and step
(not one example), when such a projection evaluates to a big number:

* `HeapObject.HeapField`, `State.BigFieldsAt`: the heap addresses among the object fields of a
  constructor object, and the addresses whose object has big numbers (`State.BigAt`) there, which
  is `State.DeepBigAt` at depth `1`;
* `FieldsKept`, `FieldsKeptBelow`: a step keeps the heap fields of the objects that it leaves (below
  the allocation frontier); a release (`FieldsKept.of_payloads`), an erasure, the release of a
  constructor field (`ConstructorReleaseField.fieldsKept`) and every reference decrement
  (`ReferenceDecrement.fieldsKeptBelow`) keep them, and so do allocations, increments, tag stores
  and `size_t` and scalar stores; an object field store does not;
* `State.BigFieldsAt.kept`: a step that keeps the big numbers below the frontier (`MpzKeptBelow`)
  and the heap fields there keeps `State.BigFieldsAt`;
* `State.FieldsBig`: the locals of a list read addresses of `State.BigFieldsAt`;
  `State.FieldsBig.of_kept` and `State.FieldsBig.write` keep it;
* `ObjectProjection.bigAt`: a projection of the object at an address of `State.BigFieldsAt` is a
  big number at each of its heap addresses;
* `BigFieldLet`: `BigLet` from the states with `State.FieldsBig`; a projection of a local of the
  list is one (`BigFieldLet.of_objectProjection`), and so is every `BigLet`
  (`BigFieldLet.of_bigLet`).
-/

namespace CertiLean.Runtime

open Lean Lean.Compiler.LCNF

/-- `object.HeapField field`: `object` is a constructor object one of whose object fields is the
heap address `field`. -/
def HeapObject.HeapField (object : HeapObject) (field : Address) : Prop :=
  ∃ (fields : List Value) (usizes : List UInt64) (bytes : List UInt8),
    object.payload = .constructor fields usizes bytes ∧ Value.heap field ∈ fields

/-- `state.DeepBigAt depth address`: at depth `0`, `state.BigAt address`; at depth `depth + 1`,
`address` lies below the allocation frontier `state.next` and every heap field
(`HeapObject.HeapField`) of the object of `state` at `address` is `state.DeepBigAt depth`. -/
def State.DeepBigAt (state : State) : Nat → Address → Prop
  | 0, address => state.BigAt address
  | depth + 1, address =>
      address < state.next ∧
        ∀ ⦃object : HeapObject⦄, state.heap address = some object →
          ∀ ⦃field : Address⦄, object.HeapField field → state.DeepBigAt depth field

/-- `state.BigFieldsAt address`: `address` lies below the allocation frontier `state.next`, and
every heap field (`HeapObject.HeapField`) of the object of `state` at `address` is `State.BigAt`:
`State.DeepBigAt` at depth `1`. -/
abbrev State.BigFieldsAt (state : State) (address : Address) : Prop :=
  state.DeepBigAt 1 address

/-- A field of the constructor object at a `State.BigFieldsAt` address that is a heap address is
`State.BigAt`. -/
theorem State.BigFieldsAt.field {state : State} {address : Address}
    (big : state.BigFieldsAt address) {object : HeapObject}
    (heap : state.heap address = some object) {fields : List Value} {usizes : List UInt64}
    {bytes : List UInt8} (payload : object.payload = .constructor fields usizes bytes)
    {index : Nat} {field : Address} (read : fields[index]? = some (.heap field)) :
    state.BigAt field :=
  big.2 heap ⟨fields, usizes, bytes, payload, List.mem_of_getElem? read⟩

/-- `FieldsKept state later`: the step from `state` to `later` keeps the heap fields of the objects
it leaves: every heap object of `later` is at an address whose object in `state` exists and has
each of its heap fields (`HeapObject.HeapField`). -/
def FieldsKept (state later : State) : Prop :=
  ∀ ⦃candidate : Address⦄ ⦃found : HeapObject⦄, later.heap candidate = some found →
    ∃ before, state.heap candidate = some before ∧
      ∀ ⦃field : Address⦄, found.HeapField field → before.HeapField field

/-- Every state keeps its own heap fields. -/
theorem FieldsKept.refl (state : State) : FieldsKept state state := fun _ found lookup =>
  ⟨found, lookup, fun _ field => field⟩

/-- Two steps that keep the heap fields, one after the other, keep them. -/
theorem FieldsKept.trans {state middle later : State} (first : FieldsKept state middle)
    (second : FieldsKept middle later) : FieldsKept state later := fun _ _ lookup =>
  let ⟨_, middleLookup, secondKeeps⟩ := second lookup
  let ⟨before, beforeLookup, firstKeeps⟩ := first middleLookup
  ⟨before, beforeLookup, fun _ field => firstKeeps (secondKeeps field)⟩

/-- A step that keeps the payload of every heap object it leaves keeps the heap fields. -/
theorem FieldsKept.of_payloads {state later : State}
    (payloads :
      ∀ ⦃candidate : Address⦄ ⦃found : HeapObject⦄, later.heap candidate = some found →
        ∃ before, state.heap candidate = some before ∧ before.payload = found.payload) :
    FieldsKept state later := fun _ _ lookup =>
  let ⟨before, beforeLookup, samePayload⟩ := payloads lookup
  ⟨before, beforeLookup, fun _ ⟨fields, usizes, bytes, payload, member⟩ =>
    ⟨fields, usizes, bytes, samePayload.trans payload, member⟩⟩

/-- The replacement of a heap object by one each heap field of which is one of the replaced
object keeps the heap fields. -/
theorem FieldsKept.replaceObject {state : State} {address : Address}
    {object replacement : HeapObject} (lookup : state.heap address = some object)
    (keeps : ∀ ⦃field : Address⦄, replacement.HeapField field → object.HeapField field) :
    FieldsKept state (state.replaceObject address replacement) := by
  intro candidate found later
  by_cases same : candidate = address
  · subst same
    simp only [State.replaceObject, Heap.insert, ↓reduceIte, Option.some.injEq] at later
    exact ⟨object, lookup, fun _ field => keeps (later ▸ field)⟩
  · refine ⟨found, ?_, fun _ field => field⟩
    simpa only [State.replaceObject, Heap.insert, same, ↓reduceIte] using later

/-- The erasure of a heap object keeps the heap fields: every other object stays. -/
theorem State.eraseObject_fieldsKept (state : State) (address : Address) :
    FieldsKept state (state.eraseObject address) := by
  intro candidate found lookup
  by_cases same : candidate = address
  · subst same
    simp [State.eraseObject] at lookup
  · exact ⟨found, by simpa only [State.eraseObject, Heap.erase_other _ _ _ same] using lookup,
      fun _ field => field⟩

/-- The release of one constructor field keeps the heap fields: the release of the child keeps the
payload of every object it leaves (`SynchronousRelease.payloads`), and the field update replaces
the field by a tagged value. -/
theorem ConstructorReleaseField.fieldsKept {address : Address} {index : Nat}
    {state later : State} (field : ConstructorReleaseField address index state later) :
    FieldsKept state later := by
  cases field with
  | intro _ _ _ release releasedLookup releasedPayload _ =>
      refine (FieldsKept.of_payloads release.payloads).trans
        (FieldsKept.replaceObject releasedLookup fun _ heapField => ?_)
      obtain ⟨_, _, _, replaced, member⟩ := heapField
      simp only [HeapObject.withObjectField, releasedPayload, Payload.constructor.injEq] at replaced
      obtain ⟨rfl, -, -⟩ := replaced
      rcases List.mem_or_eq_of_mem_set member with member | erased
      · exact ⟨_, _, _, releasedPayload, member⟩
      · simp [Value.erased] at erased

/-- The release of a prefix of constructor fields keeps the heap fields. -/
theorem ConstructorReleaseFields.fieldsKept {address : Address} {start count : Nat}
    {state later : State} (fields : ConstructorReleaseFields address start count state later) :
    FieldsKept state later := by
  induction fields with
  | zero => exact FieldsKept.refl _
  | succ field _ next => exact field.fieldsKept.trans next

/-- `FieldsKeptBelow state later`: the step from `state` to `later` does not lower the allocation
frontier and keeps the heap fields of the objects below the frontier of `state`: every heap object
of `later` at an address below `state.next` is at an address whose object in `state` exists and
has each of its heap fields (`HeapObject.HeapField`). -/
def FieldsKeptBelow (state later : State) : Prop :=
  state.next ≤ later.next ∧
    ∀ ⦃candidate : Address⦄, candidate < state.next → ∀ ⦃found : HeapObject⦄,
      later.heap candidate = some found →
        ∃ before, state.heap candidate = some before ∧
          ∀ ⦃field : Address⦄, found.HeapField field → before.HeapField field

/-- A step that keeps the heap fields (`FieldsKept`) and does not lower the frontier keeps the
heap fields below the frontier. -/
theorem FieldsKept.below {state later : State} (kept : FieldsKept state later)
    (frontier : state.next ≤ later.next) : FieldsKeptBelow state later :=
  ⟨frontier, fun _ _ _ lookup => kept lookup⟩

/-- Two steps that keep the frontier and the heap fields below it, one after the other, keep
them. -/
theorem FieldsKeptBelow.trans {state middle later : State} (first : FieldsKeptBelow state middle)
    (second : FieldsKeptBelow middle later) : FieldsKeptBelow state later :=
  ⟨Nat.le_trans first.1 second.1, fun _ below _ lookup =>
    let ⟨_, middleLookup, secondKeeps⟩ := second.2 (Nat.lt_of_lt_of_le below first.1) lookup
    let ⟨before, beforeLookup, firstKeeps⟩ := first.2 below middleLookup
    ⟨before, beforeLookup, fun _ field => firstKeeps (secondKeeps field)⟩⟩

/-- **A step that keeps the big numbers and the heap fields keeps `State.BigFieldsAt`.** The
object of `later` at the address has heap fields of the object of `state` there
(`FieldsKeptBelow`), which are `State.BigAt` in `state`, and so in `later` (`State.BigAt.kept`). -/
theorem State.BigFieldsAt.kept {state later : State} {address : Address}
    (big : state.BigFieldsAt address) (mpz : MpzKeptBelow state later)
    (fields : FieldsKeptBelow state later) : later.BigFieldsAt address :=
  ⟨Nat.lt_of_lt_of_le big.1 fields.1, fun _ lookup _ field =>
    let ⟨_, beforeLookup, keeps⟩ := fields.2 big.1 lookup
    (big.2 beforeLookup (keeps field)).kept mpz⟩

/-- An allocation keeps the heap fields below the frontier: it raises the frontier and puts its
object at the old frontier. -/
theorem State.allocate_fieldsKeptBelow (state : State) (object : HeapObject) :
    FieldsKeptBelow state (state.allocate object).1 :=
  ⟨Nat.le_succ _, fun address below found lookup =>
    ⟨found,
      (state.allocate_preserves_lookup object address (Nat.ne_of_lt below)).symm.trans lookup,
      fun _ field => field⟩⟩

/-- **Every reference decrement keeps the heap fields below the frontier**, persistent or not and
of every known layout: a persistent or tagged decrement keeps the state, a release keeps the
payloads (`SynchronousRelease.payloads`), and the decrement of an exclusive constructor of known
layout releases its fields (`ConstructorReleaseFields.fieldsKept`) and frees it. -/
theorem ReferenceDecrement.fieldsKeptBelow {value : Value} {count : Nat}
    {check persistent : Bool} {objects : Option Nat} {state later : State}
    (decrement : ReferenceDecrement value count check persistent objects state later) :
    FieldsKeptBelow state later := by
  refine FieldsKept.below ?_ (Nat.le_of_eq decrement.preserves_next.symm)
  cases decrement with
  | persistent | taggedChecked => exact FieldsKept.refl _
  | genericHeap _ release | knownShared _ _ _ release =>
      exact FieldsKept.of_payloads release.payloads
  | knownExclusive _ _ _ _ _ fields =>
      exact fields.fieldsKept.trans (State.eraseObject_fieldsKept _ _)

/-- Every source increment keeps the heap fields below the frontier: it changes the count of one
object at most. -/
theorem Increment.fieldsKeptBelow {value : Value} {count : Nat} {check persistent : Bool}
    {state later : State} (increment : Increment value count check persistent state later) :
    FieldsKeptBelow state later := by
  cases increment with
  | persistent | taggedChecked => exact (FieldsKept.refl _).below (Nat.le_refl _)
  | heap lookup =>
      exact FieldsKept.below (FieldsKept.replaceObject lookup fun _ field => field) (Nat.le_refl _)

/-- Every tag store keeps the heap fields below the frontier: it changes the header of one
constructor object. -/
theorem SetTag.fieldsKeptBelow {object : Value} {tag : Nat} {state later : State}
    (set : SetTag object tag state later) : FieldsKeptBelow state later := by
  cases set with
  | constructor lookup _ =>
      exact FieldsKept.below (FieldsKept.replaceObject lookup fun _ field => field) (Nat.le_refl _)

/-- Every `size_t` field store keeps the heap fields below the frontier: it changes a `size_t`
field of one constructor object. -/
theorem USizeSet.fieldsKeptBelow {object value : Value} {index : Nat} {state later : State}
    (set : USizeSet object index value state later) : FieldsKeptBelow state later := by
  cases set with
  | constructor lookup payload _ _ =>
      refine (FieldsKept.replaceObject lookup fun _ heapField => ?_).below (Nat.le_refl _)
      obtain ⟨_, _, _, replaced, member⟩ := heapField
      simp only [HeapObject.withUSizeField, payload, Payload.constructor.injEq] at replaced
      obtain ⟨rfl, -, -⟩ := replaced
      exact ⟨_, _, _, payload, member⟩

/-- Every scalar store keeps the heap fields below the frontier: it changes the scalar bytes of
one constructor object. -/
theorem ScalarSet.fieldsKeptBelow {byteOrder : ByteOrder} {object value : Value}
    {wordIndex offset : Nat} {type : Expr} {state later : State}
    (set : ScalarSet byteOrder object wordIndex offset value type state later) :
    FieldsKeptBelow state later := by
  cases set with
  | constructor lookup payload _ _ _ _ =>
      refine (FieldsKept.replaceObject lookup fun _ heapField => ?_).below (Nat.le_refl _)
      obtain ⟨_, _, _, replaced, member⟩ := heapField
      simp only [HeapObject.withScalarBytes, payload, Payload.constructor.injEq] at replaced
      obtain ⟨rfl, -, -⟩ := replaced
      exact ⟨_, _, _, payload, member⟩

/-- `state.FieldsBig projected`: every local of `projected` that `state` binds to a heap address
reads an address `address` with `State.BigFieldsAt address`. -/
def State.FieldsBig (state : State) (projected : List FVarId) : Prop :=
  ∀ ⦃objectId : FVarId⦄, objectId ∈ projected → ∀ ⦃address : Address⦄,
    state.read objectId = some (.heap address) → state.BigFieldsAt address

/-- A step from `state` to `later` that keeps the locals of `projected`, the big numbers below the
frontier of `state` (`MpzKeptBelow`) and the heap fields there (`FieldsKeptBelow`) keeps
`State.FieldsBig projected` (`State.BigFieldsAt.kept`). -/
theorem State.FieldsBig.of_kept {projected : List FVarId} {state later : State}
    (big : state.FieldsBig projected)
    (reads :
      ∀ ⦃objectId : FVarId⦄, objectId ∈ projected → later.read objectId = state.read objectId)
    (mpz : MpzKeptBelow state later) (fields : FieldsKeptBelow state later) :
    later.FieldsBig projected := fun _ member _ read =>
  (big member ((reads member).symm.trans read)).kept mpz fields

/-- A local write `fvarId := value` keeps `State.FieldsBig projected` when `value` is
`State.BigFieldsAt` at each of its heap addresses whenever the written name is that of a local of
`projected` (always, at a name no local of `projected` has): the write keeps the heap and the
frontier. -/
theorem State.FieldsBig.write {projected : List FVarId} {state : State}
    (big : state.FieldsBig projected) {fvarId : FVarId} {value : Value}
    (written :
      ∀ ⦃objectId : FVarId⦄, objectId ∈ projected → objectId.name = fvarId.name →
        ∀ ⦃address : Address⦄, value = .heap address → state.BigFieldsAt address) :
    (state.write fvarId value).FieldsBig projected := by
  intro objectId member address read
  rw [State.read_write] at read
  split at read
  · next same => exact written member same (Option.some.inj read)
  · exact big member read

/-- **A projection of an object at a `State.BigFieldsAt` address is a big number.** An object
field that a projection reads from a constructor object at an address of `State.BigFieldsAt`
is `State.BigAt` at each of its heap addresses (`State.BigFieldsAt.field`); the projection keeps
the state. -/
theorem ObjectProjection.bigAt {index : Nat} {object : Value} {state later : State}
    {result : Value} (projection : ObjectProjection index object state later result)
    (big : ∀ ⦃address : Address⦄, object = .heap address → state.BigFieldsAt address)
    {field : Address} (heap : result = .heap field) : later.BigAt field := by
  cases projection with
  | constructor lookup payload read =>
      subst heap
      exact (big rfl).field lookup payload read

/-- `BigFieldLet primitives drops projected declaration`: `BigLet primitives drops declaration`
from the states with `State.FieldsBig projected`: when the destination of the `let` `declaration`
has the name of a local of `drops`, every value that it evaluates to over `primitives` from a
state below its heap frontier with `State.DropsBig drops` and `State.FieldsBig projected`, in an
evaluated state below its heap frontier, is a big number there at each of its heap addresses
(`State.BigAt`). -/
def BigFieldLet (primitives : Primitives) (drops projected : List FVarId)
    (declaration : LetDecl .impure) : Prop :=
  ∀ ⦃objectId : FVarId⦄, objectId ∈ drops → objectId.name = declaration.fvarId.name →
    ∀ ⦃state evaluatedState : State⦄ ⦃value : Value⦄,
      state.HeapBelowNext ∧ state.DropsBig drops ∧ state.FieldsBig projected →
        EvalLet (model primitives) state declaration.type declaration.value evaluatedState value →
          evaluatedState.HeapBelowNext →
            ∀ ⦃address : Address⦄, value = .heap address → evaluatedState.BigAt address

/-- Every `BigLet` is a `BigFieldLet` at every list `projected`. -/
theorem BigFieldLet.of_bigLet {primitives : Primitives} {drops projected : List FVarId}
    {declaration : LetDecl .impure} (big : BigLet primitives drops declaration) :
    BigFieldLet primitives drops projected declaration :=
  fun _ member same _ _ _ holds evaluation bounded =>
    big member same ⟨holds.1, holds.2.1⟩ evaluation bounded

/-- **A projection of a local of `projected` is a `BigFieldLet`.** The local reads an address of
`State.BigFieldsAt` (`State.FieldsBig`), so the field it projects is a big number
(`ObjectProjection.bigAt`). -/
theorem BigFieldLet.of_objectProjection {primitives : Primitives}
    {drops projected : List FVarId} {declaration : LetDecl .impure} {index : Nat}
    {objectId : FVarId} (value_eq : declaration.value = .oproj index objectId)
    (member : objectId ∈ projected) : BigFieldLet primitives drops projected declaration := by
  intro _ _ _ _ _ _ holds evaluation _ _ heap
  rw [value_eq] at evaluation
  obtain ⟨_, read, projection⟩ := (EvalLet.objectProjection_iff _ _ _ _ _ _ _).1 evaluation
  exact ObjectProjection.bigAt projection
    (fun _ same => holds.2.2 member (by subst same; exact read)) heap

end CertiLean.Runtime
