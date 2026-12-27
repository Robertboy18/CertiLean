/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.RefCount.HeapLaw
public import CertiLean.Source.Ownership.Reuse

import all CertiLean.Runtime.Box

/-!
# The part of the heap that a run can reach

A run reads the objects that its arguments reach and the objects that it allocates, and no others.
This module states this for a set `S` of addresses and a set `N` of function names:

* `Payload.values`: the values that an object holds: the fields of a constructor, the captured
  arguments of a closure, the elements of an array, the contents of a thunk, a task or a reference;
* `State.Reaches state roots address`: the values `roots` reach `address` in the heap of `state`, in
  any number of steps through these values. `State.ClosuresOf state roots N`: every closure that
  they reach is a closure of a function of `N`;
* `State.Within S N state`: the fresh addresses are in `S`, every object at an address of `S` holds
  only values in `S`, the closures at these addresses are of functions of `N`, and the locals are in
  `S`. `State.ClosuresOf.within`: the addresses that `roots` reach and the fresh ones are such an
  `S`. `State.closuresOf_of_objects`: values in `S` reach only closures of
  functions of `N`;
* `State.Within.allocate`, `.replace`, `.erase`, `.release`, `.decrement`, …: the changes of the
  heap keep a state within `S` and `N` when the values that they store are in `S`;
* `Stays values state later result`: a step at the arguments `values` stays within every such `S`
  and `N`, and its result is in `S`.

The set `S` is fixed for a whole run: a fresh address is in it before the run allocates there. All
results hold for every state and all sets. Proof scope: none by itself.
-/

@[expose] public section

namespace CertiLean.Runtime

open Lean Lean.Compiler.LCNF

/-! ## Values, objects and what they reach -/

/-- `value.In S`: `value` is not an address, or it is an address of `S`. -/
def Value.In (S : Address → Prop) : Value → Prop
  | .heap address => S address
  | .tagged _ | .scalar _ => True

/-- With every address in scope, arguments and captures require no reachability proof. -/
theorem Value.in_all (value : Value) : value.In (fun _ => True) := by
  cases value <;> trivial

/-- The values that a task state holds. -/
def TaskState.values : TaskState → List Value
  | .queued closure => [closure]
  | .waiting dependency closure => [.heap dependency, closure]
  | .finished value => [value]
  | .promised | .running | .deactivated => []

/-- The values that an object holds: the fields of a constructor, the captured arguments of a
closure, the elements of an array, the contents of a thunk, a task, a promise or a reference. -/
def Payload.values : Payload → List Value
  | .constructor objectFields _ _ => objectFields
  | .promise address => [.heap address]
  | .closure _ _ fixedArgs => fixedArgs
  | .array _ _ elements => elements
  | .thunk value delayed => value.toList ++ delayed.toList
  | .task state => state.values
  | .ref value => value.toList
  | .structArray | .scalarArray .. | .string .. | .mpz _ | .external .. | .reserved => []

/-- `state.Reaches roots address`: the values `roots` reach `address` in the heap of `state`. It is
the address of one of them, or a value of an object that they reach. -/
inductive State.Reaches (state : State) (roots : Value → Prop) : Address → Prop
  /-- The address of a root. -/
  | root {address : Address} (root : roots (.heap address)) : state.Reaches roots address
  /-- A value of an object that is reached. -/
  | value {address child : Address} {object : HeapObject} (reached : state.Reaches roots address)
      (lookup : state.heap address = some object) (held : .heap child ∈ object.payload.values) :
      state.Reaches roots child

/-- `state.ClosuresOf roots N`: every closure that the values `roots` reach in the heap of `state`
is a closure of a function of `N`. -/
def State.ClosuresOf (state : State) (roots : Value → Prop) (N : Name → Prop) : Prop :=
  ∀ ⦃address object function arity fixedArgs⦄, state.Reaches roots address →
    state.heap address = some object → object.payload = .closure function arity fixedArgs →
      N function

/-- `payload.In S N`: the values of the payload are in `S`, and a closure is one of a function of
`N`. -/
structure Payload.In (S : Address → Prop) (N : Name → Prop) (payload : Payload) : Prop where
  values : ∀ value ∈ payload.values, value.In S
  closure : ∀ ⦃function arity fixedArgs⦄, payload = .closure function arity fixedArgs → N function

/-- **`state.Within S N`**: the fresh addresses of `state` are in `S`, the objects at addresses of
`S` hold only values in `S`, the closures among them are of functions of `N`, and the locals are in
`S`. -/
structure State.Within (S : Address → Prop) (N : Name → Prop) (state : State) : Prop where
  fresh : ∀ ⦃address⦄, state.next ≤ address → S address
  objects : ∀ ⦃address object⦄, S address → state.heap address = some object → object.payload.In S N
  locals : ∀ ⦃fvarId value⦄, state.read fvarId = some value → value.In S

variable {S : Address → Prop} {N : Name → Prop} {state later : State}

/-- **What the roots reach is a part that no run leaves.** Let every closure that `roots` reach in
`state` be one of a function of `N`, and every object be below the heap frontier. Then `state`, with
no locals, is within `N` and the addresses that `roots` reach or that are fresh. -/
theorem State.ClosuresOf.within {roots : Value → Prop} (closures : state.ClosuresOf roots N)
    (bounded : state.HeapBelowNext) :
    (Source.Model.enter state).Within
      (fun address => state.Reaches roots address ∨ state.next ≤ address) N where
  fresh _ fresh := .inr fresh
  objects address object member lookup := by
    have reached : state.Reaches roots address :=
      member.resolve_right (Nat.not_le_of_lt (bounded _ _ lookup))
    refine ⟨fun value held => ?_, fun _ _ _ closure => closures reached lookup closure⟩
    cases value with
    | heap child => exact .inl (.value reached lookup held)
    | tagged | scalar => trivial
  locals _ _ read := nomatch read

/-- **Values in a part of the heap reach only what is in it.** So when the objects of the part are in
`S` and `N` (`State.Within.objects`), every closure that values in `S` reach is one of a function of
`N`. -/
theorem State.closuresOf_of_objects {roots : Value → Prop}
    (objects :
      ∀ ⦃address object⦄, S address → state.heap address = some object → object.payload.In S N)
    (held : ∀ value, roots value → value.In S) : state.ClosuresOf roots N := by
  have inside {address : Address} (reached : state.Reaches roots address) : S address := by
    induction reached with
    | root root => exact held _ root
    | value _ lookup member reached => exact (objects reached lookup).values _ member
  exact fun _ _ _ _ _ reached lookup closure => (objects (inside reached) lookup).closure closure

/-- The roots are in the part of the heap that they reach. -/
theorem State.Reaches.in {roots : Value → Prop} {value : Value} (root : roots value) :
    value.In fun address => state.Reaches roots address ∨ state.next ≤ address := by
  cases value with
  | heap address => exact .inl (.root root)
  | tagged | scalar => trivial

/-- An object without values that is no closure is in every part of the heap. -/
theorem Payload.In.leaf {payload : Payload} (values : payload.values = [])
    (closure : ∀ function arity fixedArgs, payload ≠ .closure function arity fixedArgs) :
    payload.In S N :=
  ⟨fun _ held => (List.not_mem_nil (values ▸ held)).elim,
    fun _ _ _ same => (closure _ _ _ same).elim⟩

/-- A constructor whose fields are in `S` is in `S`. -/
theorem Payload.In.constructor {fields : List Value} {words : List UInt64} {bytes : List UInt8}
    (held : ∀ value ∈ fields, value.In S) : (Payload.constructor fields words bytes).In S N :=
  ⟨held, nofun⟩

/-- An array whose elements are in `S` is in `S`. -/
theorem Payload.In.array {elements : List Value} {size capacity : Nat}
    (held : ∀ value ∈ elements, value.In S) : (Payload.array size capacity elements).In S N :=
  ⟨held, nofun⟩

/-- Setting an entry of a list of values in `S` to a value in `S` keeps them in `S`. -/
theorem Value.In.set {values : List Value} {index : Nat} {value : Value}
    (held : ∀ value ∈ values, value.In S) (new : value.In S) :
    ∀ other ∈ values.set index value, other.In S := by
  intro other member
  rcases List.mem_or_eq_of_mem_set member with member | rfl
  · exact held _ member
  · exact new

/-! ## The changes of the heap -/

namespace State.Within

/-- A call enters its body with no locals. -/
theorem enter (within : state.Within S N) : (Source.Model.enter state).Within S N :=
  ⟨within.fresh, within.objects, nofun⟩

/-- A call returns to the locals of the caller. -/
theorem leave (within : state.Within S N) (after : later.Within S N) :
    (Source.Model.leave state later).Within S N :=
  ⟨after.fresh, after.objects, within.locals⟩

/-- A local gets a value in `S`. -/
theorem write (within : state.Within S N) (fvarId : FVarId) {value : Value} (held : value.In S) :
    (state.write fvarId value).Within S N where
  fresh := within.fresh
  objects := within.objects
  locals other found read := by
    rw [State.read_write] at read
    split at read
    · cases read
      exact held
    · exact within.locals read

/-- An object in `S` is replaced by one that is in `S`. -/
theorem replace (within : state.Within S N) {address : Address} {object : HeapObject}
    (held : S address → object.payload.In S N) :
    (state.replaceObject address object).Within S N where
  fresh := within.fresh
  objects other found member lookup := by
    by_cases same : other = address
    · subst same
      simp only [State.replaceObject, Heap.insert_self, Option.some.injEq] at lookup
      exact lookup ▸ held member
    · simp only [State.replaceObject, Heap.insert_other _ _ _ _ same] at lookup
      exact within.objects member lookup
  locals := within.locals

/-- An object is allocated, whose values are in `S`. Its address is in `S`. -/
theorem allocate (within : state.Within S N) {object : HeapObject}
    (held : object.payload.In S N) :
    (state.allocate object).1.Within S N ∧ (state.allocate object).2.In S := by
  refine ⟨⟨fun _ le => within.fresh (Nat.le_of_succ_le le), fun other found member lookup => ?_,
    within.locals⟩, within.fresh (Nat.le_refl _)⟩
  exact (within.replace (address := state.next) (object := object) fun _ => held).objects member
    lookup

/-- An object is erased. -/
theorem erase (within : state.Within S N) (address : Address) :
    (state.eraseObject address).Within S N where
  fresh := within.fresh
  objects _ _ member lookup := within.objects member (State.eraseObject_heap_some lookup).2
  locals := within.locals

/-- The count of an object is changed. -/
theorem references (within : state.Within S N) {address : Address} {object : HeapObject}
    (lookup : state.heap address = some object) (references : RefCount) :
    (state.replaceObject address (object.withReferences references)).Within S N :=
  within.replace fun member => (within.objects member lookup :)

/-- A count is raised. -/
theorem increment (within : state.Within S N) {value : Value} {count : Nat}
    {check persistent : Bool} (step : Increment value count check persistent state later) :
    later.Within S N := by
  cases step with
  | persistent | taggedChecked => exact within
  | heap lookup => exact within.references lookup _

/-- The counts of a list of values are raised. -/
theorem increments (within : state.Within S N) {values : List Value}
    (steps : Increments values state later) : later.Within S N := by
  induction steps with
  | nil => exact within
  | cons first _ rest => exact rest (within.increment first)

/-- A count is lowered and stays positive. -/
theorem decrementNonfinal (within : state.Within S N) {value : Value} {check persistent : Bool}
    {objects : Option Nat} (step : DecrementNonfinal value check persistent objects state later) :
    later.Within S N := by
  cases step with
  | persistent | taggedChecked => exact within
  | heap lookup => exact within.references lookup _

/-- References are released, with everything that only they held. -/
theorem release (within : state.Within S N) {worklist worklist' : List Value}
    (steps : SynchronousRelease worklist state worklist' later) : later.Within S N := by
  induction steps with
  | refl => exact within
  | tail step _ rest =>
      refine rest ?_
      cases step with
      | tagged | uncounted => exact within
      | nonfinal lookup _ => exact within.references lookup _
      | final => exact within.erase _

/-- A field of a constructor gets a value in `S`. -/
theorem field (within : state.Within S N) {address : Address} {object : HeapObject}
    (lookup : state.heap address = some object) (index : Nat) {value : Value} (held : value.In S) :
    (state.replaceObject address (object.withObjectField index value)).Within S N := by
  refine within.replace fun member => ?_
  have before := within.objects member lookup
  unfold HeapObject.withObjectField
  split
  · next payload =>
      rw [payload] at before
      exact .constructor (.set before.values held)
  · exact before

/-- The fields of a constructor are released. -/
theorem releaseFields (within : state.Within S N) {address : Address} {start count : Nat}
    (fields : ConstructorReleaseFields address start count state later) : later.Within S N := by
  induction fields with
  | zero => exact within
  | succ field _ rest =>
      refine rest ?_
      cases field with
      | intro _ _ _ release lookup _ _ => exact (within.release release).field lookup _ trivial

/-- A reference decrement of any kind. -/
theorem decrement (within : state.Within S N) {value : Value} {count : Nat}
    {check persistent : Bool} {objects : Option Nat}
    (step : ReferenceDecrement value count check persistent objects state later) :
    later.Within S N := by
  cases step with
  | persistent | taggedChecked => exact within
  | genericHeap _ release | knownShared _ _ _ release => exact within.release release
  | knownExclusive _ _ _ _ _ fields => exact (within.releaseFields fields).erase _

/-- An object is deleted. -/
theorem delete (within : state.Within S N) {value : Value} (step : DeleteObject value state later) :
    later.Within S N := by
  cases step with
  | tagged | scalar => exact within
  | heap => exact within.erase _

/-- An object field is stored. -/
theorem objectSet (within : state.Within S N) {object value : Value} {index : Nat}
    (held : value.In S) (set : ObjectSet object index value state later) : later.Within S N := by
  cases set with
  | constructor lookup => exact within.field lookup _ held

/-- A machine word is stored in a constructor. -/
theorem usizeSet (within : state.Within S N) {object value : Value} {index : Nat}
    (set : USizeSet object index value state later) : later.Within S N := by
  cases set with
  | constructor lookup payload =>
      refine within.replace fun member => ?_
      rw [HeapObject.withUSizeField, payload]
      exact .constructor (payload ▸ within.objects member lookup).values

/-- A scalar is stored in a constructor. -/
theorem scalarSet (within : state.Within S N) {byteOrder : ByteOrder} {object value : Value}
    {wordIndex offset : Nat} {type : Expr}
    (set : ScalarSet byteOrder object wordIndex offset value type state later) :
    later.Within S N := by
  cases set with
  | constructor lookup payload =>
      refine within.replace fun member => ?_
      rw [HeapObject.withScalarBytes, payload]
      exact .constructor (payload ▸ within.objects member lookup).values

/-- The tag of a constructor is stored. -/
theorem setTag (within : state.Within S N) {object : Value} {tag : Nat}
    (set : SetTag object tag state later) : later.Within S N := by
  cases set with
  | constructor lookup => exact within.replace fun member => (within.objects member lookup :)

end State.Within

/-! ## Steps with a result -/

/-- **A step stays in what it reaches**: `Stays values state later result` says for all `S` and `N`
that from a state within `S` and `N` at arguments `values` in `S`, the later state is within `S` and
`N`, and the result is in `S`. -/
def Stays (values : List Value) (state later : State) (result : Value) : Prop :=
  ∀ ⦃S : Address → Prop⦄ ⦃N : Name → Prop⦄, state.Within S N → (∀ value ∈ values, value.In S) →
    later.Within S N ∧ result.In S

/-- A step that stays at fewer arguments stays. -/
theorem Stays.mono {values more : List Value} {result : Value}
    (stays : Stays values state later result) (subset : values ⊆ more) :
    Stays more state later result :=
  fun _ _ within held => stays within fun _ member => held _ (subset member)

/-- The allocation of an object without values that is no closure stays. -/
theorem Stays.leaf (values : List Value) {object : HeapObject}
    (none : object.payload.values = [])
    (closure : ∀ function arity fixedArgs, object.payload ≠ .closure function arity fixedArgs) :
    Stays values state (state.allocate object).1 (state.allocate object).2 :=
  fun _ _ within _ => within.allocate (.leaf none closure)

/-- The evaluation of a literal stays: it keeps the state or allocates a number or a string. -/
theorem LiteralEvaluation.stays {limits : RuntimeLimits} {literal : LitValue} {value : Value}
    (values : List Value) (evaluation : LiteralEvaluation limits literal state later value) :
    Stays values state later value := by
  cases evaluation with
  | natMPZ | string => exact .leaf _ rfl nofun
  | _ => exact fun _ _ within _ => ⟨within, trivial⟩

/-- A boxing stays: it keeps the state or allocates a boxed scalar. -/
theorem BoxEvaluation.stays {byteOrder : ByteOrder} {type : Expr} {value result : Value}
    (evaluation : BoxEvaluation byteOrder type value state later result) :
    Stays [value] state later result := by
  cases evaluation with
  | uint8 | uint16 | uint32 => exact fun _ _ within _ => ⟨within, trivial⟩
  | _ => exact .leaf _ rfl nofun

/-- An unboxing stays: it keeps the state and returns a scalar. -/
theorem UnboxEvaluation.stays {byteOrder : ByteOrder} {type : Expr} {value result : Value}
    (evaluation : UnboxEvaluation byteOrder type value state later result) :
    Stays [value] state later result := by
  cases evaluation <;> exact fun _ _ within _ => ⟨within, trivial⟩

/-- The allocation of a constructor stays. -/
theorem ConstructorAllocation.stays {info : CtorInfo} {fields : List Value} {result : Value}
    (allocation : ConstructorAllocation info fields state later result) :
    Stays fields state later result := by
  unfold ConstructorAllocation at allocation
  split at allocation
  · obtain ⟨rfl, rfl⟩ := allocation
    exact fun _ _ within _ => ⟨within, trivial⟩
  · intro _ _ within held
    have allocated := within.allocate (object := .initialConstructor info fields)
      (.constructor held)
    rw [State.allocateConstructor] at allocation
    rwa [allocation] at allocated

/-- The projection of an object field stays: the field is a value of the object. -/
theorem ObjectProjection.stays {index : Nat} {object result : Value}
    (projection : ObjectProjection index object state later result) :
    Stays [object] state later result := by
  cases projection with
  | constructor lookup payload field =>
      exact fun _ _ within held => ⟨within,
        (within.objects (held _ List.mem_cons_self) lookup).values _
          (payload ▸ List.mem_of_getElem? field)⟩

/-- The projection of a machine word stays. -/
theorem USizeProjection.stays {index : Nat} {object result : Value}
    (projection : USizeProjection index object state later result) :
    Stays [object] state later result := by
  cases projection
  exact fun _ _ within _ => ⟨within, trivial⟩

/-- The projection of a scalar stays. -/
theorem ScalarProjection.stays {byteOrder : ByteOrder} {wordIndex offset : Nat} {type : Expr}
    {object result : Value}
    (projection : ScalarProjection byteOrder wordIndex offset type object state later result) :
    Stays [object] state later result := by
  cases projection
  exact fun _ _ within _ => ⟨within, trivial⟩

/-- The test of a count stays. -/
theorem IsShared.stays {value result : Value} (shared : IsShared value state later result) :
    Stays [value] state later result := by
  cases shared
  exact fun _ _ within _ => ⟨within, trivial⟩

/-- **A partial application of a function of `N` stays within `S` and `N`**: it allocates a closure
of this function that captures its arguments. -/
theorem State.Within.partialApply (within : state.Within S N) {globals : GlobalInfo}
    {function : Name} {fixedArgs : List Value} {result : Value} (named : N function)
    (held : ∀ value ∈ fixedArgs, value.In S)
    (step : closurePartialApply globals function fixedArgs state later result) :
    later.Within S N ∧ result.In S := by
  obtain ⟨_, _, _, _, rfl, rfl⟩ := closurePartialApply_iff.mp step
  exact within.allocate ⟨held, fun _ _ _ same => by cases same; exact named⟩

end CertiLean.Runtime
