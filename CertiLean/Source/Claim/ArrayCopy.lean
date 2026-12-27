/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Array.PushCopy
public import CertiLean.Source.Claim.ArrayCall
public import CertiLean.Source.Ownership.Reuse

/-!
# Writes into an array with any number of references and any elements

A step of the `Array` table (`ArrayOp.Step`) that writes an array does it in place, so it asks that
the array has one reference, and that an element which it overwrites or drops is a tagged value. The
runtime also writes the other arrays: it copies the array first and then writes the copy in place
(`lean_ensure_exclusive_array`, lean.h:1153, and `lean_array_push`, object.cpp:2862). And it gives
up every element that it overwrites or drops (`lean_dec`, lean.h:1169-1202). This file gives the
source steps of all these calls. Which arrays an operation copies, and with which capacity, is the
`CopyRule` of its C function (`Contract/Array/Copy.lean`).

* `TakesElements`: how the copy gets the elements. An array with one reference is freed and its
  elements move into the copy; the elements of any other array get one reference more, and the array
  loses one.
* `CopiesArray`: the copy as a source step, `lean_copy_expand_array`.
* `StoresElement`, `PopsElement`: the store of a value and the pop, which give up the old element.
* `ArrayOp.WriteStep`: the write in place of an operation. It holds of every step of the table
  (`ArrayOp.Step.writeStep`).
* `ArrayOp.CountedStep`: a step of the table, a write in place, or a copy and then the write in
  place. `ArrayOp.countedTable`: the `Array` table with these steps.
* `ArrayOp.CountedStep.reads`, `ArrayOp.CountedStep.wellFormed`: every such step keeps the locals and
  the validity of the state.
* `ArrayOp.countedStep_push_shared`: an instance in every state, a push on an array with two
  references.

An array shared between threads whose last reference is given up is left out: no step copies it.

All results hold for every state. Proof scope: none by itself.
-/

@[expose] public section

namespace CertiLean.Source.Model

open CertiLean.Runtime
open CertiLean.CompCert.V318.Concrete.Runtime.Contract (CopyRule)

/-- **How a copy gets the elements of the array at `address`** (`object.cpp:2828-2851`). If the array
has one reference, it is freed and its elements move into the copy (`moved`). Otherwise each element
gets one reference more, and the array loses one of its references and has another one
(`shared`). -/
inductive TakesElements (address : Address) (elements : List Value) (state : State) : State → Prop
  | moved {object : HeapObject} (lookup : state.heap address = some object)
      (exclusive : object.header.references = .singleThreaded 1) :
      TakesElements address elements state (state.eraseObject address)
  | shared {object : HeapObject} {counted later : State}
      (lookup : state.heap address = some object)
      (shared : object.header.references ≠ .singleThreaded 1)
      (increments : Increments elements state counted)
      (drop : DecrementNonfinal (.heap address) true false none counted later) :
      TakesElements address elements state later

/-- **The copy of the array at `address`** by the rule `rule`, from `state` to `later`: the copy gets
the elements (`TakesElements`), and it is a new array of the capacity of the rule at `copy`. Its
object size fits in 64 bits, as the runtime asks of every allocation. -/
def CopiesArray (rule : CopyRule) (address : Address) (state later : State) (copy : Address) :
    Prop :=
  ∃ object old elements middle, state.heap address = some object ∧
    object.payload = .array elements.length old elements ∧
    (object.header.references = .singleThreaded 1 → rule.exclusive elements.length old) ∧
    CapacityFits (rule.capacity elements.length old) ∧
    TakesElements address elements state middle ∧
    (later, .heap copy) =
      middle.allocate (arrayObject (rule.capacity elements.length old) elements)

section Locals

variable {address copy : Address} {elements values : List Value} {state later : State}
  {rule : CopyRule}

/-- Increments keep the locals. -/
theorem _root_.CertiLean.Runtime.Increments.reads (steps : Increments values state later)
    (x : Lean.FVarId) : later.read x = state.read x := by
  induction steps with
  | nil => rfl
  | cons first _ ih => exact ih.trans (Increment.preserves_read _ _ _ _ _ _ first x)

/-- Increments keep the validity of the state. -/
theorem _root_.CertiLean.Runtime.Increments.wellFormed {limits : RuntimeLimits}
    (steps : Increments values state later) (valid : state.WellFormed limits) :
    later.WellFormed limits := by
  induction steps with
  | nil => exact valid
  | cons first _ ih => exact ih (Increment.preserves_wellFormed _ _ _ _ _ _ first valid)

theorem TakesElements.reads (takes : TakesElements address elements state later)
    (x : Lean.FVarId) : later.read x = state.read x := by
  cases takes with
  | moved => rfl
  | shared _ _ increments drop =>
    cases drop
    exact increments.reads x

theorem TakesElements.wellFormed {limits : RuntimeLimits}
    (takes : TakesElements address elements state later) (valid : state.WellFormed limits) :
    later.WellFormed limits := by
  cases takes with
  | moved => exact state.eraseObject_wellFormed _ valid
  | shared _ _ increments drop =>
    exact DecrementNonfinal.preserves_wellFormed _ _ _ _ _ _ drop (increments.wellFormed valid)

theorem CopiesArray.reads (copies : CopiesArray rule address state later copy) (x : Lean.FVarId) :
    later.read x = state.read x := by
  obtain ⟨_, _, _, _, -, -, -, -, takes, allocated⟩ := copies
  obtain ⟨rfl, -⟩ := Prod.mk.inj allocated
  exact takes.reads x

/-- The copy keeps the validity of the state. -/
theorem CopiesArray.wellFormed (copies : CopiesArray rule address state later copy)
    (valid : state.WellFormed RuntimeLimits.lean64) : later.WellFormed RuntimeLimits.lean64 := by
  obtain ⟨object, _, elements, middle, lookup, payload, -, -, takes, allocated⟩ := copies
  obtain ⟨rfl, -⟩ := Prod.mk.inj allocated
  have array := valid.validObjects _ _ lookup
  simp only [HeapObject.Valid, payload] at array
  exact middle.allocate_wellFormed _ (takes.wellFormed valid)
    (ArrayOp.arrayObject_valid (rule.room array.2.2.2.1) array.2.2.2.2.2)

/-- The copy holds the elements in a new array with one reference. -/
theorem CopiesArray.lookup (copies : CopiesArray rule address state later copy) :
    ∃ object old elements, state.heap address = some object ∧
      object.payload = .array elements.length old elements ∧
      later.heap copy = some (arrayObject (rule.capacity elements.length old) elements) := by
  obtain ⟨object, old, elements, middle, lookup, payload, -, -, -, allocated⟩ := copies
  obtain ⟨rfl, same⟩ := Prod.mk.inj allocated
  obtain rfl := Value.heap.inj same
  exact ⟨object, old, elements, lookup, payload, middle.allocate_lookup _⟩

end Locals

/-! ## The writes that give up an element -/

/-- **The store of `value` at the index `index` of the array at `address`**, which has one reference
(`lean_array_uset`, lean.h:1169). The runtime gives up the old element first, with everything that
only this element held (`SynchronousRelease`), and then stores the value into the array, which is
still there. -/
def StoresElement (address : Address) (index : Nat) (value : Value) (state later : State) : Prop :=
  ∃ object size capacity elements old middle, state.heap address = some object ∧
    object.header.references = .singleThreaded 1 ∧
    object.payload = .array size capacity elements ∧ index < size ∧ elements[index]? = some old ∧
    value.IsObject ∧ SynchronousRelease [old] state [] middle ∧ middle.heap address = some object ∧
    later = middle.replaceObject address
      { object with payload := .array size capacity (elements.set index value) }

/-- **The pop of the array at `address`**, which has one reference (`lean_array_pop`,
lean.h:1192). The runtime lowers the size and then gives up the last element, if there is one, with
everything that only this element held (`SynchronousRelease`). -/
def PopsElement (address : Address) (state later : State) : Prop :=
  ∃ object size capacity elements, state.heap address = some object ∧
    object.header.references = .singleThreaded 1 ∧
    object.payload = .array size capacity elements ∧
    SynchronousRelease elements.getLast?.toList
      (state.replaceObject address
        { object with payload := .array (size - 1) capacity elements.dropLast }) [] later

section Writes

variable {address : Address} {index : Nat} {value : Value} {state later : State}

theorem StoresElement.reads (stores : StoresElement address index value state later)
    (x : Lean.FVarId) : later.read x = state.read x := by
  obtain ⟨_, _, _, _, _, _, -, -, -, -, -, -, release, -, rfl⟩ := stores
  exact release.preserves_read x

theorem StoresElement.wellFormed (stores : StoresElement address index value state later)
    (valid : state.WellFormed RuntimeLimits.lean64) : later.WellFormed RuntimeLimits.lean64 := by
  obtain ⟨object, _, _, elements, _, middle, -, -, payload, -, -, isObject, release, found, rfl⟩ :=
    stores
  have valid := release.preserves_wellFormed _ _ _ _ valid
  have array := valid.validObjects _ _ found
  simp only [HeapObject.Valid, payload] at array
  obtain ⟨live, tag, other, le, length, objects⟩ := array
  exact middle.replaceObject_wellFormed address object _ valid found
    ⟨live, tag, other, le, by simpa using length, fun member inside => by
      rcases List.mem_or_eq_of_mem_set inside with old | rfl
      · exact objects _ old
      · exact isObject⟩

theorem PopsElement.reads (pops : PopsElement address state later) (x : Lean.FVarId) :
    later.read x = state.read x := by
  obtain ⟨_, _, _, _, -, -, -, release⟩ := pops
  exact release.preserves_read x

theorem PopsElement.wellFormed (pops : PopsElement address state later)
    (valid : state.WellFormed RuntimeLimits.lean64) : later.WellFormed RuntimeLimits.lean64 := by
  obtain ⟨object, _, _, elements, found, -, payload, release⟩ := pops
  have array := valid.validObjects _ _ found
  simp only [HeapObject.Valid, payload] at array
  obtain ⟨live, tag, other, le, length, objects⟩ := array
  exact release.preserves_wellFormed _ _ _ _
    (state.replaceObject_wellFormed address object _ valid found
      ⟨live, tag, other, by omega, by simp [length], fun member inside =>
        objects _ (List.dropLast_subset _ inside)⟩)

end Writes

namespace ArrayOp

/-- The rule by which an operation copies the array that it writes, its first argument after the
erased type. An operation that writes no array has none. -/
def copyRule? : ArrayOp → Option CopyRule
  | .push => some .push
  | .set | .uset | .pop | .swap | .swapIfInBounds => some .write
  | _ => none

/-- Whether an operation makes an array: `Array.mkEmpty`, `Array.emptyWithCapacity` and
`Array.replicate`. -/
def makesArray : ArrayOp → Bool
  | .mkEmpty | .emptyWithCapacity | .replicate => true
  | _ => false

/-- An operation that makes an array writes none. -/
theorem copyRule?_of_makesArray {op : ArrayOp} (making : op.makesArray = true) :
    op.copyRule? = none := by
  cases op <;> first | rfl | exact nomatch making

/-- Whether an operation gives an array to its caller: it writes one (`copyRule?`) or makes one
(`makesArray`). -/
def givesArray (op : ArrayOp) : Bool := op.copyRule?.isSome || op.makesArray

/-- Whether an operation makes a string: `String.extract`, `String.Pos.Raw.extract` and
`String.Internal.extract`. -/
def makesString : ArrayOp → Bool
  | .extract | .rawExtract | .internalExtract => true
  | _ => false

/-- An operation that makes a string writes no array. -/
theorem copyRule?_of_makesString {op : ArrayOp} (making : op.makesString = true) :
    op.copyRule? = none := by
  cases op <;> first | rfl | exact nomatch making

/-- **The write in place of an operation that writes an array**, on an array with one reference.
`Array.set` and `Array.uset` store the value (`StoresElement`) and `Array.pop` drops the last element
(`PopsElement`); both give up the old element. `lean_array_swap` runs `lean_array_uswap` on two
indices in bounds, so its write is the step of `Array.swap`, which has two proof arguments more. The
write of any other operation is its step. -/
def WriteStep (op : ArrayOp) (arguments : List Value) (state later : State) (result : Value) :
    Prop :=
  match op with
  | .set => ∃ type address index value proof,
      arguments = [type, .heap address, .tagged index, value, proof] ∧
        StoresElement address index value state later ∧ result = .heap address
  | .uset => ∃ type address index value proof,
      arguments = [type, .heap address, .scalar (.usize index), value, proof] ∧
        StoresElement address index.toNat value state later ∧ result = .heap address
  | .pop => ∃ type address, arguments = [type, .heap address] ∧
      PopsElement address state later ∧ result = .heap address
  | .swapIfInBounds => Step .swap (arguments ++ [.tagged 0, .tagged 0]) state later result
  | op => op.Step arguments state later result

/-- **A step of an operation of the `Array` table, on an array with any number of references**: a
step of the table (`Step`), or, if the operation writes an array, its write in place (`WriteStep`),
or a copy of the array (`CopiesArray`) and then the write in place on the copy. -/
def CountedStep (op : ArrayOp) (arguments : List Value) (state later : State) (result : Value) :
    Prop :=
  match op.copyRule? with
  | none => op.Step arguments state later result
  | some rule =>
      op.Step arguments state later result ∨ op.WriteStep arguments state later result ∨
        ∃ type address rest middle copy, arguments = type :: .heap address :: rest ∧
          CopiesArray rule address state middle copy ∧
            op.WriteStep (type :: .heap copy :: rest) middle later result

/-- Every step of the table is a step on an array with any number of references. -/
theorem CountedStep.of_step {op : ArrayOp} {arguments : List Value} {state later : State}
    {result : Value} (step : op.Step arguments state later result) :
    op.CountedStep arguments state later result := by
  unfold CountedStep
  split
  · exact step
  · exact .inl step

/-- The cases of a step: one of the table, or a write in place or on a copy, by an operation that
writes an array. -/
theorem CountedStep.cases {op : ArrayOp} {arguments : List Value} {state later : State}
    {result : Value} (step : op.CountedStep arguments state later result) :
    op.Step arguments state later result ∨ ∃ rule, op.copyRule? = some rule ∧
      (op.WriteStep arguments state later result ∨
        ∃ type address rest middle copy, arguments = type :: .heap address :: rest ∧
          CopiesArray rule address state middle copy ∧
            op.WriteStep (type :: .heap copy :: rest) middle later result) := by
  unfold CountedStep at step
  split at step
  · exact .inl step
  · next rule found => exact step.imp_right fun written => ⟨rule, found, written⟩

/-- A step of an operation that writes no array is a step of the table. -/
theorem CountedStep.step {op : ArrayOp} {arguments : List Value} {state later : State}
    {result : Value} (step : op.CountedStep arguments state later result)
    (writes : op.copyRule? = none) : op.Step arguments state later result :=
  step.cases.resolve_right fun ⟨_, found, _⟩ => nomatch writes.symm.trans found

/-- The array at `address` with the element 0 and one free slot, in a heap without another object. -/
private def witness (address : Address) : State :=
  { State.empty with heap := State.empty.heap.insert address (arrayObject 2 [.tagged 0]) }

/-- An operation that writes an array has a step of the table with every address as its result. -/
private theorem exists_step_of_writes {op : ArrayOp} (writes : op.copyRule?.isSome = true)
    (address : Address) :
    ∃ arguments state later, op.Step arguments state later (.heap address) := by
  have found : (witness address).heap address = some (arrayObject 2 [.tagged 0]) :=
    Heap.insert_self _ _ _
  cases op with
  | push =>
    exact ⟨[.tagged 0, .heap address, .tagged 0], witness address, _, _, _, _, _, _, _, _, rfl,
      found, rfl, rfl, by decide, trivial, rfl, rfl⟩
  | set =>
    exact ⟨[.tagged 0, .heap address, .tagged 0, .tagged 0, .tagged 0], witness address, _, _, _, _,
      _, _, _, _, _, _, _, rfl, found, rfl, rfl, by decide, rfl, trivial, rfl, rfl⟩
  | uset =>
    exact ⟨[.tagged 0, .heap address, .scalar (.usize 0), .tagged 0, .tagged 0], witness address, _,
      _, _, _, _, _, _, _, _, _, _, rfl, found, rfl, rfl, by decide, rfl, trivial, rfl, rfl⟩
  | pop =>
    exact ⟨[.tagged 0, .heap address], witness address, _, _, _, _, _, _, _, rfl, found, rfl, rfl,
      .inr ⟨0, rfl⟩, rfl, rfl⟩
  | swap =>
    exact ⟨[.tagged 0, .heap address, .tagged 0, .tagged 0, .tagged 0, .tagged 0], witness address, _,
      _, _, _, _, _, _, _, _, _, _, _, _, rfl, found, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | swapIfInBounds =>
    exact ⟨[.tagged 0, .heap address, .tagged 0, .tagged 0], witness address, _, _, _, _, _, _, _, _,
      _, rfl, found, rfl, rfl, .inl ⟨_, _, rfl, rfl, rfl, rfl⟩⟩
  | _ => cases writes

/-- The result of a write in place is an address, that of the array. -/
private theorem WriteStep.result_eq {op : ArrayOp} (writes : op.copyRule?.isSome = true)
    {arguments : List Value} {state later : State} {result : Value}
    (write : op.WriteStep arguments state later result) : ∃ address, result = .heap address := by
  cases op with
  | push =>
    obtain ⟨_, address, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := write
    exact ⟨address, rfl⟩
  | set | uset =>
    obtain ⟨_, address, _, _, _, _, _, rfl⟩ := write
    exact ⟨address, rfl⟩
  | pop =>
    obtain ⟨_, address, _, _, rfl⟩ := write
    exact ⟨address, rfl⟩
  | swap | swapIfInBounds =>
    obtain ⟨_, address, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := write
    exact ⟨address, rfl⟩
  | _ => cases writes

/-- **Every result of a step on arrays with any number of references is a result of a step of the
table**, from some state. So a type that holds of the results of the table holds of it. -/
theorem CountedStep.exists_step {op : ArrayOp} {arguments : List Value} {state later : State}
    {result : Value} (step : op.CountedStep arguments state later result) :
    ∃ arguments state later, op.Step arguments state later result := by
  rcases step.cases with step | ⟨rule, writes, write | ⟨_, _, _, _, _, _, _, write⟩⟩
  · exact ⟨_, _, _, step⟩
  all_goals
    have some : op.copyRule?.isSome = true := by rw [writes]; rfl
    obtain ⟨address, rfl⟩ := write.result_eq some
    exact exists_step_of_writes some address

/-- The `Array` table with the steps `CountedStep`: the operations with the names, C functions and
drop masks of `ArrayOp.table`. -/
def countedTable : CallTable ArrayOp :=
  { table with Step := CountedStep }

variable {op : ArrayOp} {arguments : List Value} {state later : State} {result : Value}

/-- **A step of the table that writes an array is a write in place**, from every valid state: the
element that it overwrites or drops is a tagged value, which has no count to give up.
`Array.swapIfInBounds` also has the step that writes nothing. -/
theorem Step.writeStep (step : op.Step arguments state later result)
    (inBounds : op ≠ .swapIfInBounds) (valid : state.WellFormed RuntimeLimits.lean64) :
    op.WriteStep arguments state later result := by
  have kept (payload : Nat) (state : State) : SynchronousRelease [.tagged payload] state [] state :=
    .tail (.tagged _ _ _) (.refl _ _)
  unfold WriteStep
  split
  · obtain ⟨type, address, object, index, value, proof, size, capacity, elements, _, rfl, found,
      one, payload, below, old, isObject, rfl, rfl⟩ := step
    exact ⟨_, _, _, _, _, rfl, ⟨object, size, capacity, elements, _, state, found, one, payload,
      below, old, isObject, kept _ _, found, rfl⟩, rfl⟩
  · obtain ⟨type, address, object, index, value, proof, size, capacity, elements, _, rfl, found,
      one, payload, below, old, isObject, rfl, rfl⟩ := step
    exact ⟨_, _, _, _, _, rfl, ⟨object, size, capacity, elements, _, state, found, one, payload,
      below, old, isObject, kept _ _, found, rfl⟩, rfl⟩
  · obtain ⟨type, address, object, size, capacity, elements, rfl, found, one, payload, last, rfl,
      rfl⟩ := step
    have array := valid.validObjects _ _ found
    simp only [HeapObject.Valid, payload] at array
    obtain ⟨-, -, -, -, length, -⟩ := array
    refine ⟨_, _, rfl, ⟨object, size, capacity, elements, found, one, payload, ?_⟩, rfl⟩
    rcases last with empty | ⟨tag, last⟩
    · obtain rfl := List.eq_nil_of_length_eq_zero (length.trans empty)
      exact .refl _ _
    · rw [List.getLast?_eq_getElem?, length, last]
      exact kept _ _
  · exact absurd rfl inBounds
  · exact step

variable (op) in
/-- Every write in place keeps the locals. -/
theorem WriteStep.reads (step : op.WriteStep arguments state later result) (x : Lean.FVarId) :
    later.read x = state.read x := by
  unfold WriteStep at step
  split at step
  · obtain ⟨_, _, _, _, _, -, stored, -⟩ := step
    exact stored.reads x
  · obtain ⟨_, _, _, _, _, -, stored, -⟩ := step
    exact stored.reads x
  · obtain ⟨_, _, -, popped, -⟩ := step
    exact popped.reads x
  · exact step.reads x
  · exact step.reads x

/-- Every write in place keeps the validity of the state. -/
theorem WriteStep.wellFormed (step : op.WriteStep arguments state later result)
    (valid : state.WellFormed RuntimeLimits.lean64) : later.WellFormed RuntimeLimits.lean64 := by
  unfold WriteStep at step
  split at step
  · obtain ⟨_, _, _, _, _, -, stored, -⟩ := step
    exact stored.wellFormed valid
  · obtain ⟨_, _, _, _, _, -, stored, -⟩ := step
    exact stored.wellFormed valid
  · obtain ⟨_, _, -, popped, -⟩ := step
    exact popped.wellFormed valid
  · exact step.wellFormed valid
  · exact step.wellFormed valid

/-- **Every step keeps the locals.** -/
theorem CountedStep.reads (step : op.CountedStep arguments state later result) (x : Lean.FVarId) :
    later.read x = state.read x := by
  rcases step.cases with step | ⟨_, -, write | ⟨_, _, _, _, _, -, copies, write⟩⟩
  · exact step.reads x
  · exact write.reads op x
  · exact (write.reads op x).trans (copies.reads x)

/-- **Every step keeps the validity of the state.** -/
theorem CountedStep.wellFormed (step : op.CountedStep arguments state later result)
    (valid : state.WellFormed RuntimeLimits.lean64) : later.WellFormed RuntimeLimits.lean64 := by
  rcases step.cases with step | ⟨_, -, write | ⟨_, _, _, _, _, -, copies, write⟩⟩
  · exact step.wellFormed valid
  · exact write.wellFormed valid
  · exact write.wellFormed (copies.wellFormed valid)

/-- **A push on an array with two references**, a closed instance of the steps that copy. The heap
holds the full array `#[5]` with the count 2. The push of 7 leaves it with the count 1, and its
result is a new array `#[5, 7]` of capacity 4 with the count 1. -/
theorem countedStep_push_shared (state : State) :
    let shared := (arrayObject 1 [.tagged 5]).withReferences (.singleThreaded 2)
    let before := (state.allocate shared).1
    ∃ later, CountedStep .push [.tagged 0, .heap state.next, .tagged 7] before later
        (.heap (state.next + 1)) ∧
      later.heap state.next = some (arrayObject 1 [.tagged 5]) ∧
      later.heap (state.next + 1) = some (arrayObject 4 [.tagged 5, .tagged 7]) := by
  intro shared before
  have lookup : before.heap state.next = some shared := state.allocate_lookup shared
  have drop : DecrementNonfinal (.heap state.next) true false none before
      (before.replaceObject state.next (shared.withReferences (.singleThreaded 1))) :=
    .heap lookup rfl
  have copies : CopiesArray .push state.next before _ _ :=
    ⟨shared, 1, [.tagged 5], _, lookup, rfl, nofun, show 24 + 8 * 4 < 2 ^ 64 by decide,
      .shared lookup nofun (.cons (.taggedChecked _ _ _) (.nil _)) drop, rfl⟩
  refine ⟨_, .inr (.inr ⟨_, _, _, _, _, rfl, copies, _, _, _, _, 1, 4, [.tagged 5],
    rfl, State.allocate_lookup _ _, rfl, rfl, by decide, trivial, rfl, rfl⟩), ?_, ?_⟩
  · simp [before, State.replaceObject, State.allocate, Heap.insert, shared, arrayObject,
      HeapObject.withReferences]
  · simp [before, State.replaceObject, State.allocate, Heap.insert, arrayObject, CopyRule.push,
      CertiLean.CompCert.V318.Concrete.Runtime.Contract.pushCapacity]

end ArrayOp

end CertiLean.Source.Model
