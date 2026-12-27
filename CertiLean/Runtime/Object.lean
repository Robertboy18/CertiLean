/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EmitC.NameBytes
public import CertiLean.Impure.Ready

/-!
# Runtime objects, values and states

The logical model of Lean 4.37 runtime data on which the impure LCNF semantics runs.
`RefCount` is the reference-count field of a live header: uncounted, single-threaded,
multi-threaded, or stuck in the drop band of Lean 4.37, where decrements no longer adjust the
count and the object is never freed (increments still adjust it until `LEAN_RC_STICKY`; the
logical view keeps no exact count there). The single- and multi-threaded counts are exact. `SpecialTag` lists the runtime tags 244 to 255 of `lean.h`, `Scalar` the
unboxed C scalar locals, and a `Value` is a tagged immediate, a heap address or a scalar. A
`HeapObject` is a `Header` with a `Payload`; a constructor payload keeps its object fields,
`USize` fields and scalar bytes in separate lists.

`HeapObject.Valid` is the shape invariant of a live object: a live count, the tag and
`m_other` equations of `lean.h`, the constructor limits of `RuntimeLimits`, the optional
linearity marker (`LinearMarkedOther`) and the lengths of initialized data. No
`structArray` or `reserved` payload is valid. A `State` holds the locals, a `Heap` and the
next fresh address; `State.WellFormed` requires every object to lie below that address and
to be valid. `State.write` compares the names of free variables by their UTF-8 bytes.

The theorems show that a valid object has a byte tag when `maxCtorTag ≤ 255`
(`HeapObject.Valid.tag_le_byte`), that a constructor built from `CtorReady` metadata and
object fields of the right length is valid (`HeapObject.initialConstructor_valid`), and that
`State.allocate` returns the address `next`, leaves the other addresses unchanged and keeps a
state well formed (`State.allocate_wellFormed`, `State.allocateConstructor_wellFormed`).
`Runtime.RefCount` imports this module.
-/

@[expose] public section

namespace CertiLean.Runtime

open Lean

/-- A heap address of the logical model: a natural number. -/
abbrev Address := Nat

/--
Logical view of the reference-count field in a live Lean object header.

`uncounted` covers persistent and compact-region objects (field 0).
`singleThreaded references` and `multiThreaded references` are exact counts,
stored by `lean.h` as `references` and as `-references`.

`stuck` is a count that left the range of the 32-bit field. Lean 4.37 catches
such a count in the drop band at or below `LEAN_RC_STICKY_DROP`
(`INT_MIN + 0x20000000`, `lean.h:155-160`, `:659-672`). There decrements stop
adjusting the count, so the object is never freed; increments still adjust it
until it reaches `LEAN_RC_STICKY` (`INT_MIN + 0x10000000`, where
`lean_is_unstuck_mt` turns false), so the concrete word can still move inside
the band. `stuck` discards the exact count once drops stop: `RefCount.increment`
reaches `stuck` exactly where `lean_inc_ref_n` leaves the exact range, keeps it
there, and `RefCount.Encodes .stuck` relates it to every word of the band.
-/
inductive RefCount where
  | uncounted
  | singleThreaded (references : Nat)
  | multiThreaded (references : Nat)
  | stuck

/-- A count of a live object: a counted count is positive; `uncounted` and `stuck` are live. -/
def RefCount.Live : RefCount → Prop
  | .uncounted | .stuck => True
  | .singleThreaded references | .multiThreaded references =>
      references > 0

/-- Runtime tags above `LeanMaxCtorTag`, in the order fixed by `lean.h`. -/
inductive SpecialTag where
  | promise
  | closure
  | array
  | structArray
  | scalarArray
  | string
  | mpz
  | thunk
  | task
  | ref
  | external
  | reserved
  deriving Repr

/-- The `lean.h` tag of a special object kind: 244 (`LeanPromise`) for `promise` up to 255 (`LeanReserved`)
for `reserved`. -/
def SpecialTag.encode : SpecialTag → Nat
  | .promise => 244
  | .closure => 245
  | .array => 246
  | .structArray => 247
  | .scalarArray => 248
  | .string => 249
  | .mpz => 250
  | .thunk => 251
  | .task => 252
  | .ref => 253
  | .external => 254
  | .reserved => 255

/-- Non-object values that are carried in C scalar locals. -/
inductive Scalar where
  | uint8 (value : UInt8)
  | uint16 (value : UInt16)
  | uint32 (value : UInt32)
  | uint64 (value : UInt64)
  | usize (value : UInt64)
  | floatBits (bits : UInt64)
  | float32Bits (bits : UInt32)
  deriving Repr, DecidableEq

/--
Values visible to impure LCNF.

`tagged` models odd immediate `lean_object*` values produced by `lean_box`.
`heap` models aligned object pointers. The remaining constructors model
unboxed C scalar locals.
-/
inductive Value where
  | tagged (payload : Nat)
  | heap (address : Address)
  | scalar (value : Scalar)
  deriving Repr, DecidableEq

/-- The value of an erased argument: the tagged immediate with payload 0 (`lean_box(0)`). -/
def Value.erased : Value := .tagged 0

/-- A value that a `lean_object*` local can hold: a tagged immediate or a heap address, not a scalar. -/
def Value.IsObject : Value → Prop
  | .tagged _ | .heap _ => True
  | .scalar _ => False

/-- Abstract task states corresponding to the state machine documented in `lean.h`. -/
inductive TaskState where
  | queued (closure : Value)
  | waiting (dependency : Address) (closure : Value)
  | promised
  | running
  | deactivated
  | finished (value : Value)
  deriving Repr

/--
Payload layouts represented by the Lean 4.37 runtime model.

`structArray` and `reserved` retain their ABI tags, but are deliberately
uninhabited by `HeapObject.Valid`: the pinned runtime exposes no construction
or destruction semantics for either tag. A reference has no value between
`ST.Prim.Ref.take` and `ST.Prim.Ref.put`.
-/
inductive Payload where
  | constructor
      (objectFields : List Value)
      (usizeFields : List UInt64)
      (scalarBytes : List UInt8)
  | promise (task : Address)
  | closure (function : Name) (arity : Nat) (fixedArgs : List Value)
  | array (size capacity : Nat) (elements : List Value)
  | structArray
  | scalarArray
      (elementBytes size capacity : Nat)
      (bytes : List UInt8)
  | string
      (size capacity utf8Length : Nat)
      (bytes : List UInt8)
  | mpz (value : Int)
  | thunk (value closure : Option Value)
  | task (state : TaskState)
  | ref (value : Option Value)
  | external (classToken dataToken : Nat)
  | reserved
  deriving Repr

/-- The logical header of a heap object: its reference count, its tag (`m_tag`) and its `m_other` field. -/
structure Header where
  references : RefCount
  tag : Nat
  other : Nat

/-- A heap object of the logical model: a header and a payload. -/
structure HeapObject where
  header : Header
  payload : Payload

/-- Every value of the list is an object value (`Value.IsObject`). -/
def allObjectValues (values : List Value) : Prop :=
  ∀ value ∈ values, value.IsObject

/-- An optional value is absent or an object value. -/
def optionalObjectValue : Option Value → Prop
  | none => True
  | some value => value.IsObject

/-- The closure or the result that a task state holds is an object value; the other states hold no value. -/
def TaskState.Valid : TaskState → Prop
  | .queued closure => closure.IsObject
  | .waiting _ closure => closure.IsObject
  | .promised | .running | .deactivated => True
  | .finished value => value.IsObject

/--
`LEAN_LINEAR_MARK_MASK`: the top bit of the 8-bit `m_other` field, set by
`markLinear` on arrays, scalar arrays, and strings.
-/
def linearMarkMask : Nat := 0x80

/--
The `m_other` value of an array, scalar array, or string: `base` (zero, or
the scalar element size) with the linearity marker clear or set.
-/
def LinearMarkedOther (base other : Nat) : Prop :=
  other = base ∨ other = base + linearMarkMask

/-- An `m_other` equal to `base` (linearity marker clear) satisfies `LinearMarkedOther base`. -/
@[simp]
theorem linearMarkedOther_unmarked (base : Nat) :
    LinearMarkedOther base base :=
  Or.inl rfl

/--
ABI-level shape invariant for a live heap object.

This records the tag and `m_other` equations used by `lean.h`, together with
the constructor limits checked by `lean_alloc_ctor` and the initialized-prefix
relations of arrays and strings. Capacity describes allocated storage; payload
lists contain only initialized semantic data. Arrays, scalar arrays, and
strings may carry the linearity marker in `m_other`; `lean_alloc_sarray`
rejects element sizes that reach it, and `lean_sarray_elem_size` masks it
out.
-/
def HeapObject.Valid (limits : RuntimeLimits) (object : HeapObject) : Prop :=
  object.header.references.Live ∧
    match object.payload with
    | .constructor objectFields usizeFields scalarBytes =>
        object.header.tag ≤ limits.maxCtorTag ∧
          object.header.other = objectFields.length ∧
          objectFields.length < limits.maxCtorFields ∧
          limits.wordBytes * usizeFields.length + scalarBytes.length <
            limits.maxCtorScalarBytes ∧
          allObjectValues objectFields
    | .promise _ =>
        object.header.tag = SpecialTag.promise.encode ∧
          object.header.other = 0
    | .closure _ arity fixedArgs =>
        object.header.tag = SpecialTag.closure.encode ∧
          object.header.other = 0 ∧
          arity > 0 ∧ fixedArgs.length < arity ∧
          allObjectValues fixedArgs
    | .array size capacity elements =>
        object.header.tag = SpecialTag.array.encode ∧
          LinearMarkedOther 0 object.header.other ∧ size ≤ capacity ∧
          elements.length = size ∧ allObjectValues elements
    | .structArray =>
        False
    | .scalarArray elementBytes size capacity bytes =>
        object.header.tag = SpecialTag.scalarArray.encode ∧
          LinearMarkedOther elementBytes object.header.other ∧
          elementBytes < linearMarkMask ∧ size ≤ capacity ∧
          bytes.length = elementBytes * size
    | .string size capacity utf8Length bytes =>
        object.header.tag = SpecialTag.string.encode ∧
          LinearMarkedOther 0 object.header.other ∧ size ≤ capacity ∧
          utf8Length ≤ size ∧ bytes.length = size
    | .mpz _ =>
        object.header.tag = SpecialTag.mpz.encode ∧
          object.header.other = 0
    | .thunk value closure =>
        object.header.tag = SpecialTag.thunk.encode ∧
          object.header.other = 0 ∧
          optionalObjectValue value ∧ optionalObjectValue closure
    | .task state =>
        object.header.tag = SpecialTag.task.encode ∧
          object.header.other = 0 ∧ state.Valid
    | .ref value =>
        object.header.tag = SpecialTag.ref.encode ∧
          object.header.other = 0 ∧ optionalObjectValue value
    | .external _ _ =>
        object.header.tag = SpecialTag.external.encode ∧
          object.header.other = 0
    | .reserved =>
        False

/-- A valid object has a tag of at most 255 when `limits.maxCtorTag ≤ 255`. -/
theorem HeapObject.Valid.tag_le_byte
    {limits : RuntimeLimits}
    {object : HeapObject}
    (hmax : limits.maxCtorTag ≤ 255)
    (hvalid : object.Valid limits) :
    object.header.tag ≤ 255 := by
  unfold HeapObject.Valid at hvalid
  rcases hvalid with ⟨_, hshape⟩
  cases hpayload : object.payload <;>
    simp [hpayload, SpecialTag.encode] at hshape <;>
    omega

/-- The constructor object that an allocation of `info` with the object fields `objectFields` builds: count
`singleThreaded 1`, tag `info.cidx`, `m_other` equal to `info.size`, `info.usize` zero `USize` fields and
`info.ssize` zero scalar bytes. -/
def HeapObject.initialConstructor (info : Lean.Compiler.LCNF.CtorInfo)
    (objectFields : List Value) : HeapObject where
  header := {
    references := .singleThreaded 1
    tag := info.cidx
    other := info.size
  }
  payload := .constructor objectFields
    (List.replicate info.usize 0)
    (List.replicate info.ssize 0)

/-- `HeapObject.initialConstructor info objectFields` is valid under `limits` when `CtorReady limits info`
holds, `objectFields` has `info.size` elements and all of them are object values. -/
theorem HeapObject.initialConstructor_valid
    (hready : CtorReady limits info)
    (hsize : objectFields.length = info.size)
    (hobjects : allObjectValues objectFields) :
    (HeapObject.initialConstructor info objectFields).Valid limits := by
  rcases hready with ⟨htag, hfields, hscalars⟩
  simp [HeapObject.Valid, HeapObject.initialConstructor, RefCount.Live,
    hsize, htag, hfields, hscalars, hobjects]

/-- A logical heap: a partial map from addresses to heap objects. -/
abbrev Heap := Address → Option HeapObject

/-- The heap with no objects. -/
def Heap.empty : Heap := fun _ => none

/-- The heap `heap` with `object` stored at `address`; the other addresses keep their objects. -/
def Heap.insert (heap : Heap) (address : Address)
    (object : HeapObject) : Heap :=
  fun candidate => if candidate = address then some object else heap candidate

/-- The inserted address holds the inserted object. -/
@[simp]
theorem Heap.insert_self (heap : Heap) (address : Address)
    (object : HeapObject) :
    heap.insert address object address = some object := by
  simp [Heap.insert]

/-- An address other than the inserted one holds what it held before the insertion. -/
theorem Heap.insert_other (heap : Heap) (address other : Address)
    (object : HeapObject) (h : other ≠ address) :
    heap.insert address object other = heap other := by
  simp [Heap.insert, h]

/-- A runtime state of the logical model: the values of the local free variables, the heap and the next fresh
address. -/
structure State where
  locals : FVarId → Option Value
  heap : Heap
  next : Address

/-- The state with no bound locals, the empty heap and next fresh address 0. -/
def State.empty : State where
  locals := fun _ => none
  heap := Heap.empty
  next := 0

/-- The value of the free variable `fvarId` in `state`, or `none` if it is unbound. -/
def State.read (state : State) (fvarId : FVarId) : Option Value :=
  state.locals fvarId

section ByteComparisons

attribute [local instance high] EmitC.Utf8.Name.bytesDecEq

/-- The state `state` with the free variable `fvarId` bound to `value`: a free variable with the name of
`fvarId` reads `value`, the others read as in `state`. The two names are compared by the UTF-8 bytes of
their components (`EmitC.Utf8.Name.bytesDecEq`, which is `Lean.Name.instDecidableEq` by
`EmitC.Utf8.Name.bytesDecEq_eq`), so that a kernel evaluation of a read after a write does not decide
`String.decEq`. -/
def State.write (state : State) (fvarId : FVarId) (value : Value) : State :=
  { state with
    locals := fun candidate =>
      if candidate.name = fvarId.name then some value else state.locals candidate }

end ByteComparisons

/-- A read after a write, with the names compared by `Lean.Name.instDecidableEq`: the written free variable reads
the written value, every other one reads as before. -/
theorem State.read_write (state : State) (writtenId candidateId : Lean.FVarId) (value : Value) :
    (state.write writtenId value).read candidateId =
      if candidateId.name = writtenId.name then some value else state.read candidateId := by
  unfold State.write State.read
  rw [EmitC.Utf8.Name.bytesDecEq_eq]

/-- A read of a free variable whose name differs from the written one returns the value before the write. -/
@[simp]
theorem State.read_write_of_name_ne
    (state : State) (writtenId candidateId : Lean.FVarId)
    (value : Value) (hne : candidateId.name ≠ writtenId.name) :
    (state.write writtenId value).read candidateId =
      state.read candidateId := by
  rw [State.read_write, ite_eq_right hne]

/-- Allocates `object` at the address `state.next`: the new state stores it there and increments `next`, and
the returned value is `.heap state.next`. -/
def State.allocate (state : State) (object : HeapObject) : State × Value :=
  let address := state.next
  ({ state with
      heap := state.heap.insert address object
      next := address + 1 },
    .heap address)

/-- Every address that holds an object lies below `state.next`. -/
def State.HeapBelowNext (state : State) : Prop :=
  ∀ address object, state.heap address = some object → address < state.next

/-- A well-formed state: every object of the heap lies below `next` and is valid under `limits`. -/
structure State.WellFormed (limits : RuntimeLimits) (state : State) : Prop where
  heapBelowNext : state.HeapBelowNext
  validObjects :
    ∀ address object, state.heap address = some object → object.Valid limits

/-- Writing a local keeps a state well formed (the heap and `next` are unchanged). -/
theorem State.WellFormed.write
    {limits : RuntimeLimits} {state : State}
    (hstate : State.WellFormed limits state)
    (fvarId : Lean.FVarId) (value : Value) :
    State.WellFormed limits (State.write state fvarId value) := by
  exact {
    heapBelowNext := hstate.heapBelowNext
    validObjects := hstate.validObjects
  }

/-- `State.allocate` returns the heap address `state.next`. -/
@[simp]
theorem State.allocate_value (state : State) (object : HeapObject) :
    (state.allocate object).2 = .heap state.next := by
  rfl

/-- After `State.allocate`, the address `state.next` holds the allocated object. -/
@[simp]
theorem State.allocate_lookup (state : State) (object : HeapObject) :
    (state.allocate object).1.heap state.next = some object := by
  simp [State.allocate]

/-- `State.allocate` leaves the object at every address other than `state.next` unchanged. -/
theorem State.allocate_preserves_lookup (state : State)
    (object : HeapObject) (address : Address) (h : address ≠ state.next) :
    (state.allocate object).1.heap address = state.heap address := by
  simp [State.allocate, Heap.insert_other, h]

/-- `State.allocate` preserves `State.HeapBelowNext`. -/
theorem State.allocate_heapBelowNext (state : State) (object : HeapObject)
    (hstate : state.HeapBelowNext) :
    (state.allocate object).1.HeapBelowNext := by
  intro address candidate hlookup
  by_cases haddress : address = state.next
  · subst address
    change state.next < state.next + 1
    exact Nat.lt_succ_self state.next
  · have hold : state.heap address = some candidate := by
      simpa [State.allocate, Heap.insert, haddress] using hlookup
    have hlt := hstate address candidate hold
    exact Nat.lt_succ_of_lt hlt

/-- Allocating an object that is valid under `limits` keeps a state well formed under `limits`. -/
theorem State.allocate_wellFormed (state : State) (object : HeapObject)
    (hstate : state.WellFormed limits) (hobject : object.Valid limits) :
    (state.allocate object).1.WellFormed limits := by
  constructor
  · exact state.allocate_heapBelowNext object hstate.heapBelowNext
  · intro address candidate hlookup
    by_cases haddress : address = state.next
    · subst address
      have heq : object = candidate :=
        Option.some.inj <| by simpa [State.allocate] using hlookup
      exact heq ▸ hobject
    · apply hstate.validObjects address candidate
      simpa [State.allocate, Heap.insert, haddress] using hlookup

/-- Allocates `HeapObject.initialConstructor info objectFields` with `State.allocate`. -/
def State.allocateConstructor (state : State)
    (info : Lean.Compiler.LCNF.CtorInfo) (objectFields : List Value) :
    State × Value :=
  state.allocate (HeapObject.initialConstructor info objectFields)

/-- Allocating a constructor leaves the locals unchanged. -/
@[simp]
theorem State.read_allocateConstructor (state : State)
    (info : Lean.Compiler.LCNF.CtorInfo) (objectFields : List Value)
    (fvarId : Lean.FVarId) :
    (state.allocateConstructor info objectFields).1.read fvarId =
      state.read fvarId := by
  rfl

/-- After `State.allocateConstructor`, the address `state.next` holds `HeapObject.initialConstructor info
objectFields`. -/
@[simp]
theorem State.allocateConstructor_lookup (state : State)
    (info : Lean.Compiler.LCNF.CtorInfo) (objectFields : List Value) :
    (state.allocateConstructor info objectFields).1.heap state.next =
      some (HeapObject.initialConstructor info objectFields) := by
  simp [State.allocateConstructor]

/-- Allocating a constructor keeps a state well formed under `limits` when `CtorReady limits info` holds,
`objectFields` has `info.size` elements and all of them are object values. -/
theorem State.allocateConstructor_wellFormed
    (state : State) (limits : RuntimeLimits)
    (info : Lean.Compiler.LCNF.CtorInfo) (objectFields : List Value)
    (hstate : state.WellFormed limits)
    (hready : CtorReady limits info)
    (hsize : objectFields.length = info.size)
    (hobjects : allObjectValues objectFields) :
    (state.allocateConstructor info objectFields).1.WellFormed limits := by
  exact State.allocate_wellFormed state
    (HeapObject.initialConstructor info objectFields)
    hstate
    (HeapObject.initialConstructor_valid hready hsize hobjects)

end CertiLean.Runtime

/- Realized here, once, for the modules that use them (each would otherwise realize its own copy): the equation
lemmas of the definitions below (`eq_<n>`, with the `else_eq` lemmas of their `_sparseCasesOn_<n>` definitions). -/
attribute [local simp] CertiLean.Runtime.Heap.empty CertiLean.Runtime.State.empty CertiLean.Runtime.State.read
  CertiLean.Runtime.State.write CertiLean.Runtime.Value.IsObject
