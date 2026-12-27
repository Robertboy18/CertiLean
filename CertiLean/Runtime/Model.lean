/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Scalar

import all Lean.Compiler.LCNF.Basic

/-!
# The impure runtime model

The concrete runtime on which the impure LCNF semantics runs. Object and machine-word
projections read constructor payloads without changing the state. `Value.caseTag?` is
the value observed by case dispatch, bounded by the byte tag of well-formed heaps and,
through `Value.ObjectCaseTagBounded`, by the `unsigned` result of `lean_obj_tag`.
Exclusivity and the `IsShared` observation are read from the reference count.

`Primitives` collects the runtime operations that do not yet have concrete models.
Constructor allocation, object-field updates (`ObjectSet`), tag updates (`SetTag`) and
machine-word updates (`USizeSet`) are defined on the heap, with validity of the updated
objects and preservation of well-formedness. `model` assembles these into the
`RuntimeModel` used by the semantics, and its tag observation agrees with
`Value.caseTag?`.
-/

@[expose] public section

namespace CertiLean.Runtime

open Lean

open Lean.Compiler.LCNF

/-- Read one object field from a constructor payload. -/
inductive ObjectProjection :
    Nat → Value → State → State → Value → Prop where
  | constructor
      (hlookup : state.heap address = some object)
      (hpayload :
        object.payload =
          .constructor objectFields usizeFields scalarBytes)
      (hfield : objectFields[index]? = some result) :
      ObjectProjection index (.heap address) state state result

/-- Read one machine-word scalar field from a constructor payload. -/
inductive USizeProjection :
    Nat → Value → State → State → Value → Prop where
  | constructor
      (hlookup : state.heap address = some object)
      (hpayload :
        object.payload =
          .constructor objectFields usizeFields scalarBytes)
      (hindex : objectFields.length ≤ index)
      (hfield :
        usizeFields[index - objectFields.length]? = some result) :
      USizeProjection index (.heap address) state state
        (.scalar (.usize result))

/-- An object-field projection leaves the state unchanged. -/
theorem ObjectProjection.preservesState
    (hprojection :
      ObjectProjection index value state state' result) :
    state' = state := by
  cases hprojection
  rfl

/-- A projection reads the indexed field of the constructor at its address. -/
theorem ObjectProjection.getElem?_eq_some
    (projection : ObjectProjection index (.heap address) state final result)
    (lookup : state.heap address = some object)
    (payload : object.payload = .constructor fields words bytes) :
    fields[index]? = some result := by
  cases projection with
  | constructor found actual field =>
    obtain rfl := Option.some.inj (found.symm.trans lookup)
    obtain ⟨rfl, _, _⟩ := Payload.constructor.inj (actual.symm.trans payload)
    exact field

/-- A machine-word projection leaves the state unchanged. -/
theorem USizeProjection.preservesState
    (hprojection :
      USizeProjection index value state state' result) :
    state' = state := by
  cases hprojection
  rfl

/-- The case tag of a scalar: the value of an unsigned integer or machine-word scalar, and `none`
for the float bit patterns. -/
def Scalar.caseTag? : Scalar → Option Nat
  | .uint8 value => some value.toNat
  | .uint16 value => some value.toNat
  | .uint32 value => some value.toNat
  | .uint64 value => some value.toNat
  | .usize value => some value.toNat
  | .floatBits _ | .float32Bits _ => none

/-- The value observed by `EmitC.Direct.emitTag` for object and scalar locals. -/
def Value.caseTag? : Value → State → Option Nat
  | .tagged payload, _ => some payload
  | .heap address, state => (state.heap address).map (·.header.tag)
  | .scalar value, _ => Scalar.caseTag? value

/-- The tag that a `cases` on `value` reads: its case tag, and at `small = true` only below
`2 ^ 32`. -/
def Value.readTag? (small : Bool) (value : Value) (state : State) : Option Nat :=
  match small with
  | true => (value.caseTag? state).filter fun tag => decide (tag < 2 ^ 32)
  | false => value.caseTag? state

/-- Without the bound a `cases` reads the case tag. -/
theorem Value.readTag?_false (value : Value) (state : State) :
    value.readTag? false state = value.caseTag? state := rfl

/-- The tag that a `cases` reads is the case tag of the value. -/
theorem Value.caseTag?_of_readTag? {small : Bool} {value : Value} {state : State} {tag : Nat}
    (read : value.readTag? small state = some tag) : value.caseTag? state = some tag := by
  cases small
  · exact read
  · exact (Option.filter_eq_some_iff.mp read).1

/-- With the bound (`on`) a `cases` reads only tags below `2 ^ 32`. -/
theorem Value.lt_of_readTag? {small : Bool} {value : Value} {state : State} {tag : Nat}
    (on : small = true) (read : value.readTag? small state = some tag) : tag < 2 ^ 32 := by
  subst on
  exact of_decide_eq_true (Option.filter_eq_some_iff.mp read).2

/-- A `cases` reads the case tag of a value where it is below `2 ^ 32` or there is no bound. -/
theorem Value.readTag?_of_caseTag? {small : Bool} {value : Value} {state : State} {tag : Nat}
    (found : value.caseTag? state = some tag) (bound : small = true → tag < 2 ^ 32) :
    value.readTag? small state = some tag := by
  cases small
  · exact found
  · exact Option.filter_eq_some_iff.mpr ⟨found, decide_eq_true (bound rfl)⟩

/-- A tag that a `cases` reads from one value it reads from every value with this case tag, also
in a model without the bound (`weaker`). -/
theorem Value.readTag?_transfer {small small' : Bool} {value other : Value} {state later : State}
    {tag : Nat} (read : value.readTag? small state = some tag)
    (weaker : small' = true → small = true)
    (same : value.caseTag? state = some tag → other.caseTag? later = some tag) :
    other.readTag? small' later = some tag :=
  readTag?_of_caseTag? (same (caseTag?_of_readTag? read)) fun on => lt_of_readTag? (weaker on) read

/-- Two values with the same case tag give the same tag to a `cases`. -/
theorem Value.readTag?_congr {value other : Value} {state later : State}
    (same : value.caseTag? state = other.caseTag? later) (small : Bool) :
    value.readTag? small state = other.readTag? small later := by
  unfold Value.readTag?
  rw [same]

/-- A `cases` on a `UInt8` reads its value, with the bound and without it. -/
theorem Value.readTag?_uint8 (small : Bool) (byte : UInt8) (state : State) :
    (Value.scalar (.uint8 byte)).readTag? small state = some byte.toNat :=
  readTag?_of_caseTag? rfl fun _ => Nat.lt_trans byte.toNat_lt (by decide)

/-- In a state well-formed for `RuntimeLimits.lean64`, the case tag of a heap value is at most 255.
-/
theorem State.WellFormed.heap_caseTag_le_byte
    {state : State}
    {address : Address}
    {tag : Nat}
    (hstate : state.WellFormed RuntimeLimits.lean64)
    (htag :
      Value.caseTag? (.heap address) state = some tag) :
    tag ≤ 255 := by
  cases hlookup : state.heap address with
  | none =>
      simp [Value.caseTag?, hlookup] at htag
  | some object =>
      have htag' : some object.header.tag = some tag := by
        simpa [Value.caseTag?, hlookup] using htag
      cases Option.some.inj htag'
      exact
        (hstate.validObjects address object hlookup).tag_le_byte
          (by decide)

/-- In a state well-formed for `RuntimeLimits.lean64`, the case tag of a heap value is below
`UInt32.size`. -/
theorem State.WellFormed.heap_caseTag_lt_uint32
    {state : State}
    {address : Address}
    {tag : Nat}
    (hstate : state.WellFormed RuntimeLimits.lean64)
    (htag :
      Value.caseTag? (.heap address) state = some tag) :
    tag < UInt32.size :=
  Nat.lt_of_le_of_lt
    (hstate.heap_caseTag_le_byte htag)
    (by decide)

/--
Source object values whose tags are exactly representable by the unsigned
result of `lean_obj_tag`.

Heap values obtain the bound from the validated object header. Tagged values
carry the separate invariant that their unboxed payload fits in `unsigned`.
-/
inductive Value.ObjectCaseTagBounded : Value → Prop where
  | tagged
      (payload : Nat)
      (hfit : payload < UInt32.size) :
      Value.ObjectCaseTagBounded (.tagged payload)
  | heap (address : Address) :
      Value.ObjectCaseTagBounded (.heap address)

/-- In a state well-formed for `RuntimeLimits.lean64`, the case tag of a value satisfying
`Value.ObjectCaseTagBounded` is below `UInt32.size`, so it fits the `unsigned` result of
`lean_obj_tag`. -/
theorem Value.ObjectCaseTagBounded.caseTag_lt_uint32
    {value : Value}
    {state : State}
    {tag : Nat}
    (hvalue : value.ObjectCaseTagBounded)
    (hstate : state.WellFormed RuntimeLimits.lean64)
    (htag : value.caseTag? state = some tag) :
    tag < UInt32.size := by
  cases hvalue with
  | tagged payload hfit =>
      have htag' : some payload = some tag := by
        simpa [Value.caseTag?] using htag
      cases Option.some.inj htag'
      exact hfit
  | heap address =>
      exact hstate.heap_caseTag_lt_uint32 htag

/-- The `lean_is_exclusive` test on a count: true exactly for the single-threaded count 1. -/
def RefCount.isExclusive : RefCount → Bool
  | .singleThreaded 1 => true
  | _ => false

/-- A single-threaded count other than 1 is not exclusive. -/
theorem RefCount.isExclusive_singleThreaded_eq_false
    (references : Nat) (hne : references ≠ 1) :
    (RefCount.singleThreaded references).isExclusive = false := by
  cases references with
  | zero => rfl
  | succ references =>
      cases references with
      | zero => exact (hne rfl).elim
      | succ references => rfl

/-- The byte of `!lean_is_exclusive`: 0 for an exclusive count, 1 otherwise. -/
def RefCount.sharedFlag (references : RefCount) : UInt8 :=
  if references.isExclusive then 0 else 1

/-- The `!lean_is_exclusive` observation emitted for impure `isShared`. -/
inductive IsShared : Value → State → State → Value → Prop where
  | heap
      (hlookup : state.heap address = some object) :
      IsShared (.heap address) state state
        (.scalar (.uint8 object.header.references.sharedFlag))

/-- The `isShared` observation leaves the state unchanged. -/
theorem IsShared.preservesState
    (hshared : IsShared value state state' result) :
    state' = state := by
  cases hshared
  rfl

/--
Runtime operations not yet replaced by concrete CertiLean definitions.

Fields leave this structure as they receive verified models. The concrete
`RuntimeModel` below already fixes values, states, local access, erased values,
constructor allocation, field projections and writes, tag updates, the `isShared` and tag
observations, and increments.
-/
structure Primitives where
  byteOrder : ByteOrder
  literal : LitValue → State → State → Value → Prop
  call : Name → List Value → State → State → Value → Prop
  partialApply : Name → List Value → State → State → Value → Prop
  applyClosure : Value → List Value → State → State → Value → Prop
  reset : Nat → Value → State → State → Value → Prop
  reuse : Value → CtorInfo → Bool → List Value → State → State → Value → Prop
  box : Expr → Value → State → State → Value → Prop
  unbox : Expr → Value → State → State → Value → Prop
  decrement : Value → Nat → Bool → Bool → Option Nat → State → State → Prop
  delete : Value → State → State → Prop
  /-- Whether a `cases` reads only tags below `2 ^ 32` (`Value.readTag?`). The C code of a `cases`
  on an object reads the tag with `lean_obj_tag`, whose result has 32 bits, while a boxed scalar can
  hold a payload of 63 bits. At `true` there is no step of a `cases` on a boxed scalar of `2 ^ 32`
  or more. -/
  smallTags : Bool := false

/-- The primitives `primitives` with the bound on the tags of a `cases` (`smallTags`) at
`small = true` and without it at `small = false`. -/
def Primitives.withSmallTags (primitives : Primitives) (small : Bool) : Primitives :=
  { primitives with smallTags := small }

/-- `Primitives.withSmallTags` sets the switch. -/
theorem Primitives.withSmallTags_smallTags (primitives : Primitives) (small : Bool) :
    (primitives.withSmallTags small).smallTags = small := rfl

/--
Deterministic constructor allocation in the concrete heap model. A constructor with no object,
`usize` or scalar field (`CtorInfo.isScalar`; Lean 4.37 gives it the type `tagged`,
Lean/Compiler/LCNF/Basic.lean:161-168) yields the boxed scalar `.tagged info.cidx` and leaves the
state unchanged, as the emitter prints `lean_box(cidx)` for it (the `.ctor` case of
`Direct.emitLet`, and Lean 4.37's `emitCtor` in Lean/Compiler/LCNF/EmitC.lean:584-585); every other constructor
allocates its heap object (`State.allocateConstructor`).
-/
def ConstructorAllocation
    (info : CtorInfo) (fields : List Value)
    (state state' : State) (result : Value) : Prop :=
  if info.isScalar then
    state' = state ∧ result = .tagged info.cidx
  else
    state.allocateConstructor info fields = (state', result)

/--
The post-state and value of `ConstructorAllocation` as a function: the unchanged state and the
boxed scalar `.tagged info.cidx` for a constructor with `CtorInfo.isScalar`, the allocation
`State.allocateConstructor` otherwise.
-/
def State.constructorAllocation (state : State) (info : CtorInfo) (fields : List Value) :
    State × Value :=
  if info.isScalar then (state, .tagged info.cidx) else state.allocateConstructor info fields

namespace ConstructorAllocation

/-- `State.constructorAllocation` computes `ConstructorAllocation`. -/
theorem iff_constructorAllocation_eq
    {info : CtorInfo} {fields : List Value} {state state' : State} {result : Value} :
    ConstructorAllocation info fields state state' result ↔
      state.constructorAllocation info fields = (state', result) := by
  unfold ConstructorAllocation State.constructorAllocation
  split
  · constructor
    · rintro ⟨rfl, rfl⟩
      rfl
    · intro allocation
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj allocation
      exact ⟨rfl, rfl⟩
  · exact Iff.rfl

/-- A constructor with no runtime field is the boxed scalar of its index and keeps the state. -/
theorem scalar_iff
    {info : CtorInfo} {fields : List Value} {state state' : State} {result : Value}
    (scalar : info.isScalar = true) :
    ConstructorAllocation info fields state state' result ↔
      state' = state ∧ result = .tagged info.cidx := by
  simp only [ConstructorAllocation, scalar, ite_true]

/-- A constructor with a runtime field allocates its heap object. -/
theorem reference_iff
    {info : CtorInfo} {fields : List Value} {state state' : State} {result : Value}
    (reference : info.isScalar = false) :
    ConstructorAllocation info fields state state' result ↔
      state.allocateConstructor info fields = (state', result) := by
  simp only [ConstructorAllocation, reference, Bool.false_eq_true, ite_false]

/--
The field test of the emitter: a constructor with an object, `usize` or scalar field is not
scalar.
-/
theorem isScalar_eq_false_of_reference
    {info : CtorInfo}
    (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0)) :
    info.isScalar = false := by
  unfold CtorInfo.isScalar CtorInfo.isRef
  by_cases size : info.size = 0 <;> by_cases usize : info.usize = 0 <;>
    by_cases ssize : info.ssize = 0 <;> simp_all <;> omega

/--
At a constructor that the emitter allocates with `lean_alloc_ctor` (one with an object, `usize`
or scalar field), the allocation is that of its heap object.
-/
theorem allocate_of_reference
    {info : CtorInfo} {fields : List Value} {state state' : State} {result : Value}
    (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
    (allocation : ConstructorAllocation info fields state state' result) :
    state.allocateConstructor info fields = (state', result) :=
  (reference_iff (isScalar_eq_false_of_reference reference)).mp allocation

end ConstructorAllocation

/-- The object with object field `index` of its constructor payload set to `value`. The object is
unchanged if its payload is not a constructor or `index` is out of range. -/
def HeapObject.withObjectField
    (object : HeapObject) (index : Nat) (value : Value) : HeapObject :=
  match object.payload with
  | .constructor objectFields usizeFields scalarBytes =>
      { object with
        payload :=
          .constructor (objectFields.set index value)
            usizeFields scalarBytes }
  | _ => object

/-- The object with header tag `tag`. -/
def HeapObject.withTag (object : HeapObject) (tag : Nat) : HeapObject :=
  { object with header := { object.header with tag } }

/-- The object with machine-word field `index` of its constructor payload set to `value`, where
`index` counts machine-word fields only. The object is unchanged if its payload is not a constructor
or `index` is out of range. -/
def HeapObject.withUSizeField
    (object : HeapObject) (index : Nat) (value : UInt64) : HeapObject :=
  match object.payload with
  | .constructor objectFields usizeFields scalarBytes =>
      { object with
        payload :=
          .constructor objectFields (usizeFields.set index value)
            scalarBytes }
  | _ => object

/-- Setting one entry of a list of object values to an object value gives a list of object values.
-/
theorem allObjectValues_set
    (values : List Value) (index : Nat) (value : Value)
    (hvalues : allObjectValues values)
    (hvalue : value.IsObject) :
    allObjectValues (values.set index value) := by
  intro candidate hcandidate
  match List.mem_or_eq_of_mem_set hcandidate with
  | .inl hmember => exact hvalues candidate hmember
  | .inr heq => exact heq ▸ hvalue

/-- Setting an object field of a valid constructor object to an object value keeps it valid. -/
theorem HeapObject.withObjectField_valid
    (object : HeapObject) (index : Nat) (value : Value)
    (hobject : object.Valid limits)
    (hpayload :
      object.payload =
        .constructor objectFields usizeFields scalarBytes)
    (hvalue : value.IsObject) :
    (object.withObjectField index value).Valid limits := by
  unfold HeapObject.Valid at hobject ⊢
  rw [hpayload] at hobject
  simpa [HeapObject.withObjectField, hpayload, List.length_set] using
    ⟨hobject.1, hobject.2.1, hobject.2.2.1,
      hobject.2.2.2.1, hobject.2.2.2.2.1,
      allObjectValues_set objectFields index value
        hobject.2.2.2.2.2 hvalue⟩

/-- Changing the tag of a valid constructor object to a tag at most `limits.maxCtorTag` keeps it
valid. -/
theorem HeapObject.withTag_valid
    (object : HeapObject) (tag : Nat)
    (hobject : object.Valid limits)
    (hpayload :
      object.payload =
        .constructor objectFields usizeFields scalarBytes)
    (htag : tag ≤ limits.maxCtorTag) :
    (object.withTag tag).Valid limits := by
  unfold HeapObject.Valid at hobject ⊢
  rw [hpayload] at hobject
  simpa [HeapObject.withTag, hpayload] using
    ⟨hobject.1, htag, hobject.2.2⟩

/-- Setting a machine-word field of a valid constructor object keeps it valid. -/
theorem HeapObject.withUSizeField_valid
    (object : HeapObject) (index : Nat) (value : UInt64)
    (hobject : object.Valid limits)
    (hpayload :
      object.payload =
        .constructor objectFields usizeFields scalarBytes) :
    (object.withUSizeField index value).Valid limits := by
  unfold HeapObject.Valid at hobject ⊢
  rw [hpayload] at hobject
  simpa [HeapObject.withUSizeField, hpayload, List.length_set] using hobject

/-- Write one object field of a constructor payload. -/
inductive ObjectSet :
    Value → Nat → Value → State → State → Prop where
  | constructor
      (hlookup : state.heap address = some object)
      (hpayload :
        object.payload =
          .constructor objectFields usizeFields scalarBytes)
      (hindex : index < objectFields.length)
      (hvalue : value.IsObject) :
      ObjectSet (.heap address) index value state
        (state.replaceObject address <|
          object.withObjectField index value)

/-- Change the constructor tag stored in an object header. -/
inductive SetTag : Value → Nat → State → State → Prop where
  | constructor
      (hlookup : state.heap address = some object)
      (hpayload :
        object.payload =
          .constructor objectFields usizeFields scalarBytes) :
      SetTag (.heap address) tag state
        (state.replaceObject address <| object.withTag tag)

/-- Write one machine-word scalar field of a constructor payload. -/
inductive USizeSet :
    Value → Nat → Value → State → State → Prop where
  | constructor
      (hlookup : state.heap address = some object)
      (hpayload :
        object.payload =
          .constructor objectFields usizeFields scalarBytes)
      (hbase : objectFields.length ≤ index)
      (hindex : index - objectFields.length < usizeFields.length) :
      USizeSet (.heap address) index (.scalar (.usize value)) state
        (state.replaceObject address <|
          object.withUSizeField (index - objectFields.length) value)

/-- An object-field write preserves `State.WellFormed`. -/
theorem ObjectSet.preserves_wellFormed
    (hset : ObjectSet object index value state state')
    (hstate : state.WellFormed limits) :
    state'.WellFormed limits := by
  cases hset with
  | constructor hlookup hpayload _ hvalue =>
      exact State.replaceObject_wellFormed
        state _ _ _ hstate hlookup
        (HeapObject.withObjectField_valid
          _ _ _ (hstate.validObjects _ _ hlookup)
          hpayload hvalue)

/-- A tag update to a tag at most `limits.maxCtorTag` preserves `State.WellFormed`. -/
theorem SetTag.preserves_wellFormed
    (hset : SetTag object tag state state')
    (hstate : state.WellFormed limits)
    (htag : tag ≤ limits.maxCtorTag) :
    state'.WellFormed limits := by
  cases hset with
  | constructor hlookup hpayload =>
      exact State.replaceObject_wellFormed
        state _ _ _ hstate hlookup
        (HeapObject.withTag_valid
          _ _ (hstate.validObjects _ _ hlookup)
          hpayload htag)

/-- A machine-word field write preserves `State.WellFormed`. -/
theorem USizeSet.preserves_wellFormed
    (hset : USizeSet object index value state state')
    (hstate : state.WellFormed limits) :
    state'.WellFormed limits := by
  cases hset with
  | constructor hlookup hpayload _ _ =>
      exact State.replaceObject_wellFormed
        state _ _ _ hstate hlookup
        (HeapObject.withUSizeField_valid
          _ _ _ (hstate.validObjects _ _ hlookup)
          hpayload)

/--
The progressively concrete runtime used by impure-LCNF semantics.

This definition prevents the already modeled operations from being replaced
by unrelated semantic oracles in later pass proofs.
-/
def model (primitives : Primitives) : RuntimeModel where
  Value := Value
  State := State
  erased := Value.erased
  literal := primitives.literal
  read := State.read
  write := State.write
  allocCtor := ConstructorAllocation
  objectProj := ObjectProjection
  usizeProj := USizeProjection
  scalarProj := ScalarProjection primitives.byteOrder
  call := primitives.call
  partialApply := primitives.partialApply
  applyClosure := primitives.applyClosure
  reset := primitives.reset
  reuse := primitives.reuse
  box := primitives.box
  unbox := primitives.unbox
  isShared := IsShared
  tag := fun value => value.readTag? primitives.smallTags
  objectSet := ObjectSet
  usizeSet := USizeSet
  scalarSet := ScalarSet primitives.byteOrder
  setTag := SetTag
  increment := Increment
  decrement := primitives.decrement
  delete := primitives.delete

end CertiLean.Runtime

/- Realized here, once, for the modules that use them (each would otherwise realize its own copy): the equation
lemmas of the definitions below (`eq_<n>`, with the `else_eq` lemmas of their `_sparseCasesOn_<n>` definitions) and
the `else_eq` lemmas below. -/
attribute [local simp] CertiLean.Runtime.HeapObject.withObjectField._sparseCasesOn_1.else_eq
  CertiLean.Runtime.RefCount.isExclusive CertiLean.Runtime.RefCount.sharedFlag CertiLean.Runtime.model
