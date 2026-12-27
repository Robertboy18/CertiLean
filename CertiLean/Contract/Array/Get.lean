/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Contract
public import CertiLean.Source.Claim.ArrayRep

/-!
# The contracts of `lean_array_fget_borrowed`, `lean_array_uget_borrowed`,
`lean_array_get_borrowed` and the reads that own their result

`Array.getInternalBorrowed` is `lean_array_fget_borrowed` (lean.h:1112-1114), a static inline
function of `lean.h` whose body the LP64 header does not hold, so a program that calls it through
its prototype calls an external. It returns slot `lean_unbox(i)` of `m_data`
(`lean_array_get_core`, lean.h:1055) without incrementing its count: the result is borrowed from
the array. This module states its calls as a contract, in the style of `Contract.Entry`: on a
pointer to an array object and the scalar object of an index below its size, the call leaves the
memory unchanged and returns the word of the slot of the index.

* `ArrayGetBorrowed`: the calls that the contract admits.
* `arrayGetBorrowedEntry`: the registry entry of
  `lean_object * lean_array_fget_borrowed(lean_object *, lean_object *)`.
* `arrayGetBorrowedModel`, `arrayGetBorrowed_model`: a model implementation that reads the slot
  at `arrayDataOffset + 8 * (word / 2)`, and its non-vacuity: on every array object whose slots
  hold its `size` elements and every index below `size` the model returns a result that the rule
  admits. For every memory and every array object.
* The contract row of `arrayGetBorrowedEntry` for `Array.getInternalBorrowed`
  (`@[contract_row]`), from which the table of the `Array` calls is generated.
* `ArrayUgetBorrowed`, `arrayUgetBorrowedEntry`, `arrayUgetBorrowedModel`,
  `arrayUgetBorrowed_model` and the contract row for `Array.ugetBorrowed`: the same for
  `lean_array_uget_borrowed` (lean.h:1104-1106), whose index is a raw `size_t` word `w` (no
  `lean_unbox`): the slot at `arrayDataOffset + 8 * w.toNat`, for every array object and every
  word below its size.
* `ArrayGetBangBorrowed`, `arrayGetBangBorrowedEntry`, `arrayGetBangBorrowedModel`,
  `arrayGetBangBorrowed_model` and the contract row for `Array.get!InternalBorrowed`: the same for
  `lean_array_get_borrowed` (lean.h:1133-1146), whose first argument is the default value: in
  bounds it reads the slot as `lean_array_fget_borrowed` does on the other two arguments, for every
  default value; a call out of bounds (which increments the default value and panics) is outside
  the contract.
* `ArrayGetOwned`, `arrayFgetEntry`, `arrayUgetEntry`, `arrayGetOwnedModel`,
  `arrayGetOwned_model` and the contract rows for `Array.getInternal` and `Array.uget`: the reads
  `lean_array_fget` and `lean_array_uget` (lean.h:1099-1110), which add one to the count of the
  element and give it to the caller.
* `ArrayGetBang`, `arrayGetBangEntry`, `arrayGetBangModel`, `arrayGetBang_model` and the contract
  row for `Array.get!Internal`: the same for `lean_array_get` (lean.h:1118-1131), whose first
  argument is the default value, which a call in bounds does not read; a call out of bounds is
  outside the contract.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Source.Claim (ArrayFields ArraySlots arrayDataOffset)

/-- The calls of `lean_object * lean_array_fget_borrowed(b_lean_obj_arg a, b_lean_obj_arg i)`
that the contract admits: `a` points to offset 0 of an array object of size `size` and capacity
`capacity` (`ArrayFields`), `i` is the scalar object of an index below `size` (`taggedWord`,
`lean_box`); the final memory is the memory and the result is the word of slot `index` of
`m_data`, unchanged (no count is incremented). -/
def ArrayGetBorrowed (arguments : List Value) (memory : Memory.State) (result : Value)
    (finalMemory : Memory.State) : Prop :=
  ∃ block size capacity index, arguments = [.pointer block Offset.zero, .long (taggedWord index)] ∧
    ArrayFields memory block size capacity ∧ index < size ∧ finalMemory = memory ∧
    memory.load .int64 block ((arrayDataOffset + 8 * index : Nat) : Int) = some result

/-- The registry entry of `lean_object * lean_array_fget_borrowed(lean_object *, lean_object *)`,
with the rule `ArrayGetBorrowed` at every ghost. -/
def arrayGetBorrowedEntry : Entry where
  spec :=
    ⟨"lean_array_fget_borrowed",
      [RuntimeHeaderClight.objectPointerType LP64ClightContext.context,
        RuntimeHeaderClight.objectPointerType LP64ClightContext.context],
      RuntimeHeaderClight.objectPointerType LP64ClightContext.context⟩
  rule _ := ArrayGetBorrowed

/-- A model implementation of `lean_array_fget_borrowed`: on a pointer to an array and a word it
reads the slot at `arrayDataOffset + 8 * (word / 2)` (`lean_unbox`) and returns it; the memory is
unchanged. -/
def arrayGetBorrowedModel (memory : Memory.State) : List Value → Option (Value × Memory.State)
  | [.pointer block _, .long word] =>
      (memory.load .int64 block ((arrayDataOffset + 8 * (word.toNat / 2) : Nat) : Int)).map
        fun result => (result, memory)
  | _ => none

/-- **NON-VACUITY of `ArrayGetBorrowed`.** On every array object (`ArrayFields`) whose slots hold
its `size` elements (`ArraySlots`) and every index below `size`, the model implementation
`arrayGetBorrowedModel` returns a result and a final memory, and the rule admits them. -/
theorem arrayGetBorrowed_model {memory : Memory.State} {block : Block} {size capacity index : Nat}
    {elements : List Value} (fields : ArrayFields memory block size capacity)
    (slots : ArraySlots memory block elements) (length : elements.length = size)
    (below : index < size) :
    ∃ result finalMemory,
      arrayGetBorrowedModel memory [.pointer block Offset.zero, .long (taggedWord index)] =
          some (result, finalMemory) ∧
        ArrayGetBorrowed [.pointer block Offset.zero, .long (taggedWord index)] memory result
          finalMemory := by
  have small : index < Source.Model.bound := by
    obtain ⟨-, -, -, le, fits⟩ := fields
    have bound : Source.Model.bound = 2 ^ 63 := rfl
    have words : UInt64.size = 2 ^ 64 := rfl
    unfold arrayDataOffset at fits
    omega
  have unboxed : (taggedWord index).toNat / 2 = index := by
    rw [MpzGhost.taggedWord_toNat small]
    omega
  have loaded := slots index (length ▸ below)
  refine ⟨elements[index]'(length ▸ below), memory, ?_, block, size, capacity, index, rfl, fields,
    below, rfl, loaded⟩
  simp only [arrayGetBorrowedModel, unboxed, loaded, Option.map_some]

/-! The contract row of `lean_array_fget_borrowed`: the entry `arrayGetBorrowedEntry`, met by
`arrayGetBorrowedModel` (`arrayGetBorrowed_model`), for `Array.getInternalBorrowed`. -/
attribute [contract_row "lean_array_fget_borrowed" arrayGetBorrowed_model
  Array.getInternalBorrowed] arrayGetBorrowedEntry

/-- The calls of `b_lean_obj_res lean_array_uget_borrowed(b_lean_obj_arg a, size_t i)` that the
contract admits: `a` points to offset 0 of an array object of size `size` and capacity `capacity`
(`ArrayFields`), `i` is the word of an index below `size` (no boxing); the final memory is the
memory and the result is the word of slot `index.toNat` of `m_data`, unchanged (no count is
incremented). -/
def ArrayUgetBorrowed (arguments : List Value) (memory : Memory.State) (result : Value)
    (finalMemory : Memory.State) : Prop :=
  ∃ block size capacity index, arguments = [.pointer block Offset.zero, .long index] ∧
    ArrayFields memory block size capacity ∧ index.toNat < size ∧ finalMemory = memory ∧
    memory.load .int64 block ((arrayDataOffset + 8 * index.toNat : Nat) : Int) = some result

/-- The registry entry of `lean_object * lean_array_uget_borrowed(lean_object *, size_t)`, with
the rule `ArrayUgetBorrowed` at every ghost. -/
def arrayUgetBorrowedEntry : Entry where
  spec :=
    ⟨"lean_array_uget_borrowed",
      [RuntimeHeaderClight.objectPointerType LP64ClightContext.context,
        ScalarClight.sizeType LP64ClightContext.context],
      RuntimeHeaderClight.objectPointerType LP64ClightContext.context⟩
  rule _ := ArrayUgetBorrowed

/-- A model implementation of `lean_array_uget_borrowed`: on a pointer to an array and a word it
reads the slot at `arrayDataOffset + 8 * word.toNat` and returns it; the memory is unchanged. -/
def arrayUgetBorrowedModel (memory : Memory.State) : List Value → Option (Value × Memory.State)
  | [.pointer block _, .long word] =>
      (memory.load .int64 block ((arrayDataOffset + 8 * word.toNat : Nat) : Int)).map
        fun result => (result, memory)
  | _ => none

/-- **NON-VACUITY of `ArrayUgetBorrowed`.** On every array object (`ArrayFields`) whose slots hold
its `size` elements (`ArraySlots`) and every word `index` with `index.toNat < size`, the model
implementation `arrayUgetBorrowedModel` returns a result and a final memory, and the rule admits
them. -/
theorem arrayUgetBorrowed_model {memory : Memory.State} {block : Block} {size capacity : Nat}
    {elements : List Value} {index : UInt64} (fields : ArrayFields memory block size capacity)
    (slots : ArraySlots memory block elements) (length : elements.length = size)
    (below : index.toNat < size) :
    ∃ result finalMemory,
      arrayUgetBorrowedModel memory [.pointer block Offset.zero, .long index] =
          some (result, finalMemory) ∧
        ArrayUgetBorrowed [.pointer block Offset.zero, .long index] memory result finalMemory := by
  have loaded := slots index.toNat (length ▸ below)
  refine ⟨elements[index.toNat]'(length ▸ below), memory, ?_, block, size, capacity, index, rfl,
    fields, below, rfl, loaded⟩
  simp only [arrayUgetBorrowedModel, loaded, Option.map_some]

/-! The contract row of `lean_array_uget_borrowed`: the entry `arrayUgetBorrowedEntry`, met by
`arrayUgetBorrowedModel` (`arrayUgetBorrowed_model`), for `Array.ugetBorrowed`. -/
attribute [contract_row "lean_array_uget_borrowed" arrayUgetBorrowed_model Array.ugetBorrowed]
  arrayUgetBorrowedEntry

/-- The calls of
`lean_object * lean_array_get_borrowed(b_lean_obj_arg d, b_lean_obj_arg a, b_lean_obj_arg i)` that
the contract admits: `d` is any value and the calls on `a` and `i` are those of
`lean_array_fget_borrowed` (`ArrayGetBorrowed`): the index is below the size of the array, the final
memory is the memory and the result is the word of the slot of the index, unchanged. -/
def ArrayGetBangBorrowed (arguments : List Value) (memory : Memory.State) (result : Value)
    (finalMemory : Memory.State) : Prop :=
  ∃ default rest, arguments = default :: rest ∧ ArrayGetBorrowed rest memory result finalMemory

/-- The registry entry of
`lean_object * lean_array_get_borrowed(lean_object *, lean_object *, lean_object *)`, with the
rule `ArrayGetBangBorrowed` at every ghost. -/
def arrayGetBangBorrowedEntry : Entry where
  spec :=
    ⟨"lean_array_get_borrowed",
      [RuntimeHeaderClight.objectPointerType LP64ClightContext.context,
        RuntimeHeaderClight.objectPointerType LP64ClightContext.context,
        RuntimeHeaderClight.objectPointerType LP64ClightContext.context],
      RuntimeHeaderClight.objectPointerType LP64ClightContext.context⟩
  rule _ := ArrayGetBangBorrowed

/-- A model implementation of `lean_array_get_borrowed`: on a default value and the other
arguments it runs `arrayGetBorrowedModel` on the other arguments. -/
def arrayGetBangBorrowedModel (memory : Memory.State) : List Value → Option (Value × Memory.State)
  | _ :: rest => arrayGetBorrowedModel memory rest
  | [] => none

/-- **NON-VACUITY of `ArrayGetBangBorrowed`.** For every default value, on every array object
(`ArrayFields`) whose slots hold its `size` elements (`ArraySlots`) and every index below `size`,
the model implementation `arrayGetBangBorrowedModel` returns a result and a final memory, and the
rule admits them: `arrayGetBorrowed_model` on the other arguments. -/
theorem arrayGetBangBorrowed_model {memory : Memory.State} {default : Value} {block : Block}
    {size capacity index : Nat} {elements : List Value}
    (fields : ArrayFields memory block size capacity) (slots : ArraySlots memory block elements)
    (length : elements.length = size) (below : index < size) :
    ∃ result finalMemory,
      arrayGetBangBorrowedModel memory
          [default, .pointer block Offset.zero, .long (taggedWord index)] =
          some (result, finalMemory) ∧
        ArrayGetBangBorrowed [default, .pointer block Offset.zero, .long (taggedWord index)] memory
          result finalMemory :=
  let ⟨result, finalMemory, ran, admitted⟩ := arrayGetBorrowed_model fields slots length below
  ⟨result, finalMemory, ran, default, _, rfl, admitted⟩

/-! The contract row of `lean_array_get_borrowed`: the entry `arrayGetBangBorrowedEntry`, met by
`arrayGetBangBorrowedModel` (`arrayGetBangBorrowed_model`), for `Array.get!InternalBorrowed`. -/
attribute [contract_row "lean_array_get_borrowed" arrayGetBangBorrowed_model
  Array.get!InternalBorrowed] arrayGetBangBorrowedEntry

/-- The memory effect of `lean_inc(o)` (lean.h:748) on the object word `o`, by the two cases of
the runtime's `lean_inc` (`RefCountRuntimeLayer.Call.taggedInc` and `.heapInc`): a tagged scalar
word (`lean_is_scalar`) leaves the memory unchanged, and a pointer to offset 0 of a block runs
`lean_inc_ref_n(o, 1)` (`lean_inc_ref`, lean.h:734) on its `m_rc` field
(`RefCountRuntimeLayer.IncrementMemory`). -/
def IncrementWord (memory : Memory.State) (word : Value) (finalMemory : Memory.State) : Prop :=
  (∃ w : UInt64, word = .long w ∧ w % 2 = 1 ∧ finalMemory = memory) ∨
    ∃ block, word = .pointer block Offset.zero ∧
      RefCountRuntimeLayer.IncrementMemory memory block 1 finalMemory

/-- The calls of `lean_object * lean_array_fget(b_lean_obj_arg a, b_lean_obj_arg i)`
(lean.h:1108) and of `lean_object * lean_array_uget(b_lean_obj_arg a, size_t i)` (lean.h:1099)
that the contract admits, at the word `word` of the indices (`taggedWord`, `lean_box`, for
`lean_array_fget`, which unboxes it; `UInt64.ofNat` for `lean_array_uget`): `a` points to offset
0 of an array object of size `size` and capacity `capacity` (`ArrayFields`), `i` is the word of
an index below `size`; the result is the word of slot `index` of `m_data`
(`lean_array_get_core`) and the final memory is that of `lean_inc` on it (`IncrementWord`): the
caller owns the result. -/
def ArrayGetOwned (word : Nat → UInt64) (arguments : List Value) (memory : Memory.State)
    (result : Value) (finalMemory : Memory.State) : Prop :=
  ∃ block size capacity index, arguments = [.pointer block Offset.zero, .long (word index)] ∧
    ArrayFields memory block size capacity ∧ index < size ∧
    memory.load .int64 block ((arrayDataOffset + 8 * index : Nat) : Int) = some result ∧
    IncrementWord memory result finalMemory

/-- The registry entry of `lean_object * lean_array_fget(lean_object *, lean_object *)`, with the
rule `ArrayGetOwned taggedWord` at every ghost. -/
def arrayFgetEntry : Entry where
  spec :=
    ⟨"lean_array_fget",
      [RuntimeHeaderClight.objectPointerType LP64ClightContext.context,
        RuntimeHeaderClight.objectPointerType LP64ClightContext.context],
      RuntimeHeaderClight.objectPointerType LP64ClightContext.context⟩
  rule _ := ArrayGetOwned taggedWord

/-- The registry entry of `lean_object * lean_array_uget(lean_object *, size_t)`, with the rule
`ArrayGetOwned UInt64.ofNat` at every ghost. -/
def arrayUgetEntry : Entry where
  spec :=
    ⟨"lean_array_uget",
      [RuntimeHeaderClight.objectPointerType LP64ClightContext.context,
        ScalarClight.sizeType LP64ClightContext.context],
      RuntimeHeaderClight.objectPointerType LP64ClightContext.context⟩
  rule _ := ArrayGetOwned UInt64.ofNat

/-- A model implementation of `lean_array_fget` and `lean_array_uget` at the read-back `unword`
of the index words: on a pointer to an array and a word `w` it reads the slot at
`arrayDataOffset + 8 * unword w`; on a pointer slot it stores the count `incRefN rc 1` of the
`m_rc` field `rc` of its block (`lean_inc_ref`), on any other slot it leaves the memory
unchanged, and it returns the slot. -/
def arrayGetOwnedModel (unword : UInt64 → Nat) (memory : Memory.State) :
    List Value → Option (Value × Memory.State)
  | [.pointer block _, .long w] =>
      match memory.load .int64 block ((arrayDataOffset + 8 * unword w : Nat) : Int) with
      | some (.pointer element offset) =>
          (RefCountRuntimeLayer.countAt? memory element).bind fun rc =>
            (memory.store .int32 element 0
                (.int (CertiLean.Runtime.RcModel.incRefN rc 1).toUInt32)).map
              fun finalMemory => (.pointer element offset, finalMemory)
      | some result => some (result, memory)
      | none => none
  | _ => none

/-- **NON-VACUITY of `ArrayGetOwned`.** At every word `word` of the indices that `unword` reads
back below `Source.Model.bound` (`unboxed`), on every array object (`ArrayFields`) whose slots
hold its `size` elements (`ArraySlots`) and every index below `size` whose element is a tagged
scalar word or a pointer to offset 0 of a block with a readable and writable `m_rc` field, the
model implementation `arrayGetOwnedModel unword` returns a result and a final memory, and the
rule admits them. -/
theorem arrayGetOwned_model {word : Nat → UInt64} {unword : UInt64 → Nat}
    (unboxed : ∀ i, i < Source.Model.bound → unword (word i) = i) {memory : Memory.State}
    {block : Block} {size capacity index : Nat} {elements : List Value}
    (fields : ArrayFields memory block size capacity) (slots : ArraySlots memory block elements)
    (length : elements.length = size) (below : index < size)
    (object : (∃ w : UInt64, elements[index]? = some (.long w) ∧ w % 2 = 1) ∨
      ∃ element rc, elements[index]? = some (.pointer element Offset.zero) ∧
        DecRef.CountAt memory element Offset.zero rc ∧
        memory.validAccess .int32 element 0 .writable = true) :
    ∃ result finalMemory,
      arrayGetOwnedModel unword memory [.pointer block Offset.zero, .long (word index)] =
          some (result, finalMemory) ∧
        ArrayGetOwned word [.pointer block Offset.zero, .long (word index)] memory result
          finalMemory := by
  have small : index < Source.Model.bound := by
    obtain ⟨-, -, -, le, fits⟩ := fields
    have bound : Source.Model.bound = 2 ^ 63 := rfl
    have words : UInt64.size = 2 ^ 64 := rfl
    unfold arrayDataOffset at fits
    omega
  have inside : index < elements.length := length ▸ below
  have loaded := slots index inside
  rcases object with ⟨w, got, odd⟩ | ⟨element, rc, got, count, writable⟩
  · rw [List.getElem?_eq_getElem inside, Option.some.injEq] at got
    rw [got] at loaded
    refine ⟨.long w, memory, ?_, block, size, capacity, index, rfl, fields, below, loaded,
      Or.inl ⟨w, rfl, odd, rfl⟩⟩
    simp only [arrayGetOwnedModel, unboxed index small, loaded]
  · rw [List.getElem?_eq_getElem inside, Option.some.injEq] at got
    rw [got] at loaded
    obtain ⟨finalMemory, stored⟩ := DecRef.store_some
      (.int (CertiLean.Runtime.RcModel.incRefN rc 1).toUInt32) writable
    have counted : RefCountRuntimeLayer.countAt? memory element = some rc := by
      unfold RefCountRuntimeLayer.countAt?
      unfold DecRef.CountAt at count
      rw [count]
      simp
    refine ⟨.pointer element Offset.zero, finalMemory, ?_, block, size, capacity, index, rfl,
      fields, below, loaded, Or.inr ⟨element, rfl, rc, count, Or.inl stored⟩⟩
    simp only [arrayGetOwnedModel, unboxed index small, loaded, counted, stored, Option.bind_some,
      Option.map_some]

/-! The contract rows of `lean_array_fget` and `lean_array_uget`: the entries `arrayFgetEntry`
and `arrayUgetEntry`, met by `arrayGetOwnedModel` (`arrayGetOwned_model`), for
`Array.getInternal` and `Array.uget`. -/
attribute [contract_row "lean_array_fget" arrayGetOwned_model Array.getInternal] arrayFgetEntry
attribute [contract_row "lean_array_uget" arrayGetOwned_model Array.uget] arrayUgetEntry

/-- The calls of
`lean_object * lean_array_get(b_lean_obj_arg d, b_lean_obj_arg a, b_lean_obj_arg i)`
(lean.h:1118-1131) that the contract admits: `d` is any value and the calls on `a` and `i` are those
of `lean_array_fget` (`ArrayGetOwned taggedWord`). In bounds the C body is
`lean_array_uget(a, lean_unbox(i))`, which does not read `d`; a call out of bounds, which increments
the default value and panics, is outside the contract. -/
def ArrayGetBang (arguments : List Value) (memory : Memory.State) (result : Value)
    (finalMemory : Memory.State) : Prop :=
  ∃ default rest, arguments = default :: rest ∧
    ArrayGetOwned taggedWord rest memory result finalMemory

/-- The registry entry of
`lean_object * lean_array_get(lean_object *, lean_object *, lean_object *)`, with the rule
`ArrayGetBang` at every ghost. -/
def arrayGetBangEntry : Entry where
  spec :=
    ⟨"lean_array_get",
      [RuntimeHeaderClight.objectPointerType LP64ClightContext.context,
        RuntimeHeaderClight.objectPointerType LP64ClightContext.context,
        RuntimeHeaderClight.objectPointerType LP64ClightContext.context],
      RuntimeHeaderClight.objectPointerType LP64ClightContext.context⟩
  rule _ := ArrayGetBang

/-- A model implementation of `lean_array_get`: on a default value and the other arguments it runs
`arrayGetOwnedModel` on the other arguments, whose index word it unboxes (`lean_unbox`). -/
def arrayGetBangModel (memory : Memory.State) : List Value → Option (Value × Memory.State)
  | _ :: rest => arrayGetOwnedModel (·.toNat / 2) memory rest
  | [] => none

/-- **NON-VACUITY of `ArrayGetBang`.** For every default value, on every array object
(`ArrayFields`) whose slots hold its `size` elements (`ArraySlots`) and every index below `size`
whose element is a tagged scalar word or a pointer to offset 0 of a block with a readable and
writable `m_rc` field, the model implementation `arrayGetBangModel` returns a result and a final
memory, and the rule admits them: `arrayGetOwned_model` on the other arguments. -/
theorem arrayGetBang_model {memory : Memory.State} {default : Value} {block : Block}
    {size capacity index : Nat} {elements : List Value}
    (fields : ArrayFields memory block size capacity) (slots : ArraySlots memory block elements)
    (length : elements.length = size) (below : index < size)
    (object : (∃ w : UInt64, elements[index]? = some (.long w) ∧ w % 2 = 1) ∨
      ∃ element rc, elements[index]? = some (.pointer element Offset.zero) ∧
        DecRef.CountAt memory element Offset.zero rc ∧
        memory.validAccess .int32 element 0 .writable = true) :
    ∃ result finalMemory,
      arrayGetBangModel memory [default, .pointer block Offset.zero, .long (taggedWord index)] =
          some (result, finalMemory) ∧
        ArrayGetBang [default, .pointer block Offset.zero, .long (taggedWord index)] memory result
          finalMemory :=
  let ⟨result, finalMemory, ran, admitted⟩ :=
    arrayGetOwned_model (word := taggedWord) (unword := (·.toNat / 2))
      (fun index small => by
        show (taggedWord index).toNat / 2 = index
        rw [MpzGhost.taggedWord_toNat small]
        omega)
      fields slots length below object
  ⟨result, finalMemory, ran, default, _, rfl, admitted⟩

/-! The contract row of `lean_array_get`: the entry `arrayGetBangEntry`, met by
`arrayGetBangModel` (`arrayGetBang_model`), for `Array.get!Internal`. -/
attribute [contract_row "lean_array_get" arrayGetBang_model Array.get!Internal] arrayGetBangEntry

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
