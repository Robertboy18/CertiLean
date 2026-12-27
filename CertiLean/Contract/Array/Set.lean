/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Array.Get

/-!
# The contracts of `lean_array_fset` and `lean_array_uset`

`Array.set` is `lean_array_fset` (lean.h:1177), a static inline function of `lean.h` whose body the
LP64 header does not hold, so a program that calls it through its prototype calls an external. It is
`lean_array_uset(a, lean_unbox(i), v)` (lean.h:1169): it makes the array exclusive
(`lean_ensure_exclusive_array`, lean.h:1153), releases the old element of slot `i` (`lean_dec`),
stores `v` there and returns the array. This module states its calls as a contract, in the style of
`Contract.Entry`, on the branch that writes in place and releases nothing: on an exclusive array
(`m_rc = 1`) whose slot `i` holds a scalar object (`lean_dec` of a scalar does nothing), the call
stores `v` into slot `i` and returns the array itself. A shared array (copied by the runtime) or an
old element that is a pointer (whose count the call decrements) is outside the contract: such a call
has no admitted result. `Array.uset` is `lean_array_uset` itself, the same store at the
`size_t` index `i` (no boxing), so both are one contract at the word of the index.

* `ArraySetInPlace word`: the calls that the contract admits when the index `index` is passed as
  the word `word index` (`taggedWord` for `lean_array_fset`, `UInt64.ofNat` for
  `lean_array_uset`).
* `arraySetEntry`, `arrayUsetEntry`: the registry entries of
  `lean_object * lean_array_fset(lean_object *, lean_object *, lean_object *)` and
  `lean_object * lean_array_uset(lean_object *, size_t, lean_object *)`.
* `ArraySetInPlace.after`: the array after a call: its fields, `m_rc`, access, the other slots
  kept and the new value in slot `i`, at every word that some `unword` reads back.
* `arraySetModel`, `arraySet_model`: a model implementation that stores the value at
  `arrayDataOffset + 8 * unword w` for the word `w` (`w / 2` for `lean_array_fset`, `w` for
  `lean_array_uset`), and its non-vacuity: on every exclusive array object with a writable slot
  below its size that holds a scalar object, and every value of type `lean_object *`, the model
  returns a result that the rule admits.
* The contract rows of `arraySetEntry` for `Array.set` and of `arrayUsetEntry` for `Array.uset`
  (`@[contract_row]`), from which the table of the `Array` calls is generated.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Source.Claim (ArrayFields arrayDataOffset)

/-- The calls of an in-place store into an array whose index `index` is passed as the word
`word index` that the contract admits: those of
`lean_object * lean_array_fset(lean_obj_arg a, b_lean_obj_arg i, lean_obj_arg v)` at
`word := taggedWord` (the scalar object of the index, `lean_box`) and those of
`lean_object * lean_array_uset(lean_obj_arg a, size_t i, lean_obj_arg v)` at
`word := UInt64.ofNat` (the index itself), on the branch that writes in place: `a` points to
offset 0 of an array object of size `size` and capacity `capacity` (`ArrayFields`) whose `m_rc`
(the `int32` at 0) is 1, `i` is the word of an index below `size` whose slot holds a scalar
object, and `v` is a value of type `lean_object *`. The result is `a`, and the final memory is the
memory after the store of `v` into slot `index`. -/
def ArraySetInPlace (word : Nat → UInt64) (arguments : List Value) (memory : Memory.State)
    (result : Value) (finalMemory : Memory.State) : Prop :=
  ∃ block size capacity index old x,
    arguments = [.pointer block Offset.zero, .long (word index), x] ∧
    ArrayFields memory block size capacity ∧ index < size ∧
    memory.load .int32 block 0 = some (.int Word32.one) ∧
    memory.load .int64 block ((arrayDataOffset + 8 * index : Nat) : Int) =
      some (.long (taggedWord old)) ∧
    Scalar.CanonicalFor (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) x ∧
    memory.store .int64 block ((arrayDataOffset + 8 * index : Nat) : Int) x = some finalMemory ∧
    result = .pointer block Offset.zero

/-- The registry entry of
`lean_object * lean_array_fset(lean_object *, lean_object *, lean_object *)`, with the rule
`ArraySetInPlace taggedWord` at every ghost. -/
def arraySetEntry : Entry where
  spec :=
    ⟨"lean_array_fset",
      [RuntimeHeaderClight.objectPointerType LP64ClightContext.context,
        RuntimeHeaderClight.objectPointerType LP64ClightContext.context,
        RuntimeHeaderClight.objectPointerType LP64ClightContext.context],
      RuntimeHeaderClight.objectPointerType LP64ClightContext.context⟩
  rule _ := ArraySetInPlace taggedWord

/-- The registry entry of `lean_object * lean_array_uset(lean_object *, size_t, lean_object *)`,
with the rule `ArraySetInPlace UInt64.ofNat` at every ghost. -/
def arrayUsetEntry : Entry where
  spec :=
    ⟨"lean_array_uset",
      [RuntimeHeaderClight.objectPointerType LP64ClightContext.context,
        ScalarClight.sizeType LP64ClightContext.context,
        RuntimeHeaderClight.objectPointerType LP64ClightContext.context],
      RuntimeHeaderClight.objectPointerType LP64ClightContext.context⟩
  rule _ := ArraySetInPlace UInt64.ofNat

/-- **The array after a call.** At every word `word` of the indices that `unword` reads back below
`Source.Model.bound`, on the array at `block` of size `size` and capacity `capacity` and an index
below the size, the call returns the array and leaves an array of the same size and capacity whose
slots other than `index` are kept and whose slot `index` holds the stored value; `m_rc` and every
access permission of the block are kept, and every other block agrees. -/
theorem ArraySetInPlace.after {word : Nat → UInt64} {unword : UInt64 → Nat}
    (unboxed : ∀ i, i < Source.Model.bound → unword (word i) = i)
    {memory finalMemory : Memory.State} {result : Value} {block : Block}
    {index : Nat} {x : Value} {size capacity : Nat}
    (call : ArraySetInPlace word [.pointer block Offset.zero, .long (word index), x] memory result
      finalMemory)
    (fields : ArrayFields memory block size capacity) (below : index < size) :
    result = .pointer block Offset.zero ∧ ArrayFields finalMemory block size capacity ∧
      finalMemory.load .int32 block 0 = memory.load .int32 block 0 ∧
      (∀ chunk offset permission, finalMemory.validAccess chunk block offset permission =
        memory.validAccess chunk block offset permission) ∧
      (∀ j, j ≠ index → finalMemory.load .int64 block ((arrayDataOffset + 8 * j : Nat) : Int) =
        memory.load .int64 block ((arrayDataOffset + 8 * j : Nat) : Int)) ∧
      finalMemory.load .int64 block ((arrayDataOffset + 8 * index : Nat) : Int) = some x ∧
      finalMemory.nextBlock = memory.nextBlock ∧
      ∀ other, other ≠ block → memory.AgreesAt finalMemory other := by
  obtain ⟨block', size', capacity', index', -, x', same, fields', below', -, -, canonical, store,
    rfl⟩ := call
  obtain ⟨rfl, tagged, rfl⟩ : block = block' ∧ word index = word index' ∧ x = x' := by
    simpa using same
  obtain rfl := fields.size_eq fields'
  obtain rfl := fields.capacity_eq fields'
  have small : index' < Source.Model.bound := by
    obtain ⟨-, -, -, le, fits⟩ := fields
    have bound : Source.Model.bound = 2 ^ 63 := rfl
    have words : UInt64.size = 2 ^ 64 := rfl
    unfold arrayDataOffset at fits
    omega
  have smallIndex : index < Source.Model.bound := by
    obtain ⟨-, -, -, le, fits⟩ := fields
    have bound : Source.Model.bound = 2 ^ 63 := rfl
    have words : UInt64.size = 2 ^ 64 := rfl
    unfold arrayDataOffset at fits
    omega
  obtain rfl : index = index' := by
    have := congrArg unword tagged
    rwa [unboxed index smallIndex, unboxed index' small] at this
  obtain ⟨⟨carrier, headed⟩, sized, held, le, fits⟩ := fields
  have kept : ∀ (chunk : Clight.MemoryChunk) (offset : Int),
      offset + Int.ofNat (Memory.chunkSize chunk) ≤ 24 →
        finalMemory.load chunk block offset = memory.load chunk block offset := by
    intro chunk offset below
    exact Memory.State.load_store_other_same_block store
      (Or.inr (by simp [arrayDataOffset] at below ⊢; omega))
  refine ⟨rfl, ⟨⟨carrier, ?_⟩, ?_, ?_, le, fits⟩, kept .int32 0 (by simp [Memory.chunkSize]),
    fun chunk offset permission => Memory.State.validAccess_store store _ _ _ _, fun j ne => ?_, ?_,
    Memory.State.nextBlock_store store, fun other ne => Memory.State.store_agreesAt_of_ne ne store⟩
  · rw [kept .int32 4 (by simp [Memory.chunkSize])]
    exact headed
  · rw [kept .int64 8 (by simp [Memory.chunkSize])]
    exact sized
  · rw [kept .int64 16 (by simp [Memory.chunkSize])]
    exact held
  · rcases Nat.lt_or_gt_of_ne ne with lower | higher
    · exact Memory.State.load_store_other_same_block store
        (Or.inr (by simp [Memory.chunkSize]; omega))
    · exact Memory.State.load_store_other_same_block store
        (Or.inl (by simp [Memory.chunkSize]; omega))
  · rw [Memory.State.load_store_same store, Memory.decode_encode_of_canonical (by rfl) canonical]

/-- A model implementation of an in-place store into an array whose index word `w` the function
`unword` reads back (`w / 2`, `lean_unbox`, for `lean_array_fset`; `w` for `lean_array_uset`):
on a pointer to an array, a word and a value, it stores the value at
`arrayDataOffset + 8 * unword w`; the result is the array pointer. -/
def arraySetModel (unword : UInt64 → Nat) (memory : Memory.State) :
    List Value → Option (Value × Memory.State)
  | [.pointer block offset, .long w, x] =>
      (memory.store .int64 block ((arrayDataOffset + 8 * unword w : Nat) : Int) x).map
        fun final => (.pointer block offset, final)
  | _ => none

/-- **NON-VACUITY of `ArraySetInPlace`.** At every word `word` of the indices that `unword` reads
back below `Source.Model.bound`, on every exclusive array object (`ArrayFields`, `m_rc = 1`) and
every index below its size whose slot is writable and holds a scalar object, and every value of
type `lean_object *`, the model implementation `arraySetModel unword` returns a result and a final
memory, and the rule admits them. -/
theorem arraySet_model {word : Nat → UInt64} {unword : UInt64 → Nat}
    (unboxed : ∀ i, i < Source.Model.bound → unword (word i) = i)
    {memory : Memory.State} {block : Block} {size capacity index old : Nat}
    {x : Value} (fields : ArrayFields memory block size capacity) (below : index < size)
    (exclusive : memory.load .int32 block 0 = some (.int Word32.one))
    (scalar : memory.load .int64 block ((arrayDataOffset + 8 * index : Nat) : Int) =
      some (.long (taggedWord old)))
    (canonical :
      Scalar.CanonicalFor (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) x)
    (slotWritable :
      memory.validAccess .int64 block ((arrayDataOffset + 8 * index : Nat) : Int) .writable =
        true) :
    ∃ result finalMemory,
      arraySetModel unword memory [.pointer block Offset.zero, .long (word index), x] =
          some (result, finalMemory) ∧
        ArraySetInPlace word [.pointer block Offset.zero, .long (word index), x] memory result
          finalMemory := by
  have small : index < Source.Model.bound := by
    obtain ⟨-, -, -, le, fits⟩ := fields
    have bound : Source.Model.bound = 2 ^ 63 := rfl
    have words : UInt64.size = 2 ^ 64 := rfl
    unfold arrayDataOffset at fits
    omega
  have unboxedIndex : unword (word index) = index := unboxed index small
  obtain ⟨final, store⟩ := Memory.State.store_exists_of_validAccess memory .int64 block _ x
    slotWritable
  refine ⟨.pointer block Offset.zero, final, ?_, block, size, capacity, index, old, x, rfl, fields,
    below, exclusive, scalar, canonical, store, rfl⟩
  simp only [arraySetModel, unboxedIndex, store, Option.map_some]

/-! The contract rows of `lean_array_fset` and `lean_array_uset`: the entries `arraySetEntry` and
`arrayUsetEntry`, met by `arraySetModel` (`arraySet_model`), for `Array.set` and `Array.uset`. -/
attribute [contract_row "lean_array_fset" arraySet_model Array.set] arraySetEntry

attribute [contract_row "lean_array_uset" arraySet_model Array.uset] arrayUsetEntry

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
