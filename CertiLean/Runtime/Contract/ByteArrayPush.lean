/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.Contract.ByteArray

/-!
# The contract of `lean_byte_array_push`

`ByteArray.push` is the extern `lean_byte_array_push` (declared at lean.h:1310), compiled C++ of
the runtime, outside `lean.h`, so this module states what it does as a contract, in the style of
`Contract.Entry`. The contract covers the branch that writes in place: on an exclusive byte array
(`m_rc = 1`, `lean_is_exclusive`) with a free byte (`m_size < m_capacity`), the runtime stores the
pushed byte at `m_data[m_size]`, increments `m_size` and returns the array itself.

* `byteArrayPushStores`: the two stores of the in-place branch, the byte `b` at
  `arrayDataOffset + m_size`, then `m_size = m_size + 1` at offset 8.
* `ByteArrayPushInPlace`: the rule, on a byte array object of `bytes` (`Source.Claim.byteArrayRep`)
  whose capacity word `m_capacity` (at offset 16) is above `bytes.length`, whose object of that
  capacity fits in 64 bits and whose `m_rc` is 1, and a byte `b` (a `uint8_t`, its zero extension
  as an `int`): the result is the array pointer and the final memory is the memory after
  `byteArrayPushStores`.
* `byteArrayPushEntry`: the entry `lean_object * lean_byte_array_push(lean_object *, uint8_t)`
  with that rule (the rule reads no MPZ object, so it ignores the ghost).
* `byteArrayRep_push`: the two stores on a byte array object of `bytes` leave a byte array object
  of `bytes ++ [b]`.
* `ByteArrayPushInPlace.result_rep`: **the meaning of the rule**: if the argument represents
  `bytes`, the result is the argument and represents `bytes ++ [b]` in the final memory.
* `byteArrayPushModel`, `byteArrayPush_model`: an implementation that meets the rule, the two
  stores after reading `m_size`, on every exclusive byte array with a free byte whose byte and size
  word are writable, at every byte.
* The contract row of `byteArrayPushEntry` for `ByteArray.push` (`@[contract_row]`).

## Not covered

The branches that copy a shared byte array (`m_rc` other than 1) or grow a full one
(`m_size = m_capacity`) are outside the contract: a call on such an array has no admitted result.
`byteArrayRep` leaves the header open; the rule reads `m_rc` and `m_capacity` itself.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Source.Claim (arrayDataOffset byteArrayRep)

/-- The `uint8_t` zero extension of a byte is its own `(uint8_t)` cast. -/
theorem cast_uint8 (b : UInt8) : Word32.cast .i8 .unsigned b.toUInt32 = b.toUInt32 := by
  have small := b.toNat_lt
  simp only [Word32.cast, Word32.ofBits, FixedWidth.zeroExtend]
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth] <;> omega

/-- The stores of the in-place branch of `lean_byte_array_push` on the byte array at `block` of
size `size`: the pushed byte `b` at offset `arrayDataOffset + size`, then `m_size = size + 1` at
offset 8. -/
def byteArrayPushStores (memory : Memory.State) (block : Block) (size : Nat) (b : UInt8) :
    Option Memory.State :=
  (memory.store .int8Unsigned block ((arrayDataOffset + size : Nat) : Int)
    (.int b.toUInt32)).bind fun filled =>
      filled.store .int64 block 8 (.long (UInt64.ofNat (size + 1)))

/--
The calls of `lean_obj_res lean_byte_array_push(lean_obj_arg a, uint8_t b)` that the contract
admits, the branch that writes in place: `a` points to offset 0 of a byte array object of `bytes`
(`byteArrayRep`) whose `m_capacity` (the `int64` at 16) is a capacity `capacity` above the size
`bytes.length`, with `arrayDataOffset + capacity < 2 ^ 64`, and whose `m_rc` (the `int32` at 0)
is 1, and `b` is the zero extension of a byte. The result is `a`, and the final memory is the
memory after `byteArrayPushStores`.
-/
def ByteArrayPushInPlace (arguments : List Value) (memory : Memory.State) (result : Value)
    (finalMemory : Memory.State) : Prop :=
  ∃ (block : Block) (bytes : List UInt8) (capacity : Nat) (b : UInt8),
    arguments = [.pointer block Offset.zero, .int b.toUInt32] ∧
    byteArrayRep.holds memory bytes (.pointer block Offset.zero) ∧
    memory.load .int64 block 16 = some (.long (UInt64.ofNat capacity)) ∧
    bytes.length < capacity ∧ arrayDataOffset + capacity < UInt64.size ∧
    memory.load .int32 block 0 = some (.int Word32.one) ∧
    byteArrayPushStores memory block bytes.length b = some finalMemory ∧
    result = .pointer block Offset.zero

/-- The registry entry of `lean_object * lean_byte_array_push(lean_object *, uint8_t)`, with the
rule `ByteArrayPushInPlace` at every ghost. -/
def byteArrayPushEntry : Entry where
  spec :=
    ⟨"lean_byte_array_push",
      [RuntimeHeaderClight.objectPointerType LP64ClightContext.context, ScalarClight.uint8Type],
      RuntimeHeaderClight.objectPointerType LP64ClightContext.context⟩
  rule _ := ByteArrayPushInPlace

/-- **The stores of a push keep a byte array object.** On a byte array object of `bytes` at
`block` whose object with one more byte fits in 64 bits, the stores `byteArrayPushStores` of a
byte `b` leave a byte array object of `bytes ++ [b]`: the size word is `bytes.length + 1`, the
bytes below `bytes.length` lie past the size word and before the stored byte, and byte
`bytes.length` is `b`. -/
theorem byteArrayRep_push {memory stored : Memory.State} {block : Block} {bytes : List UInt8}
    {b : UInt8} (holds : byteArrayRep.holds memory bytes (.pointer block Offset.zero))
    (fits : arrayDataOffset + (bytes.length + 1) < UInt64.size)
    (stores : byteArrayPushStores memory block bytes.length b = some stored) :
    byteArrayRep.holds stored (bytes ++ [b]) (.pointer block Offset.zero) := by
  obtain ⟨block', same, -, -, data⟩ := holds
  obtain rfl : block = block' := by simpa using same
  obtain ⟨filled, filledStore, finalStore⟩ : ∃ filled,
      memory.store .int8Unsigned block ((arrayDataOffset + bytes.length : Nat) : Int)
          (.int b.toUInt32) = some filled ∧
        filled.store .int64 block 8 (.long (UInt64.ofNat (bytes.length + 1))) = some stored := by
    simpa [byteArrayPushStores, Option.bind_eq_some_iff] using stores
  refine ⟨block, rfl, by simpa using fits, ?_, fun index byte found => ?_⟩
  · rw [Memory.State.load_store_same finalStore,
      Memory.decode_encode_of_canonical (type := .long .unsigned Clight.noAttr)
        (value := .long (UInt64.ofNat (bytes.length + 1))) (by rfl) trivial]
    simp
  · rw [Memory.State.load_store_other_same_block finalStore
      (Or.inl (by simp [Memory.chunkSize, arrayDataOffset] <;> omega))]
    by_cases old : index < bytes.length
    · rw [Memory.State.load_store_other_same_block filledStore
        (Or.inr (by simp [Memory.chunkSize]; omega))]
      rw [List.getElem?_append_left old] at found
      exact data index byte found
    · have bound := (List.getElem?_eq_some_iff.mp found).1
      simp only [List.length_append, List.length_singleton] at bound
      obtain rfl : index = bytes.length := by omega
      rw [List.getElem?_concat_length] at found
      obtain rfl := Option.some.inj found
      change filled.load .int8Unsigned block ((arrayDataOffset + bytes.length : Nat) : Int) = _
      rw [Memory.State.load_store_same filledStore,
        Memory.decode_encode_of_canonical (type := .int .i8 .unsigned Clight.noAttr)
          (chunk := .int8Unsigned) (value := .int b.toUInt32) (by rfl) (cast_uint8 b)]

namespace ByteArrayPushInPlace

variable {memory finalMemory : Memory.State} {result : Value}

/-- **A push represents the bytes with the pushed byte last.** If the array argument represents
`bytes` (`byteArrayRep`), the result of a call that pushes the byte `b` is the argument and
represents `bytes ++ [b]` in the final memory (`byteArrayRep_push`). -/
theorem result_rep {x : Value} {bytes : List UInt8} {b : UInt8}
    (call : ByteArrayPushInPlace [x, .int b.toUInt32] memory result finalMemory)
    (holds : byteArrayRep.holds memory bytes x) :
    result = x ∧ byteArrayRep.holds finalMemory (bytes ++ [b]) result := by
  obtain ⟨block, bytes', capacity, b', same, holds', -, room, fits, -, stores, rfl⟩ := call
  obtain ⟨rfl, byteEq⟩ : x = .pointer block Offset.zero ∧ b.toUInt32 = b'.toUInt32 := by
    simpa using same
  obtain rfl := UInt8.toUInt32_inj.mp byteEq
  obtain rfl := byteArrayRep.functional memory bytes bytes' _ holds holds'
  exact ⟨rfl, byteArrayRep_push holds' (by omega) stores⟩

end ByteArrayPushInPlace

/-- A model implementation of `lean_byte_array_push` on its in-place branch: on a pointer to a
byte array and a 32-bit word `w`, it reads `m_size` at offset 8 and performs the stores
`byteArrayPushStores` of the low byte of `w`; the result is the array pointer. -/
def byteArrayPushModel (memory : Memory.State) : List Value → Option (Value × Memory.State)
  | [.pointer block offset, .int w] =>
      match memory.load .int64 block 8 with
      | some (.long size) =>
          (byteArrayPushStores memory block size.toNat w.toUInt8).map fun final =>
            (.pointer block offset, final)
      | _ => none
  | _ => none

/-- **NON-VACUITY of `ByteArrayPushInPlace`.** On every byte array object of `bytes` at `block`
with `m_rc = 1` whose capacity word is a capacity above `bytes.length` whose object fits in 64
bits, and whose byte `bytes.length` and size word are writable, at every byte `b`, the model
implementation `byteArrayPushModel` returns a result and a final memory, and the rule admits
them. -/
theorem byteArrayPush_model {memory : Memory.State} {block : Block} {bytes : List UInt8}
    {capacity : Nat} {b : UInt8}
    (holds : byteArrayRep.holds memory bytes (.pointer block Offset.zero))
    (capacityRead : memory.load .int64 block 16 = some (.long (UInt64.ofNat capacity)))
    (room : bytes.length < capacity) (fits : arrayDataOffset + capacity < UInt64.size)
    (exclusive : memory.load .int32 block 0 = some (.int Word32.one))
    (byteWritable : memory.validAccess .int8Unsigned block
      ((arrayDataOffset + bytes.length : Nat) : Int) .writable = true)
    (sizeWritable : memory.validAccess .int64 block 8 .writable = true) :
    ∃ result finalMemory,
      byteArrayPushModel memory [.pointer block Offset.zero, .int b.toUInt32] =
          some (result, finalMemory) ∧
        ByteArrayPushInPlace [.pointer block Offset.zero, .int b.toUInt32] memory result
          finalMemory := by
  obtain ⟨filled, filledStore⟩ := Memory.State.store_exists_of_validAccess memory .int8Unsigned
    block _ (.int b.toUInt32) byteWritable
  have filledWritable : filled.validAccess .int64 block 8 .writable = true := by
    rw [Memory.State.validAccess_store filledStore]
    exact sizeWritable
  obtain ⟨final, finalStore⟩ := Memory.State.store_exists_of_validAccess filled .int64 block 8
    (.long (UInt64.ofNat (bytes.length + 1))) filledWritable
  have stores : byteArrayPushStores memory block bytes.length b = some final := by
    rw [byteArrayPushStores, filledStore]
    exact finalStore
  have holds' := holds
  obtain ⟨block', same, size, sizeRead, -⟩ := holds'
  obtain rfl : block = block' := by simpa using same
  have sized : (UInt64.ofNat bytes.length).toNat = bytes.length := by
    unfold arrayDataOffset at size
    exact UInt64.toNat_ofNat_of_lt' (by omega)
  refine ⟨.pointer block Offset.zero, final, ?_,
    block, bytes, capacity, b, rfl, holds, capacityRead, room, fits, exclusive, stores, rfl⟩
  simp [byteArrayPushModel, sizeRead, sized, UInt8.toUInt8_toUInt32, stores]

/-! The contract row of `lean_byte_array_push`: the entry `byteArrayPushEntry`, met by
`byteArrayPushModel` (`byteArrayPush_model`), for `ByteArray.push`. -/
attribute [contract_row "lean_byte_array_push" byteArrayPush_model ByteArray.push]
  byteArrayPushEntry

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
