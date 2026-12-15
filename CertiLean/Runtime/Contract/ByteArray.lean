/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.Contract
import CertiLean.Source.Claim.ArrayRep

/-!
# The contracts of `lean_byte_array_size` and `lean_byte_array_fget`

`ByteArray.size` is the extern `lean_byte_array_size` (lean.h:1290), `lean_box` of the size
`m_size` of a scalar array, and `ByteArray.get` is the extern `lean_byte_array_fget`
(lean.h:1306), the byte `lean_sarray_cptr(a)[lean_unbox(i)]` as a `uint8_t` (the proof that the
index is below the size is erased). Both are static inline functions of `lean.h` whose bodies the
LP64 header does not hold, so a program that calls them calls externals through their
prototypes. This module states both as one family of contracts, in the style of
`Contract.Entry`:

* `Source.Claim.byteArrayRep`: a list of bytes as a byte array object, the LP64 layout of
  `lean_sarray_object` with one-byte elements (lean.h:214-219): `m_size` at 8 and byte `i` of
  `m_data` at `arrayDataOffset + i`, readable as an unsigned 8-bit integer.
* `ByteArrayRead read`: on a byte array object of `bytes` and the scalar objects `lean_box(n)` of
  indices `n < 2 ^ 63` where `read bytes indices` is defined, the call returns
  `read bytes indices` and leaves the memory unchanged.
* `byteArrayReadEntry symbol resultType indexCount read`: the entry
  `resultType symbol(lean_object *, …)` with `indexCount` index parameters and that rule.
* `byteArrayReadModel read`, `byteArrayRead_model`: an implementation that meets every rule of
  the family, which reads `m_size` and the bytes of the object and applies `read` at the unboxed
  indices.
* `byteArraySizeRead`, `byteArraySizeEntry`: the member of `lean_byte_array_size`, the scalar
  object of the size at no index, for a size below `2 ^ 63` (`byteArraySizeRead_of_lt`).
* `byteArrayByteRead`, `byteArrayFgetEntry`: the member of `lean_byte_array_fget`, byte `n` as a
  `uint8_t` at an index `n` below the size, at every size of the array (`byteArrayByteRead_of_lt`).

## Not covered

`lean_byte_array_size` admits no call on `2 ^ 63` bytes or more (the size has no scalar object,
`byteArraySizeRead`). `lean_byte_array_fget` admits no call at an index at or past the size (the C
code reads past the bytes there; `ByteArray.get` takes a proof that the index is below the size,
so no compiled call reaches it) nor at an index that is not a scalar object (`ByteArrayRead`); its
array may have `2 ^ 63` bytes or more, since `byteArrayRep` bounds only the object size by `2 ^ 64`.
`byteArrayRep` leaves the header and `m_capacity` open, which neither function reads.
-/

namespace CertiLean.Source.Claim

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- The bytes `bytes` as a byte array object in memory (the LP64 layout of `lean_sarray_object`
with one-byte elements): a pointer to offset 0 of a block whose `m_size` at 8 is the number of
bytes, whose object size `arrayDataOffset + bytes.length` fits in 64 bits, and whose unsigned byte
at `arrayDataOffset + i` is byte `i` of `bytes`. -/
def byteArrayRep : MemRep (List UInt8) where
  holds memory bytes v := ∃ block, v = .pointer block Offset.zero ∧
    arrayDataOffset + bytes.length < UInt64.size ∧
    memory.load .int64 block 8 = some (.long (UInt64.ofNat bytes.length)) ∧
    ∀ (index : Nat) (byte : UInt8), bytes[index]? = some byte →
      memory.load .int8Unsigned block (Int.ofNat (arrayDataOffset + index)) =
        some (.int byte.toUInt32)
  functional := by
    rintro memory bytes bytes' v ⟨block, rfl, fits, size, data⟩ ⟨block', same, fits', size', data'⟩
    simp only [Value.pointer.injEq, and_true] at same
    subst block'
    rw [size] at size'
    have lengths : bytes.length = bytes'.length := by
      have := congrArg UInt64.toNat (Value.long.inj (Option.some.inj size'))
      unfold arrayDataOffset at fits fits'
      rwa [UInt64.toNat_ofNat_of_lt' (by omega), UInt64.toNat_ofNat_of_lt' (by omega)] at this
    refine List.ext_getElem lengths fun index h h' => ?_
    have read := data index _ (List.getElem?_eq_getElem h)
    rw [data' index _ (List.getElem?_eq_getElem h')] at read
    exact (UInt8.toUInt32_inj.mp (Value.int.inj (Option.some.inj read))).symm

end CertiLean.Source.Claim

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Source.Claim (arrayDataOffset byteArrayRep)

/--
The calls of a C function `T f(b_lean_obj_arg a, b_lean_obj_arg i₁, …)` that reads a byte array
at boxed indices, with the reading `read`, that the contract admits: the first argument is a byte
array object of `bytes` (`byteArrayRep`), the others the scalar objects `lean_box(n)` of indices
`n < 2 ^ 63`, and `read bytes indices` is the result. The memory is unchanged.
-/
def ByteArrayRead (read : List UInt8 → List Nat → Option Value) (arguments : List Value)
    (memory : Memory.State) (result : Value) (finalMemory : Memory.State) : Prop :=
  ∃ (x : Value) (bytes : List UInt8) (indices : List Nat),
    arguments = x :: indices.map (fun n => .long (taggedWord n)) ∧
    byteArrayRep.holds memory bytes x ∧ (∀ n ∈ indices, n < Source.Model.bound) ∧
    read bytes indices = some result ∧ finalMemory = memory

/-- The registry entry of `resultType symbol(lean_object *, …)` with `indexCount` index
parameters after the byte array, with the rule `ByteArrayRead read` at every ghost. -/
def byteArrayReadEntry (symbol : String) (resultType : Clight.CType) (indexCount : Nat)
    (read : List UInt8 → List Nat → Option Value) : Entry where
  spec :=
    ⟨symbol,
      List.replicate (indexCount + 1)
        (RuntimeHeaderClight.objectPointerType LP64ClightContext.context),
      resultType⟩
  rule _ := ByteArrayRead read

/-- The reading of `lean_byte_array_size`: at no index, the scalar object of the size, when the
size is below the bound of the scalar objects; nothing elsewhere. -/
def byteArraySizeRead (bytes : List UInt8) : List Nat → Option Value
  | [] => if bytes.length < Source.Model.bound then some (.long (taggedWord bytes.length)) else none
  | _ :: _ => none

/-- The reading of `lean_byte_array_fget`: at one index, the byte there as a `uint8_t` (the `int`
of its zero extension); nothing at an index at or past the size, nor at other index lists. -/
def byteArrayByteRead (bytes : List UInt8) : List Nat → Option Value
  | [n] => bytes[n]?.map fun byte => .int byte.toUInt32
  | _ => none

/-- The registry entry of `lean_byte_array_size`, the C function of `ByteArray.size`. -/
def byteArraySizeEntry : Entry :=
  byteArrayReadEntry "lean_byte_array_size"
    (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) 0 byteArraySizeRead

/-- The registry entry of `lean_byte_array_fget`, the C function of `ByteArray.get`. -/
def byteArrayFgetEntry : Entry :=
  byteArrayReadEntry "lean_byte_array_fget" ScalarClight.uint8Type 1 byteArrayByteRead

/-- At a size below the bound of the scalar objects, the reading of `lean_byte_array_size` is the
scalar object of the size. -/
theorem byteArraySizeRead_of_lt {bytes : List UInt8} (small : bytes.length < Source.Model.bound) :
    byteArraySizeRead bytes [] = some (.long (taggedWord bytes.length)) :=
  ite_eq_left small

/-- At an index below the size, the reading of `lean_byte_array_fget` is the byte there. -/
theorem byteArrayByteRead_of_lt {bytes : List UInt8} {n : Nat} (before : n < bytes.length) :
    byteArrayByteRead bytes [n] = some (.int bytes[n].toUInt32) := by
  simp only [byteArrayByteRead, List.getElem?_eq_getElem before, Option.map_some]

/-- The byte that an unsigned 8-bit load at `arrayDataOffset + index` of `block` reads, `0` where
the load reads no integer. -/
def loadedByte (memory : Memory.State) (block : Block) (index : Nat) : UInt8 :=
  match memory.load .int8Unsigned block (Int.ofNat (arrayDataOffset + index)) with
  | some (.int byte) => byte.toUInt8
  | _ => 0

/-- The index that the word of a scalar object holds (`lean_unbox`, the word divided by 2), `0`
for a value that is not a word. -/
def unboxedWord : Value → Nat
  | .long word => word.toNat / 2
  | _ => 0

/--
A model implementation of a reading `read` of byte arrays. On a pointer and words it reads the
size word `m_size` at offset 8 of the block and that many bytes from `arrayDataOffset`
(`loadedByte`), and returns `read` of those bytes at the unboxed words (`unboxedWord`).
-/
def byteArrayReadModel (read : List UInt8 → List Nat → Option Value) (memory : Memory.State) :
    List Value → Option Value
  | .pointer block _ :: positions =>
      match memory.load .int64 block 8 with
      | some (.long size) =>
          read ((List.range size.toNat).map (loadedByte memory block)) (positions.map unboxedWord)
      | _ => none
  | _ => none

/-- **NON-VACUITY of `ByteArrayRead`.** On every byte array object and every list of scalar
indices where `read` is defined, the model implementation `byteArrayReadModel read` returns a
result, and the rule admits that result with the memory unchanged (instances:
`byteArraySizeRead_of_lt`, `byteArrayByteRead_of_lt`). -/
theorem byteArrayRead_model (read : List UInt8 → List Nat → Option Value)
    {memory : Memory.State} {x : Value} {bytes : List UInt8} {indices : List Nat} {result : Value}
    (holds : byteArrayRep.holds memory bytes x) (small : ∀ n ∈ indices, n < Source.Model.bound)
    (reads : read bytes indices = some result) :
    ∃ result,
      byteArrayReadModel read memory (x :: indices.map fun n => .long (taggedWord n)) =
          some result ∧
        ByteArrayRead read (x :: indices.map fun n => .long (taggedWord n)) memory result
          memory := by
  refine ⟨result, ?_, x, bytes, indices, rfl, holds, small, reads, rfl⟩
  obtain ⟨block, rfl, fits, size, data⟩ := holds
  have count : (UInt64.ofNat bytes.length).toNat = bytes.length := by
    unfold arrayDataOffset at fits
    exact UInt64.toNat_ofNat_of_lt' (by omega)
  have stored : (List.range bytes.length).map (loadedByte memory block) = bytes := by
    refine List.ext_getElem (by simp) fun index h h' => ?_
    simp only [List.getElem_map, List.getElem_range, loadedByte,
      data index _ (List.getElem?_eq_getElem h'), UInt8.toUInt8_toUInt32]
  have unboxed : (indices.map fun n => Value.long (taggedWord n)).map unboxedWord = indices := by
    refine List.ext_getElem (by simp) fun index h h' => ?_
    simp only [List.getElem_map, unboxedWord,
      MpzGhost.taggedWord_toNat (small _ (List.getElem_mem h'))]
    omega
  simp only [byteArrayReadModel, size, count, stored, unboxed, reads]

/-! The contract rows of `lean_byte_array_size` and `lean_byte_array_fget`: the entries
`byteArraySizeEntry` and `byteArrayFgetEntry`, met by `byteArrayReadModel`
(`byteArrayRead_model`), for `ByteArray.size` and `ByteArray.get`. -/
attribute [contract_row "lean_byte_array_size" byteArrayRead_model ByteArray.size]
  byteArraySizeEntry

attribute [contract_row "lean_byte_array_fget" byteArrayRead_model ByteArray.get]
  byteArrayFgetEntry

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
