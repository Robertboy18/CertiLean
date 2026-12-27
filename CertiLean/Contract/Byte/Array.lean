/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Scalar.Array
public import CertiLean.Runtime.ByteHash

@[expose] public section

open CertiLean.Source.Model (ScalarKind ScalarIndex)

/-!
# The contracts of the byte array reads of `lean.h` and the runtime

`ByteArray.size` is the extern `lean_byte_array_size` (lean.h:1318), `lean_box` of the size
`m_size` of a scalar array, and `ByteArray.get` is the extern `lean_byte_array_fget`
(lean.h:1334), the byte `lean_sarray_cptr(a)[lean_unbox(i)]` as a `uint8_t` (the proof that the
index is below the size is erased). Both are static inline functions of `lean.h` whose bodies the
LP64 header does not hold, so a program that calls them calls externals through their
prototypes. `ByteArray.validateUTF8` is the extern `lean_string_validate_utf8`, a function of the
runtime library (not of `lean.h`) that returns whether the bytes are valid UTF-8 as a `uint8_t`;
its contract is that it returns the Lean definition `ByteArray.validateUTF8` of the bytes (a
trusted item of the runtime, like the other runtime contracts). `ByteArray.decEq` is the extern
`lean_sarray_dec_eq` (lean.h:1303), `lean_sarray_eq` of two scalar arrays as a `uint8_t`, and
`ByteArray.decidableLT` is the extern `lean_byte_array_dec_lt` (lean.h:1366), the runtime function
`lean_byte_array_lt` as a `uint8_t`: static inline functions of `lean.h` that the LP64 header does
not hold either. This module states the boxed reads of one array as one family of contracts and the
two reads of two arrays as a second one, in the style of `Contract.Entry`:

* `Source.Claim.byteArrayRep`: a list of bytes as a byte array object, the LP64 layout of
  `lean_sarray_object` with one-byte elements (lean.h:232-237): `m_size` at 8 and byte `i` of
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
* `byteArrayHashRead` uses the seed and byte length of Lean 4.37.0 `runtime/object.cpp`.
  The runtime contract specifies the result of `hash_str`. Lean's `ByteArray.hash` is opaque.
* `byteArrayValidRead`, `byteArrayValidateEntry`: the member of `lean_string_validate_utf8`, at no
  index `ByteArray.validateUTF8` of the bytes as a `uint8_t`, at every size of the array.
* `ByteArrayPairRead read`, `byteArrayPairEntry`: on two byte array objects of `bytes` and
  `bytes'` where `read bytes bytes'` is defined, the call `resultType symbol(lean_object *,
  lean_object *)` returns it and leaves the memory unchanged; `byteArrayPairReadModel read` and
  `byteArrayPairRead_model` are its model implementation (`byteArrayRep_loaded` reads an object).
* `byteArrayTestRead test`, `byteArrayDecEqEntry`, `byteArrayDecLtEntry`: the members of a Boolean
  test of two byte arrays as a `uint8_t`, at `lean_sarray_dec_eq` the equality and at
  `lean_byte_array_dec_lt` the order `<` of `ByteArray`, at every two arrays.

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
def byteArrayRep : MemRep (List UInt8) := ScalarKind.byte.rep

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
  ScalarArray.Read .byte .boxed read arguments memory result finalMemory

/-- The registry entry of `resultType symbol(lean_object *, …)` with `indexCount` index
parameters after the byte array, with the rule `ByteArrayRead read` at every ghost. -/
def byteArrayReadEntry (symbol : String) (resultType : Clight.CType) (indexCount : Nat)
    (read : List UInt8 → List Nat → Option Value) : Entry where
  spec := (ScalarArray.entry .byte .boxed symbol resultType indexCount read).spec
  rule _ := ByteArrayRead read

/-- The reading of `lean_byte_array_size`: at no index, the scalar object of the size, when the
size is below the bound of the scalar objects; nothing elsewhere. -/
def byteArraySizeRead (bytes : List UInt8) : List Nat → Option Value :=
  ScalarArray.size .byte .boxed bytes

/-- The reading of `lean_byte_array_fget`: at one index, the byte there as a `uint8_t` (the `int`
of its zero extension); nothing at an index at or past the size, nor at other index lists. -/
def byteArrayByteRead (bytes : List UInt8) : List Nat → Option Value :=
  ScalarArray.get .byte bytes

/-- Lean 4.37.0 `lean.h:1325-1333`. A tagged index at or past the size returns zero. -/
def byteArrayGetRead (bytes : List UInt8) : List Nat → Option Value
  | [i] => some (.int (bytes[i]?.getD 0).toUInt32)
  | _ => none

/-- `lean_byte_array_get` on tagged indices (Lean 4.37.0 `lean.h:1325-1333`). -/
def byteArrayGetEntry : Entry :=
  byteArrayReadEntry "lean_byte_array_get" ScalarClight.uint8Type 1 byteArrayGetRead

/-- The reading of `lean_string_validate_utf8`: at no index, whether the bytes are valid UTF-8
(`ByteArray.validateUTF8`, the Lean definition that the runtime function implements) as a `uint8_t`;
nothing at other index lists. -/
def byteArrayValidRead (bytes : List UInt8) : List Nat → Option Value
  | [] => some (.int (ByteArray.mk bytes.toArray).validateUTF8.toUInt8.toUInt32)
  | _ :: _ => none

/-- The registry entry of `lean_byte_array_size`, the C function of `ByteArray.size`. -/
def byteArraySizeEntry : Entry :=
  byteArrayReadEntry "lean_byte_array_size"
    (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) 0 byteArraySizeRead

/-- The registry entry of `lean_byte_array_fget`, the C function of `ByteArray.get`. -/
def byteArrayFgetEntry : Entry :=
  byteArrayReadEntry "lean_byte_array_fget" ScalarClight.uint8Type 1 byteArrayByteRead

/-- The registry entry of `lean_string_validate_utf8`, the C function of
`ByteArray.validateUTF8`. -/
def byteArrayValidateEntry : Entry :=
  byteArrayReadEntry "lean_string_validate_utf8" ScalarClight.uint8Type 0 byteArrayValidRead

/-- `lean_byte_array_hash` calls `hash_str` with seed 11 on the full byte array. The runtime
passes `lean_sarray_size` directly, including embedded and trailing zeros. -/
def byteArrayHashRead (bytes : List UInt8) : List Nat → Option Value
  | [] => some (.long (ToClight.stringHashBytes ⟨bytes.toArray⟩ 11))
  | _ :: _ => none

/-- The runtime consumes one borrowed byte array and returns a `uint64_t`. -/
def byteArrayHashEntry : Entry :=
  byteArrayReadEntry "lean_byte_array_hash" ScalarClight.uint64Type 0 byteArrayHashRead

/-- At a size below the bound of the scalar objects, the reading of `lean_byte_array_size` is the
scalar object of the size. -/
theorem byteArraySizeRead_of_lt {bytes : List UInt8} (small : bytes.length < Source.Model.bound) :
    byteArraySizeRead bytes [] = some (.long (taggedWord bytes.length)) :=
  ite_eq_left small

/-- At an index below the size, the reading of `lean_byte_array_fget` is the byte there. -/
theorem byteArrayByteRead_of_lt {bytes : List UInt8} {n : Nat} (before : n < bytes.length) :
    byteArrayByteRead bytes [n] = some (.int bytes[n].toUInt32) := by
  change bytes[n]?.map (fun x => Value.int x.toUInt32) = _
  rw [List.getElem?_eq_getElem before]
  rfl

/-- The byte that an unsigned 8-bit load at `arrayDataOffset + index` of `block` reads, `0` where
the load reads no integer. -/
def loadedByte (memory : Memory.State) (block : Block) (index : Nat) : UInt8 :=
  ScalarKind.byte.load memory block index

/-- A byte array object of `bytes` is a pointer to offset 0 of a block whose size word `m_size`
counts `bytes`, and whose loaded bytes (`loadedByte`) up to that count are `bytes`. -/
theorem byteArrayRep_loaded {memory : Memory.State} {bytes : List UInt8} {x : Value}
    (holds : byteArrayRep.holds memory bytes x) :
    ∃ block, x = .pointer block Offset.zero ∧ ∃ size : UInt64,
      memory.load .int64 block 8 = some (.long size) ∧
        (List.range size.toNat).map (loadedByte memory block) = bytes := by
  exact ScalarKind.rep_loaded (k := .byte) holds

/--
A model implementation of a reading `read` of byte arrays. On a pointer and words it reads the
size word `m_size` at offset 8 of the block and that many bytes from `arrayDataOffset`
(`loadedByte`), and returns `read` of those bytes at the unboxed words (`unboxedWord`).
-/
def byteArrayReadModel (read : List UInt8 → List Nat → Option Value) (memory : Memory.State) :
    List Value → Option Value :=
  ScalarArray.model .byte .boxed read memory

/-- **NON-VACUITY of `ByteArrayRead`.** On every byte array object and every list of scalar
indices where `read` is defined, the model implementation `byteArrayReadModel read` returns a
result, and the rule admits that result with the memory unchanged (instances:
`byteArraySizeRead_of_lt`, `byteArrayByteRead_of_lt`, and `byteArrayValidRead` at every bytes). -/
theorem byteArrayRead_model (read : List UInt8 → List Nat → Option Value)
    {memory : Memory.State} {x : Value} {bytes : List UInt8} {indices : List Nat} {result : Value}
    (holds : byteArrayRep.holds memory bytes x) (small : ∀ n ∈ indices, n < Source.Model.bound)
    (reads : read bytes indices = some result) :
    ∃ result,
      byteArrayReadModel read memory (x :: indices.map fun n => .long (taggedWord n)) =
          some result ∧
        ByteArrayRead read (x :: indices.map fun n => .long (taggedWord n)) memory result
          memory := by
  exact ⟨result, ScalarArray.read_model (k := .byte) (idx := .boxed) (read := read)
    (is := indices) holds small reads⟩

/--
The calls of a C function `T f(b_lean_obj_arg a, b_lean_obj_arg b)` that reads two byte arrays
with the reading `read`, that the contract admits: the arguments are byte array objects of `bytes`
and `bytes'` (`byteArrayRep`), and `read bytes bytes'` is the result. The memory is unchanged.
-/
def ByteArrayPairRead (read : List UInt8 → List UInt8 → Option Value) (arguments : List Value)
    (memory : Memory.State) (result : Value) (finalMemory : Memory.State) : Prop :=
  ∃ (x y : Value) (bytes bytes' : List UInt8), arguments = [x, y] ∧
    byteArrayRep.holds memory bytes x ∧ byteArrayRep.holds memory bytes' y ∧
    read bytes bytes' = some result ∧ finalMemory = memory

/-- The registry entry of `resultType symbol(lean_object *, lean_object *)`, with the rule
`ByteArrayPairRead read` at every ghost. -/
def byteArrayPairEntry (symbol : String) (resultType : Clight.CType)
    (read : List UInt8 → List UInt8 → Option Value) : Entry where
  spec :=
    ⟨symbol, List.replicate 2 (RuntimeHeaderClight.objectPointerType LP64ClightContext.context),
      resultType⟩
  rule _ := ByteArrayPairRead read

/-- The reading of a Boolean test `test` of two byte arrays: the test of the arrays of the two
lists of bytes as a `uint8_t` (the `int` of its zero extension), at every two lists. -/
def byteArrayTestRead (test : ByteArray → ByteArray → Bool) (bytes bytes' : List UInt8) :
    Option Value :=
  some (.int (test (ByteArray.mk bytes.toArray) (ByteArray.mk bytes'.toArray)).toUInt8.toUInt32)

/-- The registry entry of `lean_sarray_dec_eq`, the C function of `ByteArray.decEq`. -/
def byteArrayDecEqEntry : Entry :=
  byteArrayPairEntry "lean_sarray_dec_eq" ScalarClight.uint8Type
    (byteArrayTestRead fun a b => decide (a = b))

/-- The registry entry of `lean_byte_array_dec_lt`, the C function of `ByteArray.decidableLT`. -/
def byteArrayDecLtEntry : Entry :=
  byteArrayPairEntry "lean_byte_array_dec_lt" ScalarClight.uint8Type
    (byteArrayTestRead fun a b => decide (a < b))

/--
A model implementation of a reading `read` of two byte arrays. On two pointers it reads the size
words `m_size` at offset 8 of the two blocks and that many bytes of each from `arrayDataOffset`
(`loadedByte`), and returns `read` of the two lists of bytes.
-/
def byteArrayPairReadModel (read : List UInt8 → List UInt8 → Option Value)
    (memory : Memory.State) : List Value → Option Value
  | [.pointer block _, .pointer block' _] =>
      match memory.load .int64 block 8, memory.load .int64 block' 8 with
      | some (.long size), some (.long size') =>
          read ((List.range size.toNat).map (loadedByte memory block))
            ((List.range size'.toNat).map (loadedByte memory block'))
      | _, _ => none
  | _ => none

/-- **NON-VACUITY of `ByteArrayPairRead`.** On every two byte array objects where `read` is
defined, the model implementation `byteArrayPairReadModel read` returns a result, and the rule
admits that result with the memory unchanged (instances: `byteArrayTestRead` at every two arrays,
so `byteArrayDecEqEntry` and `byteArrayDecLtEntry` at every two byte array objects). -/
theorem byteArrayPairRead_model (read : List UInt8 → List UInt8 → Option Value)
    {memory : Memory.State} {x y : Value} {bytes bytes' : List UInt8} {result : Value}
    (holds : byteArrayRep.holds memory bytes x) (holds' : byteArrayRep.holds memory bytes' y)
    (reads : read bytes bytes' = some result) :
    ∃ result, byteArrayPairReadModel read memory [x, y] = some result ∧
      ByteArrayPairRead read [x, y] memory result memory := by
  refine ⟨result, ?_, x, y, bytes, bytes', rfl, holds, holds', reads, rfl⟩
  obtain ⟨block, rfl, size, sized, stored⟩ := byteArrayRep_loaded holds
  obtain ⟨block', rfl, size', sized', stored'⟩ := byteArrayRep_loaded holds'
  simp only [byteArrayPairReadModel, sized, sized', stored, stored', reads]

/-! The contract rows for `ByteArray.size`, `ByteArray.get!`, `ByteArray.get`, `ByteArray.validateUTF8`
and `ByteArray.hash` share the model `byteArrayReadModel` and its proof `byteArrayRead_model`. -/
attribute [contract_row "lean_byte_array_size" byteArrayRead_model ByteArray.size]
  byteArraySizeEntry

attribute [contract_row "lean_byte_array_get" byteArrayRead_model ByteArray.get!]
  byteArrayGetEntry

attribute [contract_row "lean_byte_array_fget" byteArrayRead_model ByteArray.get]
  byteArrayFgetEntry

attribute [contract_row "lean_string_validate_utf8" byteArrayRead_model ByteArray.validateUTF8]
  byteArrayValidateEntry

attribute [contract_row "lean_byte_array_hash" byteArrayRead_model ByteArray.hash]
  byteArrayHashEntry

/-! The contract rows of `lean_sarray_dec_eq` and `lean_byte_array_dec_lt`: the entries
`byteArrayDecEqEntry` and `byteArrayDecLtEntry`, met by `byteArrayPairReadModel`
(`byteArrayPairRead_model`), for `ByteArray.decEq` and `ByteArray.decidableLT`. -/
attribute [contract_row "lean_sarray_dec_eq" byteArrayPairRead_model ByteArray.decEq]
  byteArrayDecEqEntry

attribute [contract_row "lean_byte_array_dec_lt" byteArrayPairRead_model ByteArray.decidableLT]
  byteArrayDecLtEntry

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
