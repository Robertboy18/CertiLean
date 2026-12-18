/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.Contract.ByteArray

/-!
# The contracts of the byte array reads

* The contract rows of `ByteArray.size`, `ByteArray.get` and `ByteArray.validateUTF8` give their
  entries (`contract_rows%`), with the C functions and the parameters of their signatures.
* The readings of the three members on the bytes `[7, 200, 3]`: the scalar object of the size at
  no index, the byte at an index below the size, nothing past it, and `0` for the validity (`200`
  starts a two-byte sequence that `3` does not continue); on the bytes `[1, 2, 3]` the validity is
  `1`.
* The contract rows of `ByteArray.decEq` and `ByteArray.decidableLT` give the entries of
  `lean_sarray_dec_eq` and `lean_byte_array_dec_lt`, with two parameters; their readings return
  the equality and the order of the bytes as a `uint8_t` (`[1, 2]` is below `[1, 3]` and below
  `[1, 2, 0]`, and not below itself).
-/

namespace CertiLeanTest.Runtime.ByteArrayContract

open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

example : contract_rows% [ByteArray.size] = [Contract.byteArraySizeEntry] := rfl

example : contract_rows% [ByteArray.get] = [Contract.byteArrayFgetEntry] := rfl

example : contract_rows% [ByteArray.validateUTF8] = [Contract.byteArrayValidateEntry] := rfl

example : contract_rows% [ByteArray.size, ByteArray.get, ByteArray.validateUTF8] =
    [Contract.byteArrayFgetEntry, Contract.byteArraySizeEntry, Contract.byteArrayValidateEntry] :=
  rfl

example : Contract.byteArraySizeEntry.spec.name = "lean_byte_array_size" ∧
    Contract.byteArraySizeEntry.spec.arguments.length = 1 := ⟨rfl, rfl⟩

example : Contract.byteArrayFgetEntry.spec.name = "lean_byte_array_fget" ∧
    Contract.byteArrayFgetEntry.spec.arguments.length = 2 := ⟨rfl, rfl⟩

example : Contract.byteArrayValidateEntry.spec.name = "lean_string_validate_utf8" ∧
    Contract.byteArrayValidateEntry.spec.arguments.length = 1 := ⟨rfl, rfl⟩

example : Contract.byteArraySizeRead [7, 200, 3] [] = some (.long (taggedWord 3)) :=
  Contract.byteArraySizeRead_of_lt (by decide)

example : Contract.byteArrayByteRead [7, 200, 3] [1] = some (.int 200) :=
  Contract.byteArrayByteRead_of_lt (by decide)

example : Contract.byteArrayByteRead [7, 200, 3] [3] = none := rfl

example : Contract.byteArraySizeRead [7, 200, 3] [0] = none := rfl

example : Contract.byteArrayValidRead [7, 200, 3] [] = some (.int 0) := by
  rw [Contract.byteArrayValidRead,
    show (ByteArray.mk [7, 200, 3].toArray).validateUTF8 = false by decide +kernel]
  rfl

example : Contract.byteArrayValidRead [1, 2, 3] [] = some (.int 1) := by
  rw [Contract.byteArrayValidRead,
    show (ByteArray.mk [1, 2, 3].toArray).validateUTF8 = true by decide +kernel]
  rfl

example : Contract.byteArrayValidRead [1, 2, 3] [0] = none := rfl

example : contract_rows% [ByteArray.decEq, ByteArray.decidableLT] =
    [Contract.byteArrayDecEqEntry, Contract.byteArrayDecLtEntry] :=
  rfl

example : Contract.byteArrayDecEqEntry.spec.name = "lean_sarray_dec_eq" ∧
    Contract.byteArrayDecEqEntry.spec.arguments.length = 2 := ⟨rfl, rfl⟩

example : Contract.byteArrayDecLtEntry.spec.name = "lean_byte_array_dec_lt" ∧
    Contract.byteArrayDecLtEntry.spec.arguments.length = 2 := ⟨rfl, rfl⟩

example : Contract.byteArrayTestRead (fun a b => decide (a = b)) [1, 2] [1, 2] = some (.int 1) := by
  rw [Contract.byteArrayTestRead,
    show decide (ByteArray.mk [1, 2].toArray = ByteArray.mk [1, 2].toArray) = true by
      decide +kernel]
  rfl

example : Contract.byteArrayTestRead (fun a b => decide (a = b)) [1, 2] [1, 3] = some (.int 0) := by
  rw [Contract.byteArrayTestRead,
    show decide (ByteArray.mk [1, 2].toArray = ByteArray.mk [1, 3].toArray) = false by
      decide +kernel]
  rfl

example : Contract.byteArrayTestRead (fun a b => decide (a < b)) [1, 2] [1, 3] = some (.int 1) := by
  rw [Contract.byteArrayTestRead,
    show decide (ByteArray.mk [1, 2].toArray < ByteArray.mk [1, 3].toArray) = true by
      decide +kernel]
  rfl

example :
    Contract.byteArrayTestRead (fun a b => decide (a < b)) [1, 2] [1, 2, 0] = some (.int 1) := by
  rw [Contract.byteArrayTestRead,
    show decide (ByteArray.mk [1, 2].toArray < ByteArray.mk [1, 2, 0].toArray) = true by
      decide +kernel]
  rfl

example : Contract.byteArrayTestRead (fun a b => decide (a < b)) [1, 2] [1, 2] = some (.int 0) := by
  rw [Contract.byteArrayTestRead,
    show decide (ByteArray.mk [1, 2].toArray < ByteArray.mk [1, 2].toArray) = false by
      decide +kernel]
  rfl

end CertiLeanTest.Runtime.ByteArrayContract
