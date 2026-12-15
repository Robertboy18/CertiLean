/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.Contract.ByteArray

/-!
# The contracts of `lean_byte_array_size` and `lean_byte_array_fget`

* The contract rows of `ByteArray.size` and `ByteArray.get` give their entries
  (`contract_rows%`), with the C functions and the parameters of their signatures.
* The readings of the two members on the bytes `[7, 200, 3]`: the scalar object of the size at no
  index, the byte at an index below the size, nothing past it.
-/

namespace CertiLeanTest.Runtime.ByteArrayContract

open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

example : contract_rows% [ByteArray.size] = [Contract.byteArraySizeEntry] := rfl

example : contract_rows% [ByteArray.get] = [Contract.byteArrayFgetEntry] := rfl

example : contract_rows% [ByteArray.size, ByteArray.get] =
    [Contract.byteArrayFgetEntry, Contract.byteArraySizeEntry] := rfl

example : Contract.byteArraySizeEntry.spec.name = "lean_byte_array_size" ∧
    Contract.byteArraySizeEntry.spec.arguments.length = 1 := ⟨rfl, rfl⟩

example : Contract.byteArrayFgetEntry.spec.name = "lean_byte_array_fget" ∧
    Contract.byteArrayFgetEntry.spec.arguments.length = 2 := ⟨rfl, rfl⟩

example : Contract.byteArraySizeRead [7, 200, 3] [] = some (.long (taggedWord 3)) :=
  Contract.byteArraySizeRead_of_lt (by decide)

example : Contract.byteArrayByteRead [7, 200, 3] [1] = some (.int 200) :=
  Contract.byteArrayByteRead_of_lt (by decide)

example : Contract.byteArrayByteRead [7, 200, 3] [3] = none := rfl

example : Contract.byteArraySizeRead [7, 200, 3] [0] = none := rfl

end CertiLeanTest.Runtime.ByteArrayContract
