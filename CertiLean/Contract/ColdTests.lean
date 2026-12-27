/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Big.Word
public import CertiLean.Contract.Byte.Array
public import CertiLean.Contract.String.Byte

/-!
# The contracts of three tests of the runtime library

Three `static inline` functions of `lean.h` answer a test with a function of the runtime library,
which is compiled C++ (`src/runtime/object.cpp`) and has no body in the header:

* `byteArrayEqColdEntry`: `lean_sarray_dec_eq` (`ByteArray.decEq`) calls `lean_sarray_eq_cold` on
  two scalar arrays of the same size. The function compares `m_size` elements of the size that the
  header of the first array gives, so the contract is about two byte arrays of the same size of
  which the first has elements of one byte in its header (`OneByteElements`). The result is the
  equality of their bytes.
* `stringLtEntry`: `lean_string_dec_lt` (`String.decidableLT`) returns `lean_string_lt`, the order
  of the UTF-8 bytes of two strings, which is the order `<` of `String`.
* `bigNonnegEntry`: `lean_int_dec_nonneg` (`Int.decNonneg`) calls `lean_int_big_nonneg` on a big
  integer. The result is whether the integer is at least 0.

None of the three changes the memory, and each borrows its arguments. Each contract has a model
that meets it: `byteArrayEqCold_model`, `stringLt_model` and `bigNonneg_rule`.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Source.Claim (byteArrayRep stringObjectRep)

/-- The C type of an object. -/
local notation "objectPointer" => RuntimeHeaderClight.objectPointerType LP64ClightContext.context

/-! ## The equality of two byte arrays -/

/-- The elements of the scalar array at `x` have one byte: `lean_sarray_elem_size(x)`
(lean.h:1250-1253), the byte `m_other` of the header without the mark of a linear object, is 1. -/
def OneByteElements (memory : Memory.State) (x : Value) : Prop :=
  ∃ block word, x = .pointer block Offset.zero ∧ memory.load .int32 block 4 = some (.int word) ∧
    Memory.extractBitfield .i32 .unsigned 16 8 word &&& ~~~128 = 1

/-- The calls of `bool lean_sarray_eq_cold(b_lean_obj_arg a1, b_lean_obj_arg a2)` that the contract
admits: two byte arrays of the same size, the first with elements of one byte. The result is the C
`bool` of the equality of their bytes, and the memory is unchanged. -/
def ByteArrayEqCold (arguments : List Value) (memory : Memory.State) (result : Value)
    (finalMemory : Memory.State) : Prop :=
  ∃ x y bytes bytes', arguments = [x, y] ∧ byteArrayRep.holds memory bytes x ∧
    byteArrayRep.holds memory bytes' y ∧ OneByteElements memory x ∧
    bytes.length = bytes'.length ∧ result = Scalar.valueOfBool (decide (bytes = bytes')) ∧
    finalMemory = memory

/-- The registry entry of `lean_sarray_eq_cold`. -/
def byteArrayEqColdEntry : Entry where
  spec := ⟨"lean_sarray_eq_cold", [objectPointer, objectPointer], ScalarClight.boolType⟩
  rule _ := ByteArrayEqCold

/-- **Every pair of byte arrays of the same size has a result**, that of the model which reads the
bytes of both (`byteArrayPairReadModel`) and compares them. -/
theorem byteArrayEqCold_model {memory : Memory.State} {x y : Value} {bytes bytes' : List UInt8}
    (holds : byteArrayRep.holds memory bytes x) (holds' : byteArrayRep.holds memory bytes' y)
    (one : OneByteElements memory x) (size : bytes.length = bytes'.length) :
    ∃ result,
      byteArrayPairReadModel (fun b b' => some (Scalar.valueOfBool (decide (b = b')))) memory
        [x, y] = some result ∧ ByteArrayEqCold [x, y] memory result memory := by
  obtain ⟨result, model, _⟩ := byteArrayPairRead_model
    (fun b b' => some (Scalar.valueOfBool (decide (b = b')))) holds holds' rfl
  refine ⟨_, ?_, x, y, bytes, bytes', rfl, holds, holds', one, size, rfl, rfl⟩
  obtain ⟨block, rfl, _, sized, stored⟩ := byteArrayRep_loaded holds
  obtain ⟨block', rfl, _, sized', stored'⟩ := byteArrayRep_loaded holds'
  simp only [byteArrayPairReadModel, sized, sized', stored, stored']

attribute [contract_row "lean_sarray_eq_cold" byteArrayEqCold_model] byteArrayEqColdEntry

/-! ## The order of two strings -/

/-- The calls of `bool lean_string_lt(b_lean_obj_arg s1, b_lean_obj_arg s2)` that the contract
admits: any two strings. The result is the C `bool` of `<`, which is the order of the UTF-8 bytes,
and the memory is unchanged. -/
def StringLt (arguments : List Value) (memory : Memory.State) (result : Value)
    (finalMemory : Memory.State) : Prop :=
  ∃ x y text text', arguments = [x, y] ∧ stringObjectRep.holds memory text x ∧
    stringObjectRep.holds memory text' y ∧ result = Scalar.valueOfBool (decide (text < text')) ∧
    finalMemory = memory

/-- The registry entry of `lean_string_lt`. -/
def stringLtEntry : Entry where
  spec := ⟨"lean_string_lt", [objectPointer, objectPointer], ScalarClight.boolType⟩
  rule _ := StringLt

/-- The order of the two strings that the memory has at two blocks (`stringTextModel`). -/
def stringLtModel (memory : Memory.State) : List Value → Option Value
  | [.pointer block _, .pointer block' _] => do
      let text ← stringTextModel memory block
      let text' ← stringTextModel memory block'
      some (Scalar.valueOfBool (decide (text < text')))
  | _ => none

/-- **Every pair of strings has a result**, that of the model. -/
theorem stringLt_model {memory : Memory.State} {x y : Value} {text text' : String}
    (holds : stringObjectRep.holds memory text x) (holds' : stringObjectRep.holds memory text' y) :
    ∃ result, stringLtModel memory [x, y] = some result ∧
      StringLt [x, y] memory result memory := by
  refine ⟨_, ?_, x, y, text, text', rfl, holds, holds', rfl, rfl⟩
  obtain ⟨block, rfl, -⟩ := id holds
  obtain ⟨block', rfl, -⟩ := id holds'
  simp only [stringLtModel, stringTextModel_of_holds holds, stringTextModel_of_holds holds']
  rfl

attribute [contract_row "lean_string_lt" stringLt_model] stringLtEntry

/-! ## The sign of a big integer -/

/-- The registry entry of `bool lean_int_big_nonneg(b_lean_obj_arg a)`: on a big integer, whether it
is at least 0. The memory is unchanged. -/
def bigNonnegEntry : Entry where
  spec := ⟨"lean_int_big_nonneg", [objectPointer], ScalarClight.boolType⟩
  rule ghost arguments memory result finalMemory :=
    ∃ block i, arguments = [.pointer block Offset.zero] ∧
      ghost.intOf memory (.pointer block Offset.zero) = some i ∧
      result = Scalar.valueOfBool (decide (0 ≤ i)) ∧ finalMemory = memory

/-- **Every big integer has a result**, at every ghost that reads it. -/
theorem bigNonneg_rule {ghost : MpzGhost} {memory : Memory.State} {block : Block} {i : Int}
    (read : ghost.intOf memory (.pointer block Offset.zero) = some i) :
    bigNonnegEntry.rule ghost [.pointer block Offset.zero] memory
      (Scalar.valueOfBool (decide (0 ≤ i))) memory :=
  ⟨_, i, rfl, read, rfl, rfl⟩

attribute [contract_row "lean_int_big_nonneg" bigNonneg_rule] bigNonnegEntry

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
