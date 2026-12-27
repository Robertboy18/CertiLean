/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Scalar.Array

import all CertiLean.Contract.Scalar.Array

/-!
# Scalar array externs

The two `uget` entries take `size_t`. The bounds proof takes no C argument.
Both floating-point accessors return `double`, preserving all 64 bits.
`lean_sarray_size` is one C function for the arrays of both formats.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.EmitC
open CertiLean.CompCert.V318.Concrete
open CertiLean.Source.Model (ScalarKind)

/-- `lean_byte_array_uget` reads the byte at the given word index. -/
def byteArrayUgetEntry : Entry :=
  ScalarArray.entry .byte .word "lean_byte_array_uget" ScalarClight.uint8Type 1
    (ScalarArray.get .byte)

/-- `lean_float_array_size` boxes the element count. -/
def floatArraySizeEntry : Entry :=
  ScalarArray.sizeEntry .float .boxed "lean_float_array_size"

/-- `lean_sarray_size` returns the element count of a byte or a float array as a `size_t`. -/
def scalarArraySizeEntry : Entry where
  spec := (ScalarArray.sizeEntry .byte .word "lean_sarray_size").spec
  rule _ arguments memory result later :=
    ∃ k, ScalarArray.Read k .word (ScalarArray.size k .word) arguments memory result later

/-- The size word of a represented array of either format is the result of the rule, with the memory
unchanged. The model loads this word and nothing else. -/
theorem scalarArraySize_model {k : ScalarKind} {memory : Memory.State} {x : Value}
    {xs : List k.Element} (holds : k.rep.holds memory xs x) :
    ∃ block, x = .pointer block Offset.zero ∧
      memory.load .int64 block 8 = some (.long (UInt64.ofNat xs.length)) ∧
        ∀ ghost, scalarArraySizeEntry.rule ghost [x] memory (.long (UInt64.ofNat xs.length))
          memory := by
  have represented := holds
  obtain ⟨block, rfl, fits, size, -⟩ := represented
  exact ⟨block, rfl, size, fun _ => ⟨k, _, xs, [], rfl, holds, fun _ h => absurd h List.not_mem_nil,
    ite_eq_left (ScalarKind.size_lt fits), rfl⟩⟩

/-- `lean_float_array_fget` unboxes the index before reading the double. -/
def floatArrayFgetEntry : Entry :=
  ScalarArray.entry .float .boxed "lean_float_array_fget" ScalarClight.float64Type 1
    (ScalarArray.get .float)

/-- `lean_float_array_uget` accepts an unboxed word directly. -/
def floatArrayUgetEntry : Entry :=
  ScalarArray.entry .float .word "lean_float_array_uget" ScalarClight.float64Type 1
    (ScalarArray.get .float)

attribute [contract_row "lean_byte_array_uget" ScalarArray.read_model ByteArray.uget]
  byteArrayUgetEntry
attribute [contract_row "lean_float_array_size" ScalarArray.read_model FloatArray.size]
  floatArraySizeEntry
attribute [contract_row "lean_sarray_size" scalarArraySize_model ByteArray.usize FloatArray.usize]
  scalarArraySizeEntry
attribute [contract_row "lean_float_array_fget" ScalarArray.read_model FloatArray.get]
  floatArrayFgetEntry
attribute [contract_row "lean_float_array_uget" ScalarArray.read_model FloatArray.uget]
  floatArrayUgetEntry

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
