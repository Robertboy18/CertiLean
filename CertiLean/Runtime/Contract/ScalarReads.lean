/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Runtime.Contract.ScalarArray

/-!
# Scalar array externs

The two `uget` entries take `size_t`. The bounds proof takes no C argument.
Both floating-point accessors return `double`, preserving all 64 bits.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.EmitC

/-- `lean_byte_array_uget` reads the byte at the given word index. -/
def byteArrayUgetEntry : Entry :=
  ScalarArray.entry .byte .word "lean_byte_array_uget" ScalarClight.uint8Type 1
    (ScalarArray.get .byte)

/-- `lean_float_array_size` boxes the element count. -/
def floatArraySizeEntry : Entry :=
  ScalarArray.entry .float .boxed "lean_float_array_size"
    (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) 0 (ScalarArray.size .float)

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
attribute [contract_row "lean_float_array_fget" ScalarArray.read_model FloatArray.get]
  floatArrayFgetEntry
attribute [contract_row "lean_float_array_uget" ScalarArray.read_model FloatArray.uget]
  floatArrayUgetEntry

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
