/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Inline.Float

/-!
# The Clight of the `float` functions of `lean.h`

The pinned Lean 4.37.0 runtime header defines the `@[extern]` implementations of the
arithmetic and comparisons of `Float32` and of the conversions of the integer types to `Float32`
as `static inline` C functions (`lean.h`, lines 3609-3626):

    static inline float lean_float32_add(float a, float b) { return a + b; }
    static inline float lean_float32_sub(float a, float b) { return a - b; }
    static inline float lean_float32_mul(float a, float b) { return a * b; }
    static inline float lean_float32_div(float a, float b) { return a / b; }
    static inline float lean_float32_negate(float a) { return -a; }
    static inline uint8_t lean_float32_beq(float a, float b) { return a == b; }
    static inline uint8_t lean_float32_decLe(float a, float b) { return a <= b; }
    static inline uint8_t lean_float32_decLt(float a, float b) { return a < b; }
    static inline float lean_uint8_to_float32(uint8_t a) { return (float) a; }
    static inline float lean_uint16_to_float32(uint16_t a) { return (float) a; }
    static inline float lean_uint32_to_float32(uint32_t a) { return (float) a; }
    static inline float lean_uint64_to_float32(uint64_t a) { return (float) a; }
    static inline float lean_usize_to_float32(size_t a) { return (float) a; }
    static inline float lean_int8_to_float32(uint8_t a) { return (float)(int8_t) a; }
    static inline float lean_int16_to_float32(uint16_t a) { return (float)(int16_t) a; }
    static inline float lean_int32_to_float32(uint32_t a) { return (float)(int32_t) a; }
    static inline float lean_int64_to_float32(uint64_t a) { return (float)(int64_t) a; }
    static inline float lean_isize_to_float32(size_t a) { return (float)(ptrdiff_t) a; }

The definitions below are those bodies in Clight1, with the parameter identifiers `first` and
`second`, as in `Runtime.Header.Inline.Float`: `float` is `ScalarClight.float32Type`, the
arithmetic and the comparisons are `FloatHeaderClight.arithmetic` and
`FloatHeaderClight.comparison` at it, an unsigned conversion is
`FloatHeaderClight.conversion` to it, and `int8_t`, …, `int64_t` are the signed types of
`Runtime.Header.Inline.Bool`. The LP64 `size_t` is `uint64_t` (`unsigned long`), so the body of
`lean_usize_to_float32` is `ofUInt64`, that of `lean_uint64_to_float32`, and `ptrdiff_t` is
`int64_t` (`long`), so the body of `lean_isize_to_float32` (`lean.h`, line 3626,
`(float)(ptrdiff_t) a`) is `ofInt64`, that of `lean_int64_to_float32`.
-/

@[expose] public section

namespace CertiLean.EmitC.Float32HeaderClight

open CertiLean.CompCert.V318

/-- The conversion to `target` of the signed integer of type `signed` whose bits are `a` of the
unsigned type `source`: `return (U)(T) a;` with `U` the type `target` and `T` the type
`signed`. -/
def signedConversion (source signed target : Clight.CType) (first : Clight.Ident) :
    Clight.Function :=
  UIntHeaderClight.unaryFunction source target first
    (.cast (.cast (.variable first source) signed) target)

/-- `float`. -/
abbrev float32Type : Clight.CType :=
  ScalarClight.float32Type

/-- `lean_float32_add`: `return a + b;`. -/
def add (first second : Clight.Ident) : Clight.Function :=
  FloatHeaderClight.arithmetic .add first second float32Type

/-- `lean_float32_sub`: `return a - b;`. -/
def sub (first second : Clight.Ident) : Clight.Function :=
  FloatHeaderClight.arithmetic .sub first second float32Type

/-- `lean_float32_mul`: `return a * b;`. -/
def mul (first second : Clight.Ident) : Clight.Function :=
  FloatHeaderClight.arithmetic .mul first second float32Type

/-- `lean_float32_div`: `return a / b;`. -/
def div (first second : Clight.Ident) : Clight.Function :=
  FloatHeaderClight.arithmetic .div first second float32Type

/-- `lean_float32_negate`: `return -a;`. -/
def negate (first : Clight.Ident) : Clight.Function :=
  UIntHeaderClight.unaryFunction float32Type float32Type first
    (.unary .neg (.variable first float32Type) float32Type)

/-- `lean_float32_beq`: `return a == b;`. -/
def beq (first second : Clight.Ident) : Clight.Function :=
  FloatHeaderClight.comparison .equal first second float32Type

/-- `lean_float32_decLe`: `return a <= b;`. -/
def decLe (first second : Clight.Ident) : Clight.Function :=
  FloatHeaderClight.comparison .lessEqual first second float32Type

/-- `lean_float32_decLt`: `return a < b;`. -/
def decLt (first second : Clight.Ident) : Clight.Function :=
  FloatHeaderClight.comparison .less first second float32Type

/-- `lean_uint8_to_float32`: `return (float) a;`. -/
def ofUInt8 (first : Clight.Ident) : Clight.Function :=
  FloatHeaderClight.conversion ScalarClight.uint8Type ScalarClight.float32Type first

/-- `lean_uint16_to_float32`: `return (float) a;`. -/
def ofUInt16 (first : Clight.Ident) : Clight.Function :=
  FloatHeaderClight.conversion ScalarClight.uint16Type ScalarClight.float32Type first

/-- `lean_uint32_to_float32`: `return (float) a;`. -/
def ofUInt32 (first : Clight.Ident) : Clight.Function :=
  FloatHeaderClight.conversion UIntHeaderClight.uint32Type ScalarClight.float32Type first

/-- `lean_uint64_to_float32`: `return (float) a;`. -/
def ofUInt64 (first : Clight.Ident) : Clight.Function :=
  FloatHeaderClight.conversion ScalarClight.uint64Type ScalarClight.float32Type first

/-- `lean_int8_to_float32`: `return (float)(int8_t) a;` for `a` of type `uint8_t`. -/
def ofInt8 (first : Clight.Ident) : Clight.Function :=
  signedConversion ScalarClight.uint8Type BoolHeaderClight.int8Type ScalarClight.float32Type first

/-- `lean_int16_to_float32`: `return (float)(int16_t) a;` for `a` of type `uint16_t`. -/
def ofInt16 (first : Clight.Ident) : Clight.Function :=
  signedConversion ScalarClight.uint16Type BoolHeaderClight.int16Type ScalarClight.float32Type
    first

/-- `lean_int32_to_float32`: `return (float)(int32_t) a;` for `a` of type `uint32_t`. -/
def ofInt32 (first : Clight.Ident) : Clight.Function :=
  signedConversion UIntHeaderClight.uint32Type ScalarClight.signedIntType
    ScalarClight.float32Type first

/-- `lean_int64_to_float32`: `return (float)(int64_t) a;` for `a` of type `uint64_t`. -/
def ofInt64 (first : Clight.Ident) : Clight.Function :=
  signedConversion ScalarClight.uint64Type (.long .signed Clight.noAttr) ScalarClight.float32Type
    first

end CertiLean.EmitC.Float32HeaderClight
