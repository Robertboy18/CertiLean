/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Inline.UInt

/-!
# The Clight of the `Bool` conversions of `lean.h` with no unsigned body

The pinned Lean 4.37.0 runtime header defines the conversions of `Bool` (a `uint8_t` in C) as
`static inline` C functions (`lean.h`, lines 2237-2246). Those to the unsigned types other than
`uint8_t` have the bodies `UIntHeaderClight.conversion` of `Runtime.Header.Inline.UInt`; the
others are

    static inline uint8_t lean_bool_to_uint8(uint8_t a) { return a; }
    static inline uint8_t lean_bool_to_int8(uint8_t a) { return (uint8_t)(int8_t)a; }
    static inline uint16_t lean_bool_to_int16(uint8_t a) { return (uint16_t)(int16_t)a; }
    static inline uint32_t lean_bool_to_int32(uint8_t a) { return (uint32_t)(int32_t)a; }
    static inline uint64_t lean_bool_to_int64(uint8_t a) { return (uint64_t)(int64_t)a; }
    static inline size_t lean_bool_to_isize(uint8_t a) { return (size_t)(ptrdiff_t)a; }

The definitions below are those bodies in Clight1, with the parameter identifier `first`, as in
`Runtime.Header.Inline.UInt`: `int8_t`, `int16_t` and `int32_t` are the signed `char`, `short` and
`int`, `int64_t` and `ptrdiff_t` the signed `long` of the LP64 targets, and `size_t` the
`unsigned long`.
-/

@[expose] public section

namespace CertiLean.EmitC.BoolHeaderClight

open CertiLean.CompCert.V318

/-- `lean_bool_to_uint8`: `return a;`. -/
def toUInt8 (first : Clight.Ident) : Clight.Function :=
  UIntHeaderClight.unaryFunction ScalarClight.uint8Type ScalarClight.uint8Type first
    (.variable first ScalarClight.uint8Type)

/-- `lean_bool_to_intN`: `return (uintN_t)(intN_t)a;`, with `signed` the C type `intN_t` and
`target` the width of `uintN_t`. -/
def toSigned (signed : Clight.CType) (target : UIntHeaderClight.Width) (first : Clight.Ident) :
    Clight.Function :=
  UIntHeaderClight.unaryFunction ScalarClight.uint8Type target.type first
    (.cast (.cast (.variable first ScalarClight.uint8Type) signed) target.type)

/-- `int8_t`, the signed `char`. -/
abbrev int8Type : Clight.CType := .int .i8 .signed Clight.noAttr

/-- `int16_t`, the signed `short`. -/
abbrev int16Type : Clight.CType := .int .i16 .signed Clight.noAttr

/-- The body of `return b1 || b2;` and `return b1 && b2;` of two `uint8_t` parameters `first`
and `second` as `clightgen` gives it: `if (b1) t = whenTrue; else t = whenFalse; return t;`,
with the `int` temporary `temporary`. -/
def strict (whenTrue whenFalse : Clight.Expr) (first second temporary : Clight.Ident) :
    Clight.Function where
  returnType := ScalarClight.uint8Type
  callingConvention := Clight.defaultCallingConvention
  parameters := [(first, ScalarClight.uint8Type), (second, ScalarClight.uint8Type)]
  variables := []
  temporaries := [(temporary, UIntHeaderClight.intType)]
  body := .sequence
    (.ifThenElse (.variable first ScalarClight.uint8Type)
      (.setTemp temporary whenTrue) (.setTemp temporary whenFalse))
    (.return (some (.tempVariable temporary UIntHeaderClight.intType)))

/-- `(_Bool)b2`, the value of the second parameter `second` as a `_Bool`. -/
def secondBool (second : Clight.Ident) : Clight.Expr :=
  .cast (.variable second ScalarClight.uint8Type) ScalarClight.boolType

/-- `lean_strict_or`: `return b1 || b2;`. -/
def strictOr (first second temporary : Clight.Ident) : Clight.Function :=
  strict (.constInt 1 UIntHeaderClight.intType) (secondBool second) first second temporary

/-- `lean_strict_and`: `return b1 && b2;`. -/
def strictAnd (first second temporary : Clight.Ident) : Clight.Function :=
  strict (secondBool second) (.constInt 0 UIntHeaderClight.intType) first second temporary

end CertiLean.EmitC.BoolHeaderClight
