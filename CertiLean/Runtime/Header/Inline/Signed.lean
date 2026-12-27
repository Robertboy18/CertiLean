/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Inline.Bool

/-!
# The Clight of the conversions between the signed integer types of `lean.h`

The pinned Lean 4.37.0 runtime header passes an `Int8`, `Int16`, `Int32` or `Int64` as the
`uintN_t` of its bits and defines the conversions between these types as `static inline` C
functions (`lean.h`, lines 2633-2635, 2774-2776, 2914-2916 and 3056-3058), each a single
expression of three casts:

    static inline uint16_t lean_int8_to_int16(uint8_t a) { return (uint16_t)(int16_t)(int8_t)a; }
    static inline uint8_t lean_int16_to_int8(uint16_t a) { return (uint8_t)(int8_t)(int16_t)a; }
    static inline uint64_t lean_int32_to_int64(uint32_t a) { return (uint64_t)(int64_t)(int32_t)a; }
    static inline uint32_t lean_int64_to_int32(uint64_t a) { return (uint32_t)(int32_t)(int64_t)a; }

and the same for the other eight pairs. `conversion` is this body in Clight1, with the parameter
identifier `first`, as in `Runtime.Header.Inline.UInt`: `int8_t`, `int16_t` and `int32_t` are the
signed `char`, `short` and `int`, and `int64_t` is the signed `long` of the LP64 targets.
-/

@[expose] public section

namespace CertiLean.EmitC.SignedHeaderClight

open CertiLean.CompCert.V318

/-- `lean_intN_to_intM`: `return (uintM_t)(intM_t)(intN_t)a;` for `a` of the C type `source`
(`uintN_t`), with `signed` the C type `intN_t`, `target` the C type `intM_t` and `width` the
width of `uintM_t`. -/
def conversion (source signed target : Clight.CType) (width : UIntHeaderClight.Width)
    (first : Clight.Ident) : Clight.Function :=
  UIntHeaderClight.unaryFunction source width.type first
    (.cast (.cast (.cast (.variable first source) signed) target) width.type)

end CertiLean.EmitC.SignedHeaderClight
