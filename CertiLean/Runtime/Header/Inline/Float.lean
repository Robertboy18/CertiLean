/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Inline.Bool

/-!
# The Clight of the `double` functions of `lean.h`

The pinned Lean 4.37.0 runtime header defines the `@[extern]` implementations of the
arithmetic, comparisons and integer conversions of `Float` as `static inline` C functions
(`lean.h`, lines 3448-3465 and 3628-3629):

    static inline double lean_float_add(double a, double b) { return a + b; }
    static inline double lean_float_sub(double a, double b) { return a - b; }
    static inline double lean_float_mul(double a, double b) { return a * b; }
    static inline double lean_float_div(double a, double b) { return a / b; }
    static inline double lean_float_negate(double a) { return -a; }
    static inline uint8_t lean_float_beq(double a, double b) { return a == b; }
    static inline uint8_t lean_float_decLe(double a, double b) { return a <= b; }
    static inline uint8_t lean_float_decLt(double a, double b) { return a < b; }
    static inline double lean_uint8_to_float(uint8_t a) { return (double) a; }
    static inline double lean_uint16_to_float(uint16_t a) { return (double) a; }
    static inline double lean_uint32_to_float(uint32_t a) { return (double) a; }
    static inline double lean_uint64_to_float(uint64_t a) { return (double) a; }
    static inline double lean_usize_to_float(size_t a) { return (double) a; }
    static inline double lean_int8_to_float(uint8_t a) { return (double)(int8_t) a; }
    static inline double lean_int16_to_float(uint16_t a) { return (double)(int16_t) a; }
    static inline double lean_int32_to_float(uint32_t a) { return (double)(int32_t) a; }
    static inline double lean_int64_to_float(uint64_t a) { return (double)(int64_t) a; }
    static inline double lean_isize_to_float(size_t a) { return (double)(ptrdiff_t) a; }
    static inline float lean_float_to_float32(double a) { return (float)a; }
    static inline double lean_float32_to_float(float a) { return (double)a; }

The definitions below are those bodies in Clight1, with parameter identifiers `first` and
`second`, as in `Runtime.Header.Inline.UInt`: `double` is `ScalarClight.float64Type`, `float`
is `ScalarClight.float32Type`, a comparison has type `int` and the `return` casts the value to
the return type; `size_t` is the LP64 `unsigned long`, as in `Runtime.Header.Inline.UInt`, and
`int8_t`, …, `int64_t` are the signed types of `Runtime.Header.Inline.Bool`; `ptrdiff_t` is the
LP64 `int64_t` (`long`), so the body of `lean_isize_to_float` (`lean.h`, line 3465,
`(double)(ptrdiff_t) a`) is `ofInt64`, that of `lean_int64_to_float`.
`lean_float_to_bits` and `lean_float_of_bits` are not `static inline`: they
are `LEAN_EXPORT` functions of the runtime library (`lean.h`, lines 3446-3447) and stay
external.
-/

@[expose] public section

namespace CertiLean.EmitC.FloatHeaderClight

open CertiLean.CompCert.V318

/-- `double`. -/
abbrev float64Type : Clight.CType :=
  ScalarClight.float64Type

/-- A header function of parameters `first` and `second` of the floating type `type` (`double`
unless given) with return type `returnType` returning `value`. -/
def binaryFunction (returnType : Clight.CType) (first second : Clight.Ident)
    (value : Clight.Expr) (type : Clight.CType := float64Type) : Clight.Function where
  returnType := returnType
  callingConvention := Clight.defaultCallingConvention
  parameters := [(first, type), (second, type)]
  variables := []
  temporaries := []
  body := .return (some value)

/-- A header function of the floating type `type` (`double` unless given) returning `a op b` of
type `type`. -/
def arithmetic (operation : Clight.BinaryOperation) (first second : Clight.Ident)
    (type : Clight.CType := float64Type) : Clight.Function :=
  binaryFunction type first second
    (.binary operation (.variable first type) (.variable second type) type) type

/-- `lean_float_add`: `return a + b;`. -/
def add (first second : Clight.Ident) : Clight.Function :=
  arithmetic .add first second

/-- `lean_float_sub`: `return a - b;`. -/
def sub (first second : Clight.Ident) : Clight.Function :=
  arithmetic .sub first second

/-- `lean_float_mul`: `return a * b;`. -/
def mul (first second : Clight.Ident) : Clight.Function :=
  arithmetic .mul first second

/-- `lean_float_div`: `return a / b;`. -/
def div (first second : Clight.Ident) : Clight.Function :=
  arithmetic .div first second

/-- `lean_float_negate`: `return -a;`. -/
def negate (first : Clight.Ident) : Clight.Function :=
  UIntHeaderClight.unaryFunction float64Type float64Type first
    (.unary .neg (.variable first float64Type) float64Type)

/-- A comparison `a op b` of type `int` of the floating type `type` (`double` unless given),
returned as `uint8_t`. -/
def comparison (operation : Clight.BinaryOperation) (first second : Clight.Ident)
    (type : Clight.CType := float64Type) : Clight.Function :=
  binaryFunction ScalarClight.uint8Type first second
    (.binary operation (.variable first type) (.variable second type) UIntHeaderClight.intType)
    type

/-- `lean_float_beq`: `return a == b;`. -/
def beq (first second : Clight.Ident) : Clight.Function :=
  comparison .equal first second

/-- `lean_float_decLe`: `return a <= b;`. -/
def decLe (first second : Clight.Ident) : Clight.Function :=
  comparison .lessEqual first second

/-- `lean_float_decLt`: `return a < b;`. -/
def decLt (first second : Clight.Ident) : Clight.Function :=
  comparison .less first second

/-- A conversion `return ((target)a);` from `source` to `target`. -/
def conversion (source target : Clight.CType) (first : Clight.Ident) : Clight.Function :=
  UIntHeaderClight.unaryFunction source target first (.cast (.variable first source) target)

/-- `lean_uint8_to_float`: `return (double) a;`. -/
def ofUInt8 (first : Clight.Ident) : Clight.Function :=
  conversion ScalarClight.uint8Type float64Type first

/-- `lean_uint16_to_float`: `return (double) a;`. -/
def ofUInt16 (first : Clight.Ident) : Clight.Function :=
  conversion ScalarClight.uint16Type float64Type first

/-- `lean_uint32_to_float`: `return (double) a;`. -/
def ofUInt32 (first : Clight.Ident) : Clight.Function :=
  conversion UIntHeaderClight.uint32Type float64Type first

/-- `lean_uint64_to_float`: `return (double) a;`. -/
def ofUInt64 (first : Clight.Ident) : Clight.Function :=
  conversion ScalarClight.uint64Type float64Type first

/-- `lean_usize_to_float`: `return (double) a;`. The LP64 `size_t` is `uint64_t`, so this is the
body `ofUInt64` of `lean_uint64_to_float`. -/
def ofUSize (first : Clight.Ident) : Clight.Function :=
  ofUInt64 first

/-- The conversion to `double` of the signed integer of type `signed` whose bits are `a` of the
unsigned type `source`: `return (double)(T) a;` with `T` the type `signed`. -/
def ofSigned (source signed : Clight.CType) (first : Clight.Ident) : Clight.Function :=
  UIntHeaderClight.unaryFunction source float64Type first
    (.cast (.cast (.variable first source) signed) float64Type)

/-- `lean_int8_to_float`: `return (double)(int8_t) a;` for `a` of type `uint8_t`. -/
def ofInt8 (first : Clight.Ident) : Clight.Function :=
  ofSigned ScalarClight.uint8Type BoolHeaderClight.int8Type first

/-- `lean_int16_to_float`: `return (double)(int16_t) a;` for `a` of type `uint16_t`. -/
def ofInt16 (first : Clight.Ident) : Clight.Function :=
  ofSigned ScalarClight.uint16Type BoolHeaderClight.int16Type first

/-- `lean_int32_to_float`: `return (double)(int32_t) a;` for `a` of type `uint32_t`. -/
def ofInt32 (first : Clight.Ident) : Clight.Function :=
  ofSigned UIntHeaderClight.uint32Type ScalarClight.signedIntType first

/-- `lean_int64_to_float`: `return (double)(int64_t) a;` for `a` of type `uint64_t`. -/
def ofInt64 (first : Clight.Ident) : Clight.Function :=
  ofSigned ScalarClight.uint64Type (.long .signed Clight.noAttr) first

/-- `lean_float_to_float32`: `return (float)a;`. -/
def toFloat32 (first : Clight.Ident) : Clight.Function :=
  conversion float64Type ScalarClight.float32Type first

/-- `lean_float32_to_float`: `return (double)a;`. -/
def ofFloat32 (first : Clight.Ident) : Clight.Function :=
  conversion ScalarClight.float32Type float64Type first

end CertiLean.EmitC.FloatHeaderClight
