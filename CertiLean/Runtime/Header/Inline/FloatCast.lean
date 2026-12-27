/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Inline.Float32

/-!
# The Clight of the float-to-integer casts of `lean.h`

The pinned Lean 4.37.0 runtime header converts a `double` (`lean.h`, lines 3391-3402) and a
`float` (lines 3552-3563) to the unsigned words by one text per width:

    static inline uint8_t lean_float_to_uint8(double a) {
        return 0. <= a ? (a < 256. ? (uint8_t)a : UINT8_MAX) : 0;
    }

with the bounds `65536.`, `4294967296.` and `18446744073709551616.` and the maxima `UINT16_MAX`,
`UINT32_MAX` and `UINT64_MAX` at `uint16_t`, `uint32_t` and `uint64_t`, and the same texts on a
`float a` (`lean_float32_to_uint8` …). The bounds are `double` literals, so a `float` is
compared after its conversion to `double`. `lean_float_to_usize` (`lean_float32_to_usize`)
calls `lean_float_to_uint64` (`lean_float32_to_uint64`) when `sizeof(size_t) == sizeof(uint64_t)`
and `lean_float_to_uint32` otherwise; it is not transcribed here.

`unsignedCast source target` is the body at the source type `source` (`double` or `float`) and the
width `target` (`Target`), in Clight1, with the parameter identifier `first` and the temporary
`temporary`: the maxima are those of the C library, `(255)`, `(65535)`, `(4294967295U)` and
`18446744073709551615UL`, the constant `0` is `int`, and both conditionals have the usual arithmetic
conversion of `uintN_t` and the type of `UINTN_MAX` (`int`, `int`, `unsigned int`, `unsigned long`).
Clight has no conditional expression: CompCert's `SimplExpr` translates the outer conditional to an
`if` assigning the temporary `temporary`, and the inner one, whose value is the value of the outer
branch, to an `if` assigning `temporary` and then `temporary` again from its cast to the type of the
outer conditional (CompCert 3.18 reuses the temporary of the outer destination); the body returns
`temporary`. This transcription of the `SimplExpr` translation of nested `Econdition`s is trusted,
as are the other transcriptions of `lean.h` into Clight. The skips of `SimplExpr`'s `makeseq` are
kept.

The signed casts of a `double` (lines 3409-3432) store into a local `intN_t result`:

    static inline uint8_t lean_float_to_int8(double a) {
        int8_t result;
        if (lean_float_isnan(a)) result = 0;
        else result = -129. < a ? (a < 128. ? (int8_t)a : INT8_MAX) : INT8_MIN;
        return (uint8_t)result;
    }

with the bounds `-32769.` and `32768.`, `-2147483649.` and `2147483648.`, and
`-9223372036854775809.` and `9223372036854775808.` (both `2 ^ 63` in magnitude as `double`s) at
`int16_t`, `int32_t` and `int64_t`, and the casts of a `float` (lines 3570-3593) are the same texts
on a `float a` that test `lean_float32_isnan(a)`. `lean_float_isnan` and `lean_float32_isnan` are
functions of the runtime library, not of the header; `signedCast` transcribes
`lean_float_isnan(a)` and `lean_float32_isnan(a)` as `a != a`, which holds exactly on a NaN (it
compares two `float`s at a `float a`). `signedCast source target` is the body at the source type
`source` (`double` or `float`) and the width `target` (`SignedTarget`), with the parameter
`first`, the variable `result` and the temporary `temporary`: the lower bound is the negation of
a `double` literal, the extrema are those of the C library (`(-128)`, `(-32767-1)`,
`(-2147483647-1)` and `(-9223372036854775807L-1)`; `127`, `32767`, `2147483647` and
`9223372036854775807L`), both conditionals have the type `int` (`long` for `int64_t`), and the
conditionals translate as in `unsignedCast`, into the temporary `temporary`, which is then
assigned to `result`. `lean_float_to_isize` (lines 3433-3444) branches on
`sizeof(size_t) == sizeof(uint64_t)`; it is not transcribed here.
-/

@[expose] public section

namespace CertiLean.EmitC.FloatCastClight

open CertiLean.CompCert.V318

/-- An unsigned width of the casts. -/
structure Target where
  /-- The return type `uintN_t`, the type of the cast `(uintN_t)a`. -/
  type : Clight.CType
  /-- The type of the two conditionals. -/
  conditionalType : Clight.CType
  /-- The constant `UINTN_MAX`. -/
  maximum : Clight.Expr
  /-- The bits of the `double` bound `2 ^ N`. -/
  bound : UInt64

/-- `uint8_t`: the bound `256.` and `UINT8_MAX`, `(255)`, of type `int`. -/
def Target.uint8 : Target :=
  ⟨ScalarClight.uint8Type, UIntHeaderClight.intType, .constInt 255 UIntHeaderClight.intType,
    0x4070000000000000⟩

/-- `uint16_t`: the bound `65536.` and `UINT16_MAX`, `(65535)`, of type `int`. -/
def Target.uint16 : Target :=
  ⟨ScalarClight.uint16Type, UIntHeaderClight.intType, .constInt 65535 UIntHeaderClight.intType,
    0x40F0000000000000⟩

/-- `uint32_t`: the bound `4294967296.` and `UINT32_MAX`, `(4294967295U)`, of type
`unsigned int`. -/
def Target.uint32 : Target :=
  ⟨ScalarClight.uint32Type, ScalarClight.uint32Type, .constInt 4294967295 ScalarClight.uint32Type,
    0x41F0000000000000⟩

/-- `uint64_t`: the bound `18446744073709551616.` and `UINT64_MAX`, `18446744073709551615UL`,
of type `unsigned long`. -/
def Target.uint64 : Target :=
  ⟨ScalarClight.uint64Type, ScalarClight.uint64Type,
    .constLong 18446744073709551615 ScalarClight.uint64Type, 0x43F0000000000000⟩

/-- The body of `return 0. <= a ? (a < bound ? (uintN_t)a : UINTN_MAX) : 0;` on the parameter
`first` of type `source`, with the temporary `temporary`. -/
def unsignedCast (source : Clight.CType) (target : Target) (first temporary : Clight.Ident) :
    Clight.Function where
  returnType := target.type
  callingConvention := Clight.defaultCallingConvention
  parameters := [(first, source)]
  variables := []
  temporaries := [(temporary, target.conditionalType)]
  body :=
    let type := target.conditionalType
    let double := ScalarClight.float64Type
    let int := UIntHeaderClight.intType
    let value := Clight.Expr.variable first source
    let set (result : Clight.Expr) : Clight.Statement :=
      .sequence (.sequence .skip (.setTemp temporary (.cast result type)))
        (.setTemp temporary (.cast (.tempVariable temporary type) type))
    .sequence
      (.sequence .skip
        (.ifThenElse (.binary .lessEqual (.constFloat 0 double) value int)
          (.sequence .skip
            (.ifThenElse (.binary .less value (.constFloat target.bound double) int)
              (set (.cast value target.type))
              (set target.maximum)))
          (.sequence .skip (.setTemp temporary (.cast (.constInt 0 int) type)))))
      (.return (some (.tempVariable temporary type)))

/-- A signed width of the casts. -/
structure SignedTarget where
  /-- The type `intN_t` of `result` and of the cast `(intN_t)a`. -/
  type : Clight.CType
  /-- The return type `uintN_t`. -/
  returnType : Clight.CType
  /-- The type of the two conditionals. -/
  conditionalType : Clight.CType
  /-- The constant `INTN_MAX`. -/
  maximum : Clight.Expr
  /-- The constant `INTN_MIN`. -/
  minimum : Clight.Expr
  /-- The bits of the `double` literal that the lower bound negates. -/
  lower : UInt64
  /-- The bits of the `double` upper bound. -/
  upper : UInt64

/-- `int8_t`: the bounds `-129.` and `128.`, `INT8_MAX`, `127`, and `INT8_MIN`, `(-128)`. -/
def SignedTarget.int8 : SignedTarget :=
  let int := UIntHeaderClight.intType
  ⟨.int .i8 .signed Clight.noAttr, ScalarClight.uint8Type, int, .constInt 127 int,
    .unary .neg (.constInt 128 int) int, 0x4060200000000000, 0x4060000000000000⟩

/-- `int16_t`: the bounds `-32769.` and `32768.`, `INT16_MAX`, `32767`, and `INT16_MIN`,
`(-32767-1)`. -/
def SignedTarget.int16 : SignedTarget :=
  let int := UIntHeaderClight.intType
  ⟨.int .i16 .signed Clight.noAttr, ScalarClight.uint16Type, int, .constInt 32767 int,
    .binary .sub (.unary .neg (.constInt 32767 int) int) (.constInt 1 int) int,
    0x40E0002000000000, 0x40E0000000000000⟩

/-- `int32_t`: the bounds `-2147483649.` and `2147483648.`, `INT32_MAX`, `2147483647`, and
`INT32_MIN`, `(-2147483647-1)`. -/
def SignedTarget.int32 : SignedTarget :=
  let int := UIntHeaderClight.intType
  ⟨int, ScalarClight.uint32Type, int, .constInt 2147483647 int,
    .binary .sub (.unary .neg (.constInt 2147483647 int) int) (.constInt 1 int) int,
    0x41E0000000200000, 0x41E0000000000000⟩

/-- `int64_t`: the bounds `-9223372036854775809.` and `9223372036854775808.`, both `2 ^ 63` in
magnitude, `INT64_MAX`, `9223372036854775807L`, and `INT64_MIN`, `(-9223372036854775807L-1)`. -/
def SignedTarget.int64 : SignedTarget :=
  let long := ScalarClight.signedLongType
  ⟨long, ScalarClight.uint64Type, long, .constLong 9223372036854775807 long,
    .binary .sub (.unary .neg (.constLong 9223372036854775807 long) long)
      (.constInt 1 UIntHeaderClight.intType) long,
    0x43E0000000000000, 0x43E0000000000000⟩

/-- The body of `if (a != a) result = 0; else result = -lower < a ? (a < upper ? (intN_t)a :
INTN_MAX) : INTN_MIN; return (uintN_t)result;` on the parameter `first` of type `source`, with the
variable `result` and the temporary `temporary`. -/
def signedCast (source : Clight.CType) (target : SignedTarget)
    (first result temporary : Clight.Ident) : Clight.Function where
  returnType := target.returnType
  callingConvention := Clight.defaultCallingConvention
  parameters := [(first, source)]
  variables := [(result, target.type)]
  temporaries := [(temporary, target.conditionalType)]
  body :=
    let type := target.conditionalType
    let double := ScalarClight.float64Type
    let int := UIntHeaderClight.intType
    let value := Clight.Expr.variable first source
    let set (e : Clight.Expr) : Clight.Statement :=
      .sequence (.sequence .skip (.setTemp temporary (.cast e type)))
        (.setTemp temporary (.cast (.tempVariable temporary type) type))
    let store (e : Clight.Expr) : Clight.Statement := .assign (.variable result target.type) e
    .sequence
      (.sequence .skip
        (.ifThenElse (.binary .notEqual value value int)
          (.sequence .skip (store (.constInt 0 int)))
          (.sequence
            (.sequence .skip
              (.ifThenElse
                (.binary .less (.unary .neg (.constFloat target.lower double) double) value int)
                (.sequence .skip
                  (.ifThenElse (.binary .less value (.constFloat target.upper double) int)
                    (set (.cast value target.type))
                    (set target.maximum)))
                (.sequence .skip (.setTemp temporary (.cast target.minimum type)))))
            (store (.tempVariable temporary type)))))
      (.sequence .skip
        (.return (some (.cast (.variable result target.type) target.returnType))))

end CertiLean.EmitC.FloatCastClight
