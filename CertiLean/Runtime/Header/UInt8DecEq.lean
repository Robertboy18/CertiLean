/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Lowering.Scalar

/-!
# The Clight of `lean_uint8_dec_eq`

The pinned Lean 4.37.0 runtime header defines

    static inline uint8_t lean_uint8_dec_eq(uint8_t a1, uint8_t a2) { return a1 == a2; }

(`lean.h`, line 2276), the C implementation of `@[extern "lean_uint8_dec_eq"] UInt8.decEq`
(`Init/Prelude.lean`, line 2631). The definition has internal linkage in every translation unit
that includes the header: the prototype `uint8_t lean_uint8_dec_eq(uint8_t, uint8_t);` that
EmitC emits for the extern declaration takes the linkage of the visible `static` definition
(C11 6.2.2p4-5), and CompCert 3.18 keeps the body as an internal function of the program.

`function first second` is that body in the Clight1 that CompCert produces, with parameter
identifiers `first` and `second`: both `unsigned char` parameters live in memory, `==`
compares them as `int`, and the `int` result is cast to the `unsigned char` return type.
-/

@[expose] public section

namespace CertiLean.EmitC.UInt8DecEqHeaderClight

open CertiLean.CompCert.V318

/-- The returned expression `a1 == a2` over the parameters `first` and `second`. -/
def expression (first second : Clight.Ident) : Clight.Expr :=
  .binary .equal
    (.variable first ScalarClight.uint8Type)
    (.variable second ScalarClight.uint8Type)
    (ToClight.intType .signed)

/-- The Clight1 definition of `lean_uint8_dec_eq` with parameters `first` and `second`. -/
def function (first second : Clight.Ident) : Clight.Function where
  returnType := ScalarClight.uint8Type
  callingConvention := Clight.defaultCallingConvention
  parameters := [(first, ScalarClight.uint8Type), (second, ScalarClight.uint8Type)]
  variables := []
  temporaries := []
  body := .return (some (expression first second))

end CertiLean.EmitC.UInt8DecEqHeaderClight
