/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Header.Bool

/-!
# `lean_strict_or` and `lean_strict_and` compute `strictOr` and `strictAnd`

Lean's `strictOr` and `strictAnd` (`Init.Core`, `b₁ || b₂` and `b₁ && b₂`, both arguments
evaluated) are `@[extern]` functions of the `lean.h` functions

    static inline uint8_t lean_strict_or(uint8_t b1, uint8_t b2) { return b1 || b2; }
    static inline uint8_t lean_strict_and(uint8_t b1, uint8_t b2) { return b1 && b2; }

`clightgen` gives the two bodies one shape (`BoolHeaderClight.strict`): a test of `b1` that sets
an `int` temporary to one of two values, then the return of that temporary at `uint8_t`; for
`||` the values are `1` and `(_Bool)b2`, for `&&` they are `(_Bool)b2` and `0`
(`BoolHeaderClight.strictOr`, `BoolHeaderClight.strictAnd`). `computes_strictOr` and
`computes_strictAnd` state that the body on the `uint8_t` values of two Booleans `a` and `b`
returns the `uint8_t` value of `strictOr a b` and `strictAnd a b`, for every program, runtime
interface and distinct parameter identifiers, at every `System.Platform.numBits`; they are the
header rows (`@[header_row]`) of `strictOr` and `strictAnd`, both proved by `header_computes` on
the four pairs of Booleans.
-/

namespace LeanCodegen.EmitC.BoolHeaderClight

open LeanCodegen.CompCert.V318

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

end LeanCodegen.EmitC.BoolHeaderClight

namespace LeanCodegen.Tactic.Header.Bool

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.Runtime.Header.Inline
open LeanCodegen.EmitC

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
  {first second : Clight.Ident}

/-- `lean_strict_or` on `a` and `b` returns `strictOr a b`. -/
@[header_row strictOr "lean_strict_or"]
theorem computes_strictOr (distinct : first ≠ second) (temporary : Clight.Ident) (a b : Bool) :
    Computes program runtime (BoolHeaderClight.strictOr first second temporary)
      [.int a.toUInt8.toUInt32, .int b.toUInt8.toUInt32]
      (.int (strictOr a b).toUInt8.toUInt32) := by
  cases a <;> cases b <;> header_computes [BoolHeaderClight.strictOr, BoolHeaderClight.strict,
    BoolHeaderClight.secondBool, ScalarClight.boolType, distinct, Ne.symm distinct]

/-- `lean_strict_and` on `a` and `b` returns `strictAnd a b`. -/
@[header_row strictAnd "lean_strict_and"]
theorem computes_strictAnd (distinct : first ≠ second) (temporary : Clight.Ident) (a b : Bool) :
    Computes program runtime (BoolHeaderClight.strictAnd first second temporary)
      [.int a.toUInt8.toUInt32, .int b.toUInt8.toUInt32]
      (.int (strictAnd a b).toUInt8.toUInt32) := by
  cases a <;> cases b <;> header_computes [BoolHeaderClight.strictAnd, BoolHeaderClight.strict,
    BoolHeaderClight.secondBool, ScalarClight.boolType, distinct, Ne.symm distinct]

end LeanCodegen.Tactic.Header.Bool
