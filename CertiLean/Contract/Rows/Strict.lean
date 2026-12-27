/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Rows.Bool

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

@[expose] public section

namespace CertiLean.Tactic.Header.Bool

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC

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

end CertiLean.Tactic.Header.Bool
