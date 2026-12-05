/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Runtime.Header.Inline.Concrete
import LeanCodegen.Tactic.Header.Row
import LeanCodegen.Tactic.Header.Simp

/-!
# The header-function tactic

`header_computes [h₁, …]` proves a goal `Computes program runtime function arguments v` for a
`lean.h` function `function` transcribed into Clight1 (`Runtime.Header.Inline`) by
`computes_of_execStmt?`, the soundness theorem of the header checker:

* the parameter names are duplicate-free (`simp` with the hypotheses `h₁, …`, which state that
  the symbolic parameter identifiers are distinct);
* the parameter types are by-value types (`byValueType_of_all`, closed by evaluation);
* the arguments are canonical for the parameter types (`UIntWidth.castedValue`, …);
* the checker `execStmt?` runs the body to `.returned v` for every memory and temporaries:
  `header_exec [h₁, …]` unfolds the checker, the scalar operations of the concrete model
  (`Concrete.Scalar`, `Word32`, `Word64`, `FixedWidth`) and the transcribed bodies with `simp` at
  the simp set `header_simp` (`Tactic.Header.Simp`), and closes the remaining equation of words by
  `rfl` or by `simp` on the `toNat` of both sides. This module puts the checker and the operations
  of the concrete model in `header_simp`, with `toLong_signed_zero` and `toLong_signed_64`, the
  `int` constants of the 64-bit bodies widened to `long`; `Tactic.Header.Word` adds the bodies of
  `Runtime.Header.Inline.UInt` and the lemmas that relate the words of the concrete model to the
  Lean operations at each unsigned width.

The hypotheses `h₁, …` are the distinctness of the parameter identifiers and the case
hypotheses of the argument values (for example `b ≠ 0` for `lean_uint32_div`).
-/

namespace LeanCodegen.Tactic.Header

open Lean.Parser.Tactic

/-- The `int` constant `0` widened to `long`, as in a comparison of a `uint64_t` with `0`. -/
@[header_simp]
theorem toLong_signed_zero : LeanCodegen.CompCert.V318.Concrete.Word32.toLong .signed 0 = 0 := by decide

/-- The `int` constant `64` widened to `long`, as in `b % 64` on a `uint64_t`. -/
@[header_simp]
theorem toLong_signed_64 : LeanCodegen.CompCert.V318.Concrete.Word32.toLong .signed 64 = 64 := by decide

attribute [header_simp]
  LeanCodegen.Runtime.Header.Inline.execStmt?
  LeanCodegen.Runtime.Header.Inline.evalExpr?
  LeanCodegen.Runtime.Header.Inline.parameterValue?
  LeanCodegen.Runtime.Header.Inline.scalarTypeBEq
  LeanCodegen.EmitC.ToClight.intType
  LeanCodegen.EmitC.ToClight.ofSignedness
  LeanCodegen.EmitC.ScalarClight.uint8Type
  LeanCodegen.EmitC.ScalarClight.uint16Type
  LeanCodegen.EmitC.ScalarClight.uint32Type
  LeanCodegen.EmitC.ScalarClight.uint64Type
  LeanCodegen.CompCert.V318.Clight.Expr.typeOf
  LeanCodegen.CompCert.V318.Clight.noAttr
  LeanCodegen.CompCert.V318.ClightSemantics.TempEnvironment.set
  LeanCodegen.CompCert.V318.Concrete.clightModel
  LeanCodegen.CompCert.V318.Concrete.Scalar.binary
  LeanCodegen.CompCert.V318.Concrete.Scalar.unary
  LeanCodegen.CompCert.V318.Concrete.Scalar.compare
  LeanCodegen.CompCert.V318.Concrete.Scalar.binaryArithmetic
  LeanCodegen.CompCert.V318.Concrete.Scalar.evaluateWord32
  LeanCodegen.CompCert.V318.Concrete.Scalar.evaluateWord64
  LeanCodegen.CompCert.V318.Concrete.Scalar.compareWord64
  LeanCodegen.CompCert.V318.Concrete.Scalar.evaluateBinary64
  LeanCodegen.CompCert.V318.Concrete.Scalar.compareBinary64
  LeanCodegen.EmitC.ScalarClight.float64Type
  LeanCodegen.EmitC.ScalarClight.float32Type
  LeanCodegen.CompCert.V318.Concrete.Scalar.cast
  LeanCodegen.CompCert.V318.Concrete.Scalar.shift
  LeanCodegen.CompCert.V318.Concrete.Scalar.valueOfBool
  LeanCodegen.CompCert.V318.Concrete.Scalar.compareWord32
  LeanCodegen.CompCert.V318.Concrete.Scalar.comparisonOfOperation
  LeanCodegen.CompCert.V318.Concrete.Scalar.boolValue
  LeanCodegen.CompCert.V318.Concrete.typeConversion
  LeanCodegen.CompCert.V318.Concrete.classifyCompare
  LeanCodegen.CompCert.V318.Concrete.classifyBinaryArithmetic
  LeanCodegen.CompCert.V318.Concrete.binaryArithmeticType
  LeanCodegen.CompCert.V318.Concrete.classifyCast
  LeanCodegen.CompCert.V318.Concrete.classifyShift
  LeanCodegen.CompCert.V318.Concrete.classifyBool
  LeanCodegen.CompCert.V318.Concrete.removeAttributes
  LeanCodegen.CompCert.V318.Concrete.changeAttributes
  LeanCodegen.CompCert.V318.Concrete.Word64.equal
  LeanCodegen.CompCert.V318.Concrete.Word64.unsignedLess
  LeanCodegen.CompCert.V318.Concrete.Word64.unsignedLessEqual
  LeanCodegen.CompCert.V318.Concrete.Word64.shiftLeft
  LeanCodegen.CompCert.V318.Concrete.Word64.shiftRight
  LeanCodegen.CompCert.V318.Concrete.Word64.div?
  LeanCodegen.CompCert.V318.Concrete.Word64.rem?
  LeanCodegen.CompCert.V318.Concrete.Word64.unsigned
  LeanCodegen.CompCert.V318.Concrete.Word64.zero
  LeanCodegen.CompCert.V318.Concrete.Word64.one
  LeanCodegen.CompCert.V318.Concrete.Word64.repr
  LeanCodegen.CompCert.V318.Concrete.Word64.ofBits
  LeanCodegen.CompCert.V318.Concrete.Word32.equal
  LeanCodegen.CompCert.V318.Concrete.Word32.unsignedLess
  LeanCodegen.CompCert.V318.Concrete.Word32.unsignedLessEqual
  LeanCodegen.CompCert.V318.Concrete.Word32.shiftLeft
  LeanCodegen.CompCert.V318.Concrete.Word32.shiftRight
  LeanCodegen.CompCert.V318.Concrete.Word32.div?
  LeanCodegen.CompCert.V318.Concrete.Word32.rem?
  LeanCodegen.CompCert.V318.Concrete.Word32.unsigned
  LeanCodegen.CompCert.V318.Concrete.Word32.zero
  LeanCodegen.CompCert.V318.Concrete.Word32.one
  LeanCodegen.CompCert.V318.Concrete.Word32.repr
  LeanCodegen.CompCert.V318.Concrete.Word32.ofBits
  LeanCodegen.CompCert.V318.Concrete.FixedWidth.equal
  LeanCodegen.CompCert.V318.Concrete.FixedWidth.unsignedLess
  LeanCodegen.CompCert.V318.Concrete.FixedWidth.unsignedLessEqual
  LeanCodegen.CompCert.V318.Concrete.FixedWidth.div?
  LeanCodegen.CompCert.V318.Concrete.FixedWidth.rem?
  LeanCodegen.CompCert.V318.Concrete.FixedWidth.unsignedDiv?
  LeanCodegen.CompCert.V318.Concrete.FixedWidth.unsignedRem?
  LeanCodegen.CompCert.V318.Concrete.FixedWidth.unsignedDiv
  LeanCodegen.CompCert.V318.Concrete.FixedWidth.unsignedRem
  LeanCodegen.CompCert.V318.Concrete.FixedWidth.shiftLeft?
  LeanCodegen.CompCert.V318.Concrete.FixedWidth.shiftRight?
  LeanCodegen.CompCert.V318.Concrete.FixedWidth.shiftLeft
  LeanCodegen.CompCert.V318.Concrete.FixedWidth.unsignedShiftRight
  LeanCodegen.CompCert.V318.Concrete.FixedWidth.unsigned
  LeanCodegen.CompCert.V318.Concrete.FixedWidth.zero
  LeanCodegen.CompCert.V318.Concrete.FixedWidth.repr
  LeanCodegen.CompCert.V318.Concrete.Scalar.add
  LeanCodegen.CompCert.V318.Concrete.Scalar.subtract
  LeanCodegen.CompCert.V318.Concrete.Scalar.notInt
  LeanCodegen.CompCert.V318.Concrete.Scalar.negative
  LeanCodegen.CompCert.V318.Concrete.classifyAdd
  LeanCodegen.CompCert.V318.Concrete.classifySubtract
  LeanCodegen.CompCert.V318.Concrete.classifyNotInt
  LeanCodegen.CompCert.V318.Concrete.classifyNegative
  LeanCodegen.CompCert.V318.Concrete.Word32.mul
  LeanCodegen.CompCert.V318.Concrete.Word64.mul
  LeanCodegen.CompCert.V318.Concrete.FixedWidth.mul

/-- Unfold the header checker `execStmt?` and the scalar operations of the concrete model with
`simp` at the simp set `header_simp` and the lemmas `extra`, then close the remaining equation by
`rfl` or, for an equation of `UInt32` or `UInt64` words, by `simp` on their `toNat`. -/
macro "header_exec" " [" extra:simpLemma,* "]" : tactic =>
  `(tactic| (
    simp [header_simp, $extra,*] <;>
    first
      | rfl
      | (apply UInt32.toNat_inj.mp; simp [header_simp, $extra,*]; done)
      | (apply UInt64.toNat_inj.mp; simp [header_simp, $extra,*]; done)))

/-- Prove `Computes program runtime function arguments v` by `computes_of_execStmt?`: the side
conditions by `simp` at `header_simp` and `extra`, evaluation and the canonical-argument lemmas,
the body by `header_exec [extra]`. -/
macro "header_computes" " [" extra:simpLemma,* "]" : tactic =>
  `(tactic| (
    refine LeanCodegen.Runtime.Header.Inline.computes_of_execStmt?
      (by simp [header_simp, $extra,*])
      (LeanCodegen.Runtime.Header.Inline.byValueType_of_all rfl) rfl ?_ ?_
    · simp only [LeanCodegen.Runtime.Header.Inline.ParametersCasted, header_simp, $extra,*]
      and_intros <;> first
        | trivial
        | exact LeanCodegen.Runtime.Header.Inline.UIntWidth.uint32.castedValue _
        | exact LeanCodegen.Runtime.Header.Inline.UIntWidth.uint8.castedValue _
        | exact LeanCodegen.Runtime.Header.Inline.UIntWidth.uint16.castedValue _
        | exact LeanCodegen.Runtime.Header.Inline.UIntWidth.uint64.castedValue _
        | exact LeanCodegen.Runtime.Header.Inline.castedValue_float64 _
        | exact LeanCodegen.Runtime.Header.Inline.castedValue_float32 _
    · intro _ _
      header_exec [$extra,*]))

end LeanCodegen.Tactic.Header
