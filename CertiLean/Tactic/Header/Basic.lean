/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.Header.Inline.Concrete
import CertiLean.Tactic.Header.Row
import CertiLean.Tactic.Header.Simp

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

namespace CertiLean.Tactic.Header

open Lean.Parser.Tactic

/-- The `int` constant `0` widened to `long`, as in a comparison of a `uint64_t` with `0`. -/
@[header_simp]
theorem toLong_signed_zero : CertiLean.CompCert.V318.Concrete.Word32.toLong .signed 0 = 0 := by decide

/-- The `int` constant `64` widened to `long`, as in `b % 64` on a `uint64_t`. -/
@[header_simp]
theorem toLong_signed_64 : CertiLean.CompCert.V318.Concrete.Word32.toLong .signed 64 = 64 := by decide

attribute [header_simp]
  CertiLean.Runtime.Header.Inline.execStmt?
  CertiLean.Runtime.Header.Inline.evalExpr?
  CertiLean.Runtime.Header.Inline.parameterValue?
  CertiLean.Runtime.Header.Inline.scalarTypeBEq
  CertiLean.EmitC.ToClight.intType
  CertiLean.EmitC.ScalarClight.uint8Type
  CertiLean.EmitC.ScalarClight.uint16Type
  CertiLean.EmitC.ScalarClight.uint32Type
  CertiLean.EmitC.ScalarClight.uint64Type
  CertiLean.CompCert.V318.Clight.Expr.typeOf
  CertiLean.CompCert.V318.Clight.noAttr
  CertiLean.CompCert.V318.ClightSemantics.TempEnvironment.set
  CertiLean.CompCert.V318.Concrete.clightModel
  CertiLean.CompCert.V318.Concrete.Scalar.binary
  CertiLean.CompCert.V318.Concrete.Scalar.unary
  CertiLean.CompCert.V318.Concrete.Scalar.compare
  CertiLean.CompCert.V318.Concrete.Scalar.binaryArithmetic
  CertiLean.CompCert.V318.Concrete.Scalar.evaluateWord32
  CertiLean.CompCert.V318.Concrete.Scalar.evaluateWord64
  CertiLean.CompCert.V318.Concrete.Scalar.compareWord
  CertiLean.CompCert.V318.Concrete.Scalar.evaluateBinary64
  CertiLean.CompCert.V318.Concrete.Scalar.compareBinary64
  CertiLean.EmitC.ScalarClight.float64Type
  CertiLean.EmitC.ScalarClight.float32Type
  CertiLean.CompCert.V318.Concrete.Scalar.cast
  CertiLean.CompCert.V318.Concrete.Scalar.shift
  CertiLean.CompCert.V318.Concrete.Scalar.valueOfBool
  CertiLean.CompCert.V318.Concrete.Scalar.comparisonOfOperation
  CertiLean.CompCert.V318.Concrete.Scalar.boolValue
  CertiLean.CompCert.V318.Concrete.typeConversion
  CertiLean.CompCert.V318.Concrete.classifyCompare
  CertiLean.CompCert.V318.Concrete.classifyBinaryArithmetic
  CertiLean.CompCert.V318.Concrete.binaryArithmeticType
  CertiLean.CompCert.V318.Concrete.classifyCast
  CertiLean.CompCert.V318.Concrete.classifyShift
  CertiLean.CompCert.V318.Concrete.classifyBool
  CertiLean.CompCert.V318.Concrete.removeAttributes
  CertiLean.CompCert.V318.Concrete.changeAttributes
  CertiLean.CompCert.V318.Concrete.FixedWord.toBits
  CertiLean.CompCert.V318.Concrete.FixedWord.ofBits
  CertiLean.CompCert.V318.Concrete.FixedWord.equal
  CertiLean.CompCert.V318.Concrete.FixedWord.unsignedLess
  CertiLean.CompCert.V318.Concrete.FixedWord.unsignedLessEqual
  CertiLean.CompCert.V318.Concrete.FixedWord.shiftLeft
  CertiLean.CompCert.V318.Concrete.FixedWord.shiftRight
  CertiLean.CompCert.V318.Concrete.FixedWord.div?
  CertiLean.CompCert.V318.Concrete.FixedWord.rem?
  CertiLean.CompCert.V318.Concrete.FixedWord.unsigned
  CertiLean.CompCert.V318.Concrete.Word64.zero
  CertiLean.CompCert.V318.Concrete.Word64.one
  CertiLean.CompCert.V318.Concrete.Word64.repr
  CertiLean.CompCert.V318.Concrete.Word64.ofBits
  CertiLean.CompCert.V318.Concrete.Word32.zero
  CertiLean.CompCert.V318.Concrete.Word32.one
  CertiLean.CompCert.V318.Concrete.Word32.repr
  CertiLean.CompCert.V318.Concrete.Word32.ofBits
  CertiLean.CompCert.V318.Concrete.FixedWidth.equal
  CertiLean.CompCert.V318.Concrete.FixedWidth.unsignedLess
  CertiLean.CompCert.V318.Concrete.FixedWidth.unsignedLessEqual
  CertiLean.CompCert.V318.Concrete.FixedWidth.div?
  CertiLean.CompCert.V318.Concrete.FixedWidth.rem?
  CertiLean.CompCert.V318.Concrete.FixedWidth.unsignedDiv?
  CertiLean.CompCert.V318.Concrete.FixedWidth.unsignedRem?
  CertiLean.CompCert.V318.Concrete.FixedWidth.unsignedDiv
  CertiLean.CompCert.V318.Concrete.FixedWidth.unsignedRem
  CertiLean.CompCert.V318.Concrete.FixedWidth.shiftLeft?
  CertiLean.CompCert.V318.Concrete.FixedWidth.shiftRight?
  CertiLean.CompCert.V318.Concrete.FixedWidth.shiftLeft
  CertiLean.CompCert.V318.Concrete.FixedWidth.unsignedShiftRight
  CertiLean.CompCert.V318.Concrete.FixedWidth.unsigned
  CertiLean.CompCert.V318.Concrete.FixedWidth.zero
  CertiLean.CompCert.V318.Concrete.FixedWidth.repr
  CertiLean.CompCert.V318.Concrete.Scalar.add
  CertiLean.CompCert.V318.Concrete.Scalar.subtract
  CertiLean.CompCert.V318.Concrete.Scalar.notInt
  CertiLean.CompCert.V318.Concrete.Scalar.negative
  CertiLean.CompCert.V318.Concrete.classifyAdd
  CertiLean.CompCert.V318.Concrete.classifySubtract
  CertiLean.CompCert.V318.Concrete.classifyNotInt
  CertiLean.CompCert.V318.Concrete.classifyNegative
  CertiLean.CompCert.V318.Concrete.FixedWord.mul
  CertiLean.CompCert.V318.Concrete.FixedWidth.mul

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
    refine CertiLean.Runtime.Header.Inline.computes_of_execStmt?
      (by simp [header_simp, $extra,*])
      (CertiLean.Runtime.Header.Inline.byValueType_of_all rfl) rfl ?_ ?_
    · simp only [CertiLean.Runtime.Header.Inline.ParametersCasted, header_simp, $extra,*]
      and_intros <;> first
        | trivial
        | exact CertiLean.Runtime.Header.Inline.UIntWidth.uint32.castedValue _
        | exact CertiLean.Runtime.Header.Inline.UIntWidth.uint8.castedValue _
        | exact CertiLean.Runtime.Header.Inline.UIntWidth.uint16.castedValue _
        | exact CertiLean.Runtime.Header.Inline.UIntWidth.uint64.castedValue _
        | exact CertiLean.Runtime.Header.Inline.castedValue_float64 _
        | exact CertiLean.Runtime.Header.Inline.castedValue_float32 _
    · intro _ _
      header_exec [$extra,*]))

end CertiLean.Tactic.Header
