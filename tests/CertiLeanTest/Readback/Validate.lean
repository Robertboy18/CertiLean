/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Readback.CertiLeanEq
import CertiLeanExamples.Source.Corpus.Arith
import CertiLeanExamples.Source.Corpus.Pow3
import CertiLeanExamples.Source.Corpus.EvenM
import CertiLeanExamples.Source.Corpus.IsEven
import CertiLeanExamples.Source.Corpus.JpEx

/-!
# The validator on the source corpus

The conclusion of each corpus check (`Model.Certificate.topHalf` at a corpus certificate: a closed
run of the recorded root from the empty state that returns the representation of the checked
proposition), proved again by `validate_root` and `decide` instead of a `Model.Certificate`. The
certificates prove more (a specification of every declaration, for every represented input), so they
stay; these are regression tests of the validator on recorded programs with recursion, join points
and mutual recursion. Scope: the RC-free recordings of `Source.DropRC`.
-/

open Lean Lean.Compiler.LCNF CertiLean CertiLean.Runtime CertiLean.Source
open CertiLean.Source.Model CertiLean.Source.Readback CertiLean.Source.Corpus

namespace CertiLeanTest.Readback.Validate

section Arith

open ArithCheck

example : ∃ r s', closedCall programCount10.decls prim enter leave rootCount10.impure.name
    [.tagged 0] State.empty s' r ∧ r = boolVal (decide (count 10 = 10)) :=
  validate_root (n := 20) (by decide)

example : ∃ r s', closedCall programCount0.decls prim enter leave rootCount0.impure.name
    [.tagged 0] State.empty s' r ∧ r = boolVal (decide (count 0 = 0)) :=
  validate_root (n := 10) (by decide)

set_option maxRecDepth 16384 in
example : ∃ r s', closedCall programSumTo100.decls prim enter leave rootSumTo100.impure.name
    [.tagged 0] State.empty s' r ∧ r = boolVal (decide (sumTo 100 = 5050)) :=
  validate_root (n := 110) (by decide)

example : ∃ r s', closedCall programCountBounds.decls prim enter leave rootCountBounds.impure.name
    [.tagged 0] State.empty s' r ∧ r = boolVal (decide (2 ≤ count 3 ∧ count 3 < 5)) :=
  validate_root (n := 10) (by decide)

example : ∃ r s', closedCall programSubOneAddOne.decls prim enter leave
    rootSubOneAddOne.impure.name [.tagged 0] State.empty s' r ∧
      r = boolVal (decide (subOne (addOne (2 ^ 64)) = 2 ^ 64)) :=
  validate_root (n := 10) (by decide)

end Arith

example : ∃ r s', closedCall Pow3Check.programPow3.decls prim enter leave
    rootPow3.impure.name [.tagged 0] State.empty s' r ∧
      r = boolVal (decide (pow3 5 = 243)) :=
  validate_root (n := 10) (by decide)

example : ∃ r s', closedCall EvenMCheck.programEvenM7.decls prim enter leave
    rootEvenM7.impure.name [.tagged 0] State.empty s' r ∧ r = boolVal (decide (evenM 7 = false)) :=
  validate_root (n := 12) (by decide)

example : ∃ r s', closedCall IsEvenCheck.program10.decls prim enter leave rootIsEven10.impure.name
    [.tagged 0] State.empty s' r ∧ r = boolVal (decide (isEven 10 = true)) :=
  validate_root (n := 15) (by decide)

example : ∃ r s', closedCall IsEvenCheck.program7.decls prim enter leave rootIsEven7.impure.name
    [.tagged 0] State.empty s' r ∧ r = boolVal false :=
  validate_root (n := 12) (by decide)

example : ∃ r s', closedCall JpExCheck.programJpEx7.decls prim enter leave rootJpEx7.impure.name
    [.tagged 0] State.empty s' r ∧ r = boolVal (decide (jpEx 7 = 3)) :=
  validate_root (n := 10) (by decide)

/-- Too little fuel: at fuel `5` the summaries do not reach the end of `count 10`. -/
example : validate ArithCheck.programCount10 rootCount10.impure.name 5 (fun _ : Unit => [.tagged 0])
    (fun _ => boolVal (decide (count 10 = 10))) [()] = false := by decide

end CertiLeanTest.Readback.Validate
