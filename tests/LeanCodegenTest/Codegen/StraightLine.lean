/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.GetOr0.Source
import LeanCodegen.Simulation.Concrete.StraightLine.Check

/-!
# Tests for `StraightLineReady.check`

The kernel runs the check on straight-line bodies with each kind of `let`,
and `StraightLineReady.of_check` turns the result into the certificate. Bodies
outside the shape (a string literal, a natural literal at `UInt32.size`, a
scalar destination for an erased value, a `cases`) fail the check.
-/

namespace LeanCodegen.Tactic.StraightLineTests

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318.Concrete.Runtime

/-- A `let` of `value` at type `type`, followed by `next`. -/
def letBody (index : Nat) (type : Expr) (value : LetValue .impure) (next : Code .impure) :
    Code .impure :=
  .let { fvarId := ⟨.num `_uniq index⟩, binderName := .num `_x index, type, value } next

/-- The impure object type `tobj`. -/
def tobj : Expr := .const `tobj []

/-- The type `UInt32`. -/
def uint32 : Expr := .const ``UInt32 []

/-- An erased object, a natural literal, and a `UInt32` literal, then a return. -/
def chain : Code .impure :=
  letBody 1 tobj .erased <|
    letBody 2 tobj (.lit (.nat 7)) <|
      letBody 3 uint32 (.lit (.uint32 42)) (.return ⟨.num `_uniq 3⟩)

example : StraightLineReady chain := .of_check (by decide +kernel)

example : StraightLineReady (.return ⟨.num `_uniq 1⟩) := .of_check (by decide +kernel)

example : StraightLineReady.check (letBody 1 tobj (.lit (.str "x")) (.return ⟨.num `_uniq 1⟩)) =
    false := by
  decide +kernel

example : StraightLineReady.check
    (letBody 1 tobj (.lit (.nat UInt32.size)) (.return ⟨.num `_uniq 1⟩)) = false := by
  decide +kernel

example : StraightLineReady.check (letBody 1 uint32 .erased (.return ⟨.num `_uniq 1⟩)) =
    false := by
  decide +kernel

example : StraightLineReady.check EndToEnd.GetOr0.code = false := by
  decide +kernel

end LeanCodegen.Tactic.StraightLineTests
