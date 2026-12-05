/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EmitC.Direct.SupportedType

/-!
# Tests for `supported_eq` and `supported_cases`

`supported_eq f` proves that `f x` is the match of `x` on the `ImpureType` patterns, for an `f` whose definition
matches on `SupportedType.ofExpr? x` first. The examples use it on two fresh functions: `isFloat` gives a `Bool` and
its default alternative is reached both by `none` and by other supported types; `width?` gives an `Option`. The negative
cases check that it leaves a goal open when the right side is wrong (`Float32` sent to the default) and when `f` does
not match on `ofExpr?` (`isFloatByEq` compares the expression itself).

`supported_cases` splits the `ofExpr? x` of a hypothesis or of the goal. The examples use it over the matches of
`isFloat` and `width?`: at a local variable `x` (replaced by each supported type's expression), at an `x` that is not a
variable (the first component of a pair), at the constants `ImpureType.uint8` and `ImpureType.uint16`, in the goal and
in a hypothesis. The negative case checks that it fails on a hypothesis without `ofExpr?`.
-/

namespace LeanCodegen.Tactic.SupportedEqTests

open Lean Lean.Compiler.LCNF
open LeanCodegen.EmitC.Correspondence

/-- Whether an impure type is `Float` or `Float32`, by its supported type. -/
def isFloat (type : Expr) : Bool :=
  match SupportedType.ofExpr? type with
  | some .float
  | some .float32 => true
  | _ => false

/-- `isFloat` is the match of its type on the two float patterns. -/
theorem isFloat_eq (type : Expr) :
    isFloat type =
      match type with
      | ImpureType.float
      | ImpureType.float32 => true
      | _ => false := by
  supported_eq isFloat

/-- The bit width of an unsigned fixed-width impure type, by its supported type. -/
def width? (type : Expr) : Option Nat :=
  match SupportedType.ofExpr? type with
  | some .uint8 => some 8
  | some .uint16 => some 16
  | some .uint32 => some 32
  | some .uint64 => some 64
  | _ => none

/-- `width?` is the match of its type on the four unsigned patterns. -/
theorem width?_eq (type : Expr) :
    width? type =
      match type with
      | ImpureType.uint8 => some 8
      | ImpureType.uint16 => some 16
      | ImpureType.uint32 => some 32
      | ImpureType.uint64 => some 64
      | _ => none := by
  supported_eq width?

/-- A wrong right side: `Float32` goes to the default alternative, so `supported_eq` does not close the left
disjunct. -/
example (type : Expr) :
    (isFloat type =
      match type with
      | ImpureType.float => true
      | _ => false) ∨ True := by
  fail_if_success (left; supported_eq isFloat)
  exact .inr trivial

/-- Whether an impure type is `Float` or `Float32`, by comparing the expression itself. -/
def isFloatByEq (type : Expr) : Bool :=
  type == ImpureType.float || type == ImpureType.float32

/-- `isFloatByEq` does not match on `ofExpr?`, so `supported_eq` does not close the left disjunct. -/
example (type : Expr) :
    (isFloatByEq type =
      match type with
      | ImpureType.float
      | ImpureType.float32 => true
      | _ => false) ∨ True := by
  fail_if_success (left; supported_eq isFloatByEq)
  exact .inr trivial

/-- At a local variable: an `isFloat` type is `Float` or `Float32`. -/
theorem eq_float_or_float32_of_isFloat {type : Expr} (floating : isFloat type = true) :
    type = ImpureType.float ∨ type = ImpureType.float32 := by
  unfold isFloat at floating
  supported_cases at floating <;> first | exact .inl rfl | exact .inr rfl | cases floating

/-- At an expression that is not a variable: the goal's `ofExpr?` is generalized with the hypothesis's. -/
example (types : Expr × Expr) (eight : width? types.1 = some 8) :
    SupportedType.ofExpr? types.1 = some .uint8 := by
  unfold width? at eight
  supported_cases at eight <;> first | rfl | cases eight

/-- At a constant, in the goal: `width?` of `UInt16` is 16. -/
example : width? ImpureType.uint16 = some 16 := by
  unfold width?
  supported_cases

/-- At a constant, in a hypothesis: `width?` of `UInt8` is not 16. -/
example (sixteen : width? ImpureType.uint8 = some 16) : False := by
  unfold width? at sixteen
  supported_cases at sixteen
  cases sixteen

/-- `isFloatByEq` does not match on `ofExpr?`, so `supported_cases` fails at its hypothesis. -/
example (type : Expr) (floating : isFloatByEq type = true) : isFloatByEq type = true := by
  unfold isFloatByEq at floating ⊢
  fail_if_success supported_cases at floating
  exact floating

end LeanCodegen.Tactic.SupportedEqTests
