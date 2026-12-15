/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Body.FieldShapedCalls

/-!
# The shape checker under claims

`pairBody` is the impure body that Lean 4.35 gives a function of a structure `Pair` with a `Bool`
flag and two lists, `if c.both then listEmpty c.left && listEmpty c.right else listEmpty
c.left`: a scalar read of the flag, a `cases` on it, object projections of the two lists, and
calls of `listEmpty`, a function of the module whose parameter needs the list shape. The checks
are kernel evaluations:

* `codeClaimShapeOk` accepts it at the list shape for the projected locals and the claims of the
  parameter on both fields (`accepted`);
* it rejects it without the claims (`rejected_without_claims`), as `codeShapeOk` does
  (`codeShapeOk_rejects`): an object projection gets a shape only from a claim;
* it rejects it when the projected locals have no shape (`rejected_without_shapes`): the call
  arguments then do not fit the parameter shape of `listEmpty`.
-/

namespace CertiLeanTest.Heap.ClaimShapeCheck

open Lean Lean.Compiler.LCNF CertiLean.Simulation.Concrete.Heap

/-- The parameter `c`. -/
def x1 : FVarId := ⟨`x_1⟩
/-- The flag. -/
def x2 : FVarId := ⟨`x_2⟩
/-- The left list in the `false` arm. -/
def x3 : FVarId := ⟨`x_3⟩
/-- The result in the `false` arm. -/
def x4 : FVarId := ⟨`x_4⟩
/-- The left list in the `true` arm. -/
def x5 : FVarId := ⟨`x_5⟩
/-- The right list in the `true` arm. -/
def x6 : FVarId := ⟨`x_6⟩
/-- The first result in the `true` arm. -/
def x7 : FVarId := ⟨`x_7⟩
/-- The second result in the `true` arm. -/
def x8 : FVarId := ⟨`x_8⟩
/-- The parameter of `listEmpty`. -/
def xp : FVarId := ⟨`p⟩
/-- The type of every local. -/
def ty : Expr := .const `obj []

/-- The shape of a list: `nil` without fields, `cons` with two object fields. -/
def listShape : ObjectShape := .constructor [⟨0, 0, 0, 0⟩, ⟨1, 2, 0, 0⟩]

/-- The constructor `Bool.false`. -/
def boolFalse : CtorInfo := { name := `Bool.false, cidx := 0, size := 0, usize := 0, ssize := 0 }
/-- The constructor `Bool.true`. -/
def boolTrue : CtorInfo := { name := `Bool.true, cidx := 1, size := 0, usize := 0, ssize := 0 }

/-- `let x := v; k`. -/
def letD (x : FVarId) (v : LetValue .impure) (k : Code .impure) : Code .impure :=
  .let { fvarId := x, binderName := x.name, type := ty, value := v } k

/-- A `cases` on a `Bool` local. -/
def u8Cases (d : FVarId) (f t : Code .impure) : Code .impure :=
  .cases ⟨`Bool, ty, d, #[.ctorAlt boolFalse f, .ctorAlt boolTrue t]⟩

/-- The body. -/
def pairBody : Code .impure :=
  letD x2 (.sproj 2 0 x1) <|
    u8Cases x2
      (letD x3 (.oproj 0 x1) <| letD x4 (.fap `listEmpty #[.fvar x3]) <| .return x4)
      (letD x5 (.oproj 0 x1) <| letD x6 (.oproj 1 x1) <|
        letD x7 (.fap `listEmpty #[.fvar x5]) <|
          u8Cases x7 (.return x7) (letD x8 (.fap `listEmpty #[.fvar x6]) <| .return x8))

/-- The declaration `listEmpty` (only its name and parameters matter to the checker). -/
def listEmptyDecl : Decl .impure :=
  { name := `listEmpty, levelParams := [], type := ty,
    params := #[{ fvarId := xp, binderName := `p, type := ty, borrow := true }],
    value := .code (.return xp), inlineAttr? := none }

/-- The signature: the parameter of `listEmpty` has the list shape; no result shapes. -/
def signature : ShapeSignature :=
  { locals := fun name => if name == `listEmpty then
        fun id => if id == xp then some listShape else none
      else fun _ => none,
    result := fun _ => none }

/-- The list shape for the projected locals. -/
def shapes : ShapeContext := fun id =>
  if id == x3 || id == x5 || id == x6 then some listShape else none

/-- The parameter claims the list shape on its fields 0 and 1. -/
def claims : ClaimContext := fun id =>
  if id == x1 then [([0], listShape), ([1], listShape)] else []

/-- Accepted under the claims. -/
theorem accepted :
    codeClaimShapeOk [listEmptyDecl] signature shapes claims none pairBody = true := by
  decide
/-- Rejected without the claims (the projections carry shapes). -/
theorem rejected_without_claims :
    codeClaimShapeOk [listEmptyDecl] signature shapes (fun _ => []) none pairBody = false := by
  decide
/-- Rejected by `codeShapeOk`. -/
theorem codeShapeOk_rejects :
    codeShapeOk [listEmptyDecl] signature shapes none pairBody = false := by
  decide
/-- Rejected when the projections carry no shapes (the call arguments do not fit). -/
theorem rejected_without_shapes :
    codeClaimShapeOk [listEmptyDecl] signature (fun _ => none) claims none pairBody = false := by
  decide
/-- The module `[listEmptyDecl]` passes `checkModule`. -/
theorem module_checked : checkModule [listEmptyDecl] signature = true := by decide

end CertiLeanTest.Heap.ClaimShapeCheck
