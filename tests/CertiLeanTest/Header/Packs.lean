/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import Lean.AddDecl
import Lean.Meta.AppBuilder
import CertiLean.CompCert.V318.Clight

/-!
# Several equations in one check of the kernel

The tests of the header tables prove an equation for each of 268 rows, and each needs a lookup in a
table of that length. A declaration has a kernel cache of its own, so a theorem for each row
evaluates the table again. `addPack` lets the kernel check some rows in one theorem and adds the
theorem of each row, with its own statement, as a projection of it.
-/

namespace CertiLeanTest.Header

open Lean Meta CertiLean.CompCert.V318

/-- `run` at a naming `ident : String → Clight.Ident` of the C names. -/
def withNaming {α : Type} (run : Expr → MetaM α) : MetaM α := do
  withLocalDeclD `ident (← mkArrow (mkConst ``String) (mkConst ``Clight.Ident)) run

/-- Adds the theorems `equations` for all values of `variables`, each by `rfl`. The kernel checks
them in one theorem `pack`, their conjunction, so they share what it has evaluated of the tables. -/
def addPack (pack : Name) (variables : Array Expr) (equations : Array (Name × Expr)) : MetaM Unit := do
  let add (name : Name) (type value : Expr) : MetaM Unit := do
    addDecl <| .thmDecl { name, levelParams := [], type := ← mkForallFVars variables type,
                          value := ← mkLambdaFVars variables value }
  let proofs ← equations.mapM fun (_, equation) => do
    let some (_, left, _) := equation.eq? | throwError "not an equation"
    return (equation, ← mkEqRefl left)
  let (type, value) := proofs.pop.foldr (init := proofs.back!) fun (left, proof) (right, rest) =>
    (mkAnd left right, mkApp4 (mkConst ``And.intro) left right proof rest)
  add pack type value
  let mut rest := mkAppN (mkConst pack) variables
  for (name, equation) in equations.pop do
    add name equation (.proj ``And 0 rest)
    rest := .proj ``And 1 rest
  add equations.back!.1 equations.back!.2 rest

end CertiLeanTest.Header
