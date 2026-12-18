/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.Contract.OwnedCosts

/-!
# Instances of the costs of the owned-locals flow of a module

* `module_costsTable`: in the module `[f, g]` with `g p := inc p; dec[ref] p; return p` and
  `f p := let y := g p; return y`, `OwnedFlow.costsTable?` finds `g` (headroom 1) in its first round
  and `f` (the cost 1 of its call of `g`) in the second.
* `module_costsCheck`: `OwnedFlow.costsCheck` accepts those costs, and
  `module_moduleCostsCheck`: `OwnedFlow.moduleCostsCheck` accepts the module.
* `self_costsTable`: a declaration whose `let` calls itself has no table.
* `module_moduleCallTypesCheck`: `OwnedFlow.moduleCallTypesCheck` accepts the module in a context
  that gives every local the object type; `untyped_moduleCallTypesCheck`: it rejects the module in a
  context that gives no local a type.

Each instance is one module; the check and its soundness hold for every module.
-/

namespace CertiLeanTest.Heap.OwnedCosts

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318
open CertiLean.EmitC

/-- The owned object parameter `name`. -/
def owned (name : Name) : Param .impure where
  fvarId := .mk name
  binderName := name
  type := ImpureType.object
  borrow := false

/-- The declaration `name` with one owned object parameter `p` and the code `code`. -/
def unary (name : Name) (code : Code .impure) : Decl .impure where
  toSignature := { name, levelParams := [], type := ImpureType.object, params := #[owned `p] }
  value := .code code
  recursive := false
  inlineAttr? := none

/-- `let y := callee p`. -/
def callLet (callee : Name) : LetDecl .impure where
  fvarId := .mk `y
  binderName := `y
  type := ImpureType.object
  value := .fap callee #[.fvar (.mk `p)]

/-- `let y := callee p; return y`. -/
def callOf (callee : Name) : Code .impure :=
  .let (callLet callee) (.return (.mk `y))

/-- `g p := inc p; dec[ref] p; return p` (headroom 1) and `f p := let y := g p; return y`, the
caller first. -/
def module : List (Decl .impure) :=
  [unary `f (callOf `g),
    unary `g (.inc (.mk `p) 1 true false (.dec (.mk `p) 1 true false none (.return (.mk `p))))]

/-- The table: `g` in the first round with its headroom 1, then `f` with the cost 1 of its call. -/
theorem module_costsTable : OwnedFlow.costsTable? module 4 = some [(`g, 1), (`f, 1)] := by
  decide +kernel

/-- The check accepts the costs of the table. -/
theorem module_costsCheck :
    OwnedFlow.costsCheck module (OwnedFlow.costsOfTable [(`g, 1), (`f, 1)]) 4 = true := by
  decide +kernel

/-- The table that `OwnedFlow.costsTable?` finds passes the check. -/
theorem module_moduleCostsCheck : OwnedFlow.moduleCostsCheck module 4 = true := by decide +kernel

/-- A `let` call of a declaration of itself has no costs: they add up. -/
theorem self_costsTable : OwnedFlow.costsTable? [unary `h (callOf `h)] 4 = none := by decide +kernel

/-- The emitter context at the LP64 target whose locals have the type `localType`. -/
def context (localType : FVarId → Option Expr) : Direct.Context where
  localName := fun _ => none
  localType := localType
  functionInfo := fun _ => none
  joinInfo := fun _ => none
  currentFunction := `f
  currentParameters := #[]
  closureMaxArgs := 16
  target := .lp64
  targetValid := by simp [Surface.TargetModel.Valid, Surface.TargetModel.lp64,
    Surface.IntegerModel.Valid, Surface.IntegerModel.lp64]
  inlineExpansion := fun _ _ _ => none

/-- With every local of the object type, the argument `p` of the call of `g` in `f` has the type
of the parameter of `g`. -/
theorem module_moduleCallTypesCheck :
    OwnedFlow.moduleCallTypesCheck (context fun _ => some ImpureType.object) module = true := by
  decide +kernel

/-- With no local typed, the argument `p` of the call of `g` in `f` has no type. -/
theorem untyped_moduleCallTypesCheck :
    OwnedFlow.moduleCallTypesCheck (context fun _ => none) module = false := by
  decide +kernel

end CertiLeanTest.Heap.OwnedCosts
