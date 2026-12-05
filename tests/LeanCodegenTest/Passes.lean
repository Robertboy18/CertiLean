/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import Lean.Elab.Command
import Lean.Compiler.LCNF.Passes
import LeanCodegen.Impure.Check
import LeanCodegen.Passes.CoalesceRC

/-!
# A test of Lean's `coalesceRC` pass

Two `dec input 1` in a row pass `validateDecl` but not `validateCoalesceInput`. Lean's `coalesceRC` turns them into
one `dec input 2`, which `validateDecl` rejects (a decrement count other than 1 is outside `DeclReady`).
-/

namespace LeanCodegen.Audit.CoalesceRC

open Lean
open Lean.Compiler.LCNF
open LeanCodegen

private def inputId : FVarId := .mk `input

private def inputParam : Param .impure where
  fvarId := inputId
  binderName := `input
  type := default
  borrow := false

private def globals : GlobalInfo where
  functionArity := fun name =>
    if name == `LeanCodegen.Audit.CoalesceRC.reproducer then some 1 else none
  constructorTags := fun _ => []

private def inputDecl : Decl .impure where
  toSignature := {
    name := `LeanCodegen.Audit.CoalesceRC.reproducer
    levelParams := []
    type := default
    params := #[inputParam]
  }
  value := .code <|
    .dec inputId 1 false false none <|
    .dec inputId 1 false false none <|
    .return inputId
  recursive := false
  inlineAttr? := none

run_cmd do
  unless validateDecl globals RuntimeLimits.lean64 inputDecl do
    throwError "the coalescing input unexpectedly failed DeclReady validation"
  if validateCoalesceInput inputDecl then
    throwError "the duplicate-decrement input unexpectedly passed validation"
  let declarations ← Lean.Elab.Command.liftCoreM <|
    (Lean.Compiler.LCNF.coalesceRC.run #[inputDecl]).run
  have hphase :
      Lean.Compiler.LCNF.coalesceRC.phaseOut.toPurity = .impure := rfl
  let output : Decl .impure := hphase ▸ declarations[0]!
  match output.value with
  | .code (.dec fvarId count false false none (.return resultId)) =>
      unless fvarId == inputId && resultId == inputId && count == 2 do
        throwError "unexpected CoalesceRC output"
  | _ =>
      throwError "expected one coalesced decrement"
  if validateDecl globals RuntimeLimits.lean64 output then
    throwError "coalesced decrement unexpectedly satisfies DeclReady"

end LeanCodegen.Audit.CoalesceRC
