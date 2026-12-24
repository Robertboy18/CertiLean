/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanCertify.Statement

/-! # Recovering the original theorem statement -/

namespace CertiLeanTest.Certify.Statement

open Lean CertiLeanCertify

theorem original (argument : Nat) : argument = argument := rfl
theorem renamed (value : Nat) : value = value := rfl
theorem premised (_ : False) (argument : Nat) : argument = argument := rfl
theorem narrowed : (0 : Nat) = 0 := rfl

run_cmd Elab.Command.liftCoreM do
  let observeType := fun name => do
    let row ← Statement.observe "refines" name
    ofExcept (row.getObjVal? "type")
  let type ← observeType ``original
  unless type == (← observeType ``renamed) do throwError "binder spelling changed the statement"
  for altered in [``premised, ``narrowed] do
    if type == (← observeType altered) then throwError "missed a changed statement: {altered}"
  let accepted ← try
    discard <| Statement.observe "refines" ``Nat.succ
    pure true
  catch _ => pure false
  if accepted then throwError "a constructor was recorded as a theorem"
  let levels := Statement.expr [`first] 0 (.sort (.param `first))
  unless levels.toOption.isSome && levels.toOption ==
      (Statement.expr [`renamed] 0 (.sort (.param `renamed))).toOption do
    throwError "universe parameter spellings affect statement identity"
  for invalid in [Expr.bvar 0, .sort (.param `unbound), .fvar ⟨`free⟩, .mvar ⟨`meta⟩,
      .sort (.mvar ⟨`meta⟩)] do
    if (Statement.expr [] 0 invalid).isOk then throwError "accepted an open expression"
  let first := nameComponents (.str .anonymous "a.b")
  if first == nameComponents `a.b || nameComponents (.num `a 1) == nameComponents (.str `a "1") then
    throwError "distinct declaration names serialized identically"

end CertiLeanTest.Certify.Statement
