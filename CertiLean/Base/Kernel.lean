/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Base.Kernel.Evaluation
public import CertiLean.Tactic.Certify.Bridge

/-!
# Kernel commands for recorded programs

Recorded source modules import this file to check the compiler run with
`check_bridge` and its equations with the kernel. Code needing only the kernel
imports `Base.Kernel.Evaluation` when no bridge check is needed.
-/

public meta section

namespace CertiLean.EndToEnd
open Lean Meta Elab Tactic Command

/-- Elaborates `kernel_value`: elaborates the closed term at type `type` and adds the compiled definition `name`, in
the current namespace, with the equation `name.eq` by `addValue`; with no doc comment to pass, `name` gets the
docstring that `addValue` generates ("The value of …, computed by the interpreter and checked by the kernel …"). -/
@[command_elab kernelValue]
def elabKernelValue : CommandElab := fun stx => do
  match stx with
  | `(kernel_value $name:ident : $type := $value) =>
      liftTermElabM do
        let type ← Term.elabType type
        let value ← Term.elabTermEnsuringType value type
        Term.synthesizeSyntheticMVarsNoPostponing
        let value ← instantiateMVars value
        if value.hasMVar || value.hasFVar then
          throwError "kernel_value: the value must be closed{indentExpr value}"
        let declName := (← getCurrNamespace) ++ name.getId
        discard <| addValue declName (declName ++ `eq) type value none true
  | _ => throwUnsupportedSyntax

end CertiLean.EndToEnd
