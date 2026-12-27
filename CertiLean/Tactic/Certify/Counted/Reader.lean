/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Closure.Everywhere
public import CertiLean.EndToEnd.Closing.Route.Context
public import CertiLean.Tactic.Certify.Answers

/-!
# Replaying a reader at the initialized heap

The recording and ordered member indices of the reader stay fixed when its
runtime switches change. Reuse the checked entry conjunction at the new input
names. Body proofs are reusable only when their full statements still agree.
-/

public meta section

namespace CertiLean.Tactic.Certify.CountedRoute

open Lean Meta Elab CertiLean.EndToEnd CertiLean.CompCert.V318.Concrete.Runtime

/-- Share the resolver for the callee argument of a body check. The kernel
checks the original proposition after applying `withResolver`. -/
def shareResolver (input reference check : Expr) : MetaM Expr := do
  let args := check.getAppArgs
  unless check.isAppOfArity ``RouteWitness.check 21 do
    throwError "expected a body check, got{indentExpr check}"
  -- The callee follows the profile, the call table and the declarations.
  let callee := args[9]!
  let calleeTy := mkApp2 (mkConst ``JoinedCallee) args[1]! args[2]!
  let test ← withLocalDeclD `callee calleeTy fun variableE =>
    mkLambdaFVars #[variableE] (mkAppN check.getAppFn (args.set! 9 variableE))
  let same ← mkEqRefl (mkApp (mkConst ``Closing.Input.recording) reference)
  let current ← mkEqRefl (mkApp (mkConst ``Closing.Input.directContext) input)
  return mkAppN (mkConst ``Closing.Input.withResolver)
    #[args[1]!, args[2]!, input, reference, same, callee, current, test, ← mkEqRefl (toExpr true)]

/-- Supply the reader's earlier proof when a second check states the same fact.
The hook still publishes and kernel-checks the new statement, including every
runtime parameter and the relation answering foreign calls. -/
def replayReader (hooks : Module.Hooks) (original repeated : Name) : Module.Hooks :=
  let checks := [`entries_ready, `bodies_ready, `ready, `body_ready, `body_ready_everywhere]
  let prior := checks.map fun suffix => (repeated ++ suffix, original ++ suffix)
  { hooks with addTheorem := fun n type value doc => do
    if let some name := prior.lookup n then
      if (← getEnv).contains name then
        let checked ← Answers.atAnswers name
        if ← withNewMCtxDepth <| isDefEq (← inferType checked) type then
          return ← hooks.addTheorem n type checked doc
    hooks.addTheorem n type value doc }

end CertiLean.Tactic.Certify.CountedRoute
