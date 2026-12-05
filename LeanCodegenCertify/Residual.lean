/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Codegen.Certify

/-!
# The module's proof of a residual

`certify` proves the certificates of a function `f` in an environment of its own, first without
a closing tactic, so a nonempty residual `f.codegen.residual` stays open there even when the
module closes it with `certify_codegen f by tac`. This module finds the proof of the residual
that this command left in the declarations of the module (`moduleResidualProof?`), and closes the
residual that `certify` generates with it (`closeWithModuleProof`). The proof is not trusted: it
must have the type of the generated residual, and the kernel checks it again as part of the
theorem the residual closes (`f.codegen.body_ready` on the validator route,
`f.codegen.callee.g.computes` on the call route), after the constants of the module it uses are
checked against the generated certificates or copied, each checked by the kernel; the axioms of
that theorem pass the audit of every generated theorem.
-/

namespace LeanCodegenCertify

open Lean Meta Elab

/--
The proof of `name.codegen.residual` in the declarations of the module of `moduleEnv`, when
`certify_codegen name by tac` closed a residual there:
* on the validator route, the argument `holesReady` of
  `BodyModule.check_sound_of_holes` in the proof of `name.codegen.body_ready`;
* on the call route, the proof of a theorem `name.codegen.callee.g.computes` whose statement is
  the value of `name.codegen.residual`, the residual of the callee `g`.

`none` when the module has no definition `name.codegen.residual` or neither of these proofs.
-/
def moduleResidualProof? (moduleEnv : Environment) (name : Name) : Option Expr := do
  let ns := name ++ `codegen
  let some (.defnInfo residual) := moduleEnv.find? (ns ++ `residual) | none
  let soundness := ``LeanCodegen.CompCert.V318.Concrete.Runtime.BodyModule.check_sound_of_holes
  if let (some (.thmInfo ready), some info) :=
      (moduleEnv.find? (ns ++ `body_ready), moduleEnv.find? soundness) then
    let arity := info.type.getForallBinderNames.length
    if let some application := ready.value.find? (·.isAppOfArity soundness arity) then
      return application.appArg!
  let callees := ns ++ `callee
  moduleEnv.constants.map₂.foldl (init := none) fun found constant info =>
    found <|> match info with
      | .thmInfo computes =>
          if callees.isPrefixOf constant && constant.getPrefix != callees &&
              constant.componentsRev.head? == some `computes &&
              computes.type == residual.value then
            some computes.value
          else none
      | _ => none

/--
Close `goal`, the residual `residualName` that certify generates, with `proof`, the proof of the
residual of that name in the module (`moduleResidualProof?`), after `copy`, which adds the
constants of the module that `proof` uses and the environment lacks: the type of `proof` in the
environment must be the residual up to definitional unfolding (`isDefEq`). The kernel checks
`proof` with the theorem the residual closes.
-/
def closeWithModuleProof (residualName : Name) (proof : Expr) (copy : Term.TermElabM Unit)
    (goal : MVarId) : Term.TermElabM Bool := do
  copy
  let type ← try inferType proof catch error =>
    throwError "the proof of {residualName} in the module is not a term of the environment \
      where certify proves the certificates: {error.toMessageData}"
  unless ← isDefEq type (← goal.getType) do
    throwError "the proof of {residualName} in the module does not prove the residual \
      {residualName} that certify generates"
  goal.assign proof
  return true

end LeanCodegenCertify
