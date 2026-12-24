/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Route.Images
import CertiLean.Tactic.Certify.Decision
import CertiLean.EndToEnd.Closing.Covered.JoinsEntry
import CertiLean.EndToEnd.Closing.Covered.ScalarJoinsEntry
import CertiLean.Base.Attempt

/-! # Counted image proofs alongside the covered route -/

namespace CertiLean.Tactic.Certify

open Lean Meta Lean.Elab.Term
open CertiLean.EndToEnd CertiLean.CompCert.V318.Concrete.Runtime

/-- Use the program, declaration, function and callees from the covered claim.
The counted proof must check at those exact arguments, including its tag switch. -/
private def proveImages (old counted : Expr) (name : Name) : TermElabM KernelCost := do
  let x := old.getAppArgs
  let y := (← inferType counted).getAppArgs
  let declarations := x[4]!
  let globals := mkApp (mkConst ``GlobalInfo.ofDecls) declarations
  let prim := mkApp2 (mkConst ``Runtime.Primitives.withPartialApply) (mkConst ``Source.Model.prims) globals
  unless ← isDefEq x[3]! prim do throwError "different primitives in the covered call"
  let helpers ← mkAppM ``List.tail #[y[2]!]
  let small := y[7]!.isConstOf ``Bool.true
  let rule := if small then ``HeaderRouteModuleCallRefines.taggedImages
    else ``HeaderRouteModuleCallRefines.images
  let mut proof := mkAppN (mkConst rule)
    #[mkApp (mkConst ``RouteConfig.toRouteNeeds) y[0]!, x[0]!, x[5]!, helpers, x[6]!, y[5]!, counted]
  for _ in [:2] do
    let .forallE _ condition _ _ ← whnf (← inferType proof) | throwError "missing name check"
    proof := mkApp proof (← mkDecideProof condition)
  let check (term : Expr) : TermElabM Expr := do
    let .forallE _ eq _ _ ← whnf (← inferType term) | throwError "missing code check"
    let some (_, _, rhs) := eq.eq? | throwError "expected an equality"
    return mkApp term (← mkEqRefl rhs)
  proof ← check proof
  proof ← check (mkApp proof declarations)
  proof ← check proof
  if small then proof ← check proof
  let runtime := (← inferType proof).getAppArgs[1]!
  let head := if small then ``TaggedImageRuns else ``ImageRuns
  let type := mkApp5 (mkConst head) x[0]! runtime declarations x[6]! x[5]!
  if small then
    return ← addTheorem name type proof
      "The counted execution on a constructor image needs only the covered tag bounds at entry."
  addTheorem name type proof
    "Every terminating typed closed call on a constructor image returns in the counted \
      runtime. The placement may share fields and roots and hold full-width boxed scalars."

/-- Try the image theorem only on covered calls without added externs.
For bounded switches, also check the code and keep the tag premise. Restore the existing proofs and messages if any check fails. -/
def countedImages? (original counted name : Name) : TermElabM (Option (KernelCost × Array Name)) := do
  let env ← getEnv
  let some old := env.find? original | return none
  unless [``CoveredCasesEntryRefines, ``CoveredJoinsEntryRefines, ``CoveredJoinsPresentEntryRefines,
      ``CoveredScalarJoinsEntryRefines, ``CoveredScalarJoinsPresentEntryRefines].any
      old.type.isAppOf do return none
  let some info := env.find? counted | return none
  unless info.type.isAppOfArity ``HeaderRouteModuleCallRefines 8 do return none
  let args := info.type.getAppArgs
  unless args[6]!.isConstOf ``Bool.false do return none
  attemptOr (keep := Option.isSome) (do
    let cost ← proveImages old.type (mkConst counted) name
    let .ok axioms ← (auditedAxioms [name]).run | return none
    return some (cost, axioms))
    fun error => do
      trace[CertiLean.kernel] "no image claim for {original}: {error.toMessageData}"
      return none

end CertiLean.Tactic.Certify
