/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.Arguments
import CertiLean.Tactic.Certify.Decision
import CertiLean.Tactic.Certify.Heartbeats

/-!
# The reported claim under the assumption on the arguments

A claim at reached memories (`EndToEnd.CountedReachedRuns`, `EndToEnd.CountedStaticReachedRuns`)
takes a premise `pre` on the arguments at the entry. Three of its forms say that the arguments are
values of the types of their parameters: `ParametersOfTypes table types` (values of the types of a
type table), `ParametersRepresent types` (values of a constructor of the layouts of a type) and
`Runtime.SourceReps types` (natural numbers, integers and scalars). Each is the assumption
`ArgumentsRepresent` at argument types that it fixes (`ArgumentsRepresent.ofTypes_iff`,
`ArgumentsRepresent.represent_iff`, `ArgumentsRepresent.sourceReps_iff`), so the claim holds under
the assumption in place of the premise, and the claim under the assumption gives the claim under
the premise again. The same holds of the typed claims of the shaped route with no reached form
(`TypedModuleCallRefines` under `ParametersRepresent`, `TableTypedModuleCallRefines` under
`ParametersOfTypes`), whose claim under the assumption is `ArgumentsModuleCallRefines`.

`add? name selected` adds that claim as `name`, from the claim `selected` that the report reads,
named after it (`f.certified.typed_reached_assumed` from `f.certified.typed_reached`,
`f.certified.refines_reached_assumed` from `f.certified.refines_reached`), by
`EndToEnd.CountedReachedRuns.ofTypes_assumed`, `EndToEnd.CountedReachedRuns.represent_assumed`,
`EndToEnd.CountedReachedRuns.sourceReps_assumed`,
`EndToEnd.CountedStaticReachedRuns.sourceReps_assumed`, `TypedModuleCallRefines.assumed` or
`TableTypedModuleCallRefines.assumed` (`f.certified.typed_assumed` from `f.certified.typed`). The
claim `selected` stays as it is.

Such a claim is optional work, which a verdict does once it is complete and audited (`audited`):
the claim gets its own audit, and when it fails, the environment is restored and the verdict stands
without it. Only an interrupt propagates.
-/

namespace CertiLean.Tactic.Certify.Assumed

open Lean Meta Elab Term

register_option certified.assumedHeartbeats : Nat := {
  defValue := 0
  descr := "a limit, in thousands of heartbeats, of each claim under the assumption on the \
    arguments that a verdict adds once it is complete and audited, counted from the start of the \
    claim (within what is left of the limit under certified.sharedHeartbeats) and checked again at \
    its end, the kernel's work included; 0: the limit of the decision alone"
}

/-- `audited claims`, optional work once a verdict is complete and audited: `claims` adds the
claims that it names, and their audit (`auditedAxioms`) follows, both under a limit of
`certified.assumedHeartbeats` thousand heartbeats of their own when it is set
(`withFreshHeartbeats`, `capHeartbeats`), which is checked again once they end, so that it also
bounds the work in which no check runs; the value of `claims` and the axioms of the claims. Every
error of either but an interrupt, a rejection of the audit and a resource limit included, restores
the environment and is the reason (on one line), so the verdict stands without the claims. -/
def audited {α : Type} (claims : TermElabM (List Name × α)) :
    TermElabM (Except String (α × Array Name)) := do
  let env ← getEnv
  let limit := certified.assumedHeartbeats.get (← getOptions)
  let step : TermElabM (Except String (α × Array Name)) := do
    let (names, value) ← claims
    let axioms ← (auditedAxioms names).run
    unless limit == 0 do Core.checkMaxHeartbeats "assumed"
    return match axioms with
      | .ok axioms => .ok (value, axioms)
      | .error rejection => .error s!"{rejection.phase}: {rejection.reason}"
  let result ← tryCatchRuntimeEx (if limit == 0 then step
      else withFreshHeartbeats (withTheReader Core.Context (capHeartbeats (limit * 1000)) step))
    fun error => do
      if error.isInterrupt then throw error
      return .error ((← error.toMessageData.toString).replace "\n" " ")
  if result matches .error _ then setEnv env
  return result

/-- The corollary that states the claim `type` under the assumption `ArgumentsRepresent` in place
of its premise on the arguments, read off the head of `type` and the form of the premise (the
argument at 8 of `CountedReachedRuns`, at 9 of `CountedStaticReachedRuns`): `fun arguments state =>
ParametersOfTypes ..`, `fun arguments state => ParametersRepresent ..` or `Runtime.SourceReps types`;
the typed claims `TypedModuleCallRefines` and `TableTypedModuleCallRefines`, whose premises are
`ParametersRepresent` and `ParametersOfTypes`; `none` for every other claim. -/
def corollary? (type : Expr) : Option Name :=
  let type := type.consumeMData
  let premise (pre : Expr) : Option Name :=
    match pre.consumeMData with
    | .lam _ _ (.lam _ _ body _) _ =>
        let body := body.consumeMData
        if body.isAppOfArity ``Simulation.Concrete.Heap.ParametersOfTypes 5 then
          some ``EndToEnd.CountedReachedRuns.ofTypes_assumed
        else if body.isAppOfArity ``Simulation.Concrete.Heap.ParametersRepresent 4 then
          some ``EndToEnd.CountedReachedRuns.represent_assumed
        else none
    | pre =>
        if pre.isAppOfArity ``Runtime.SourceReps 1 then
          some ``EndToEnd.CountedReachedRuns.sourceReps_assumed
        else none
  if type.isAppOfArity ``EndToEnd.CountedReachedRuns 9 then premise (type.getArg! 8)
  else if type.isAppOfArity ``EndToEnd.CountedStaticReachedRuns 10 &&
      (type.getArg! 9).consumeMData.isAppOfArity ``Runtime.SourceReps 1 then
    some ``EndToEnd.CountedStaticReachedRuns.sourceReps_assumed
  else if type.isAppOfArity ``CompCert.V318.Concrete.Runtime.TypedModuleCallRefines 9 then
    some ``CompCert.V318.Concrete.Runtime.TypedModuleCallRefines.assumed
  else if type.isAppOfArity ``CompCert.V318.Concrete.Runtime.TableTypedModuleCallRefines 10 then
    some ``CompCert.V318.Concrete.Runtime.TableTypedModuleCallRefines.assumed
  else none

/-- The claims of `f` that `add?` states under the assumption, relative to `f.certified`, each as
`m_assumed` for the claim `m` (`certificateSuffixes` reserves those names). -/
def sources : List Name := [`refines, `typed, `refines_reached, `typed_reached]

/-- Adds the theorem `name`, the claim `selected` under the assumption `ArgumentsRepresent` in
place of its premise on the arguments (`corollary?`), and audits it (`audited`): the name, the
kernel's cost and the axioms. `none` when `selected` has no such premise. The claim is optional, so
every error but an interrupt leaves the environment unchanged and is the reason why the claim is
not added: the corollary does not elaborate, `name` is a constant already (a name collision, which
`certificateSuffixes` reserves), the kernel or the audit rejects the corollary, or a resource limit
stops it (on one line). -/
def add? (name selected : Name) :
    TermElabM (Except String (Option (Name × KernelCost × Array Name))) := do
  let env ← getEnv
  let some info := env.find? selected | return .ok none
  let some corollary := corollary? info.type | return .ok none
  let result ← audited do
    if env.contains name then
      throwError "{name} exists already; certify adds it as the claim {selected} under the \
        assumption that the arguments represent Lean values of the parameter types"
    let value ← mkAppM corollary #[mkConst selected]
    let cost ← addTheorem name (← instantiateMVars (← inferType value)) value
      s!"The claim `{selected}` under the assumption that the arguments represent Lean values of \
        the parameter types (`Simulation.Concrete.Heap.ArgumentsRepresent`, a stated assumption) \
        in place of its premise on the arguments, by `{corollary}`: the premise is the assumption \
        at the argument types of this statement, so this claim gives `{selected}` again."
    return ([name], cost)
  return result.map fun (cost, axioms) => some (name, cost, axioms)

/-- The claim that the report reads of the principal claim `principal` (`claimTheorem`):
`principal_reached` when the environment has it, otherwise `principal`. -/
def reported (env : Environment) (principal : Name) : Name :=
  if env.contains (principal.appendAfter "_reached") then principal.appendAfter "_reached"
  else principal

end CertiLean.Tactic.Certify.Assumed
