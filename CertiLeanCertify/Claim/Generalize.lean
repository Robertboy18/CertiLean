/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Declaration

/-!
# Refinement for every argument predicate

A call first proved under a representation assumption can later acquire a proof
for all inputs. Keep every generated name and all the caller's binders. Replace
the restricted corollary by a theorem quantified over *any* predicate, and
check its specialization at the original type before publishing the change.
-/

public meta section

namespace CertiLeanCertify

open Lean Elab Meta
open CertiLean.EndToEnd
open CertiLean.Tactic.Certify
open CertiLean.CompCert.V318.Concrete.Runtime (ArgumentsModuleCallRefines ModuleCallUnder)
open CertiLean.Simulation.Concrete.Heap (ArgumentsRepresent)

/-- Use all source executions, or specialize a reached-memory theorem whose
argument condition is `True`. The caller still supplies the same heap and
closure hypotheses at exactly the same depth. -/
private def unrestricted (target runs pre : Expr) : MetaM Expr := do
  if target.isAppOfArity ``ArgumentsModuleCallRefines 10 then
    return ← mkAppM ``ModuleCallUnder.of_selected #[runs, ← mkEqRefl (mkConst ``Bool.true), pre]
  if target.isAppOf ``ClosureWrapperRootsUnder then
    return ← mkAppM ``WrapperExecution.forward #[runs, pre]
  if target.isAppOf ``AccumulatorWrapperRootsUnder then
    return ← mkAppM ``WrapperExecution.accumulator #[runs, pre]
  unless target.isAppOfArity ``CountedReachedRuns 9 do
    throwError "expected a reached call"
  let t ← inferType runs
  unless t.isAppOfArity ``CountedReachedRuns 9 && t.appArg!.getLambdaBody.isConstOf ``True do
    throwError "the reached proof still needs an argument condition"
  let proof := mkAppN (mkConst ``CountedReachedRuns.mono) (t.getAppArgs ++ #[pre, runs])
  let .forallE _ implies _ _ ← inferType proof | throwError "expected an implication"
  mkApp proof <$> forallTelescope implies fun xs _ => mkLambdaFVars xs (mkConst ``True.intro)

/-- The proof specializes at the old precondition, including any disjunction
with a spine condition. This comparison is on theorem types, independently of
how the report describes their premises. -/
private def generalizeEntry (old : ConstantInfo) (witness : Name) :
    Term.TermElabM (KernelCost × Array Name) := do
  let (type, value, back) ← forallTelescope old.type fun xs target => do
    -- A typed module call fixes the predicate through a table and argument
    -- types. Factor out precisely that predicate, keeping every other input.
    let (head, pred) := if target.isAppOfArity ``ArgumentsModuleCallRefines 10 then
        let a := target.getAppArgs
        (mkAppN (mkConst ``ModuleCallUnder) (a.take 4 ++ a.extract 6 10),
          mkApp2 (mkConst ``ArgumentsRepresent) a[4]! a[5]!)
      else (target.appFn!, target.appArg!)
    withLocalDecl `pre .implicit (← inferType pred) fun pre => do
      let run := mkAppN (mkConst witness) xs
      let proof ← unrestricted target run pre
      let type ← mkForallFVars (xs.push pre) (mkApp head pre)
      let value ← mkLambdaFVars (xs.push pre) proof
      let back ← mkLambdaFVars xs (mkApp (mkAppN (mkConst old.name) xs) pred)
      return (type, value, back)
  let cost ← addTheorem old.name type value
    s!"The call for every argument predicate, by `{witness}`. The original argument \
      representation predicate is one specialization."
  let check ← withoutModifyingEnv do
    addTheorem (old.name ++ `specialization) old.type back
      "The unrestricted theorem gives the original call."
  let .ok used ← (auditedAxioms [old.name]).run | throwError "unrestricted proof failed its audit"
  let total : KernelCost := {
    heartbeats := cost.heartbeats + check.heartbeats
    milliseconds := cost.milliseconds + check.milliseconds }
  return (total, used)

/-- Recheck the independent declarations in their original environment, then
prove the unrestricted corollary. If another declaration uses the restricted
theorem the graft restores it and the replacement is rejected. -/
private def replay (base : Environment) (proof prior : Name) :
    Term.TermElabM (KernelCost × Array Name × Nat) := do
  let source ← getEnv
  let old ← getConstInfo prior
  setEnv base
  let added := source.constants.map₂.foldl (init := #[]) fun names name _ =>
    if name == old.name || base.contains name then names else names.push name
  let replay : StateT (NameMap Name) CoreM Unit := do
    for name in added do discard <| graftConstant source base id name
  replay.run' {}
  let (cost, used) ← generalizeEntry old proof
  return (cost, used, ← declarationSize [prior])

/-- Apply the unrestricted proof within the unused portion of the counted
claim budget. A failed replay, including a failed specialization at the original
type, keeps the entire original certificate and its assumption report. -/
def generalizeClaims (base : Environment) (ns : Name) (result : Certified) :
    Term.TermElabM Certified := do
  let some priorCost := result.cells? | return result
  let env ← getEnv
  let candidates := [(`refines_forwarded, `refines_reached_assumed),
    (`refines_header, `typed_reached_assumed), (`refines_numbers, `refines_reached_assumed),
    (`refines_selected, `typed_assumed), (`refines_later, `refines_reached_assumed)]
  let some (proof, prior) := candidates.find? fun (p, a) =>
      env.contains (ns ++ p) && env.contains (ns ++ a) &&
        !base.contains (ns ++ p) && !base.contains (ns ++ a) | return result
  -- A first switch may only discharge the first tag. Keep the spine
  -- hypothesis unless the remaining execution was proved unrestricted.
  if proof == `refines_later &&
      (← getConstInfo (ns ++ proof)).type.getForallBody.isAppOf ``ClosureWrapperRootsUnder then
    return result
  let limit := ownLimit (1000 * certified.cellsHeartbeats.get (← getOptions))
    (← readThe Core.Context).maxHeartbeats
  let spent := 1000 * (priorCost.heartbeats + 1)
  if limit != 0 && spent ≥ limit then return result
  let started ← IO.monoMsNow
  let remaining := limit - spent
  let (checked, heartbeats) ← withOwnAccount remaining <|
    attemptOr (keep := Option.isSome) (do
      let proof ← replay base (ns ++ proof) (ns ++ prior)
      Core.checkMaxHeartbeats "argument predicate"
      return some proof)
    fun error => do
      stepFails ((ns ++ prior).appendAfter " (without its assumption)") error
      return none
  let some (kernel, used, size) := checked | return result
  let extra : StepCost := {
    step := "argument predicate", milliseconds := (← IO.monoMsNow) - started,
    heartbeats := heartbeats / 1000, kernel, size }
  let cost := StepCost.total #[priorCost, extra]
  return { result with
    axioms := result.axioms ++ used.filter (!result.axioms.contains ·)
    cells? := some { cost with step := priorCost.step ++ " and all argument predicates" } }

end CertiLeanCertify
