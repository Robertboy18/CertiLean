/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Ground.Literal
public import CertiLean.EndToEnd.Closing.Ground.ValueRuns
public import CertiLean.Tactic.Certify.Decision

/-!
# Reached callers beside a ground claim

The ground route checks a dispatcher call. A covered reader can also have a counted
claim from reached memories at the inline-closure header. They concern different
programs. Keep the first program and give the second its own namespace.
-/

public meta section

namespace CertiLean.Tactic.Certify

open Lean Elab Term CertiLean.EndToEnd

/-- Keep the successful decision and add the covered reader's reached proof, when
the alternate decision supplies it. Recheck every dependency of the second program
and audit the result at its public name. On failure keep the first decision alone. -/
def keepCoveredRead (entry : Before Term.SavedState) (ns : Name) (first : Certified)
    (alternate : DecisionM Certified) : TermElabM Certified := do
  let reached := ns ++ `refines_reached
  let current ← Before.now
  if current.env.contains reached then return first
  -- Recover counted callers for heap objects and constructors. The separate
  -- string routes already tie each literal to the bytes at its initial block.
  let some info := current.env.find? (ns ++ `refines) | return first
  unless [``GroundInitialRefines, ``GroundConstructorInitialRefines,
      ``GroundConstructorInitialRuns, ``GroundValueConstructorInitialRuns].any info.type.isAppOf do
    return first
  let mark ← Mark.now
  let extra ← attemptOr (keep := Option.isSome) (do
    entry.restore
    let second ← match ← alternate.run with
      | .ok second => pure second
      | .error why =>
        noteDropped (ns.str "covered route for the reader") why.summary
        return none
    let checked ← getEnv
    unless second.fragment == "covered" && checked.contains reached do return none
    current.restore
    -- The counted retry also uses `again`. Its header can be different from both.
    let preferred (name : Name) :=
      if name == reached then name else name.replacePrefix ns (ns ++ `again.read)
    let some used ← withOptions (maxRecDepth.set · recordingRecDepth)
      (graftAudited checked entry.env ns [reached] preferred) | return none
    let added := (← getEnv).constants.map₂.foldl (init := []) fun names name _ =>
      if current.env.contains name then names else name :: names
    let cost ← StepCost.since mark "covered reads" added (StepCost.total second.costs).kernel
    return some { first with
      axioms := first.axioms ++ used.filter (!first.axioms.contains ·)
      costs := first.costs.push cost
      kernelHeartbeats := first.kernelHeartbeats.push (cost.step, cost.kernel.heartbeats) })
    fun error => do
      claimFails reached error
      return none
  return extra.getD first

end CertiLean.Tactic.Certify
