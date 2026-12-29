/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Certify.Assumed
public import CertiLean.Tactic.Certify.PublishedImages
public import CertiLean.Tactic.Certify.Shaped.Reached
public import CertiLean.Tactic.Certify.Static.Publication
public import CertiLean.Tactic.Certify.Verdict.State
public import CertiLean.Tactic.Certify.Warm.Reached

/-!
# The principal claim of the certification decision

`principal` picks the claim that certify reports, adds the claims of the same body from the memories reached
from an initial memory and at the published images, audits the axioms of all of them and adds the claim under
the stated assumption. It is meta code and states no theorem itself.
-/

public meta section

namespace CertiLean.Tactic.Certify.Verdict

open Lean Meta Elab
open Lean.Elab.Term (TermElabM elabTermEnsuringType synthesizeSyntheticMVarsNoPostponing
  withDeclName)
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.Tactic

/-- The result of the decision, from the claims of its route (`progress`) and their totals (`totals`). -/
def principal (stated : Stated) (attempts : Attempts) (totals : Totals) (progress : Progress) :
    DecisionM Certified := do
  let { spent, f, ns, recording, recordE, evaluation, evaluationE, validName, checksName, code,
        fragmentText, parameters, refinesName, .. } := stated
  let { moduleCosts?, counted?, run?, covered?, shaped?, .. } := attempts
  let { callTheorems, returnsValue?, returnsAtCalls? } := totals
  let { contractRoute, arrayRoute, groundStatics?, onceRead?, returns?, returnsReason?, total?,
        totalReason?, totalScope?, routeTyped?, groundFallback?, .. } := progress
  let push := stated.push
  let mut { kernelHeartbeats, mark, .. } := progress
  mark ← Mark.now
  -- The principal claim: the typed claim of the shaped route, of the contract shaped route or of
  -- the join route when it states one (`Shaped.Outcome.typed?`, `routeTyped?`), the ground
  -- route's claim after caller allocations (`refines_caller`), or on the once
  -- route and the join route with once reads, the claim with no premise
  -- `refines_initial_closed` or `refines_initial_nested` when certify states it
  -- (`Once.addNoPremiseClaim`), else, at an object once read whose initializer reads ground
  -- statics, the claim `refines_static_closed` from the caller worlds that place them with the
  -- cell cold or warm (`Once.addObjectStaticClaim`); on the contract module route with checked
  -- drops and table reads, the claim at a reached memory with the cells stored
  -- `refines_initial_cells` (`ContractCells.addCounted`). The counted read route can supply
  -- the initial closure heap separately, keeping the general reached claim as well.
  let env ← getEnv
  let onceClaim? := [ns ++ `refines_initial_closed, ns ++ `refines_initial_nested,
    ns ++ `refines_static_closed, ns ++ `refines_initial_cells].find? env.contains
  -- The initializer may forward a ground pointer or a tagged word through a helper. Keep both
  -- original claims and report the concrete warm run after the checked publication stores.
  -- A constant that reads statics set by the module initializer or several cells runs after a
  -- chain of assignments and publications.
  let onceCell? := match onceRead? with
    | some ([cell], _, .proved _, none, false) => some cell
    | _ => none
  let asksTables := onceCell?.isSome || Once.asksTables env refinesName
  let mut publications : Array Name := #[]
  if onceClaim?.isNone then
    if asksTables then
      for (name, kernel) in ← Once.staticPublications ns f evaluation recording
          recordE evaluationE (mkConst validName) (mkConst checksName) onceCell? do
        publications := publications.push name
        kernelHeartbeats := kernelHeartbeats.push (name.getString!, kernel.heartbeats)
        push (← StepCost.since mark "publication" [name] kernel)
        mark ← Mark.now
  -- A builder still expects its earlier warm cells and static pointers. Keep it, and a
  -- single-stage claim that a chain extends, as audited corollaries of the last other claim.
  let publication? := (publications.filter (· != ns ++ `refines_packed)).back?
  let closures? := moduleCosts?.bind fun costs =>
    (costs.find? (·.1 == ns ++ `refines_initial_closures)).map Prod.fst
  let principal := (((shaped?.bind (·.typed?)).map (·.1)) <|> routeTyped?).getD
    ((closures? <|> publication? <|> onceClaim?).getD refinesName)
  -- Each claim also from the memories reached from an initial memory, named after its source
  -- claim `n` as `n_reached` (the name the report classifies, `claimTheorem`): a shaped counted
  -- claim from every memory reached from the initial memory (`ShapedReached.add?`), at
  -- `f.certified.refines` and at the principal claim; a counted warm claim from every memory
  -- reached from an initial world with statics (`WarmReached.add?`) at the principal claim, when
  -- the shaped one does not apply; at scalar parameters also `n_reached_initial`, from the
  -- initial memory of the program (`ShapedReached.withInitial`).
  let mut reachedNames : Array Name := publications.filter (some · != publication?)
  for source in #[refinesName] ++ (if principal == refinesName then #[] else #[principal]) do
    let shapedReached? ← ShapedReached.add? (source.appendAfter "_reached") source
    let reached? ← if shapedReached?.isSome || source != closures?.elim principal (fun _ => refinesName) then
      pure shapedReached?
      else WarmReached.add? (source.appendAfter "_reached") source
    for (name, kernel) in ← ShapedReached.withInitial (EndToEnd.scalarParameters parameters)
        reached? do
      kernelHeartbeats :=
        kernelHeartbeats.push ((name.replacePrefix ns .anonymous).toString, kernel.heartbeats)
      push (← StepCost.since mark "reached" [name] kernel)
      mark ← Mark.now
      reachedNames := reachedNames.push name
  -- Keep the original typed claim and its reached corollary as the reported claims.
  -- Audit the constructed-input corollary alongside them.
  let layout? ← ShapedReached.addLayout? (ns ++ `typed_layout) principal
  if let some (name, kernel) := layout? then
    kernelHeartbeats :=
      kernelHeartbeats.push ((name.replacePrefix ns .anonymous).toString, kernel.heartbeats)
    push (← StepCost.since mark "layout" [name] kernel)
    reachedNames := reachedNames.push name
    mark ← Mark.now
  -- A supplied object image proves what the reader does after publication.
  -- Keep this separate from the primary verdict, which also tracks the initializer. A chain adds
  -- its claim to this one.
  if principal == refinesName || principal == ns ++ `refines_published_chain then
    -- The primary proof is already checked. A resource limit while specializing
    -- its image must leave that proof and its environment intact.
    let attempt : TermElabM (Option (Name × KernelCost)) := attemptOr (do
      if let some ([_], _, _, none, false) := onceRead? then
        Once.addPublished? ns
      else if groundFallback?.isSome then Once.addGroundPublished? ns
      else pure none) fun error => do
        claimFails (ns ++ `refines_published) error
        return none
    let published? ← liftM attempt
    if let some (name, kernel) := published? then
      kernelHeartbeats := kernelHeartbeats.push ("refines_published", kernel.heartbeats)
      push (← StepCost.since mark "published" [name] kernel)
      reachedNames := reachedNames.push name
      mark ← Mark.now
  for suffix in [`refines_initial_cells_reached, `refines_initial_closures_reached] do
    if env.contains (ns ++ suffix) then reachedNames := reachedNames.push (ns ++ suffix)
  -- Audit only the additional applications produced by this decision.
  if let some counted := counted? then
    for suffix in [`refines_direct, `refines_direct_built] do
      let name := ns ++ suffix
      if counted.theorems.any (·.1 == name) then reachedNames := reachedNames.push name
  let theorems := #[refinesName] ++ (if principal == refinesName then #[] else #[principal]) ++
    returns?.toArray ++ callTheorems ++ total?.toArray ++ returnsAtCalls?.toArray ++
    returnsValue?.toArray ++ reachedNames
  let mut axioms ← auditedAxioms theorems.toList
  push (← StepCost.since mark "audit" [])
  -- Optional, after the audited verdict: the claim `m` of `Assumed.source` under the assumption,
  -- `m_assumed` at `Assumed.sources`, audited alone (`Assumed.add?`); a failure only names its reason.
  mark ← Mark.now
  let reported ← Assumed.source f principal
  if Assumed.sources.contains (reported.replacePrefix ns .anonymous) then
    match ← Assumed.add? (reported.appendAfter "_assumed") reported with
    | .ok (some (name, kernel, used)) =>
      kernelHeartbeats :=
        kernelHeartbeats.push ((name.replacePrefix ns .anonymous).toString, kernel.heartbeats)
      push (← StepCost.since mark "assumed" [name] kernel)
      axioms := axioms ++ used.filter (!axioms.contains ·)
    | .ok none => pure ()
    | .error reason => push (← StepCost.since mark s!"assumed, not added: {reason}" [])
  -- A publication that a linked retry can prove or extend.
  let publishing := asksTables && principal == refinesName && total?.isNone
  return {
    fragment := if contractRoute then "contract" else if arrayRoute then "array"
      else if groundStatics?.isSome then "ground"
      else if onceRead?.isSome then "once"
      else if counted?.isSome || run?.isSome then "counted"
      else if covered?.isSome then "covered"
      else if shaped?.isSome then "shaped" else fragmentText
    refines := principal
    publicationHelper? := if publishing then
      Once.missingPublicationHelper? evaluation f onceCell? else none
    publicationImports :=
      if publishing then Once.publicationImports evaluation f else #[]
    returns?, returnsAtCalls?, returnsValue?, returnsReason?, total?, totalScope?, totalReason?,
    groundFallback?,
    axioms, kernelHeartbeats, nodes := code.size, costs := (← spent.get).2 }

end CertiLean.Tactic.Certify.Verdict
