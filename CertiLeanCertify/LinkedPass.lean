/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLeanCertify.Allowance
public import CertiLeanCertify.Claim
public import CertiLeanCertify.PublicationRetries

/-!
# Decisions with the functions of other modules linked

A claim that needs the once cells of a function filled (`needsInitialization`) can lose this premise
in a decision that links the functions of other modules and records the initializers of the closed
terms. `LinkedPass` has the context of these decisions and the budgets of the module that they
share, and `LinkReport` says what one of them linked and recorded. `keptCopies` and `improveLinked`
put the certificate of such a decision in the place of the one before.
-/

public meta section

open Lean Elab

namespace CertiLeanCertify

open CertiLean.Tactic.Certify

/-- What a decision linked into the C file of its function, and what it recorded. -/
structure LinkReport extends Recorded where
  /-- The publication budget prevented a retry or cut it short. The initializer proof may
  still fit the module's separate allowance. -/
  deferred : Bool := false
  /-- The functions of other modules that it linked (`Entry.linked`). -/
  linked : Array Name := #[]
  /-- Those that it did not link, each with the reason (`Entry.unlinked`). -/
  unlinked : Array (Name × String) := #[]
  /-- The module's environment with the linked functions. The report reads in it what the C file of
  the certificate calls (`recordedCallees`). -/
  module? : Option Environment := none
  /-- The bridge compared a section that leaves address-only callbacks as declarations. -/
  sectioned : Bool := false
  /-- Local calls with checked prototypes and separate implementation obligations. -/
  localCalls : Array Name := #[]

/-- Only list imported bodies that occur in the certificate. A callback whose
address occurs in it can have been linked in preparation for a different call.
Its prototype is not a certificate of its body. Keep the cut flag of the full
file that went through the bridge, even if the reader no longer needs a cut. -/
def LinkReport.inSection (report : LinkReport) (part : CertiLean.EndToEnd.Recording) :
    LinkReport := Id.run do
  let bodies := part.localDeclarations.foldl (init := ({} : NameSet)) fun seen d =>
    seen.insert d.name
  let prototypes := part.otherModuleDeclarations.foldl (init := ({} : NameSet)) fun seen d =>
    seen.insert d.name
  let omitted := report.linked.filterMap fun f =>
    if prototypes.contains f && !bodies.contains f then
      some (f, "the section uses only the address of this callback") else none
  return { report with
    sectioned := true
    linked := report.linked.filter bodies.contains
    unlinked := report.unlinked.filter (prototypes.contains ·.1) ++ omitted }

/-- Both the original decision and a late reader charge publication work
against the same per-module allowance. Larger attempts to prove missing
initializer runs charge `improvements`, including for a local reader whose
publication never started. Both counters use the same `budget`. -/
structure LinkedPass where
  context : Context
  source : Environment
  publications : IO.Ref Retries
  improvements : IO.Ref Retries
  budget : Nat

/-- The declarations that `name` reads and the context of a linked retry of `name`, whose steps
share one limit from now on: `retryLimit` of a step, or more for a large recording
(`Context.most?`), and at most what is left of the module's budget. None when the budget is spent.
The number of declarations only controls access to the reserve and never enters the claim. -/
def LinkedPass.retry? (link : LinkedPass) (context : Context) (env : Environment)
    (name : Name) (timings : Bool) : IO (Option (Nat × Context)) := do
  let size := (← context.run env (Compiler.LCNF.collectUsedDecls #[name])).1.1.size
  let retries ← link.publications.get
  let within := retries.limit? link.budget size
  if let some limit := within (retryLimit link.context.maxHeartbeats) then
    return some (size, { link.context with
      maxHeartbeats := limit
      start := some (← IO.getNumHeartbeats)
      most? := link.context.most?.bind within })
  link.publications.modify (·.skip)
  if timings then
    IO.eprintln s!"certify: {name} skips this retry: its module budget is spent"
  return none

/-- The names that a certification copied when the environment `env` holds the certificate of a
linked retry with the local claims beside it (`adoptLinked`): those that the retry copied, `later`,
and those of the local attempt, `earlier`, that a kept claim uses. -/
def keptCopies (env : Environment) (earlier later : NameSet) : NameSet := Id.run do
  let mut names := later
  for name in earlier do if env.contains name then names := names.insert name
  return names

/-- A local reader can need an import through an initializer, even when
the publication search stops before visiting the read. Use the premises of
the actual theorem to decide whether to try the linked proof. A claim from filled
cells needs none, unless it takes the runs of its initializers as a hypothesis. -/
def needsInitialization (env : Environment) (name theoremName : Name) : Bool := Id.run do
  let filled := name ++ `certified.refines_initial_cells
  if env.contains filled then return !(initializersRun env filled).isEmpty
  let some info := env.find? theoremName | return false
  let some form := claimFormOf? env theoremName info.type | return false
  return form.premises.any initializedPremises.contains

/-- Whether the certificate `linked` of a linked retry has claims of the local one beside its own
(`adoptLinked`). -/
def keepsLocal (linked : Certified) : Bool := linked.costs.any (·.step == localClaimsStep)

/-- The certificate `second` in the place of `first`, both with linked functions, or why `first`
stays: `compareLinked`, and `second` has every claim of `first`. The claims of `first` are about
fewer functions of the C file, not about the function alone, so none is kept as `unlinked`. -/
def improveLinked (function : Name) (first second : Certified)
    (before original : Environment) (firstCopies secondCopies : NameSet) :
    Term.TermElabM (Except String Certified) := do
  match ← compareLinked function first second before original firstCopies secondCopies with
  | .error why => return .error why
  | .ok compared => match compared.lost[0]? with
    | some (role, claim, why) => return .error s!"{claim} ({role}): {why}"
    | none => return .ok (← inPlaceOf function first second)

end CertiLeanCertify
