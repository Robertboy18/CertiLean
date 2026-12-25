/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanCertify.Claim.Report

/-!
# The claims that the report lists, and what a linked certificate keeps of them

`certificateRoles` names every claim that the report lists for a certified function, with its role.
The report and the comparison of two certificates of one function read this one list, so a claim
that the report shows is always compared.

`linkedCellsObstacle?` decides whether a certificate with linked callees takes the place of the
local one: when it removes a premise and no listed claim is lost or says less (`lostClaims`).

This is code of the report: it states no theorem.
-/

open Lean Elab Meta
open CertiLean.EndToEnd
open CertiLean.Tactic.Certify

namespace CertiLeanCertify

/-- The roles of the claims whose theorems are about the definition of the function, not about its
code: the return, total and warm-total claims. -/
def definitionRoles : List String :=
  ["returns", "returnsAtCalls", "returnsValue", "total", "warmTotal"]

/-- The total correctness theorem of `function` from one shared initialized memory, when this
certification proved it (`added`). A declaration with the same suffix in an imported module does not
establish this claim. -/
def claimWarmTotal? (env : Environment) (function : Name) (added : Array Name) : Option Name := do
  let claim := function ++ `certified.total_warm
  guard (added.contains claim)
  let .thmInfo info ← env.find? claim | none
  guard (info.type.isAppOfArity ``Scale.WarmTotal 9)
  return claim

/-- The claim with releases of owned objects of any kind (`ReleasedRoute.beside`), when this certification
proved it (`added`). It is beside the principal claim when the other claims of its route hold too. The
report does not print it, `--statements` records it, and a linked certificate has to keep it. -/
def claimReleased? (function : Name) (added : Array Name) : Option Name :=
  let claim := function ++ `certified.released
  if added.contains claim then some claim else none

/-- The row of a function certified by the header route, none on every other route. -/
def certifiedRow? (function : Name) (certified : Certified) : MetaM (Option HeaderRow) :=
  if certified.fragment == headerFragment then headerRow? function else pure none

/-- The header row `row` of a report that lists the claims `roles`: it has the premise `System.Platform.numBits = 64`
when its own theorem has it or one of these claims, whose premises do not give it (`headerPlatform`). -/
def _root_.CertiLean.Tactic.Certify.HeaderRow.ofClaims (env : Environment) (row : HeaderRow)
    (roles : List (String × Name)) : HeaderRow :=
  let asks (claim : Name) := (env.find? claim).any fun info =>
    (leadingBinders info.type).any (CertiLean.Tactic.Header.isPlatformPremise ·.2)
  { row with platform := row.platform || roles.any (asks ·.2) }

/-- Every claim that the report lists for the certified function `function`, with its role: the
principal claim and those beside it (`claim`, of `reportedClaim`), the theorems that the certificate
names (`Certified.returns?` to `Certified.total?`), those found next to the principal claim among
the theorems `added` by the certification, and the theorem `row?` of the header route
(`certifiedRow?`). -/
def certificateRoles (env : Environment) (function : Name) (certified : Certified)
    (claim : ReportedClaim) (added : Array Name) (row? : Option Name) : List (String × Name) :=
  let refines := claim.principal
  let role (name : String) (claim? : Option Name) := claim?.toList.map (name, ·)
  [(certified.kind.text, refines)] ++
    role "reached" claim.beside? ++
    role "filled" (claimFilled? refines added) ++
    role "trees" (claimTrees? refines added) ++
    role "returns" certified.returns? ++
    role "returnsAtCalls" certified.returnsAtCalls? ++
    role "returnsValue" certified.returnsValue? ++
    role "total" certified.total? ++
    role "warmTotal" (claimWarmTotal? env function added) ++
    role "cold" ((claimCold? env refines).map (·.1)) ++
    role "initial" ((claimOnceInitial? env refines).map (·.1)) ++
    role "reachedInitial" ((claimReachedInitial? env refines (some added)).map (·.1)) ++
    role "headerRow" row? ++ claim.others

/-- Whether `new` assumes nothing about the runs of closures that `old` does not. Functions that are
not known (`ClosureRuns.built?`) count as all of them. -/
def ClosureRuns.within (new old : ClosureRuns) : Bool :=
  new.hypotheses.all old.hypotheses.contains && new.conditions.all old.conditions.contains &&
    (!new.arguments || old.arguments) &&
    match old.built?, new.built? with
    | none, _ => true
    | some _, none => false
    | some old, some new => new.all old.contains

/-- What the report states of one claim that it lists, read off its statement (`readClaim`). -/
structure ClaimReading where
  /-- The premises, none when certify does not classify the statement. -/
  premises? : Option (Array String)
  /-- The runtime scope. -/
  scope : String
  /-- The reached memories that the statement names, with the premises at any other memory. -/
  memories? : Option ReachedMemories := none
  /-- What these memories cannot hold of the arguments. -/
  domains : Array ArgumentDomain := #[]
  /-- The constants and once cells whose initializers run by its hypothesis (`initializersRun`). -/
  runs : Array Name := #[]
  /-- What it assumes about the runs of the functions of closures. -/
  closures? : Option ClosureRuns := none
  deriving Repr, Inhabited

/-- What the report states of the claim `claim` of `function`, which takes `takes`, in the current
environment. The cold claim and the claim from the initial memory of the once route have premises of
their own (`claimCold?`, `claimOnceInitial?`). -/
def readClaim (function : Name) (takes : Takes) (claim : Name) : MetaM ClaimReading := do
  let env ← getEnv
  let ((premises?, scope), memories?) := claimReportWithReached env claim
  let own? := ((claimCold? env claim).map fun (cold, head, premises) => (cold, premises, head)).or
    ((claimOnceInitial? env claim).map fun (initial, premises) => (initial, premises, scope))
  let (premises?, scope) := match premises?, own?.filter (·.1 == claim) with
    | none, some (_, premises, scope) => (some premises, scope)
    | _, _ => (premises?, scope)
  let closures? ← match env.find? claim with
    | some info => closureRuns? info.type
    | none => pure none
  return { premises?, scope, memories?, closures?, runs := initializersRun env claim
           domains := ← domainsAt function takes claim scope memories? }

/-- In what the claim read as `new` says less than the one read as `old`, none when in nothing: it
has a premise, a domain, or a hypothesis on initializers or on closures that the old one lacks, or
other memories or another runtime. The last two are texts, so any difference between them counts. -/
def ClaimReading.loss? (old new : ClaimReading) : Option String := Id.run do
  let (some before, some after) := (old.premises?, new.premises?)
    | return some "certify does not classify its statement"
  let premises := after.filter (!before.contains ·)
  unless premises.isEmpty do return some s!"it has the premises {premises} too"
  unless new.scope == old.scope && new.memories? == old.memories? do
    return some s!"it has the scope {new.scope}"
  let domains := new.domains.filter (!old.domains.contains ·)
  unless domains.isEmpty do return some s!"it has the domains {domains.map ArgumentDomain.name} too"
  let runs := new.runs.filter (!old.runs.contains ·)
  unless runs.isEmpty do return some s!"it takes the runs of {runs} as a hypothesis too"
  if let some closures := new.closures? then
    unless old.closures?.any closures.within do return some "it assumes more runs of closures"
  return none

/-- The types of the constants with which a certificate names its C file: the program, a function of it, the recorded
bodies and the whole recording. The file of a linked certificate has further functions, which the report names, so
these constants differ in the two certificates of one function, and a claim is about the C code of its own certificate. -/
def fileTypes : List Name := [
  ``CertiLean.CompCert.V318.Concrete.CheckedProgram, ``CertiLean.CompCert.V318.Clight.Function,
  ``CertiLean.EndToEnd.Closing.Input, ``CertiLean.EndToEnd.Recording]

/-- Whether every constant of `names` that is not of `before` has the same type and the same value in the environments `old`
and `new`, which both extend `before`, and so have the constants that these name. The value of a constant of
`fileTypes` can differ, and the proof of a theorem. -/
def sameConstants (before old new : Environment) (names : Array Name) : Bool := Id.run do
  let mut pending := names
  let mut seen : NameSet := {}
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    if before.contains name || seen.contains name then continue
    seen := seen.insert name
    let (some first, some second) := (old.find? name, new.find? name) | return false
    unless first.type == second.type do return false
    pending := pending ++ second.type.getUsedConstants
    if second.type.getAppFn.constName?.any fileTypes.contains then continue
    if first.isTheorem && second.isTheorem then continue
    let (some first, some second) := (first.value?, second.value?) | return false
    unless first == second do return false
    pending := pending ++ second.getUsedConstants
  return true

/-- Whether the claim `claim` has the same statement in the environments `old` and `new`: the same expression, whose
constants are the same (`sameConstants`). -/
def sameStatement (before old new : Environment) (claim : Name) : Bool :=
  sameConstants before old new #[claim]

/-- `variables` gives for some binders of a new claim a binder of the old one, both as de Bruijn indices below all binders
of their claims. `old` and `new` are the types of these binders, the outermost first. The types of two that correspond have
to be the same at `variables`, and so have those of the variables that the types name. The result has these too. -/
partial def sameTypes? (old new : Array Expr) (variables : Array (Option Expr)) : Option (Array (Option Expr)) := do
  let mut found := variables
  for position in [0:new.size] do
    let some other := (← variables[position]?) | continue
    let .bvar index := other | none
    guard (index < old.size)
    found ← matchHoles new.size 0 (← new[position]?) (← old[old.size - 1 - index]?) found
  if found == variables then some found else sameTypes? old new found

/-- Whether each hypothesis of `new` is one of `old` at one choice of a variable of the old claim for each variable of the new
one, of the same type (`sameTypes?`). So the new claim asks nothing that the old one does not ask, also when two of its
hypotheses are about one variable. The hypotheses are below all binders of their claims, whose types are `oldTypes` and
`newTypes`. The result is the choice, none when there is none. -/
partial def hypothesesWithin? (oldTypes newTypes : Array Expr) (old new : List Expr)
    (variables : Array (Option Expr) := .replicate newTypes.size none) : Option (Array (Option Expr)) :=
  match new with
  | [] => some variables
  | hypothesis :: rest => old.findSome? fun other => do
      let variables ← sameTypes? oldTypes newTypes (← matchHoles newTypes.size 0 hypothesis other variables)
      hypothesesWithin? oldTypes newTypes old rest variables

/-- Whether the claim `new` of `env` has no hypothesis that the claim `old` of `original` lacks (`hypothesesWithin?`). The
report has one text for all hypotheses with one head, so the whole expressions are compared, and the constants in them and
in the types of their variables. What a variable ranges over is no hypothesis, and what the conclusion of a claim asks is
compared as the report states it. -/
def hypothesesKept (before original env : Environment) (old new : Name) : Bool := Id.run do
  let (some first, some second) := (original.find? old, env.find? new) | return false
  let (asked, types) := claimHypotheses env new second.type
  let (known, oldTypes) := claimHypotheses original old first.type
  let some variables := hypothesesWithin? oldTypes types known.toList asked.toList | return false
  let named := (types.zip variables).filterMap fun (type, other?) => other?.map fun _ => type
  return sameConstants before original env ((asked ++ named).flatMap (·.getUsedConstants))

/-- The claims of the list `listed`, which the report has for `function` in the environment `original`, that
the list `roles` of the current environment lacks or that say less there, each with its role and the reason.
Both environments extend `before`, and the certification in the current one added the theorems `added`.

Each claim is read again in both environments (`ClaimReading.loss?`), also when its statement is the same
expression: that names definitions which each certification generated for itself. What the report states of
a claim about the definition of the function (`definitionRoles`) does not say at which arguments it holds,
and of a claim that certify does not classify it states nothing, so these have to keep their statements
(`sameStatement`). A theorem of `before`, as the row of the header route, is the same in both. -/
def lostClaims (function : Name) (before original : Environment)
    (listed roles : List (String × Name)) (added : Array Name) :
    MetaM (Array (String × Name × String)) := do
  let env ← getEnv
  let takes ← takenBy function
  let mut lost := #[]
  for (role, claim) in listed.eraseDups do
    let kept := roles.any fun (other, theoremName) =>
      theoremName == claim && (other == role || !definitionRoles.contains role)
    let why? ← if !kept then pure (some "the report no longer lists it") else
      if before.contains claim then pure none else
      if !added.contains claim then pure (some "another attempt added it") else do
        let same := sameStatement before original env claim
        let old ← withEnv original (readClaim function takes claim)
        if old.premises?.isNone && same then pure none else
        if definitionRoles.contains role && !same then pure (some "it has another statement") else
          pure <| (old.loss? (← readClaim function takes claim)).orElse fun _ =>
            if hypothesesKept before original env claim claim then none
            else some "it has another hypothesis, which the report only names"
    if let some why := why? then lost := lost.push (role, claim, why)
  return lost

/-- Why the certificate `second` of a linked retry does not take the place of the local one,
`first`: the first requirement that fails, `none` when it does. `original` is the environment of
the local certificate and the current one that of the retry; both extend `before`, with the copied
constants `firstCopies` and `secondCopies`. Both certificates are read as the report states them
(`reportedClaim`, `certificateRoles`):

* the linked claim proves the runs of all initializers (`initializersRun`) and has no premise and no
  domain that the local claim lacks. The local claim has another premise, or takes such runs as a
  hypothesis;
* each claim that the report lists for the local certificate, and its claim `released`, is listed for the
  linked one and says no less there (`lostClaims`). Theorems about single steps can differ: they are no
  claims;
* it depends on no assumption.

The claims of both are about the C code of the function, in the linked one with the bodies of the
linked functions, and the report names these. -/
def linkedCellsObstacle? (function : Name) (first second : Certified)
    (before original : Environment) (firstCopies secondCopies : NameSet) :
    MetaM (Option String) := do
  let env ← getEnv
  let added := addedTheorems before env secondCopies
  unless added.contains second.refines do return some s!"another attempt added {second.refines}"
  let next ← reportedClaim function second.refines added
  let runs := initializersRun env next.reported
  unless runs.isEmpty do return some s!"{next.reported} takes the runs of {runs} as a hypothesis"
  let localAdded := addedTheorems before original firstCopies
  let (old, row?) ← withEnv original do
    return (← reportedClaim function first.refines localAdded, ← certifiedRow? function first)
  let some premises := old.premises? | return some s!"certify does not classify {old.reported}"
  let some left := next.premises? | return some s!"certify does not classify {next.reported}"
  unless left.all premises.contains && (left.size < premises.size ||
      !(initializersRun original old.reported).isEmpty) do
    return some s!"{next.reported} has the premises {left}"
  unless hypothesesKept before original env old.reported next.reported do
    return some s!"{next.reported} has another hypothesis, which the report only names"
  unless next.domains.all old.domains.contains do
    return some s!"it adds the domains {next.domains.map ArgumentDomain.name}"
  let beside (added : Array Name) (claim : ReportedClaim) : List (String × Name) :=
    ("reported", claim.reported) :: (claimReleased? function added).toList.map ("released", ·)
  let listed := certificateRoles original function first old localAdded (row?.map (·.row)) ++
    beside localAdded old
  let roles := certificateRoles env function second next added
    ((← certifiedRow? function second).map (·.row)) ++ beside added next
  let lost ← lostClaims function before original listed roles added
  if let some (role, claim, why) := lost[0]? then return some s!"{claim} ({role}): {why}"
  let assumed := claimAssumptions env added.toList
  return if assumed.isEmpty then none else some s!"it has the assumptions {assumed}"

end CertiLeanCertify
