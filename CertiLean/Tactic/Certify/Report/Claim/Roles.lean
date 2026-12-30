/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Certify.Report.Claim.Report

/-!
# The claims that the report lists, and what a linked certificate keeps of them

`certificateRoles` names every claim that the report lists for a certified function, with its role.
The report and the comparison of two certificates of one function read this one list, so a claim
that the report shows is always compared.

`adoptLinked` puts a certificate with linked callees in the place of the local one when it removes a
premise (`compareLinked`). When a listed claim would be lost or say less (`lostClaims`), the local
claims stay beside the linked ones.

This is code of the report: it states no theorem.
-/

public meta section

open Lean Elab Meta
open CertiLean.EndToEnd
open CertiLean.Tactic.Certify

namespace CertiLeanCertify

/-- The roles of the claims whose theorems are about the definition of the function, not about its code
alone: the return, total, warm-total and initialized claims, and `f.certified.computes`, whose result is `f` at the
arguments. They say nothing of another function with the same code (`Entry.replacedBy`). -/
def definitionRoles : List String :=
  ["returns", "returnsAtCalls", "returnsValue", "computes", "total", "warmTotal", "totalAfterCells"]

/-- The total correctness theorem of `function` from initialized memory, when this
certification proved it (`added`). A declaration with the same suffix in an imported module does not
establish this claim. -/
def claimWarmTotal? (env : Environment) (function : Name) (added : Array Name) : Option Name := do
  let claim := function ++ `certified.total_warm
  guard (added.contains claim)
  let .thmInfo info ← env.find? claim | none
  guard (info.type.isAppOfArity ``Scale.WarmTotal 9 ||
    info.type.isAppOfArity ``OnceTotal.Correct 13 || cachedWarm function info.type)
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
  let assignment := function ++ `certified.registered.assignment
  [(certified.kind.text, refines)] ++
    role "assignment" (if certified.fragment == "registeredAction" &&
      added.contains assignment then some assignment else none) ++
    role "reached" claim.beside? ++
    role "filled" (claimFilled? refines added) ++
    role "trees" (claimTrees? refines added) ++
    role "returns" certified.returns? ++
    role "returnsAtCalls" certified.returnsAtCalls? ++
    role "returnsValue" certified.returnsValue? ++
    role "total" certified.total? ++
    role "warmTotal" (claimWarmTotal? env function added) ++
    role "totalAfterCells" (claimTotalAfterCells? env function added) ++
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
  /-- Whether it takes a `cases` with a default arm only at tags below `2 ^ 32` (`boundsTags`). -/
  tagsBounded : Bool := false
  /-- Whether it is a claim from the filled once cells (`fromFilledCells`), also with the initializers
  evaluated, so that `runs` is empty. -/
  filled : Bool := false
  deriving Repr, Inhabited

/-- What the report states of the claim `claim` of `function`, which takes `takes`, in the current
environment. The cold claim and the claim from the initial memory of the once route have premises of
their own (`claimCold?`, `claimOnceInitial?`), in which a constant has the name that `rename` gives it. -/
def readClaim (function : Name) (takes : Takes) (claim : Name) (rename : Name → Name := id) :
    MetaM ClaimReading := do
  let env ← getEnv
  let ((premises?, scope), memories?) := claimReportWithReached env claim takes
  let own? := ((claimCold? env claim rename).map fun (cold, head, premises) => (cold, premises, head)).or
    ((claimOnceInitial? env claim rename).map fun (initial, premises) => (initial, premises, scope))
  let (premises?, scope) := match premises?, own?.filter (·.1 == claim) with
    | none, some (_, premises, scope) => (some premises, scope)
    | _, _ => (premises?, scope)
  let closures? ← match env.find? claim with
    | some info => closureRuns? info.type
    | none => pure none
  return { premises?, scope, memories?, closures?, runs := initializersRun env claim
           tagsBounded := (env.find? claim).any (boundsTags env ·.type)
           filled := fromFilledCells env claim
           domains := ← domainsAt function takes claim }

/-- The claims of `roles`, the claims that a verdict lists with their roles, whose premises the
report lists beside those of the claim `selected` that `Entry.premises` gives: every one but
`selected` and the cold, initial and initial-memory claims, which carry their premises
(`Entry.coldClaim?`, `Entry.initialClaim?`, `Entry.reachedInitial?`). -/
def listedRoles (roles : List (String × Name)) (selected : Name) : List (String × Name) :=
  roles.filter fun (role, claim) =>
    claim != selected && !["cold", "initial", "reachedInitial"].contains role

/-- A claim that the report lists beside the one in front (`listedRoles`). -/
structure ListedClaim where
  /-- Its role in the report (`certificateRoles`). -/
  role : String
  /-- The theorem. -/
  claim : Name
  /-- What the report states of it, read off its own statement. -/
  reading : ClaimReading
  /-- Its runtime scope, for a claim whose memories no other line of the report gives. -/
  scope? : Option String := none
  deriving Repr, Inhabited

/-- What the claim leaves out: the arguments that its memories cannot hold or that its statement does not
pass (`domainsAt`), and for a claim at held heaps the objects outside `HeapHeld`. -/
def ListedClaim.domains (listed : ListedClaim) : Array ArgumentDomain :=
  (if listed.role == "built" || listed.role == "localWorldHeld" then #[.builtMemories] else #[]) ++
    listed.reading.domains

/-- The domains of a claim that leaves out `domains` and takes a default arm only at tags below `2 ^ 32`
when `tagsBounded`, as the report prints them. -/
def domainTexts (domains : Array ArgumentDomain) (tagsBounded : Bool) : Array String :=
  domains.map (·.text) ++ if tagsBounded then #[defaultArmDomain] else #[]

/-- The claims `claims` (its role in the report and its theorem) of `function`, which takes `takes`, each
with what the report states of it. Every one is read off its own statement (`readClaim`): a theorem that
certify does not classify has no premises, which is not a report of no premises, and a claim whose
memories cannot hold the arguments has the same premise and the same domains here as in front. `includeScope`
gives the claims whose memories no other line of the report gives. -/
def listClaims (function : Name) (takes : Takes) (claims : List (String × Name))
    (includeScope : Name → Bool := fun _ => false) : MetaM (Array ListedClaim) :=
  claims.eraseDups.toArray.mapM fun (role, claim) => do
    let reading ← readClaim function takes claim
    return { role, claim, reading
             scope? := if includeScope claim && reading.premises?.isSome then some reading.scope else none }

/-- The claims of a certified function, as its row of the report has them (`rowClaims`). -/
structure RowClaims where
  /-- The principal claim, the one in front and those beside them. -/
  claim : ReportedClaim
  /-- Every claim that the row lists, with its role (`certificateRoles`). -/
  roles : List (String × Name)
  /-- What the report states of the claim in front (`ReportedClaim.reported`). -/
  front : ClaimReading
  /-- When the claim in front is about the definition of the function (`definitionRoles`): the one that is
  in front without the claims about the definition, for the functions that this one implements. -/
  codeFront? : Option (Name × ClaimReading) := none
  /-- The other claims (`listedRoles`). -/
  listed : Array ListedClaim

/-- The claims of the certificate `certified` of `function` in the current environment, to which its
certification added the theorems `added`, with the theorem `row?` of the header route
(`certifiedRow?`). -/
def rowClaims (function : Name) (certified : Certified) (added : Array Name) (row? : Option Name) :
    MetaM RowClaims := do
  let env ← getEnv
  let claim ← reportedClaim function certified.refines added
  let roles := certificateRoles env function { certified with refines := claim.principal } claim added row?
  let definition := (roles.filter (definitionRoles.contains ·.1)).map (·.2)
  let codeFront? ← if certified.kind != .refines || !definition.contains claim.reported then pure none else do
    let code ← reportedClaim function certified.refines (added.filter (!definition.contains ·))
    pure (some (code.reported, ← readClaim function code.takes code.reported))
  -- No other line of the report gives the memories of the claims beside the principal one.
  let assignment := (roles.lookup "assignment").toList
  let unread := claim.beside?.toList ++ claim.others.map (·.2) ++ assignment
  let front ← readClaim function claim.takes claim.reported
  let front := if assignment.isEmpty then front else
    { front with scope := "The refinement covers the registered IO action at " ++
        front.scope ++ ". The assignment theorem checks the emitted statement group. " ++
        "Termination of the initializer and execution of the store are separate obligations." }
  return { claim, roles, codeFront?, front
           listed := ← listClaims function claim.takes (listedRoles roles claim.reported) unread.contains }

/-- In what the claim read as `new` says less than the one read as `old`, none when in nothing: it
has a premise, a domain, the bound on tags, or a hypothesis on initializers or on closures that the
old one lacks, or other memories or another runtime. The last two are texts, so any difference between
them counts. -/
def ClaimReading.loss? (old new : ClaimReading) : Option String := Id.run do
  let (some before, some after) := (old.premises?, new.premises?)
    | return some "certify does not classify its statement"
  let premises := after.filter (!before.contains ·)
  unless premises.isEmpty do return some s!"it has the premises {premises} too"
  unless new.scope == old.scope && new.memories? == old.memories? do
    return some s!"it has the scope {new.scope}"
  let domains := new.domains.filter (!old.domains.contains ·)
  unless domains.isEmpty do return some s!"it has the domains {domains.map ArgumentDomain.name} too"
  if new.tagsBounded && !old.tagsBounded then
    return some "it takes a `cases` with a default arm only at tags below 2 ^ 32"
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

/-- What the report states of the first claim of the certificate `certified` of `function` in the
current environment, and the claims that another certificate would have to keep, each with its role:
those that the report lists (`certificateRoles`), the first one as `reported`, and the claim with
releases of owned objects (`claimReleased?`) as `released`. The certification added the theorems
`added`. -/
def listedClaims (function : Name) (certified : Certified) (added : Array Name) :
    MetaM (ReportedClaim × List (String × Name)) := do
  let claim ← reportedClaim function certified.refines added
  let row? ← certifiedRow? function certified
  return (claim, certificateRoles (← getEnv) function certified claim added (row?.map (·.row)) ++
    ("reported", claim.reported) :: (claimReleased? function added).toList.map ("released", ·))

/-- How the certificate of a linked retry compares with the local one (`compareLinked`). -/
structure LinkedComparison where
  /-- The claims that the report lists for the local certificate, each with its role. -/
  listed : List (String × Name)
  /-- Those of them that the linked certificate lacks or that say less there, each with its role
  and the reason (`lostClaims`). -/
  lost : Array (String × Name × String)

/-- A new, checked initializer run on LP64. Apart from the word width it
can require only premises already present on the reader. A supplied run
or a theorem inherited from an import does not qualify. -/
def targetRun (env original : Environment) (claim : Name) (added : Array Name)
    (allowed : Array String) : Bool :=
  let width := "System.Platform.numBits = 64"
  !original.contains claim && added.contains claim &&
    (env.find? claim).any (fun info => evaluatedRun info.type) &&
    (claimReport env claim).1.any fun ps =>
      ps.contains width && ps.all fun p => p == width || allowed.contains p

/-- The checked LP64 run must contain the exact portable statement as its
first conjunct. Compare the binder types, permit just the additional width
premise, then unfold one evaluated conclusion. This checks the program,
ordered initializer tables, runtime and reader postcondition together. -/
private def sameStartup (env : Environment) (portable target : Name) : Bool := Id.run do
  let some p := env.find? portable | return false
  let some q := env.find? target | return false
  unless evaluatedRun q.type do return false
  let mut left := p.type.consumeMData
  let mut right := q.type.consumeMData
  while left.isForall do
    unless right.isForall && left.bindingDomain! == right.bindingDomain! do return false
    left := left.bindingBody!.consumeMData
    right := right.bindingBody!.consumeMData
  let .forallE _ width conclusion _ := right | return false
  unless CertiLean.Tactic.Header.isPlatformPremise width do return false
  let conclusion := conclusion.consumeMData
  let some head := conclusion.getAppFn.constName? | return false
  let some value := (env.find? head).bind (·.value?) | return false
  let result := (value.beta conclusion.getAppArgs).consumeMData
  return result.isAppOfArity ``And 2 && result.getArg! 0 == left.liftLooseBVars 0 1

/-- The certificate `second` of a linked retry against the local one, `first`: the first
requirement that fails, or the claims that the report would lose. `original` is the environment of
the local certificate and the current one that of the retry; both extend `before`, with the copied
constants `firstCopies` and `secondCopies`. Both certificates are read as the report states them
(`listedClaims`). The requirements are:

* the linked claim proves the runs of all initializers (`initializersRun`) and has no premise and no
  domain that the local claim lacks, and no other hypothesis that the report only names
  (`hypothesesKept`). The local claim has another premise, or takes such runs as a hypothesis.
  A separate LP64 proof can also improve a reader. When the report selects a portable claim
  conditional on initialization, it must list the old reader and the proof of those
  same runs beside that claim;
* the linked certificate depends on no assumption.

The linked claim may take a `cases` with a default arm only at tags below `2 ^ 32` where the local one
takes it at every tag (`boundsTags`): a linked function can have such a `cases`. Then the local claim
counts as lost, so a replacement has to keep it.

With `publication` the linked claim is one about the publication of a once cell, the run that a
publication retry is for. It is another theorem than the local claim, with a scope of its own, so it
has none of these requirements. The claims that the report would lose are the same.

Theorems about single steps can differ: they are no claims. The claims of both are about the C code
of the function, in the linked one with the bodies of the linked functions, and the report names
these. -/
def compareLinked (function : Name) (first second : Certified)
    (before original : Environment) (firstCopies secondCopies : NameSet)
    (publication : Bool := false) : MetaM (Except String LinkedComparison) := do
  let env ← getEnv
  let added := addedTheorems before env secondCopies
  unless added.contains second.refines do
    return .error s!"another attempt added {second.refines}"
  let (next, roles) ← listedClaims function second added
  let (old, listed) ← withEnv original <|
    listedClaims function first (addedTheorems before original firstCopies)
  let lost ← lostClaims function before original listed roles added
  if publication then return .ok { listed, lost }
  let some premises := old.premises? | return .error s!"certify does not classify {old.reported}"
  let some left := next.premises? | return .error s!"certify does not classify {next.reported}"
  let runs := initializersRun env next.reported
  -- The portable claim can require runs that a separate LP64 claim proves.
  -- Keep both only if the report still lists the reader beside them.
  let target := function ++ `certified.refines_initial_cells_lp64
  let side := listedRoles roles next.reported
  let beside := !runs.isEmpty && next.reported == function ++ `certified.refines_initial_cells &&
    side.any (·.2 == old.reported) && side.any (·.2 == target) &&
    sameStartup env next.reported target
  let extra := (next.reported == old.reported || beside) && targetRun env original target added left
  unless runs.isEmpty || (beside && extra) do
    return .error s!"{next.reported} takes the runs of {runs} as a hypothesis"
  unless left.all premises.contains && (left.size < premises.size || extra ||
      !(initializersRun original old.reported).isEmpty) do
    return .error s!"{next.reported} has the premises {left}"
  unless hypothesesKept before original env old.reported next.reported do
    return .error s!"{next.reported} has another hypothesis, which the report only names"
  unless next.domains.all old.domains.contains do
    return .error s!"it adds the domains {next.domains.map ArgumentDomain.name}"
  let assumed := claimAssumptions env added.toList
  unless assumed.isEmpty do return .error s!"it has the assumptions {assumed}"
  return .ok { listed, lost }

/-- The certificate `second` of `function` in the current environment, which takes the place of `first`.
Its costs also have the steps of `first` that added no claim (`StepCost.notAdded?`), as far as it
does not have the claim of that step either (`hasStep`). -/
def inPlaceOf (function : Name) (first second : Certified) : MetaM Certified := do
  let env ← getEnv
  let stops := first.costs.filter fun cost => cost.notAdded?.any fun (step, _) =>
    !hasStep env (function ++ `certified) step
  return { second with costs := StepCost.withStops second.costs stops }

/-- The step in the costs of a certificate that adds the local claims beside the linked ones
(`adoptLinked`). -/
def localClaimsStep : String := "local claims"

/-- Put the certificate `second` of a linked retry in the place of the local one, `first`, in the
current environment, that of the retry: the certificate, or why the local one stays
(`compareLinked`, with the same arguments).

The bodies of the linked functions can need more of the caller than the C code without them, so a
local claim can be lost while the linked certificate removes a premise. Then no claim is dropped:
every claim of the local certificate about the code is added beside the linked ones under
`function.certified.unlinked` (`unlinkedName`), with everything that it uses. The kernel checks
these constants again and the audit reads their axioms (`graftNamed`), and each claim is read
again under its new name and may not say less than before (`ClaimReading.loss?`), where the premises
of the local claim name each constant as the graft does. A lost theorem about the
definition of the function (`definitionRoles`) keeps the local certificate. What a limit stopped in the
local decision stays among the costs (`inPlaceOf`). On an error the environment is not to be used. -/
def adoptLinked (function : Name) (first second : Certified)
    (before original : Environment) (firstCopies secondCopies : NameSet)
    (publication : Bool := false) : TermElabM (Except String Certified) := do
  let compared ← match ← compareLinked function first second before original firstCopies
      secondCopies publication with
    | .error why => return .error why
    | .ok compared => pure compared
  let linked ← getEnv
  let certified := function ++ `certified
  let reason ← match compared.lost.find? (definitionRoles.contains ·.1) <|> compared.lost[0]? with
    | some (role, claim, why) => do
      let reason := s!"{claim} ({role}): {why}"
      if definitionRoles.contains role then return .error reason
      pure reason
    | none => do
      -- A counted reader of the linked file does not replace the independent
      -- proof for its local file. Keep both when publication also succeeds.
      let reader := certified ++ `refines_counted
      unless linked.contains (certified ++ `refines_published_chain) &&
          linked.contains reader && compared.listed.any (·.2 == reader) do
        return .ok (← inPlaceOf function first second)
      pure "the publication chain has a separate local reader"
  let claims := (compared.listed.filter fun (role, claim) =>
    !definitionRoles.contains role && !before.contains claim).map (·.2) |>.eraseDups
  let kept := unlinkedName certified claims
  let mark ← Mark.now
  let some (axioms, names) ← withOptions (maxRecDepth.set · recordingRecDepth) <|
      graftNamed original before certified claims kept
    | return .error s!"{reason}, and the local claims do not check beside the linked ones"
  let takes ← takenBy function
  for claim in claims do
    let old ← withEnv original <| readClaim function takes claim fun name => (names.find? name).getD name
    let new ← readClaim function takes (kept claim)
    if old.premises?.isNone && new.premises?.isNone then continue
    if let some why := old.loss? new then return .error s!"{kept claim}: {why}"
  let added := (← getEnv).constants.map₂.foldl (init := []) fun names name _ =>
    if linked.contains name then names else name :: names
  let second ← inPlaceOf function first second
  return .ok { second with
    axioms := second.axioms ++ axioms.filter (!second.axioms.contains ·)
    costs := second.costs.push (← StepCost.since mark localClaimsStep added) }

end CertiLeanCertify
