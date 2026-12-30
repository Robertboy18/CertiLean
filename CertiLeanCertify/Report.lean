/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Assumption
public import CertiLean.Contract.Rows.Domain
public import CertiLean.Tactic.Certify.Blockers
public import CertiLeanCertify.Claim
public import CertiLeanCertify.Claim.Worlds
public import CertiLean.Tactic.Certify.Report.ClosureRuns
public import CertiLeanCertify.Controlled
public import CertiLeanCertify.Extern
public import CertiLeanCertify.Residual
public import CertiLeanCertify.Statement
public import CertiLeanCertify.TrustPolicy
public import CertiLeanCertify.Work

/-!
# The rows of certify's report

Which constants of a module the report of `lake exe certify` lists (`isReported`), how it prints
names and texts (`printable` escapes the characters of `isUnprintable`, `nameText` quotes the
components that are not identifiers, `nameLt` orders the rows), and the row of one function:
`Entry` with its verdict and callees, its text line (`Entry.line`), the lines that state its claim
(`Entry.claimText`), its other claims (`Entry.listedLines`) and the optional claims that failed with
their reasons (`Entry.notAddedLines`), and its JSON object (`Entry.json`, with the step costs
`StepCost.json` and all of the work `Work.json` under `--timings`, and with every step that a decision
went on without, `DroppedStep`), the ground route's status
(`groundStatus`), the blockers with the ground fallback and the runtime exception marked
(`withGroundFallback`, `withRuntimeException`, `Entry.reportBlockers`), the auxiliaries without a
row of their own (`unreportedAuxiliaries`), the entry of a function with `@[implemented_by]` from
that of its target (`Entry.replacedBy`, `replaceImplemented`) and the text of an external function
(`externText`).
These are definitions of the report only; no theorem is stated here.
-/

public meta section

open Lean Elab
open CertiLean.EndToEnd
open CertiLean.Tactic.Certify

namespace CertiLeanCertify

/-- A local matcher's splitter can be an alias or have its own body. Either contributes
a function when Lean emits it. Realizations for imported matchers stay outside this module. -/
private def reportSplitter (env : Environment) (name : Name) : Bool :=
  match name with
  | .str parent "splitter" => Id.run do
    let publicParent := privateToUserName parent
    unless Meta.isMatcherCore env parent || Meta.isMatcherCore env publicParent do return true
    let localMatcher (n : Name) := env.constants.map₂.contains n && Meta.isMatcherCore env n
    return (localMatcher parent || localMatcher publicParent) && env.constants.map₂.contains name &&
      (Compiler.LCNF.impureExt.getState env).contains name
  | _ => true

/--
Whether `name` is a function of the module that the report lists, unless it is a constant that
the certification of a function generates (see `run`): a definition or an opaque constant that
is not a matcher, a splitter excluded by `reportSplitter`, an
auxiliary recursor or a `noConfusion` construction, and either has a name that is not
internal once its private prefix and macro scopes are erased, or has an impure LCNF
declaration in the module, so that its C code is in the module's C file, or has declaration
ranges, which Lean records for the declarations of the source and not for the constants that
elaboration generates: a private function
(a noncomputable one too), a function whose name starts with an underscore (one with
`@[implemented_by]` or a noncomputable one too), a function a macro
defines under a hygienic name and an initialization function, named or not, are listed, but not
the internal constants that elaboration adds without code, such as `f._sunfold` or the splitter
of a matcher of another module. A recognized constructor index is listed once, under its safe
name, with the recording root of the implementation. The origin decides, not the spelling.
-/
def isReported (env : Environment) (name : Name) (info : ConstantInfo) : Bool :=
    specName env name == name &&
    (!(privateToUserName name).eraseMacroScopes.isInternal ||
      ((Compiler.LCNF.impureExt.getState env).find? name).isSome ||
      (declRangeExt.find? env name).isSome || (ctorIdxImplementation? env name).isSome) &&
    !(Meta.isMatcherCore env name) && !isAuxRecursor env name && !isNoConfusion env name &&
    reportSplitter env name &&
    match info with
    | .defnInfo _ | .opaqueInfo _ => true
    | _ => false

/--
Whether the report prints the character `c` escaped: a control character (C0, delete and C1), a
line or paragraph separator, a mark, embedding or isolate of the bidirectional algorithm, or the
byte order mark, any of which could make a name or a text look like other lines of the report.
-/
def isUnprintable (c : Char) : Bool :=
  c.val < 0x20 || (0x7f ≤ c.val && c.val < 0xa0) || c.val == 0x2028 || c.val == 0x2029 ||
    c.val == 0x200e || c.val == 0x200f || (0x202a ≤ c.val && c.val ≤ 0x202e) ||
    (0x2066 ≤ c.val && c.val ≤ 0x2069) || c.val == 0xfeff

/-- The character `c` as the report prints it: `\u{h}`, `h` its code point in hexadecimal, when
`isUnprintable c`, and `c` otherwise. -/
def charText (c : Char) : String :=
  if isUnprintable c then "\\u{" ++ String.ofList (Nat.toDigits 16 c.toNat) ++ "}" else c.toString

/-- The text `text` with each character escaped as `charText` does. -/
def printable (text : String) : String :=
  text.foldl (fun acc c => acc ++ charText c) ""

/-- Whether the name component `s` is an identifier: an identifier start followed by identifier
characters, none of which is `.`, `«`, `»` or a character that `isUnprintable` accepts. -/
def isPlainComponent (s : String) : Bool :=
  match s.toList with
  | c :: rest => isIdFirst c && rest.all isIdRest
  | [] => false

/--
The name `name` as the report prints it, different for different names: its components separated
by `.`, a number in decimal, a string as it is when `isPlainComponent` accepts it and otherwise
between `«` and `»`, with `\` and `»` preceded by `\` and the characters that `isUnprintable`
accepts written as `charText` does; the anonymous name as `[anonymous]`. `Name.toString` prints
the names with macro scopes, the inaccessible names and those whose first component starts with
`#` or `?` without `«»`, so that `«#a».b` and `«#a.b»` both print as `#a.b`.
-/
def nameText : Name → String
  | .anonymous => "[anonymous]"
  | name => ".".intercalate <| name.components.map fun
      | .num _ n => toString n
      | .str _ s =>
          if isPlainComponent s then s else
          "«" ++ s.foldl (fun acc c =>
            acc ++ if c == '\\' || c == '»' then "\\" ++ c.toString else charText c) "" ++ "»"
      | .anonymous => ""

/-- The domain of the additional claim in the plain report. -/
def ClosureWorldDomain.text (domain : ClosureWorldDomain) : String :=
  s!"{nameText domain.claim} in {nameText domain.world}" ++
    (if domain.adapted then " (adapted bridge)" else "") ++
    s!" over [{", ".intercalate (domain.functions.map nameText)}]. {ClosureWorldDomain.scope} " ++
    s!"Requires {", ".intercalate ClosureWorldDomain.premises.toList}."

/-- Component arrays preserve each name independently of its display string. -/
def ClosureWorldDomain.json (domain : ClosureWorldDomain) : Json :=
  Json.mkObj [("claim", toJson domain.claim.toString), ("claimComponents", nameComponents domain.claim),
    ("world", toJson domain.world.toString), ("worldComponents", nameComponents domain.world),
    ("functions", toJson (domain.functions.map toString)),
    ("functionComponents", toJson (domain.functions.map nameComponents)),
    ("scope", toJson ClosureWorldDomain.scope), ("premises", toJson ClosureWorldDomain.premises),
    ("adapted", toJson domain.adapted)]

/-- The lines of the plain report for the claim over every closed world (`WorldsClaim.everyWorld`): the
theorem with its callers and its scope, or why there is none. -/
def WorldsClaim.callbackLines (worlds : WorldsClaim) : Array String :=
  match worlds.everyWorld with
  | .ok every => #[s!"    worlds callbacks: {every.callbacks}: {nameText every.claim}",
      s!"    worlds callbacks domain: {every.callers}",
      s!"    worlds callbacks scope: {worlds.everyScope every}",
      s!"    worlds closed terms: {every.closedTermsText}"]
  | .error reason => #[s!"    worlds callbacks: {reason}"]

/-- The fields of `WorldsClaim.json` for the claim over every closed world. -/
def WorldsClaim.callbackFields (worlds : WorldsClaim) : List (String × Json) :=
  match worlds.everyWorld with
  | .ok every => [("callbacks", toJson every.callbacks),
      ("callbacksClaim", toJson every.claim.toString),
      ("callbacksNeeds", toJson (every.needs.map toString)),
      ("callbacksNeedsComponents", toJson (every.needs.map nameComponents)),
      ("callbacksDomain", toJson every.callers),
      ("callbacksScope", toJson (worlds.everyScope every)),
      ("closedTerms", toJson every.closedTermsKind),
      ("closedTermsText", toJson every.closedTermsText)]
  | .error reason => ("callbacks", toJson reason) ::
      ["callbacksClaim", "callbacksNeeds", "callbacksDomain", "callbacksScope", "closedTerms",
        "closedTermsText"].map (·, Json.null)

/-- The lines of the plain report for the claim over all worlds, in the form of
`Entry.listedLines`. -/
def WorldsClaim.lines (worlds : WorldsClaim) : Array String :=
  #[s!"  worlds claim: {nameText worlds.claim}"] ++
    worlds.domains.map (s!"    worlds domain: {·}") ++
    worlds.premises.map (s!"    worlds premise: {·}") ++
    #[s!"    worlds scope: {worlds.scope}"] ++
    names "needs" (some worlds.needs.toArray) ++ names "stored" worlds.stored? ++
    (worlds.member?.toArray.map fun member => s!"    worlds member: {nameText member}") ++
    worlds.callbackLines ++ worlds.outcomes?.toArray.flatMap fun runs =>
      #[s!"  any runtime: {RuntimeClaims.outcome}",
        s!"    with the caller’s closure condition: {nameText runs.caller}",
        s!"    over a closed world of certified functions: {nameText runs.worlds}"]
where
  /-- One line for each name of the list `names?`. -/
  names (label : String) : Option (Array Name) → Array String
    | none => #[s!"    worlds {label}: names that certify cannot read"]
    | some names => names.map fun name => s!"    worlds {label}: {nameText name}"

/-- The JSON of the claim over all worlds. The field `member` is the theorem that the function may
be in a world, or `null`. The fields `needs` and `stored` have the functions that this certificate
does not certify and that a world for a caller has: `needs` those that the module partially applies,
and `stored` those from which the closures in its closed terms can come, with the constants of other
C files among them (`WorldsClaim.stored?`). `stored` is `null` when certify cannot read it.

The field `callbacks` is `certified` when there is the claim over every closed world. When this claim
asks that the world has some functions, `callbacks` is a sentence with their names, and they are the
list `callbacksNeeds`. The theorem is in `callbacksClaim` and its callers and scope are in
`callbacksDomain` and `callbacksScope`. When there is no such claim, `callbacks` is the reason and the
other fields are `null`. `closedTerms` is `none` when the module of this certificate reads no closed
terms, `program` when the claim is about the states that the program reaches, and `domain` when it has
a condition on their closures (`EveryWorldClaim`). `closedTermsText` has for `program` the condition on
the other code of the program, and for `domain` the condition with the reason why it stays. Both
fields say nothing about the closed terms of the functions of a world. -/
def WorldsClaim.json (worlds : WorldsClaim) : Json :=
  Json.mkObj <| worlds.callbackFields ++
    (worlds.outcomes?.toList.map fun runs => ("runtimeOutcomes", Json.mkObj [
      ("withCaller", toJson runs.caller.toString), ("overWorlds", toJson runs.worlds.toString),
      ("conclusion", toJson RuntimeClaims.outcome)])) ++
    [("claim", toJson worlds.claim.toString), ("claimComponents", nameComponents worlds.claim),
    ("member", toJson (worlds.member?.map toString)),
    ("needs", toJson (worlds.needs.map toString)),
    ("stored", toJson (worlds.stored?.map (·.map toString))), ("domains", toJson worlds.domains),
    ("premises", toJson worlds.premises), ("scope", toJson worlds.scope)]

/-- The order of the report: by `Name.toString`, and by `nameText` between names that print the
same. -/
def nameLt (left right : Name) : Bool :=
  left.toString < right.toString ||
    (left.toString == right.toString && nameText left < nameText right)

/-- What the ground route says of a function: its status and the sentence of the reason. -/
structure GroundStatus where
  /-- `checked`, `exists`, `failed` or `notRun`. -/
  status : String
  /-- The sentence of the reason that gives the status. -/
  reason : String

/--
What the ground route (`groundRejection`, run with the option `certified.ground`) says of the
function `name` with the verdict `verdict`, read off the sentence that it adds to the reason of
phase S: `checked` from `the ground route checks ...`, `exists` from `name.certified.ground exists:
...`, `failed` from `the ground route fails: ...`, each with that sentence up to the end of the
reason (the first of them in the reason when there are several); `certified` when the ground
route certifies the function (the fragment `groundConstantFragment`); and `notRun` when the reason
has none of them or another route certifies the function.
-/
def groundStatus (name : Name) (verdict : Verdict) : GroundStatus :=
  let notRun : GroundStatus := { status := "notRun", reason := "the ground route does not run on \
    the function: it runs in phase S on a simple ground declaration without [init] only" }
  match verdict with
  | .certified certified =>
      if certified.fragment == groundConstantFragment then
        { status := "certified", reason := s!"the ground route certifies {name} with \
            {certified.refines}: in the initial memory of the program, its global points to a \
            static object graph that represents the value that every run of its body in the \
            closed source semantics of the recording returns" }
      else notRun
  | .rejected rejection =>
      let sentences := [("exists", s!"{name ++ `certified ++ `ground} exists: "),
        ("checked", "the ground route checks "), ("failed", "the ground route fails: ")]
      let found := sentences.filterMap fun (status, start) =>
        match rejection.reason.splitOn ("; " ++ start) with
        | before :: rest@(_ :: _) =>
            some (before.length, { status, reason := start ++ ("; " ++ start).intercalate rest })
        | _ => none
      match found.foldl (init := none) fun first? next =>
          match first? with
          | some first => if next.1 < first.1 then some next else first?
          | none => some next with
      | some (_, ground) => ground
      | none => notRun

/-- A step that ended with an error in a decision on a function and that the decision went on without
(`noteDropped`). -/
structure DroppedStep where
  /-- The theorem, without the namespace of the certificate, or the step in words. -/
  step : String
  reason : String
  /-- Whether the certificate has a theorem of that name in the end: another attempt gave it, and its
  form can be weaker. -/
  added : Bool := false

/-- The dropped steps `steps` (`takeDropped`) of the function with the certificate namespace `ns` and the
verdict `verdict`, whose certificate is in `env?`, without those that a rejection or one of its passes
says already. -/
def DroppedStep.ofList (ns : Name) (verdict : Verdict) (env? : Option Environment)
    (steps : Array (Name × String)) : Array DroppedStep :=
  let said : Array String := match verdict with
    | .certified _ => #[]
    | .rejected why => (#[why.summary] ++ why.passes.map PassRejection.summary).map shortReason
  let certified := verdict matches .certified _
  steps.filterMap fun (step, reason) =>
    if said.contains reason then none else some {
      step := (step.replacePrefix ns .anonymous).toString (escape := false), reason
      added := certified && env?.any (·.contains step) }

/-- The verdict of one function, with its name and the functions its code calls. -/
structure Entry where
  name : Name
  /-- The physical recording root when the compiler implements this safe definition separately. -/
  implementation? : Option Name := none
  /-- The compiler declares this C symbol instead of emitting the body.
  Also present on a rejection, so reports can separate missing runtime
  proofs from failures on generated code without parsing diagnostics. -/
  externSymbol? : Option String := none
  /-- FNV-1a of the UTF-8 bytes of the C file of this certificate. -/
  cDigest? : Option String := none
  verdict : Verdict
  /-- The external C functions that the code calls, for a certified function those that the C file
  of its certificate calls (`recordedCallees`), so the bodies of the functions `linked` too, as
  `symbol (declaration)`, except those of
  `tableBodies`, `natCompareBodies` and `ofNatBodies`, then the external functions that the
  bodies of `natCompareBodies` call (`natCompareExterns`) and those that the bodies of
  `ofNatBodies` call (`ofNatExterns`), then the functions of `lean.h` the C of its
  function section calls, as `symbol (lean.h)` (`headerCallsOf`), with the cold paths such as
  `lean_obj_once_cold` in place of `onceBodies` (`HeaderCalls.onceDependencies`). -/
  externs : Array String
  /-- The functions of `lean.h` that only the module initializer for the function calls, as
  `symbol (lean.h)`, those of `externs` left out (`headerCallsOf`). -/
  initializerExterns : Array String := #[]
  /-- The functions with `@[extern]` that the code calls whose symbols are functions of `lean.h`
  that the lowered C file defines by their table body (`HeaderCalls.tableBodies`), as
  `symbol (declaration)`, and for a function with `@[extern]`, its symbol when it is one of
  `tableSymbols`, whose body each lowered unit that calls it defines; `externs` leaves them out. -/
  tableBodies : Array String := #[]
  /-- The functions with `@[extern]` that the code calls whose symbols are `dec` wrappers of the
  `Nat` comparisons that the lowered C file defines by their bodies
  (`HeaderCalls.natCompareBodies`), as `symbol (declaration)`; `externs` leaves them out and
  lists the functions their bodies call (`natCompareExterns`). -/
  natCompareBodies : Array String := #[]
  /-- The functions with `@[extern]` that the code calls whose symbols are the `ofNat` and `ofInt`
  conversions of `lean.h` (`lean_uint8_of_nat` to `lean_usize_of_nat`, `lean_int8_of_nat` to
  `lean_isize_of_nat` and `lean_int8_of_int` to `lean_isize_of_int`), `lean_nat_to_int` or the
  `Int` arithmetic (`lean_int_neg`, `lean_int_add`, `lean_int_sub`, `lean_int_mul`) that the
  lowered C file defines by their bodies (`HeaderCalls.ofNatBodies`), as `symbol (declaration)`;
  `externs` leaves them out and lists the functions their bodies call (`ofNatExterns`). -/
  ofNatBodies : Array String := #[]
  /-- The functions of `lean.h` that the C of the function calls and that the lowered C file
  defines as internal helpers for the once cells of the unit (`HeaderCalls.onceBodies`,
  `ToClight.onceDefinitions`), as `symbol (lean.h)`: `lean_obj_once`, `lean_uint8_once` to
  `lean_usize_once`, `lean_float32_once` and `lean_float_once`; `externs` leaves them out and
  lists the functions their bodies call on the cold path, such as `lean_obj_once_cold`
  (`HeaderCalls.onceDependencies`). -/
  onceBodies : Array String := #[]
  /-- The functions of `externs` that only the cold paths of `onceBodies` call
  (`HeaderCalls.onceDependencies`), such as `lean_obj_once_cold`, as `symbol (lean.h)`. -/
  coldPathExterns : Array String := #[]
  /-- Why the transparent emitter does not print the C of the function, when it does not: the
  functions of `lean.h` it calls are not listed. -/
  unlisted? : Option String := none
  /-- The functions of other modules the code calls that are not external, for a certified function
  those whose bodies the C file of its certificate does not have (`recordedCallees`). A function of
  `linked` is one of them only when a claim about the C file without its body stays beside the
  others (`keepsLocal`). -/
  others : Array Name
  /-- The functions of other modules that certify linked into the C file of the function before
  it certified it (`linkedVerdict`): the certificate is about that C file with their bodies. -/
  linked : Array Name := #[]
  /-- Discovery searched the reader and its initializers with separate bounds. -/
  splitDiscovery : Bool := false
  /-- The functions of other modules that the retry with linked functions did not link, each with the
  reason: the retry that certified the function, or the last one when none did. Empty when the
  function is certified without linked functions. -/
  unlinked : Array (Name × String) := #[]
  /-- The `@[csimp]` theorems of the module whose entries certify's compilation applied where it
  compiled the function (`ControlledCompilation.csimp`). -/
  csimp : Array Name := #[]
  /-- The thousands of heartbeats of the steps that looked for the claim from the filled once cells
  of the function (`ownAccountHeartbeats`) in every decision of it, those whose verdict is dropped
  or rejected afterwards included. `Certified.cells?` is the cost of the one step of the verdict. -/
  cellsHeartbeats : Nat := 0
  /-- All of certify's work for the function, by decision and by part of the report (`Work`); the
  JSON report has it with `--timings`. None for an entry that no decision gave. -/
  work? : Option Work := none
  /-- What the ground route says of the function, with `--ground` (`groundStatus`). -/
  ground? : Option GroundStatus := none
  /-- The premises of the claim of a certified function (`reportedClaim`), none for a function
  that is not certified; the JSON report has them only when there are any. -/
  premises : Array String := #[]
  /-- The claim that `premises` reads (`reportedTheorem`) when it is a claim from filled once cells
  (`fromFilledCells`), with the cells whose initializers run by its hypothesis (`initializersRun`):
  the claim is for the terminating source runs of these initializers, which certify does not show to
  terminate, and `premises` is empty but for a module that applies closures. There are no such cells
  when certify evaluates the initializers (`EndToEnd.EvaluatedCellRuns`). None for another claim and
  for a function that is not certified. The plain report names the theorem after the reached claim and
  prints the cells in the line `  initializers run: ...` (`initializersLines`); the JSON report has
  the theorem in the field `theorems` and the cells in the field `initializersRun`, each only when
  there are any. -/
  filledClaim? : Option (Name × Array Name) := none
  /-- The claim that `premises` reads (`reportedTheorem`) when it is the one from the static objects
  of the program (`EndToEnd.StaticModuleRunsAt`, `refines_initial_statics`); none otherwise, and
  then that claim is among `listed` when the certification added it. The plain report names
  the theorem after the reached claim, the JSON report has it in the field `theorems`. -/
  staticClaim? : Option Name := none
  /-- A source theorem for a static global. It describes initial memory, so
  it is separate from the total correctness of a function call. -/
  staticReadback? : Option Name := none
  /-- The theorem that supplies the premises in the place of the principal claim of the decision, one of `besideNames`:
  the report names it first, and it is the first of the field `theorems` of the JSON report. None when the principal
  claim keeps its place. -/
  countedClaim? : Option Name := none
  /-- A separate refinement of the selected C body. Its scope, premises
  and domains are those of its own entry in `listedClaims`. -/
  bodyRefinement? : Option Name := none
  /-- What the claims of a certified function assume about the runs of the functions of closures,
  each read off its statement (`closureRunRows`): the closures that the module gets from elsewhere,
  as from the arguments, apart from those that it builds itself. A hypothesis of a route that names
  it as a premise too (`namedRunPremises`) is in both. The plain report prints them in the lines
  `  closures run (roles): ...` (`closureRunLines`), the JSON report in the field `closuresRun`. -/
  closuresRun : Array ClosureRunRow := #[]
  /-- A separate theorem for calls restricted to the closures of a checked module. -/
  closureWorld? : Option ClosureWorldDomain := none
  /-- Calls among callable members of this entry’s own checked program. -/
  localWorld? : Option ClosureWorldDomain := none
  /-- The claim over all worlds of certified functions (`worldsClaim?`), which has no hypothesis on
  the runs of closures, for a function whose other claims have one (`closuresRun`), and with
  `--members` for every certified function. The plain report prints it in the lines
  `  worlds claim: ...` (`WorldsClaim.lines`), the JSON report in the field `worlds`. -/
  worlds? : Option WorldsClaim := none
  /-- The claims that certify tried after the verdict and could not add, each with the name of the
  step and the error that stopped it: the claim over all worlds and those over the closures of the
  module, also when the world of the whole module failed (`Entry.withoutSharedWorld`). A claim that the
  function has no use for is not tried, so it is not here. The reports give them with the optional steps
  of the decision (`Entry.notAdded`). -/
  failedClaims : Array (String × String) := #[]
  /-- Every step that ended with an error in the decisions on the function and that these went on without:
  a route that does not take the function, a stronger form of a claim that the kernel rejects, a decision
  before the one of the verdict. Most of these errors are ordinary answers about the function, so the
  plain report does not have them. The JSON report has them in the field `dropped` when there are any.
  The script scripts/dropped.py compares them with a list of the known ones: a new one can be a fault of
  certify that only costs a claim. -/
  dropped : Array DroppedStep := #[]
  /-- The theorem that `premises`, `assumptions` and `level1Scope` are about, so the one that gives a
  certified function its verdict (`ReportedClaim.reported`); none for a function that is not
  certified. The JSON report has it in the field `reported`. -/
  reported? : Option Name := none
  /-- When `reported?` is about the definition of the function (`definitionRoles`): the theorem that takes its
  place for the functions that this one implements, with what the report states of it (`Entry.aboutCode`). -/
  codeFront? : Option (Name × ClaimReading) := none
  /-- The stated assumptions (`@[certilean_assumption]`, `Assumption.assumptionsIn`) that occur in
  the statement of the claim that `premises` reads (`reported?`), directly or inside the
  definitions that it names, not inside its proof; none for a function that is not certified:
  hypotheses of the theorem for which no general proof exists yet. The plain report prints each as
  a line `  assumption: ...` and the JSON report has them in the field `assumptions` when there are
  any. -/
  assumptions : Array Name := #[]
  /-- Every other theorem of a certified function whose statement has stated assumptions, with these
  (`assumingClaims`): the other claims that the report lists and the theorems that the certification
  added to the certifying environment (`addedTheorems`: the claims and facts of nested certificates
  and initializers and the claims grafted from a second decision included). The reports give those of
  a claim of `listed` beside its premises (`Entry.assumptionsOf`) and name each other theorem
  (`Entry.unlistedAssumptions`). -/
  otherAssumptions : Array (Name × Array Name) := #[]
  /-- The domains of the source steps of the externs that the code of a certified function calls
  (`Tactic.Header.stepDomains`, and `claimDomains` for the runtime tables of the claim and for code
  that starts a task), none for a function that is not certified: the source model has
  no step of the extern outside its domain, so the claim says nothing about the runs that call it
  there, such as the premise `n.toNat < smallNatBound lean64` of `USize.toNat`. After them come the
  domains of a claim that does not cover every argument (`argumentDomains`), and
  `defaultArmDomain` when the claim that `premises` reads takes a `cases` with a default arm only at
  tags below `2 ^ 32` (`defaultArmDomains`). The other claims have domains of their own
  (`ListedClaim.domains`). They
  are not premises of the claim's statement; the plain report prints each as a line
  `  domain: ...` under the function, and the JSON report has them in the field `domains` when
  there are any. -/
  domains : Array String := #[]
  /-- The arguments that the claim leaves out (`reportedClaim`): big numbers, and arrays or strings in a
  part whose type does not show them. The JSON report has the names
  in the field `argumentDomains` when there are any (`ArgumentDomain.name`). -/
  argumentDomains : Array ArgumentDomain := #[]
  /-- How the C text of a certified function was compared with Lean's emitter
  (`BridgeComparison.ofVerdict?`), none for a function that is not certified: `exact` with
  `emitCForDecls`; `adapted` when the bridge phase compared its recording with Lean's emitter on
  its sections alone, with the declarations of the closed terms whose chains it leaves out adapted
  (`Recording.isCut`, `declareCut (emitSection ...)`), so that its C text is that of an adapted
  file. A `closureSection` keeps checked function bodies and prototypes for address-only targets.
  The `header` comparison refers to a function of the header route, which certifies
  the runtime body of its header row before the record and bridge phases (`headerVerdict?`);
  `linked cut` for a function whose C file has the bodies of functions of other modules that
  certify linked into it (`linked`), so that its C text is that of a constructed file. The plain
  report prints the line `  bridge: adapted (...)` under an adapted function and
  `  bridge: linked (...)` under a linked one, and the JSON report has the field
  `"bridge": "adapted"`, `"bridge": "closure-section"`, `"bridge": "header"`, `"bridge": "linked"` or
  `"bridge": "linked-adapted"`. After linking, a section has `"bridge": "linked-closure-section"`
  or `"bridge": "linked-closure-section-adapted"` if its enclosing recording omits initializer
  chains. A separate caller uses `"caller-section"` or `"caller-section-adapted"`.
  Its `localCalls` are local helper prototypes with explicit provider obligations.
  A certified function without the field was compared with
  `emitCForDecls` exactly. -/
  bridge? : Option BridgeComparison := none
  /-- Whether certify classifies the statement of the claim of a certified function
  (`claimForm?`): when it does not, `premises` is empty although the statement may have premises,
  and the report says that the claim is unclassified (`claimLines`, `claimFields`). -/
  classified : Bool := true
  /-- The runtime scope of the claim of a certified function (`reportedClaim`), empty for a function
  that is not certified; the plain report prints it as the line `  scope: ...` (`scopeLines`), the
  JSON report has it in the field `level1Scope`. -/
  level1Scope : String := ""
  /-- The reached memories of the claim of a certified function and its premises at any other
  memory (`reportedClaim`), none for a claim that is not from the reached memories: the plain
  report prints them as the lines `  reached: ...` and `  other memories: ...` (`reachedLines`),
  the JSON report as the fields `reachedScope` and `otherMemoryPremises` (`reachedFields`). -/
  reachedMemories? : Option ReachedMemories := none
  /-- The claim from the memories reached from the initial memory of a certified function, named
  after its source claim `n` as `n_reached` (`claimTheorem`), when its certification added one
  (`addedTheorems`); none otherwise.
  The plain report names it after the source claim and the JSON report lists it in the field
  `theorems`. -/
  reached? : Option Name := none
  /-- The claim from argument trees of a certified function, `f.certified.refines_trees`
  (`claimTrees?`), when its certification generated one; none otherwise. The plain report names it
  after the reached claim and the JSON report lists it in the field `theorems`. -/
  trees? : Option Name := none
  /-- Total correctness at the dispatcher from initialized memory. -/
  warmTotal? : Option Name := none
  /-- The caller and value domain of the initialized theorem. -/
  warmScope? : Option String := none
  /-- The cold claim of a certified function of the once route, `f.certified.refines_cold`, with the
  last component of the name of its head and the premises of its statement (`claimCold?`), none
  otherwise; the JSON report has the theorem and the premises in the field `coldClaim`. -/
  coldClaim? : Option (Name × String × Array String) := none
  /-- The claim from the initial memory of the program of a certified function of the once route,
  `f.certified.refines_initial`, with the premises of its statement (`claimOnceInitial?`), none
  otherwise; the JSON report has it in the field `initialClaim`. -/
  initialClaim? : Option (Name × Array String) := none
  /-- The claim from the initial memory of the program of a certified function with a reached
  claim at an entry with scalar parameters, `f.certified.refines_reached_initial`, with the premises
  and the scope of its statement (`claimReachedInitial?`), reported beside the reached claim
  `reached?`, whose corollary at the initial memory it is; none otherwise. The plain report
  prints it as the lines `  initial-memory claim: ...` and `    initial-memory premise: ...`,
  the JSON report has it in the field `reachedInitialClaim`. -/
  reachedInitial? : Option (Name × Array String × String) := none
  /-- The claims that the verdict lists whose premises `premises` does not give (`listedRoles`), each with
  its role and what the report states of it, read off its own statement (`listClaims`): every listed claim
  but the one that `premises` reads and the cold, initial and initial-memory claims, which carry their
  premises, so the principal claim when the report reads another, the trees, returns, total, warm-total
  and header-row claims; and the claims beside the principal one (`besideClaims`): the claim at any memory
  with its reached claims, when the principal claim is another one, and the claims from the initial cells
  (`refines_initial_cells`) and from the static objects of the program (`refines_initial_statics`).

  A claim from filled once cells names the initializers that run by its hypothesis (`ClaimReading.runs`),
  as `filledClaim?` does for the claim that `premises` reads: that hypothesis is none of its premises. The
  claims beside the principal one and the reached claim that the report names but does not read also have
  their scope (`ListedClaim.scope?`), since no other line gives their memories.

  The plain report prints a claim with premises, domains, such initializers or a scope as the lines
  `  <role> claim: ...`, `    <role> premise: ...`, `    <role> domain: ...`, `    <role> initializers
  run: ...` and `    <role> scope: ...`, and one that certify does not classify as `  <role> claim: ...
  (unclassified)` (`Entry.listedLines`). The JSON report has all of them in the field `listedClaims` when
  there are any. -/
  listed : Array ListedClaim := #[]
  /-- With `--blockers`, the JSON of the blockers of the module route (`Blockers.blockersJson`). -/
  blockers? : Option Json := none
  /-- The row of a function certified by the header route (fragment `header`, `headerRow?`), none
  otherwise. -/
  headerRow? : Option HeaderRow := none
  statements? : Option (Array Json) := none
  /-- The layouts of the claimed locals of the claim of a certified function of the covered route
  with reset blocks (`claimLayouts`), empty otherwise; the plain report prints them under the
  function (`layoutLines`) and the JSON report has them in the field `layouts`
  (`layoutFields`). -/
  layouts : Array (Name × List CertiLean.Simulation.Concrete.Heap.ConstructorLayout) := #[]
  /-- The layouts of the parameters of a certified function whose claim places its arguments by a
  heap image (`imageClaim`, `parameterLayouts`), empty otherwise; the plain report prints them
  under the function (`parameterLines`) and the JSON report has them in the field
  `parameterLayouts` (`parameterFields`). -/
  parameterLayouts :
    Array (Name × List CertiLean.Simulation.Concrete.Heap.ConstructorLayout) := #[]

/-- The blockers `blockers` of the function `name` with the verdict `verdict`, and after them, when
the claim of the ground route falls back to `EndToEnd.GroundCallRefines`,
`EndToEnd.StaticCallRefines` or `EndToEnd.StaticCallRefinesAt`
(`Certified.groundFallback?`), one more of the class `groundInitial` whose node is the error of the
claim at the initial memory of the program, so that no fallback is silent. -/
def withGroundFallback (name : Name) (verdict : Verdict) (blockers : Json) : Json :=
  match verdict with
  | .certified { groundFallback? := some reason, .. } =>
      let fallback := Json.mkObj [("body", toString name), ("class", "groundInitial"),
        ("node", reason)]
      match blockers with
      | .arr items => .arr (items.push fallback)
      | _ => .arr #[fallback]
  | _ => blockers

/-- The phase of a function whose decision raised a runtime exception (`runtimeException?`). -/
def runtimePhase : String := "X (runtime exception)"

/-- The first words of the reason of `runtimeRejection name`. -/
def runtimeReasonHead (name : Name) : String :=
  s!"certify reached a limit of Lean while it decided {name}, a runtime exception, which it \
    catches for each function, so that the module's other functions keep their verdicts: "

/-- The rejection of the function `name` whose decision (`decideFunction`) raised the runtime
exception `message` (a `maxRecDepth` exception would otherwise end the run and lose the report of
the module): not certified in the phase `runtimePhase`, with `message` in its reason. -/
def runtimeRejection (name : Name) (message : String) : Rejection :=
  { phase := runtimePhase, reason := runtimeReasonHead name ++ message }

/-- The blockers `blockers` of the function `name` with the verdict `verdict`, and after them, when
its decision raised a runtime exception (`runtimeRejection`), one more of the class
`runtimeException` whose node is the first line of the exception's message, so that the report
of blockers names it. -/
def withRuntimeException (name : Name) (verdict : Verdict) (blockers : Json) : Json :=
  match verdict with
  | .rejected { phase, reason, .. } =>
      match (reason.dropPrefix? (runtimeReasonHead name)).map (·.toString) with
      | some message =>
          if phase != runtimePhase then blockers else
          let item := Json.mkObj [("body", toString name), ("class", "runtimeException"),
            ("node", (message.splitOn "\n").headD message)]
          match blockers with
          | .arr items => .arr (items.push item)
          | _ => .arr #[item]
      | none => blockers
  | _ => blockers

/-- Decorate the blockers of the emitted implementation with the safe entry's verdict. -/
def Entry.reportBlockers (entry : Entry) (scope : Blockers.Scope) : Json :=
  withRuntimeException entry.name entry.verdict (withGroundFallback entry.name entry.verdict
    (Blockers.blockersJson (Blockers.blockers? scope (entry.implementation?.getD entry.name))))

/-- A recognized implementation already has a report row under its safe name. -/
def unreportedAuxiliaries (env : Environment) (scope : Blockers.Scope) (functions : Array Name) : Array Name :=
  Blockers.auxiliaryNames scope.declarations (functions ++ functions.filterMap (ctorIdxImplementation? env))

/-- The stated assumptions of the theorem `claim`, one other than the claim that `premises` reads. -/
def Entry.assumptionsOf (entry : Entry) (claim : Name) : Array Name :=
  (entry.otherAssumptions.find? (·.1 == claim)).elim #[] (·.2)

/-- The entry `entry` of a certified function with the theorem `claim` in front, of which the report states
`reading`: its premises, scope and memories, what it leaves out, after the domains of the steps that the
code takes, its stated assumptions, and its name in the field for the theorems of its kind. The theorem
is then none of the other claims. The entry before has the stated assumptions of every theorem in
`otherAssumptions`. -/
def Entry.withFront (entry : Entry) (claim : Name) (reading : ClaimReading) : Entry :=
  let ns := entry.name ++ `certified
  let principal := match entry.verdict with
    | .certified certified => certified.refines
    | .rejected _ => .anonymous
  let before := domainTexts entry.argumentDomains true
  { entry with
    reported? := some claim
    premises := reading.premises?.getD #[]
    classified := reading.premises?.isSome
    level1Scope := reading.scope
    reachedMemories? := reading.memories?
    argumentDomains := reading.domains
    domains := entry.domains.filter (!before.contains ·) ++ domainTexts reading.domains reading.tagsBounded
    -- `computes` is one of these names, and it can also be the principal claim, which then keeps its place.
    countedClaim? := if claim != principal && besideNames.any (claim == ns ++ ·) then some claim else none
    filledClaim? := if reading.filled then some (claim, reading.runs) else none
    staticClaim? := if claim == ns ++ `refines_initial_statics then some claim else none
    assumptions := entry.assumptionsOf claim
    otherAssumptions := entry.otherAssumptions.filter (·.1 != claim)
    closuresRun := entry.closuresRun.map fun row => { row with reported := row.claim == claim }
    listed := entry.listed.filter (·.claim != claim) }

/-- The entry `entry` of a certified function with its claims about the code alone: without the theorems
about its definition (`definitionRoles`), and when one of them is in front, with `codeFront?` in its
place. -/
def Entry.aboutCode (entry : Entry) : Entry :=
  let definition := (entry.listed.filter (definitionRoles.contains ·.role)).map (·.claim)
  let entry := entry.codeFront?.elim entry fun (claim, reading) => entry.withFront claim reading
  { entry with
    codeFront? := none
    staticReadback? := none
    warmTotal? := none
    warmScope? := none
    listed := entry.listed.filter (!definition.contains ·.claim)
    otherAssumptions := entry.otherAssumptions.filter (!definition.contains ·.1)
    closuresRun := entry.closuresRun.filter (!definitionRoles.contains ·.role)
    statements? := entry.statements?.map (·.filter fun row =>
      !(row.getObjValAs? String "role" |>.toOption).any definitionRoles.contains) }

/-- The entry `entry` of a function `f` with `@[implemented_by]` and no `@[extern]` after the entry
`replacement` of the end `g` of its chain (`implementationOf`) in the same report. Lean's compiler
emits no code for `f` (`Lean.Compiler.LCNF.shouldGenerateCode`) and replaces each call of `f` by a
call of its target on the same arguments (`Lean.Compiler.LCNF.Simp.applyImplementedBy?`), so the C
that runs for `f` is `g`'s. A `g` certified by a refinement of its impure LCNF body gives `f` its
compiler IR → C claims (`Entry.aboutCode`), with `g` as the implementation (or the implementation of `g`),
and the callees and blockers of its entry. The theorems about the definition of `g` (`definitionRoles`) are
not about `f`, so `f` gets none of them, also when one of them is in front of the entry of `g`, and the entry
says why it has no total correctness claim (`isOpaque` when `f` is an opaque constant, whose value no
theorem gives). A `g` not certified, or certified by a theorem about its definition (`computes` or `total`),
leaves `f` not certified, with the reason. The entry of `f` then stays its own, without anything of the
certificates of `g`. -/
def Entry.replacedBy (entry : Entry) (isOpaque : Bool) (replacement : Entry) : Entry :=
  let f := entry.name
  let g := replacement.name
  let implementation? := some (replacement.implementation?.getD g)
  let rejected (rejection : Rejection) : Entry :=
    { entry with implementation?, verdict := .rejected rejection }
  match replacement.verdict with
  | .certified certified =>
    if certified.kind != .refines then
      rejected { phase := "R (record)", reason := s!"implemented_by \
          {g}, whose code Lean's compiler runs for {f}, is certified by a theorem about its \
          definition ({certified.kind.text}), not by a refinement of its impure LCNF body" }
    else
      { replacement.aboutCode with
        name := f, implementation?
        verdict := .certified { certified with
          returns? := none, returnsAtCalls? := none, returnsValue? := none, returnsReason? := none,
          total? := none, totalScope? := none, extraTotals := #[]
          totalReason? := some <| if isOpaque then
              s!"no total correctness claim: implemented_by: {f} is an opaque constant, whose value no theorem \
                gives; Lean's compiler runs the code of {g} for it"
            else s!"no total correctness claim: implemented_by: the claims are about the code of {g}, which \
              Lean's compiler runs for {f}; no theorem relates {g} to the definition of {f}" } }
  | .rejected rejection =>
    rejected { rejection with
      reason := s!"implemented_by {g}, whose code Lean's compiler runs for {f}, is not \
        certified: {rejection.phase}: {rejection.reason}" }

/-- The entries `entries` of a report with the entry of each function `f` that the decision
rejected because of its `@[implemented_by]` (`replacedReason`) replaced by `Entry.replacedBy`
from the entry of the end of its chain (`implementationOf`), when the report has one; the
other entries unchanged. -/
def replaceImplemented (env : Environment) (entries : Array Entry) : Array Entry :=
  let byName : NameMap Entry := entries.foldl (init := {}) fun map entry => map.insert entry.name entry
  entries.map fun entry =>
    let f := entry.name
    let g := implementationOf env f
    match entry.verdict, Compiler.getImplementedBy? env f, byName.find? g with
    | .rejected rejection, some target, some replacement =>
      if rejection.reason != replacedReason f target || g == f then entry
      else entry.replacedBy (env.find? f matches some (.opaqueInfo _)) replacement
    | _, _, _ => entry

/--
One line of the plain report: the names as `nameText` prints them (the total once when it is the
principal certificate, kind `total`), the reason on one line with the
characters that `isUnprintable` accepts escaped (`printable`), the first line of the error of a
failed attempt at the return theorem (`Certified.returnsReason?`, so that no failure is silent),
and, after the `@[csimp]` theorems of the module active while the function was compiled, when
there are some.
-/
def Entry.line (entry : Entry) : String :=
  let headerText : Option HeaderRow → String
    | some row =>
        let premise := if row.platform then
          "; under System.Platform.numBits = 64, for 64-bit targets only" else ""
        let certificate := match row.kind with
          | .computes => "computes by the header row"
          | .total =>
            "Lean source → C total correctness by the header row, arguments and result represented by relations,"
          | .refines => "refines by the row of the runtime body"
        s!"; certificate {certificate} {nameText row.row}; trusted: {row.trusted}{premise}"
    | none => ""
  let csimp := if entry.csimp.isEmpty then "" else
    s!" (compiled under @[csimp] {", ".intercalate (entry.csimp.toList.map nameText)})"
  let name := nameText entry.name
  let linked := if entry.linked.isEmpty then "" else
    s!" (with the linked functions of other modules {", ".intercalate (entry.linked.toList.map nameText)})"
  match entry.verdict with
  | .certified certified =>
      let returnsAtCalls := match certified.returnsAtCalls? with
        | some returnsAtCalls => s!", {nameText returnsAtCalls}"
        | none => ""
      -- a failed attempt at `f.certified.returns` (or `f.certified.returnsAtCalls`), its first line
      let failure := match certified.returnsReason? with
        | some reason =>
          let first := ((reason.splitOn "\n").headD "").trimAscii.toString
          s!" (return theorem failed: {printable first})"
        | none => ""
      let counted := (entry.countedClaim?.map fun n => s!"{nameText n}, ").getD ""
      s!"certified {name}: {counted}{nameText certified.refines}\
        {match entry.reached? with | some reached => s!", {nameText reached}" | none => ""}\
        {match entry.trees? with | some trees => s!", {nameText trees}" | none => ""}\
        {match entry.filledClaim? with
          | some (filled, _) => if filled == certified.refines || entry.countedClaim? == some filled
              then "" else s!", {nameText filled}"
          | none => ""}\
        {match entry.staticClaim? with | some statics => s!", {nameText statics}" | none => ""}\
        {match entry.staticReadback? with | some read => s!", {nameText read}" | none => ""}\
        {match certified.returns? with | some returns => s!", {nameText returns}" | none => ""}\
        {match certified.total? with
          | some total => if total == certified.refines then "" else s!", {nameText total}"
          | none => ""}\
        {match certified.totalScope? with | some scope => s!" [{scope.text}]" | none => ""}\
        {String.join (certified.extraTotals.toList.map fun (name, scope) =>
          s!", {nameText name} [{scope.text}]")}\
        {match entry.warmTotal? with
          | some warm => s!", {nameText warm} [{entry.warmScope?.getD "initialized memory"}]"
          | none => ""}\
        {returnsAtCalls} \
        (fragment {certified.fragment}{headerText entry.headerRow?}){failure}{csimp}{linked}"
  | .rejected rejection =>
      match (rejection.reason.splitOn "\n").map (printable ·.trimAscii.toString) with
      | [] => s!"not certified {name}: {rejection.phase}{csimp}"
      | first :: rest =>
          s!"not certified {name}: {rejection.phase}: {first}\
            {if rest.isEmpty then "" else " " ++ "; ".intercalate rest}{csimp}"

/-- What the plain report says of a claim for the terminating source runs of the initializers of the
once cells `cells` (`initializersRun`). -/
def initializersText (cells : Array Name) : String :=
  s!"initializers run: the claim is for the terminating source runs of the initializers of \
    {", ".intercalate (cells.toList.map nameText)}, which certify does not show to terminate"

/-- The line of the plain report under a certified function whose claim is for the terminating source
runs of the initializers of the once cells `cells` (`initializersRun`); none without such cells. -/
def initializersLines (cells : Array Name) : Array String :=
  if cells.isEmpty then #[] else #[s!"  {initializersText cells}"]

/-- The theorems of `otherAssumptions` that are not among the listed claims (`listed`), such as
one about an initializer: no other line of the report names them. -/
def Entry.unlistedAssumptions (entry : Entry) : Array (Name × Array Name) :=
  entry.otherAssumptions.filter fun (claim, _) => !entry.listed.any (·.claim == claim)

/-- The lines of the plain report for the other claims that the verdict lists (`listed`): a claim with its
domains (`ListedClaim.domains`), its premises, its stated assumptions (`assumptionsOf`), the initializers
that run by its hypothesis and its scope, and a claim that certify does not classify. A claim with none of
them has no line. After them comes each theorem that is no listed claim but has stated assumptions
(`unlistedAssumptions`). -/
def Entry.listedLines (entry : Entry) : Array String :=
  let listed := entry.listed.flatMap fun row =>
    let { role, claim, reading, scope? } := row
    let assumed := (entry.assumptionsOf claim).map (s!"    {role} assumption: {·}")
    let domains := (domainTexts row.domains reading.tagsBounded).map (s!"    {role} domain: {·}")
    match reading.premises? with
    | some premises =>
        let rest := domains ++ premises.map (s!"    {role} premise: {·}") ++ assumed ++
          (if reading.runs.isEmpty then #[] else #[s!"    {role} {initializersText reading.runs}"]) ++
          scope?.toArray.map (s!"    {role} scope: {·}")
        if rest.isEmpty then #[] else #[s!"  {role} claim: {nameText claim}"] ++ rest
    | none => #[s!"  {role} claim: {nameText claim} (unclassified)"] ++ domains ++ assumed
  listed ++ entry.unlistedAssumptions.flatMap fun (claim, assumptions) =>
    assumptions.map (s!"  assumption of {nameText claim}: {·}")

/-- For a certified function that calls lock primitives, whether a theorem says that its runs keep the lock protocol
(`lockDomain`). -/
def Entry.locksKept? (entry : Entry) : Option Bool :=
  [true, false].find? fun kept => entry.domains.contains (lockDomain kept)

/-- The lines of the plain report under the line of a function that state its claim: its premises,
domains and comparison (`claimLines`), the initializers that run by its hypothesis
(`initializersLines`), its hypotheses on the runs of closures (`closureRunLines`), its
assumptions, its runtime scope (`scopeLines`) with what that scope says of the initial and reached
memories, and its layouts. The fields `premises`, `domains`, `assumptions` and `level1Scope` of
`Entry.json` have the same texts, and `initializersRun` the same cells. -/
def Entry.claimText (entry : Entry) : Array String :=
  claimLines entry.premises entry.domains entry.bridge? entry.classified ++
    (entry.filledClaim?.map (initializersLines ·.2)).getD #[] ++
    closureRunLines entry.closuresRun ++
    ((entry.worlds?.map (·.lines)).getD #[]) ++
    (entry.localWorld?.toArray.map fun d => s!"  domain: {d.text}") ++
    (entry.closureWorld?.toArray.map fun d => s!"  domain: {d.text}") ++
    entry.assumptions.map (s!"  assumption: {·}") ++ scopeLines entry.level1Scope ++
    initialLines entry.level1Scope ++ reachedLines entry.reachedMemories? ++
    layoutLines entry.layouts ++ parameterLines entry.parameterLayouts

/-- The JSON of the cost of a step; heartbeats in thousands. -/
def _root_.CertiLean.Tactic.Certify.StepCost.json (cost : StepCost) : Json :=
  Json.mkObj [("step", cost.step), ("milliseconds", cost.milliseconds),
    ("heartbeats", cost.heartbeats), ("kernelMilliseconds", cost.kernel.milliseconds),
    ("kernelHeartbeats", cost.kernel.heartbeats), ("size", cost.size)]

/-- The optional steps of a certification that added no claim, each with the error that stopped it, on one
line. A step of this kind runs after the audit of the verdict and is named `<step>, not added: <reason>`
among the costs (`Tactic.Certify.Forward.checkMembers`). -/
def notAdded (costs : Array StepCost) : Array (String × String) :=
  costs.filterMap (·.notAdded?)

/-- What certify tried for a certified function beside its verdict and could not add, each with the
error that stopped it: the optional steps of the decision (`CertiLeanCertify.notAdded`) and the claims
after it (`failedClaims`). The verdict stands without them, but the report can then state a weaker
claim. So both reports give them with and without `--timings`: the plain one as lines
`  not added: <step>: <reason>`, the JSON in the field `notAdded`. -/
def Entry.notAdded (entry : Entry) : Array (String × String) :=
  match entry.verdict with
  | .certified certified => CertiLeanCertify.notAdded certified.costs ++ entry.failedClaims
  | .rejected _ => #[]

/-- The entry after the shared world of its module failed as a whole, for the reason `reason`. certify
tries this world for every certified function with a hypothesis on the runs of closures (`closuresRun`),
so each of them has the reason among its `failedClaims`. The step `shared world` is of this case alone: an
entry that has the claim over the world (`closureWorld?`) gets other names for what fails after it. -/
def Entry.withoutSharedWorld (reason : String) (entry : Entry) : Entry :=
  if (entry.verdict matches .certified _) && !entry.closuresRun.isEmpty then
    { entry with failedClaims := entry.failedClaims.push ("shared world", reason) }
  else entry

/-- The lines of the plain report for `Entry.notAdded`. -/
def Entry.notAddedLines (entry : Entry) : Array String :=
  entry.notAdded.map fun (step, reason) => s!"  not added: {step}: {printable reason}"

/-- The field `lastPasses` of the JSON of a function that is not certified: the last passes of the
decision that give a reason why they do not certify it either (`Rejection.passes`), each with its
name, phase and reason, with `"linked": true` when the functions of other modules were linked for
it, and with `"timedOut": true` when a limit of heartbeats stopped it. A further attempt after such
a limit has an object of its own (`tryFurther`), with the name `counted (again)` or `counted
(without the initializers of closed terms)`. No field when there is none.
-/
def passesFields (rejection : Rejection) : List (String × Json) :=
  if rejection.passes.isEmpty then [] else
    [("lastPasses", Json.arr <| rejection.passes.map fun pass => Json.mkObj <|
      [("pass", toJson pass.pass), ("phase", toJson pass.phase), ("reason", toJson pass.reason)] ++
        (if pass.linked then [("linked", toJson true)] else []) ++
        (if pass.timedOut then [("timedOut", toJson true)] else []))]

/-- The field `assumptions` of a claim in the JSON report: its stated assumptions. No field when it has
none. -/
def assumptionField (assumptions : Array Name) : List (String × Json) :=
  if assumptions.isEmpty then [] else [("assumptions", toJson (assumptions.map toString))]

/-- The field `dropped` of the JSON of a function (`Entry.dropped`): each step with its reason, and with
`"added": true` when the certificate has a theorem of that name from another attempt. No field when there
is no such step. -/
def droppedFields (steps : Array DroppedStep) : List (String × Json) :=
  if steps.isEmpty then [] else
    [("dropped", Json.arr <| steps.map fun dropped => Json.mkObj <|
      [("step", toJson dropped.step), ("reason", toJson dropped.reason)] ++
        if dropped.added then [("added", toJson true)] else [])]

/-- The JSON of one function, with the costs of its steps when `timings`, and apart from them that
of the step for the claim from its filled once cells (`Certified.cells?`), the heartbeats of all
such steps, whatever the verdict (`Entry.cellsHeartbeats`), and all of the work for the function
(`Entry.work?`). -/
def Entry.json (timings : Bool) (entry : Entry) : Json :=
  let cellsHeartbeats : List (String × Json) :=
    if timings && entry.cellsHeartbeats != 0 then [("cellsHeartbeats", entry.cellsHeartbeats)]
    else []
  let work : List (String × Json) :=
    if timings then (entry.work?.map fun work => ("work", work.json)).toList else []
  let calls : List (String × Json) :=
    work ++ cellsHeartbeats ++ (entry.statements?.toList.flatMap fun rows =>
      [("statements", Json.arr rows)] ++
      (entry.reached?.map fun reached => ("reachedTheorem", Json.mkObj
        [("nameComponents", nameComponents reached), ("name", toJson reached.toString)])).toList) ++
    (entry.externSymbol?.map fun s => ("externSymbol", toJson s)).toList ++
    [("externs", toJson entry.externs),
    ("initializerExterns", toJson entry.initializerExterns),
    ("tableBodies", toJson entry.tableBodies)] ++
    (if entry.natCompareBodies.isEmpty then []
      else [("natCompareBodies", toJson entry.natCompareBodies)]) ++
    (if entry.ofNatBodies.isEmpty then []
      else [("ofNatBodies", toJson entry.ofNatBodies)]) ++
    (if entry.onceBodies.isEmpty then []
      else [("onceBodies", toJson entry.onceBodies),
        ("coldPathExterns", toJson entry.coldPathExterns)]) ++
    [("otherModuleCalls", toJson (entry.others.map toString))] ++
    (if entry.splitDiscovery then [("splitDiscovery", toJson true)] else []) ++
    (if entry.linked.isEmpty then []
      else [("linkedCallees", toJson (entry.linked.map toString))]) ++
    (if entry.unlinked.isEmpty then []
      else [("unlinkedCallees", Json.arr (entry.unlinked.map fun (callee, reason) =>
        Json.mkObj [("name", toJson callee.toString), ("reason", toJson reason)]))]) ++
    [
    ("csimp", toJson (entry.csimp.map toString))] ++
    (entry.implementation?.map fun code => ("implementationNameComponents", nameComponents code)).toList ++
    claimFields entry.premises entry.domains entry.bridge? entry.classified ++
    (entry.locksKept?.map fun kept => ("locksKept", toJson kept)).toList ++
    (if entry.argumentDomains.isEmpty then []
      else [("argumentDomains", toJson (entry.argumentDomains.map (·.name)))]) ++
    (match entry.filledClaim? with
      | some (_, cells) =>
          if cells.isEmpty then [] else [("initializersRun", toJson (cells.map toString))]
      | none => []) ++
    closureRunFields entry.closuresRun ++
    (entry.worlds?.toList.map fun worlds => ("worlds", worlds.json)) ++
    (entry.localWorld?.toList.map fun d => ("localWorld", d.json)) ++
    (entry.closureWorld?.toList.map fun d => ("closureWorld", d.json)) ++
    assumptionField entry.assumptions ++
    (match entry.unlistedAssumptions with
      | #[] => []
      | others => [("otherAssumptions", Json.arr (others.map fun (claim, assumptions) =>
          Json.mkObj ([("theorem", toJson claim.toString)] ++ assumptionField assumptions)))]) ++
    layoutFields entry.layouts ++ parameterFields entry.parameterLayouts ++
    (entry.staticReadback?.map fun read => ("staticReadback", toJson read.toString)).toList ++
    (entry.warmTotal?.map fun warm => ("warmTotal", toJson warm.toString)).toList ++
    (entry.warmScope?.map fun scope => ("warmScope", toJson scope)).toList ++
    (entry.coldClaim?.map fun (cold, _, premises) => ("coldClaim",
      Json.mkObj [("theorem", toJson cold.toString), ("premises", toJson premises)])).toList ++
    (entry.initialClaim?.map fun (initial, premises) => ("initialClaim",
      Json.mkObj [("theorem", toJson initial.toString), ("premises", toJson premises)])).toList ++
    (entry.reachedInitial?.map fun (initial, premises, scope) => ("reachedInitialClaim",
      Json.mkObj [("theorem", toJson initial.toString), ("premises", toJson premises),
        ("scope", toJson scope)])).toList ++
    (if entry.listed.isEmpty then []
      else [("listedClaims", Json.arr (entry.listed.map fun row =>
        let domains := domainTexts row.domains row.reading.tagsBounded
        Json.mkObj ([("role", toJson row.role), ("theorem", toJson row.claim.toString)] ++
          (match row.reading.premises? with
          | some premises => [("premises", toJson premises)]
          | none => [("claim", toJson "unclassified")]) ++
          (if row.domains.isEmpty then [] else [("argumentDomains", toJson (row.domains.map (·.name)))]) ++
          (if domains.isEmpty then [] else [("domains", toJson domains)]) ++
          assumptionField (entry.assumptionsOf row.claim) ++
          (if row.reading.runs.isEmpty then []
            else [("initializersRun", toJson (row.reading.runs.map toString))]) ++
          (row.scope?.map fun scope => ("scope", toJson scope)).toList)))]) ++
    (entry.unlisted?.map fun reason => ("headerCallsUnlisted", toJson reason)).toList ++
    (entry.ground?.map fun ground => ("ground", Json.mkObj [("status", ground.status),
      ("reason", ground.reason)])).toList ++
    (entry.blockers?.map fun blockers => ("blockers", blockers)).toList ++
    droppedFields entry.dropped
  match entry.verdict with
  | .certified certified =>
      let cellsCost : List (String × Json) :=
        (certified.cells?.map fun cost => ("cellsCost", cost.json)).toList
      let costs : List (String × Json) := if timings then
          [("nodes", certified.nodes),
            ("costs", Json.arr ((#[StepCost.total certified.costs] ++ certified.costs).map
              StepCost.json))]
        else []
      let fields : List (String × Json) := [("name", toString entry.name),
        ("nameComponents", nameComponents entry.name), ("status", "certified"),
        ("fragment", certified.fragment), ("cDigest", toJson entry.cDigest?),
        ("level1Scope", entry.level1Scope),
        ("theorems", toJson ((entry.countedClaim?.toArray ++ #[certified.refines] ++
          entry.reached?.toArray ++
          entry.trees?.toArray ++
          (entry.filledClaim?.toArray.map (·.1)).filter
            (fun n => n != certified.refines && entry.countedClaim? != some n) ++
          entry.staticClaim?.toArray ++ entry.staticReadback?.toArray ++
          certified.returns?.toArray ++
          certified.returnsAtCalls?.toArray ++ certified.extraTotals.map Prod.fst).map toString)),
        ("total", toJson (certified.total?.map toString)),
        ("level3Scope", (certified.totalScope?.map TotalScope.toJson).getD Json.null),
        ("totalReason", toJson certified.totalReason?),
        ("returnsValue", toJson (certified.returnsValue?.map toString))]
      Json.mkObj <| fields ++
        (if certified.extraTotals.isEmpty then [] else
          [("extraTotals", toJson (certified.extraTotals.map fun (name, scope) =>
            Json.mkObj [("theorem", toJson name.toString), ("scope", scope.toJson)]))]) ++
        (entry.reported?.map fun claim => ("reported", toJson claim.toString)).toList ++
        (entry.bodyRefinement?.map fun claim => ("bodyRefinement", toJson claim.toString)).toList ++
        (certified.returnsReason?.map fun reason => ("returnsReason", toJson reason)).toList ++
        reachedFields entry.reachedMemories? ++
        [("axioms", toJson (certified.axioms.map toString))] ++
        (if certified.kind == .refines then []
          else [("certificate", toJson certified.kind.text)]) ++
        (entry.headerRow?.map fun row => ("headerRow", Json.mkObj
          ([("symbol", toJson row.symbol), ("theorem", toJson row.row.toString),
            ("platformPremise", toJson row.platform)] ++
            (if row.kind == .total then [("total", toJson true)] else []) ++
            (if row.contracts.isEmpty then [] else [("contracts", toJson row.contracts)]) ++
            [("trusted", toJson row.trusted)]))).toList ++
        (match entry.notAdded with
          | #[] => []
          | steps => [("notAdded", Json.arr (steps.map fun (step, reason) =>
              Json.mkObj [("step", toJson step), ("reason", toJson reason)]))]) ++
        costs ++ (if timings then cellsCost else []) ++ calls
  | .rejected rejection =>
      let costs : List (String × Json) := if timings && !rejection.costs.isEmpty then
          [("nodes", rejection.nodes),
            ("costs", Json.arr ((#[StepCost.total rejection.costs] ++ rejection.costs).map
              StepCost.json))]
        else []
      let residual : List (String × Json) := match rejection.residual? with
        | some residual =>
            [("residual", Json.mkObj [("name", toString residual.name),
              ("statement", residual.statement), ("witness", residual.witness),
              ("holes", toJson residual.holes)])]
        | none => []
      Json.mkObj <| ([("name", toString entry.name), ("nameComponents", nameComponents entry.name),
        ("status", "not certified"),
        ("phase", rejection.phase), ("reason", rejection.reason)] : List (String × Json)) ++
        passesFields rejection ++ residual ++ costs ++ calls

/-- An external function as the report prints it: its C symbol and its declaration. -/
def externText : Name × Option String → String
  | (name, some symbol) => s!"{printable symbol} ({nameText name})"
  | (name, none) => s!"inline C ({nameText name})"

end CertiLeanCertify
