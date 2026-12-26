/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Route.Everywhere
import CertiLeanCertify.Claim.Form
import CertiLeanCertify.Context

/-!
# The claims over all worlds in the report

The principal claim of a function whose module applies closures assumes that the calls of the
closures which the module gets from elsewhere refine (`closuresRun`). For such a function certify
also adds its claim over all worlds of certified functions
(`Tactic.Certify.RouteEverywhere.addBeside`), from its claim of the counted route, or when it has
none from a second certificate by this route. It has no premise on runs: the callers are those whose
closures belong to certified functions. `WorldsClaim` is the record of this claim in the report, with
its domains, scope and premises in words, and `worldsClaim?` adds the claim, or says why it could
not. The premises are those in the statement `EndToEnd.RouteFunction.RefinesOverWorlds` and every
hypothesis in front of it, which certify reads off the theorem (`hypothesesInWords`).

This claim is about the worlds that have the functions which the module of the function partially
applies. When the certificate certifies all of them, there is also the claim over every closed world
(`EveryWorldClaim`), and the report says that the callbacks of the function are certified. What this
claim has about the closed terms of the function is a field of its own: nothing, a premise on what
they contain, or a condition on the callers (`EveryWorldClaim.closedTermsText`).

This is code of the report: it states no theorem.
-/

namespace CertiLeanCertify

open Lean Meta
open Lean.Compiler.LCNF (Decl)
open CertiLean.Tactic CertiLean.Tactic.Certify

/-- The claim of a function over every closed world of certified functions, also over the one without
functions. It does not ask that the world has the functions which the module of the function partially
applies: the certificate certifies them, and the callers can have closures of them too. The further
calls of other functions are then also none of these. The other premises and domains are those of the
claim over all worlds. -/
structure EveryWorldClaim where
  /-- The theorem (`EndToEnd.RouteFunction.RefinesOverEveryWorld`), with the condition that the
  closed terms of the function reach only closures of functions of the world and of functions that
  its module partially applies. It is about any values of the closed terms of their types. -/
  base : Name
  /-- What the report has about these closed terms. A module without any has no such condition
  (`EndToEnd.RouteFunction.not_stored`). With `computed` there is a second theorem
  (`EndToEnd.RouteFunction.RefinesOverEveryCaller`), where the condition is replaced by a premise on
  the contents of the closed terms. -/
  closedTerms : RouteEverywhere.ClosedTermsClaim

/-- The theorem that the report names: the one with the closed terms as the program computes them,
when there is one. -/
def EveryWorldClaim.claim (every : EveryWorldClaim) : Name :=
  every.closedTerms.claim?.getD every.base

/-- What the claim over every closed world has about closed terms: `none`, `computed`, `domain`. -/
def EveryWorldClaim.closedTermsKind (every : EveryWorldClaim) : String :=
  match every.closedTerms with
  | .none => "none"
  | .computed _ => "computed"
  | .domain _ => "domain"

/-- What the claim over every closed world has about the closed terms of the function, in words.
With `computed` this is the premise `EndToEnd.ClosedTerms.Computed`. It says nothing about the
closed terms of the functions of a world, which the domain of the claim names
(`EveryWorldClaim.callers`). -/
def EveryWorldClaim.closedTermsText (every : EveryWorldClaim) : String :=
  match every.closedTerms with
  | .none => "none in the module of this certificate"
  | .computed _ => "premise: the closed terms of this function have in the heap of the caller the \
      contents that the program computes. The static objects start as the C file lays them out. The \
      initializer of each other closed term has an execution in the source model, after those of the \
      closed terms that it reads, and returns its value. The premise compares the contents of the \
      closed terms at the recorded states: each execution starts with those left by the start or by \
      the execution before it, and the heap of the caller has the last ones. It says nothing about \
      the steps between these states or about runs of callbacks. certify does not prove that all \
      calls in the program keep the contents. It follows from this premise that every closure which \
      they reach is one of a function that this certificate certifies"
  | .domain reason => s!"domain: the closed terms of this function reach only closures of \
      functions of the world and of functions that its module partially applies. There is no claim \
      with the closed terms as the program computes them: {reason}"

/-- The functions that this certificate certifies and that a world for the claim need not have, in
words: those that the module partially applies, and with `computed` those of the closures that its
closed terms can hold (`EndToEnd.ClosedTerms.held`). -/
def EveryWorldClaim.own (every : EveryWorldClaim) : String :=
  let held := if every.closedTerms.claim?.isSome then
    " or of which its closed terms can hold closures" else ""
  "the module of this function partially applies" ++ held

/-- The callers of the claim over every closed world, in words: `RefinesOverEveryWorld` and
`RefinesOverEveryCaller` of `EndToEnd.RouteFunction`. -/
def EveryWorldClaim.callers (every : EveryWorldClaim) : String :=
  let roots := if every.closedTerms.claim?.isSome then "arguments and the closed terms of the \
      functions of the world"
    else "arguments, the closed terms of this function and the closed terms of the functions of \
      the world"
  s!"callbacks are closures of certified functions: every closure that the {roots} reach, at any \
    depth of fields and captured values and applied or not, is one of a function of one closed \
    world of certified functions of the program, or of a function that {every.own}, which this \
    certificate certifies. Certified is the function that a closure calls: the boxed version, for \
    a function that has one"

/-- The claim of a function over all worlds of certified functions. -/
structure WorldsClaim where
  /-- The theorem (`EndToEnd.RouteFunction.RefinesOverWorlds`). -/
  claim : Name
  /-- The theorem that the function may itself be in a world
  (`EndToEnd.RouteFunction.CertifiedIn`). There is none when `lean_apply_n` may not call its C
  function (`RouteWorld.callable`), as one with a scalar or void parameter or a scalar result. The
  theorem does not say that the closures of the function call this C function. The closures of a
  function with a borrowed parameter, which can have the theorem, call its boxed version, and so
  that version has to be in the world. -/
  member? : Option Name
  /-- Whether the claim reads only tags below `2 ^ 32` in a `cases` (`boundsTags`). -/
  smallTags : Bool
  /-- Whether its runtime has the contracts of the tables of standard externs
  (`EndToEnd.RouteFunction.externs`). -/
  externs : Bool
  /-- Whether the programs of the claim also have the inline function `lean_uint64_to_nat`, because
  a natural literal of the module calls it (`addsWords`). -/
  words : Bool
  /-- The hypotheses in front of its statement, in words (`hypothesesInWords`). -/
  stated : Array String
  /-- The functions that the bodies of the module partially apply and that this certificate does not
  certify (`worldNeeds?`), or none when they cannot be read. A closed world has them
  (`EndToEnd.World.Closed`), so there is one only when each of them has a certificate of its own
  (`EndToEnd.RouteFunction.CertifiedIn`). -/
  needs? : Option (Array Name)
  /-- The functions and constants that this certificate does not certify and from which the closures
  in the closed terms of the module can come (`storedClosures`), or none when they cannot be read.
  The claim is about callers whose closed terms reach only closures of functions of the world, and
  what a closed term holds is not up to the caller. So a world for the callers in the program has the
  functions whose closures the closed terms do hold, and `needs?` does not name them. When both
  arrays are empty the certificate asks for no other function. This does not say that a program, a
  world and a caller exist. -/
  stored? : Option (Array Name)
  /-- The claim over every closed world, or why there is none. -/
  everyWorld : Except String EveryWorldClaim

/-- The callers of the claims over all worlds, in words (`Runtime.State.ClosuresOf` at the roots
`EndToEnd.World.Roots`). -/
def WorldsClaim.callers : String :=
  "callbacks are closures of certified functions: every closure that the arguments, the closed \
    terms of this function and the closed terms of the functions of the world reach, at any depth \
    of fields and captured values and applied or not, is one of a function of one closed world of \
    certified functions of the program"

/-- The applications of closures in the runs of the claim, in words. The source model has no other
application (`MatchedApplyClosure`), so the claim says nothing about a run with one. -/
def WorldsClaim.applications : String :=
  "applications are complete: the claim is silent on a run that applies a closure to fewer or to \
    more arguments than it still needs, one of more than 16 arguments in all, or one shared between \
    threads with a single reference left"

/-- The runs of the callbacks, in words. A function of a world runs with the primitives of its own
certificate (`EndToEnd.RouteFunction.primitives`), whatever the switches of this claim are. The claim
is about every world, so the report always says this. -/
def WorldsClaim.callbacks : String :=
  "callbacks run in the source models of their own certificates, so the domains of these \
    certificates apply to their runs: when the certificate of a function of the world bounds the \
    tags (a `cases` with a default arm is taken only on tags below 2 ^ 32), the claim is silent on a \
    run in which a closure of this function reads a larger tag there"

/-- What the claim says nothing about, in words: the other callers, the runs with another application
of a closure, the runs in which a callback leaves the domains of its own certificate, and with
`smallTags` the runs that read a larger tag in the module itself (`defaultArmDomain`). -/
def WorldsClaim.domains (worlds : WorldsClaim) : Array String :=
  #[WorldsClaim.callers, WorldsClaim.applications, WorldsClaim.callbacks] ++
    if worlds.smallTags then #[defaultArmDomain] else #[]

/-- What it means that a program contains the C file of a certificate, in words
(`Clight.ProgramInput.ContainsUpToLocals`). Lean numbers the local variables of a C file over all of
its functions, so the C file that it writes for the whole module has other local names in general.
The function that may have another body is known by its parameter and its result type alone
(`Program.isModuleInitializer`). The emitted function of a declaration has other parameters
(`EmitC.not_initializesModule`). -/
def WorldsClaim.containment : String :=
  "A program contains the file when it has each definition of the file up to local names, with two \
    exceptions. It may define what the file only declares, except functions of the Lean runtime. And \
    a function of the form `lean_object* f(uint8_t builtin)` may have another body in the program: \
    the function that initializes the module has this form, and the C function of a Lean \
    declaration never has it. Up to local names: for each function one bijection of names renames \
    all its parameters, local variables, temporaries and labels, and leaves the name of every \
    definition of the whole program alone, also of those from other files. certify does not check \
    that the C file which Lean writes for the whole module contains this file. The commands \
    `certilean_module` and `certilean_in_module` prove it for the C file that Lean writes for the \
    elaborated source of the module"

/-- What a claim over the worlds `which` quantifies over and its runtime, in words. -/
private def WorldsClaim.scopeOver (worlds : WorldsClaim) (which : String) : String :=
  let words := if worlds.words then s!" and {wordsText}" else ""
  s!"Every terminating source run of the function, in every program that contains the C file of this \
    certificate{words} and has an initial memory, for every world of certified functions of this program \
    {which}. {WorldsClaim.containment}. No hypothesis on the runs of closures. Runtime: lean_apply_n at \
    every nesting depth of closure calls, over the {routeScope worlds.externs}\
    {if worlds.externs then everyAnswersScope else ""}"

/-- What the claim quantifies over and its runtime, in words. -/
def WorldsClaim.scope (worlds : WorldsClaim) : String :=
  worlds.scopeOver "that has each function which the modules of its functions and of this function \
    partially apply"

/-- What the claim `every` over every closed world (`WorldsClaim.everyWorld`) quantifies over and
its runtime, in words, and where its premises differ from those of the claim over all worlds
(`WorldsClaim.common`). -/
def WorldsClaim.everyScope (worlds : WorldsClaim) (every : EveryWorldClaim) : String :=
  let contents := if every.closedTerms.claim?.isSome then ". And the closed terms of this function \
      have the contents that the program computes" else ""
  worlds.scopeOver s!"that has each function which the modules of its functions partially apply, \
    also for the one without functions. The world need not have the functions which {every.own}, \
    for this certificate certifies them. The other domains are those of the claim over all worlds. \
    So are the premises, with {if contents.isEmpty then "one difference" else "two differences"}: \
    the further calls of other functions have neither the name of a function of the world nor that \
    of a function which {every.own}{contents}"

/-- The premises in the statement `EndToEnd.RouteFunction.RefinesOverWorlds`, in words: the code map
(`CodePointers`, `World.Named`), the closed terms (`RouteFunction.Tables`, `World.Tables`) with the
condition `warm` on the memory that gives them, the calls `foreign` of other functions, and what the
run in C asks of the caller (`ClightCallRunAtWarm`). The program and the world are in the scope, and
the closures of the caller in the domains. The storage of the closed terms is a condition `warm`
(`Closing.tablesWarm_transport`, `Closing.tablesWarm_mono`, `World.tables_transport`,
`World.tables_mono`). -/
def WorldsClaim.common : Array String := #[
  "CodePointers for the program, at one code map for this function and all functions of the world",
  "The closed terms of this function and of the functions of the world are stored in the memory of \
    the caller, each with the value at which its function is certified. A condition `warm` on the \
    memory and its reserved blocks, which the caller meets, gives this in every memory where it \
    holds. It passes to every later memory that keeps the reserved blocks (WarmTransport) and holds \
    with more reserved blocks too (WarmMono). The storage of these closed terms alone is such a \
    condition",
  "The source runs may have any further calls of other functions, but none with the name of a \
    function of the world",
  "WithCounts 0 and RouteTie at switches that extend those of the function",
  "AllocationStateRelation and valid reserved blocks",
  "Typed and bound source arguments with related, cast C arguments"]

/-- The premise on the types of the values that a claim gives its closed terms (`Range.Table`). -/
def typedTermsPremise : String :=
  "GeneratedValueType: the value of each closed term of this function has the type of its \
    declaration"

/-- Every hypothesis among the binders of the claim `claim` with the statement `type` (`binderKinds`),
in words. The range of a variable (`rangeOf?`) is one here too: the types of the values of the closed
terms (`typedTermsPremise`). A hypothesis without a text of its own has the name of its head
(`unlistedText`), so none is left out. -/
def hypothesesInWords (env : Environment) (claim : Name) (type : Expr) : Array String :=
  (binderKinds env claim type).filterMap fun (name, domain, kind) =>
    match kind, rangeOf? domain with
    | .variable, none => none
    | .variable, some (_, .table) => some typedTermsPremise
    | _, _ => some ((namedRunPremise? domain).getD (unlistedText name domain))

/-- The theorems of the claim with the names that `--statements` gives them. -/
def WorldsClaim.roles (worlds : WorldsClaim) : List (String × Name) :=
  let every := worlds.everyWorld.toOption.toList
  ("worlds", worlds.claim) :: worlds.member?.toList.map (("worldsMember", ·)) ++
    every.map (("worldsEvery", ·.base)) ++
    (every.filterMap (·.closedTerms.claim?)).map (("worldsEveryCaller", ·))

/-- The premises of the claim, in words: those of its statement and those in front of it. -/
def WorldsClaim.premises (worlds : WorldsClaim) : Array String :=
  WorldsClaim.common ++ worlds.stated

/-- The claim of the counted route with a premise on closures that the certification of a function
with the certificate names `ns` added (`added`): the source of the claims over worlds. -/
def closureClaim? (env : Environment) (ns : Name) (added : Array Name) : Option Name :=
  [`refines, `refines_counted, `again.refines].map (ns ++ ·) |>.find? fun claim =>
    added.contains claim && (env.find? claim).any (·.type.getForallBody.isAppOf
      ``CertiLean.EndToEnd.HeaderRouteClosuresModuleCallRefines)

/-- The functions that every world of a claim over all worlds has and that its certificate does not
certify, from the claim `source` with the premise on closures that it comes from
(`WorldsClaim.needs?`). -/
def worldNeeds? (source : Name) : MetaM (Option (Array Name)) := do
  return (← closureRuns? (← getConstInfo source).type).bind (·.built?)

/-- The functions and constants from which the closures in the closed terms `terms` can come, by the
declarations `declarations` of a C file. The definition of a closed term is followed through the
functions and closed terms of the file that it names. The result has the functions that these
definitions partially apply, and the functions and constants without a body in the file that they
name, because closures can be in their values. It leaves out the primitives of the source model,
whose results hold no other closures than their arguments. It can have more than the closed terms
hold: a definition can also apply a closure that it builds, or drop it. -/
def storedClosures (declarations : Array (Decl .impure)) (terms : List Name) :
    Array Name := Id.run do
  let mut pending := terms
  let mut seen : NameSet := {}
  let mut found := #[]
  while !pending.isEmpty do
    let name :: rest := pending | break
    pending := rest
    if seen.contains name then continue
    seen := seen.insert name
    match declarations.find? (·.name == name) with
    | some { value := .code body, .. } =>
        let (named, applied) := ((body.forM fun
          | .let { value := .fap other _, .. } _ => modify fun (named, applied) =>
              (other :: named, applied)
          | .let { value := .pap other _, .. } _ => modify fun (named, applied) =>
              (named, applied.push other)
          | _ => pure () : StateM (List Name × Array Name) Unit).run ([], #[])).2
        pending := named ++ pending
        found := found ++ applied
    | _ =>
        unless CertiLean.Source.primNames.contains name ||
            CertiLean.Runtime.Primitives.tableNames.contains name do
          found := found.push name
  return found.toList.eraseDups.toArray

/-- The functions and constants of `WorldsClaim.stored?` for the certificate `ns`, from the data
`route` of its claims (`EndToEnd.RouteFunction`) and its recording. The certificate certifies every
function of its module (`EndToEnd.RouteFunction.P`). -/
def worldStored? (ns : Name) (route : Expr) : MetaM (Option (Array Name)) := do
  let recording ← evalRecording (ns ++ `record)
  lambdaTelescope route fun _ function => do
    let namesOf (field name : Name) : MetaM (Option (List Name)) := do
      let entries ← Body.listElements (← mkProjection function field)
      return (← entries.toList.mapM fun entry => do
        Body.decodeName (← mkProjection entry name)).mapM id
    let some statics ← namesOf `pointers `fst | return none
    let some cells ← namesOf `cells `fst | return none
    let some certified ← namesOf `P `name | return none
    return (storedClosures recording.internalized.declarations (statics ++ cells)).filter
      (!certified.contains ·)

/-- Why there is no claim over every closed world: the functions `needs?` that the module partially
applies and that its certificate does not certify (`WorldsClaim.needs?`). -/
def notEveryWorld (needs? : Option (Array Name)) : String :=
  match needs? with
  | some needs =>
    if needs.isEmpty then "the module partially applies a function that is not one of its functions"
    else s!"the module partially applies functions that this certificate does not certify: \
      {", ".intercalate (needs.toList.map toString)}"
  | none => "certify cannot read which functions the module partially applies"

/-- The error of a claim that certify could not add, on one line (`Entry.failedClaims`). -/
def oneLine (error : IO.Error) : String := (toString error).replace "\n" " "

/-- Add the claim over all worlds of the function with the code of `code` beside its certificate `ns`:
from its claim of the counted route (`closureClaim?`), or from a second certificate by this route
(`RouteEverywhere.addBeside`). A function that the route does not take, or whose module does not pass
the checks, gets no claim but the error, which the report gives in the field `notAdded`
(`Entry.failedClaims`). -/
def worldsClaim? (context : Context) (env : Environment) (code ns : Name) (added : Array Name) :
    IO (Except String (WorldsClaim × Environment)) := do
  let context := { context with options := maxRecDepth.set context.options recordingRecDepth }
  try
    let (claims, checked) ←
      context.run env (RouteEverywhere.addBeside code ns (closureClaim? env ns added))
    let some { scope := dest, member, everyWorld, closedTerms } := claims.head?
      | return .error "the generator returns no claim"
    let claim := dest ++ `refines_over_worlds
    let some info := checked.find? claim | return .error s!"no theorem {claim}"
    let some route := (checked.find? (dest ++ `route_function)).bind (·.value?)
      | return .error s!"no value of {dest ++ `route_function}"
    -- The claim with the premise on closures that they come from: that of the function, or that of
    -- the second certificate in the namespace `dest`.
    let source := (closureClaim? env ns added).filter (·.getPrefix == dest)
    let source := source.getD (dest ++ `refines)
    let ((needs?, stored?), _) ← context.run checked do
      return (← worldNeeds? source, ← worldStored? ns route)
    return .ok ({
      claim
      everyWorld := if everyWorld then
          .ok { base := dest ++ `refines_over_every_world, closedTerms }
        else .error (notEveryWorld needs?)
      member? := if member then some (dest ++ `certified_in) else none
      smallTags := boundsTags checked route
      externs := hasSwitch checked `externs route
      words := addsWords checked info.type
      stated := hypothesesInWords checked claim info.type
      needs?
      stored? }, checked)
  catch error => return .error (oneLine error)

end CertiLeanCertify
