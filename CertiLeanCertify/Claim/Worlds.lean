/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Certify.Route.Everywhere
public import CertiLeanCertify.Claim.Form
public import CertiLeanCertify.Context

/-!
# The claims over all worlds in the report

The principal claim of a function whose module applies closures assumes that the calls of the
closures which the module gets from elsewhere refine (`closuresRun`). For such a function certify
also adds its claim over all worlds of certified functions
(`Tactic.Certify.RouteEverywhere.addBeside`), from its claim of the counted route, or when it has
none from a second certificate by this route. It has no premise on runs: the callers are those whose
closures belong to certified functions. With `--members` a function that applies no closures gets this
claim too, since another function can need it in its worlds. `WorldsClaim` is the record of this claim
in the report, with its domains, scope and premises in words, and `worldsClaim?` adds the claim, or
says why it could not. The premises are those in the statement
`EndToEnd.RouteFunction.RefinesOverWorlds` and every hypothesis in front of it, which certify reads
off the theorem (`hypothesesInWords`).

This claim is about the worlds that have the functions which the module of the function partially
applies. There is also the claim over every closed world (`EveryWorldClaim`), which asks a world only
for the functions among them that the certificate does not certify. When there is none, the report says
that the callbacks of the function are certified, and else it names these functions
(`EveryWorldClaim.callbacks`). What this claim has about the closed terms of the function is a field of
its own: nothing, what the program does before the call with the condition on its other code, or a
condition on the closures that they reach (`EveryWorldClaim.closedTermsText`).

This is code of the report: it states no theorem.
-/

public meta section

namespace CertiLeanCertify

open Lean Meta
open Lean.Compiler.LCNF (Decl)
open CertiLean.Tactic CertiLean.Tactic.Certify

/-- The claim of a function over every closed world of certified functions that has the functions
`needs`. When there are none, it is also over the world without functions. It does not ask that the
world has the other functions which the module of the function partially applies: the certificate
certifies them, and the callers can have closures of them too. The further calls of other functions are
then also none of these. The other premises and domains are those of the claim over all worlds. -/
structure EveryWorldClaim where
  /-- The theorem (`EndToEnd.RouteFunction.RefinesOverEveryWorld`), with the condition that the
  closed terms of the function reach only closures of functions of the world and of functions that
  its module partially applies. It is about any values of the closed terms of their types. -/
  base : Name
  /-- What the report has about these closed terms. A module without any has no such condition
  (`EndToEnd.RouteFunction.not_stored`). With `program` there is a second theorem without it
  (`EndToEnd.RouteFunction.RefinesOverEveryState`), about the states that the program reaches. -/
  closedTerms : RouteEverywhere.ClosedTermsClaim
  /-- The functions that a world for the theorem `EveryWorldClaim.claim` has to have, because this
  certificate does not certify them. -/
  needs : List Name

/-- The theorem that the report names: the one in the states that the program reaches, when there is
one. -/
def EveryWorldClaim.claim (every : EveryWorldClaim) : Name :=
  every.closedTerms.claim?.getD every.base

/-- What the report says of the callbacks of the function: `certified`, or which functions a world has
to have from other certificates. -/
def EveryWorldClaim.callbacks (every : EveryWorldClaim) : String :=
  if every.needs.isEmpty then "certified" else
    s!"the world has to have functions that this certificate does not certify: \
      {", ".intercalate (every.needs.map toString)}"

/-- Choose the state theorem when it needs no further callbacks. Otherwise the caller can
still use the base theorem with the condition on the closures of the closed terms.
Both theorems remain in `WorldsClaim.roles`. -/
def EveryWorldClaim.preferred (every : EveryWorldClaim) (needs : List Name) : EveryWorldClaim :=
  match every.closedTerms with
  | .program claim more =>
    let extra := more.filter (!needs.contains ·)
    if extra.isEmpty then every else
      let reason := s!"The theorem {claim} for states reached by the program also requires \
        the world to have {", ".intercalate (extra.map toString)}."
      { every with needs, closedTerms := .domain reason }
  | _ => every

/-- What the claim over every closed world has about closed terms: `none`, `program`, `domain`. -/
def EveryWorldClaim.closedTermsKind (every : EveryWorldClaim) : String :=
  match every.closedTerms with
  | .none => "none"
  | .program .. => "program"
  | .domain _ => "domain"

/-- The end of a sentence about functions that this certificate certifies, for the functions `needs`. -/
def EveryWorldClaim.orInWorld (every : EveryWorldClaim) : String :=
  if every.needs.isEmpty then "" else " or that the world has"

/-- What the claim over every closed world has about the closed terms of the function, in words.
With `program` these are the states `EndToEnd.ClosedTerms.Reached`. The calls of certified functions
lead from one of them to another one (`EndToEnd.ClosedTerms.Reached.call`), and what the states ask of
all other code of the program is a condition that certify does not check, so the text has it. The text
says nothing about the closed terms of the functions of a world, which the domain of the claim names
(`EveryWorldClaim.callers`). -/
def EveryWorldClaim.closedTermsText (every : EveryWorldClaim) : String :=
  match every.closedTerms with
  | .none => "none in the module of this certificate"
  | .program .. => "condition on other code: after it the objects that the closed terms of this \
      function reach are the same as before. Then the claim holds in every state that the program \
      reaches after the initializers of these closed terms. The static objects start as the C file \
      lays them out. The initializer of each other closed term has an execution in the source \
      model, after those of the closed terms that it reads, and lean_mark_persistent marks its \
      value. A value that another thread stores while it runs is new, or these closed terms before \
      it reach it. \
      Proved: after each call of a certified function, with the closures that it applies, \
      these objects are the same as before, and so they are after the mark of any other value. \
      When such a call calls a function without a certificate, more is asked of that function: \
      after it every persistent constructor object, closure, array, string, big number and \
      finished task is the same as before, no other object is persistent, and a constructor \
      object is still one. \
      certify does not check code without a certificate, as C code behind `@[extern]`. C code that \
      Lean writes changes the contents of an object only when its count is one, and these objects \
      are persistent and have no count. Every closure that they reach is one of a function that \
      this certificate certifies" ++ every.orInWorld
  | .domain reason => s!"domain: the closed terms of this function reach only closures of \
      functions of the world and of functions that its module partially applies. {reason}"

/-- The functions whose closures the callers can have beside those of a world, in words: those that the
module partially applies, and with `program` those of the closures that its closed terms can hold
(`EndToEnd.ClosedTerms.held`). This certificate certifies them, except the functions `needs`. -/
def EveryWorldClaim.own (every : EveryWorldClaim) : String :=
  let held := if every.closedTerms.claim?.isSome then
    " or of which its closed terms can hold closures" else ""
  "the module of this function partially applies" ++ held

/-- The callers of the claim over every closed world, in words: `RefinesOverEveryWorld` and
`RefinesOverEveryState` of `EndToEnd.RouteFunction`. -/
def EveryWorldClaim.callers (every : EveryWorldClaim) : String :=
  let roots := if every.closedTerms.claim?.isSome then "arguments, the closed terms of the \
      functions of the world and the values that other threads store"
    else "arguments, the closed terms of this function, the closed terms of the functions of \
      the world and the values that other threads store"
  s!"callbacks are closures of certified functions: every closure that the {roots} reach, at any \
    depth of fields and captured values and applied or not, is one of a function of one closed \
    world of certified functions of the program, or of a function that {every.own}, which this \
    certificate certifies{every.orInWorld}. Certified is the function that a closure calls: the \
    boxed version, for a function that has one"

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
  /-- The runtimes of the claim: those with the contracts that the function asks for
  (`EndToEnd.RouteFunction.externs`, `EndToEnd.RouteFunction.contracts`). -/
  runtime : CountedRuntime
  /-- Whether the programs of the claim also have the inline function `lean_uint64_to_nat`, because
  a natural literal of the module calls it (`addsWords`). -/
  words : Bool
  /-- The hypotheses in front of its statement, in words (`hypothesesInWords`). -/
  stated : Array String
  /-- The functions that the bodies of the module partially apply and that this certificate does not
  certify (`RouteEverywhere.Claims.needs`). A world for the claim has them, so there is one only when
  each of them has a certificate of its own (`EndToEnd.RouteFunction.CertifiedIn`). -/
  needs : List Name
  /-- The functions and constants that this certificate does not certify and from which the closures
  in the closed terms of the module can come (`storedClosures`), or none when they cannot be read.
  The claim is about callers whose closed terms reach only closures of functions of the world, and
  what a closed term holds is not up to the caller. So a world for the callers in the program has the
  functions whose closures the closed terms do hold, and `needs` does not name them. When both
  are empty the certificate asks for no other function. This does not say that a program, a
  world and a caller exist. -/
  stored? : Option (Array Name)
  /-- The claim over every closed world, or why there is none. -/
  everyWorld : Except String EveryWorldClaim

/-- The callers of the claims over all worlds, in words (`Runtime.State.ClosuresOf` at the roots
`EndToEnd.World.Roots`). -/
def WorldsClaim.callers : String :=
  "callbacks are closures of certified functions: every closure that the arguments, the closed \
    terms of this function, the closed terms of the functions of the world and the values that other \
    threads store reach, at any depth of fields and captured values and applied or not, is one of a \
    function of one closed world of certified functions of the program"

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
    every nesting depth of closure calls, over {worlds.runtime.plainScope}; a function of the world asks for the \
    contracts of its own certificate{if worlds.runtime.externs then everyAnswersScope else ""}"

/-- What the claim quantifies over and its runtime, in words. -/
def WorldsClaim.scope (worlds : WorldsClaim) : String :=
  worlds.scopeOver "that has each function which the modules of its functions and of this function \
    partially apply"

/-- What the claim `every` over every closed world (`WorldsClaim.everyWorld`) quantifies over and
its runtime, in words, and where its premises differ from those of the claim over all worlds
(`WorldsClaim.common`). -/
def WorldsClaim.everyScope (worlds : WorldsClaim) (every : EveryWorldClaim) : String :=
  let states := if every.closedTerms.claim?.isSome then ". And the caller is in a state that the \
      program reaches after the initializers of the closed terms of this function" else ""
  let (needed, others) := if every.needs.isEmpty then (", also for the one without functions", "")
    else (s!" and that has {", ".intercalate (every.needs.map toString)}, which this certificate \
      does not certify", "other ")
  worlds.scopeOver s!"that has each function which the modules of its functions partially \
    apply{needed}. The world need not have the {others}functions which {every.own}, \
    for this certificate certifies them. The other domains are those of the claim over all worlds. \
    So are the premises, with {if states.isEmpty then "one difference" else "two differences"}: \
    the further calls of other functions have neither the name of a function of the world nor that \
    of a function which {every.own}{states}"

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
    (every.filterMap (·.closedTerms.claim?)).map (("worldsEveryState", ·))

/-- The premises of the claim, in words: those of its statement and those in front of it. -/
def WorldsClaim.premises (worlds : WorldsClaim) : Array String :=
  WorldsClaim.common ++ worlds.stated

/-- The claim of the counted route with a premise on closures that the certification of a function
with the certificate names `ns` added (`added`): the source of the claims over worlds
(`RouteEverywhere.closureSource?`). -/
def closureClaim? (ns : Name) (added : Array Name) : CoreM (Option Name) :=
  ([`refines, `refines_counted, `again.refines].map (ns ++ ·) |>.filter added.contains).findSomeM?
    RouteEverywhere.closureSource?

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

/-- The error of a claim that certify could not add, on one line (`Entry.failedClaims`). -/
def oneLine (error : IO.Error) : String := (toString error).replace "\n" " "

/-- A claim over worlds keeps `Closing.selectedContracts` in its function map. Read the families
from that definition, asking the kernel which branch of each conditional the map selects. Keep
unknown selections intact so `CountedRuntime.of?` still rejects them. -/
private def expandSelections (env : Environment) (contracts : Expr) : Expr :=
  contracts.replace fun part => do
    let name := ``CertiLean.EndToEnd.Closing.selectedContracts
    guard (part.isAppOfArity name 4 && !part.hasLooseBVars && !part.hasFVar && !part.hasMVar)
    let definition ← (env.find? name).bind (·.value?)
    return (definition.beta part.getAppArgs).replace fun family => do
      guard (family.isAppOfArity ``ite 5)
      [family.getArg! 3, family.getArg! 4].find? (Kernel.isDefEqGuarded env {} family)

/-- The runtimes of the claims over worlds of the function with the value `route` (`EndToEnd.RouteFunction.externs`,
`EndToEnd.RouteFunction.contracts`). None when a contract of the function has no words. -/
def worldRuntime? (env : Environment) (route : Expr) : Option CountedRuntime := do
  let head := ``CertiLean.EndToEnd.RouteFunction.mk
  let function ← route.find? (·.isAppOf head)
  let field (name : Name) : Option Expr := do function.getAppArgs[← binderIndex? env head name]?
  CountedRuntime.of? (expandSelections env (← field `contracts)) (← field `externs)

/-- Add the claim over all worlds of the function with the code of `code` beside its certificate `ns`:
from its claim of the counted route (`closureClaim?`), or from a second certificate by this route
(`RouteEverywhere.addBeside`). A function that the route does not take, or whose module does not pass
the checks, gets no claim but the error, which the report gives in the field `notAdded`
(`Entry.failedClaims`). -/
def worldsClaim? (context : Context) (env : Environment) (code ns : Name) (added : Array Name) :
    IO (Except String (WorldsClaim × Environment)) := do
  let context := { context with options := maxRecDepth.set context.options recordingRecDepth }
  try
    let (claims, checked) ← context.run env do
      RouteEverywhere.addBeside code ns (← closureClaim? ns added)
    let some { scope := dest, member, needs, everyWorld, closedTerms } := claims.head?
      | return .error "the generator returns no claim"
    let claim := dest ++ `refines_over_worlds
    let some info := checked.find? claim | return .error s!"no theorem {claim}"
    let some route := (checked.find? (dest ++ `route_function)).bind (·.value?)
      | return .error s!"no value of {dest ++ `route_function}"
    let some runtime := worldRuntime? checked route
      | return .error s!"no words for the contracts of {dest ++ `route_function}"
    let (stored?, _) ← context.run checked (worldStored? ns route)
    let closedTerms := match closedTerms with
      | .domain reason => RouteEverywhere.ClosedTermsClaim.domain
          s!"There is no claim with the closed terms as the program computes them: {reason}"
      | other => other
    return .ok ({
      claim
      everyWorld := if everyWorld then
          .ok { base := dest ++ `refines_over_every_world, closedTerms,
                needs := closedTerms.needs?.getD needs }
        else .error RouteEverywhere.notCallableText
      member? := if member then some (dest ++ `certified_in) else none
      smallTags := boundsTags checked route
      runtime
      words := addsWords checked info.type
      stated := hypothesesInWords checked claim info.type
      needs
      stored? }, checked)
  catch error => return .error (oneLine error)

end CertiLeanCertify
