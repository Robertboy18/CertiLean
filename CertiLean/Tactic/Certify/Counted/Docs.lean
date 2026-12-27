/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Certify.Counted.Callees

/-!
# The texts of the counted closure route

The docstring of the body theorem and the premises of the claim as the report states them, from the plan of the
route and its steps. Nothing here enters a proof.
-/

public meta section

namespace CertiLean.Tactic.Certify.Counted

open Lean Meta Elab
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The texts of a claim of the route. -/
structure Texts where
  /-- The premises, as the report states them. -/
  premiseText : String
  /-- The predicate of the claim. -/
  claimText : String
  /-- The module whose calls the claim runs. -/
  modulesText : String
  /-- The docstring of the body theorem. -/
  bodyText : String

/-- The premises of the claim of the counted route for a body that applies closure parameters
(`certifyClosure`), as the report states them. -/
def closurePremise : String :=
  premise ++ "; the memory at the entry also relates every closure object of the source heap to \
    its block at the code map code (EmbeddedClosureHeapRelation); the closure applications are \
    the matched saturating applications of a call relation call (MatchedApplyClosure call), whose \
    every call is the counted run at headroom 0, from the entry state, of the internal function \
    that code points to, of the callee type of lean_apply_n at its number of arguments \
    (CalleesRun), keeps the locals of the caller and returns an object"

/-- The texts of the claim: the premises for the report, the predicate of the claim, the module, and the
docstring of the body theorem. `armCount` and `ownedBranch` are the arms of the final `cases` block and whether
the owned head has it, `witnessText` the witnesses of the bodies after the steps. -/
def claimTexts (tools : Tools) (plan : Plan) (armCount : Nat) (ownedBranch : Bool) (witnessText : String) :
    Texts := Id.run do
  let { context, built?, others, papNames, .. } := tools
  let { ns, allMembers, keeps?, calls, ownedCalls, ownedCall, pointed, papsSome, applyCases, applyHead?,
        applyLeading, owned, ownedRoute, ownedSteps, closureSteps, cases, pathsHead, spines?, contract,
        natSub?, closures, keptNames, sharedNames, taggedNames, increments, profileText, programText,
        runtimeText, .. } := plan
  -- The steps after the owned heads of the arms of a final `cases` block that releases.
  let armRests : Array ClosureStep := match ownedSteps.back? with
    | some (.branch _ _ _ _ arms) => arms.foldl (init := #[]) fun steps (_, _, armSteps, _) =>
      steps ++ armSteps.extract (ownedPrefix armSteps).size armSteps.size
    | _ => #[]
  let flatSteps := closureSteps.foldl (init := armRests) fun steps step => match step with
    | .branch _ _ _ _ arms => arms.foldl (fun steps arm => steps ++ arm.2.2.1) steps
    | step => steps.push step
  let mut literals := 0
  let mut boxes := 0
  let mut constructors := 0
  let mut stores := 0
  let mut headIncrements := 0
  let mut projections := 0
  let mut scalars := 0
  let mut paps := 0
  let mut unboxes := 0
  let mut scalarLiterals := 0
  let mut callSteps := 0
  for step in flatSteps do
    match step with
    | .natural .. => literals := literals + 1
    | .box .. => boxes := boxes + 1
    | .constructor .. => constructors := constructors + 1
    | .scalarSet .. => stores := stores + 1
    | .increment .. => headIncrements := headIncrements + 1
    | .projection .. => projections := projections + 1
    | .boxedScalar .. => scalars := scalars + 1
    | .pap .. => paps := paps + 1
    | .unbox .. => unboxes := unboxes + 1
    | .scalarLiteral .. => scalarLiterals := scalarLiterals + 1
    | .call .. => callSteps := callSteps + 1
    | _ => pure ()
  let literalsText := if literals == 0 then "" else
    s!" and {literals} natural literal(s) before them"
  let boxesText := if boxes == 0 then "" else
    s!" and {boxes} box(es) before them"
  let constructorsText := if constructors == 0 then "" else
    s!" and {constructors} constructor(s) before them"
  let storesText := if stores == 0 then "" else
    s!" and {stores} scalar store(s) before them"
  let headIncrementsText := if headIncrements == 0 then "" else
    s!" and {headIncrements} nonpersistent increment(s) before them"
  let projectionsText := if projections == 0 then "" else
    s!" and {projections} field projection(s) before them"
  let scalarsText := if scalars == 0 then "" else
    s!" and {scalars} boxed scalar(s) before them"
  let papsText := if paps == 0 then "" else
    s!" and {paps} partial application(s) of {papNames} before them"
  let unboxesText := if unboxes == 0 then "" else
    s!" and {unboxes} scalar unbox(es) among them"
  let scalarLiteralsText := if scalarLiterals == 0 then "" else
    s!" and {scalarLiterals} scalar literal(s) among them"
  let callsText := if callSteps == 0 then "" else
    s!" and {callSteps} call(s) of {others.toList.map (·.name)} after them"
  let headerText := if built?.isSome then "inline-closure header" else "LP64 header"
  let scalarStepsText := if scalars == 0 then "" else
    s!", one `ClosureBodyReadyOn.boxedScalar` per boxed scalar, at the `lean_box` of the \
      {headerText}"
  let literalStepsText := if literals == 0 then "" else
    s!", one `ClosureBodyReadyOn.natural` per natural literal, at the literal header of the \
      {headerText}"
  let boxStepsText := if boxes == 0 then "" else
    s!", one `ClosureBodyReadyOn.box` per box, at the helper headers of the {headerText}"
  let constructorStepsText := if constructors == 0 then "" else
    ", one `ClosureBodyReadyOn.constructor` per constructor, at the header of `lean_ctor_set`"
  let storeStepsText := if stores == 0 then "" else
    s!", one `ClosureBodyReadyOn.scalarSet` per scalar store, along the external setter routes \
      of the {headerText}"
  let incrementStepsText := if headIncrements == 0 then "" else
    s!", one `ClosureBodyReadyOn.increment` per increment before them, at the increment \
      declarations of the {headerText}"
  let projectionStepsText := if projections == 0 then "" else
    ", one `ClosureBodyReadyOn.projection` per projection, at the generated-main projection \
      identifiers"
  let papStepsText := if paps == 0 then "" else
    ", one `ClosureBodyReadyOn.pap` per partial application, from one kernel evaluation of \
      `BodyProfile.checkPap` (`ClosureBodyReadyOn.ofCheckPap`)"
  let unboxStepsText := if unboxes == 0 then "" else
    ", one `ClosureBodyReadyOn.unbox` per scalar unbox, at the generated-main projection \
      identifiers"
  let scalarLiteralStepsText := if scalarLiterals == 0 then "" else
    ", one `ClosureBodyReadyOn.scalarLiteral` per scalar literal"
  let callStepsText := if callSteps == 0 || ownedCalls then "" else
    ", one `ClosureBodyReadyOn.ofCheckCall` per call, from one kernel evaluation of \
      `BodyModule.checkCall` and of `ordinaryCall` and one of `BodyModule.validateAt` of the \
      body after it"
  let taggedText := taggedNames
  let branchText := if armCount == 0 then "" else if pathsHead.isSome then
    pathsHeadText taggedText spines?.isSome else if cases then
    s!", the case block on the parameter {taggedText} of object type that heads the body, \
      lowered to `lean_obj_tag`, by one `ClosureCasesReadyWith.objectCases` over its {armCount} \
      arms, each certified the same way, with the object type of the discriminant and the join \
      points of the arms by `Eq.refl`" ++ (if sharedNames.isEmpty then "" else
    s!", after the releases of the parameters {sharedNames.toList} at the heads of its arms, \
      one `ClosureCasesReadyWith.decrementShared` each, at the decrement declarations of the \
      inline-closure header")
  else
    s!", the case block on the C `if` route that ends them by one \
      `{if ownedBranch then "ClosureOwnedBodyReady" else "ClosureBodyReadyOn"}.scalarIf` \
      over its {armCount} arms, each certified the same way, with the discriminant type, the \
      route and the join points of the arms by `Eq.refl`"
  let closuresText := if closures then
      ", closures among them (`ArgumentsReady` at `closures := true`)" else ""
  let ownedText := if ownedCalls then
    s!" The call of {ownedCall.map (·.2.2.1)} is certified by `ClosureOwnedBodyReady` on the \
      owned parameters {keptNames.toList}{closuresText} that it passes, \
      by `ClosureOwnedBodyReady.{(ofCheckCallHead pointed).getString!}`, from \
      the closed calls of the module as `ClosureOwnedCallsRefine`." else if !owned then "" else
    s!" Before them, the head up to its last release ({ownedSteps.size} step(s)) is certified \
      by `ClosureOwnedBodyReady` on the owned parameters {keptNames.toList}{closuresText}: \
      one `ClosureOwnedBodyReady.decrement` per release (or \
      `ClosureOwnedBodyReady.decrementKnown`, `lean_dec_ref_known`, for a release with an \
      object count), at the decrement declarations of the inline-closure header, one \
      `ClosureOwnedBodyReady.increment` per increment (a count without room saturates) and \
      one `ClosureOwnedBodyReady.projection` per projection, then \
      `ClosureOwnedBodyReady.closure` of the steps after it (`ownedReady`)." ++
    if ownedSteps.all (· matches .decrement .. | .increment .. | .projection .. | .branch ..)
      then "" else
    " Its unboxes, unboxed scalar literals and boxes of tagged words are \
      `ClosureOwnedBodyReady.unbox`, `scalarLiteral` and `box`, and its closure applications \
      `ClosureOwnedBodyReady.apply`, under the premise `ApplicationsKeepReady`."
  let claimText := if contract then "EndToEnd.ModuleEntryClosureContractsRefines" else
    (if ownedRoute then "EndToEnd.ModuleEntryClosureOwned" else
    "EndToEnd.ModuleEntryClosureCounted") ++
    if pointed then "InitialRefines" else if ownedRoute then "Refines" else "RefinesWith"
  let closuresPremise := if closures then
      " at closures := true (counted objects they reach are constructors or closures, which \
        a release may free)" else ""
  let ownedPremise := if !ownedRoute then "" else
    s!"; the arguments of the parameters {keptNames.toList} that the body \
      {if ownedCalls then "passes to callees that release them" else if applyCases then
        "consumes in the closure application that heads it" else "releases"} are \
      ArgumentsReady{closuresPremise} in the caller's source state (keptArguments) and the \
      counts are in range (CountsFit 0)" ++ if !cases then "" else
    s!"; the argument of the parameter {taggedText} that the head case block reads is a \
      constructor value in the caller's source state (ObjectTagDiscriminant)" ++
    if sharedNames.isEmpty then "" else
    s!"; the arguments of the parameters {sharedNames.toList} that the arms release are shared \
      in the caller's source state: objects of no constructor whose counts exceed the number of \
      these arguments that name them (SharedValues)"
  let papPremise := if pointed then "; code points at every function of the body (pointers)" else
    if !papsSome then "" else
    s!"; code maps each of the partially applied functions {papNames} to the block of its \
      emitted C function (pointers)"
  let keepsPremise := if keeps?.isNone then "" else if natSub?.isSome then
    "; every closure application of the call relation returns a result that is \
      ArgumentsReady with the values beside its closure and arguments, also when big numbers \
      are among its arguments (ApplicationsKeepReadyBig (MatchedApplyClosure call))"
    else
    "; every closure application of the call relation returns a result that is \
      ArgumentsReady with the values beside its closure and arguments \
      (ApplicationsKeepReady (MatchedApplyClosure call))"
  let applyPremise := if !applyCases then "" else
    "; every closure application of the call relation keeps the objects that its closure, its \
      arguments and the values beside them do not reach, which its result does not reach \
      either (ApplicationsKeepUnreached (MatchedApplyClosure call)), and returns a constructor \
      value (ApplicationsReturnConstructors (MatchedApplyClosure call))"
  let premiseText := closurePremise ++ ownedPremise ++ keepsPremise ++ applyPremise ++ papPremise
  let linksText := if context.links?.isNone then "" else
    s!", with the {context.headerNames.size} `lean.h` function(s) of its header rows as call \
      targets over the function map `Closing.moduleLinkedFunctions` at the links \
      `{ns ++ `links}`"
  let othersText := if !calls then "" else
    s!", with the closure map `Closing.moduleFunctions` of the callees \
      {others.toList.map (·.name)}, whose bodies apply closures and are certified by \
      `{if ownedCalls then "ClosureCasesReady" else "ClosureBodyReady"}` \
      (`{others.toList.map (·.bodyReady)}`)"
  let modulesText := (if allMembers.isEmpty then "the empty module" else
    s!"the module of the declarations `{ns ++ `callee}`s, whose calls run their bodies") ++
    linksText ++ othersText
  let applyArms := match applyHead? with
    | some (_, .branch _ _ _ _ arms) => arms.size
    | _ => 0
  let applyStart := if applyLeading.isEmpty then "a closure application" else
    if applyLeading.all (· matches .increment ..) then
    s!"{applyLeading.size} increment(s) of its parameters, one \
      `ClosureCasesReadyWith.increment` each, then a closure application" else
    if applyLeading.any (· matches .apply ..) then
    s!"{applyLeading.size} field projection(s), increment(s), release(s) and closure \
      application(s), one `ClosureCasesReadyWith.projection`, `increment`, `decrementOwned` \
      or `apply` each, then a closure application" else
    s!"{applyLeading.size} field projection(s), increment(s) and release(s), one \
      `ClosureCasesReadyWith.projection`, `increment` or `decrementOwned` each, then a \
      closure application"
  let applyText := s!"The body `{ns ++ `code}` of `{context.f}`, which starts with \
    {applyStart} of its parameters {keptNames.toList} whose result is the discriminant of the \
    case block after it, is certified by `ClosureCasesReadyWith … true` over the generated \
    callee of its declaration on the line route, for the runtime {runtimeText} of \
    {programText}, {modulesText}, and the top-half primitives with the closure applications \
    `MatchedApplyClosure call`, for every call relation `call`, and the partial applications \
    at the arities of the declarations: one `ClosureCasesReadyWith.applyCases` over the \
    {applyArms} arm(s) of the block, lowered to `lean_obj_tag`, at the application header of \
    the inline-closure header of the arity of the application, with the object-tag layer \
    `ObjectTagLayer.header` of the header and closures among the consumed values \
    (`ArgumentsReady` at `closures := true`), under the premises `ApplicationsKeepReady`, \
    `ApplicationsKeepUnreached` and `ApplicationsReturnConstructors`; each arm is \
    `ClosureCasesReadyWith.owned` of `ClosureOwnedBodyReady` of its leading projections, \
    increments and releases on the result and the parameters that the application leaves \
    (`applyCasesReady`), then of one kernel evaluation of `BodyModule.validateAt` at \
    `counted = true` under the profile `{profileText}` on the witness `{witnessText}` of its \
    body after them (`BodyModule.validateAt_sound`)."
  return { premiseText, claimText, modulesText, bodyText :=
    (if applyCases then applyText else
    s!"The body `{ns ++ `code}` of `{context.f}`, which starts with \
    {flatSteps.size - literals - boxes - constructors - stores - headIncrements -
      projections - scalars - paps - unboxes - scalarLiterals - callSteps} closure \
    application(s) of arity 1 to \
    16{literalsText}{boxesText}{constructorsText}{storesText}{headIncrementsText}\
    {projectionsText}{scalarsText}{papsText}{unboxesText}{scalarLiteralsText}{callsText} \
    and has {increments} nonpersistent \
    increment(s), is certified by `ClosureBodyReady` over the generated callee of its \
    declaration on the line route, for the runtime \
    {runtimeText} of {programText}, \
    {modulesText}, and the top-half primitives with the closure applications \
    `MatchedApplyClosure call`, for every call relation `call`, and the partial applications \
    at the arities of the declarations: one `ClosureBodyReadyOn.apply` per application, at the \
    application header of the {headerText} of its \
    arity{literalStepsText}{boxStepsText}{constructorStepsText}{storeStepsText}\
    {incrementStepsText}{projectionStepsText}{scalarStepsText}{papStepsText}\
    {unboxStepsText}{scalarLiteralStepsText}{callStepsText}{branchText}, \
    then one kernel \
    evaluation of \
    `BodyModule.validateAt` at `counted = true` under the profile \
    `{profileText}` on the witness `{witnessText}` of the body after the \
    applications (`BodyModule.validateAt_sound`).{ownedText}") }

end CertiLean.Tactic.Certify.Counted
