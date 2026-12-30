/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.EmitC.Calls

public import CertiLean.Base.Heartbeats.Basic
public import CertiLean.Tactic.Certify.Byte.IndexRoute
public import CertiLean.Tactic.Certify.Cached.Generate
public import CertiLean.Tactic.Certify.Closure.Forward
public import CertiLean.Tactic.Certify.Closure.Paths
public import CertiLean.Tactic.Certify.Counted.ClosedTerms
public import CertiLean.Tactic.Certify.Counted.Images
public import CertiLean.Tactic.Certify.Counted.Route
public meta import CertiLean.Tactic.Certify.CheckedTable.Dispatch
public import CertiLean.Tactic.Certify.Counted.Source
public import CertiLean.Tactic.Certify.Covered.Keep
public import CertiLean.Tactic.Certify.Fresh
public import CertiLean.Tactic.Certify.Project
public import CertiLean.Tactic.Certify.GroundLoad
public import CertiLean.Tactic.Certify.GroundVerdict
public import CertiLean.Tactic.Certify.JoinedModule
public import CertiLean.Tactic.Certify.DirectCall
public import CertiLean.Tactic.Certify.Callback
public import CertiLean.Tactic.Certify.NamedCall
public import CertiLean.Tactic.Certify.Partial
public import CertiLean.Tactic.Certify.Arithmetic.Stored
public import CertiLean.Tactic.Certify.Independent
public import CertiLean.Tactic.Certify.OwnAccount
public import CertiLean.Tactic.Certify.RetainedHelper
public import CertiLean.Tactic.Certify.Selected
public import CertiLean.Tactic.Certify.Total.State

/-!
# The certification of one declaration and the names of its certificates

`certifyDeclaration f` decides whether the C code Lean's emitter produces for the declaration `f`
of the current module is certified, adding the theorems that certify it: it records `f` (R,
`recordDeclaration`), checks the bridge (B, `bridgeRecorded`) and decides the recording with
`certifyRecorded`. `certifyRecorded` runs `certifyRecordedCostingWithMembers`, which runs the decision
`certifyRecordedCostingWithRoots` (`Tactic.Certify.Verdict`, the phases K to A) with the shaped route
and, when that route takes the body and does not certify it, again without it; when
`optionParameter f` holds, first at the object-tag route and then under `Config.lp64`. A simple
ground declaration goes to the ground route first (`groundVerdict?`).
`certificateSuffixes`, `certificateParts`, `certificateOwner?` and `certificateSuffix` name the
constants that the certification adds; `headerCallsOf` and `calleesOf` give the functions of
`lean.h` and the external C functions that the C code of a declaration calls.
-/

public meta section

namespace CertiLean.Tactic.Certify

open Lean Meta Elab
open Lean.Elab.Term (TermElabM elabTermEnsuringType synthesizeSyntheticMVarsNoPostponing
  withDeclName)
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.Tactic

/--
`certifyRecordedCostingWithRoots true`: when a candidate of the shaped route is not certified by it
(`taken` is set and the attempt fails), `certifyRecordedCostingWithRoots false` decides `f` in the
environment and with the costs before the attempt, so that the reason of its rejection is the
one without the shaped route. When the line route takes a body after a failed call route
(`callsFailure` is set), a rejection or an error (other than an interrupt) is the call route's
rejection, so that a function that the line route does not certify either is rejected with the
call route's reason. A body that the covered route for object `cases` or the covered route after
owned reads would take at the inline-closure header (`casesLast` is set) is decided by the other
routes first; when they reject it, it is decided again with that route, and when that route does
not certify it either, the rejection is the first one. So is a body of object `cases` that every
attempt leaves to the run-check route with `cases` (`runCasesSeen` is set): it is decided again
with that route last. A candidate of the contract module route that the decision rejects
(`contractSeen` is set) is decided again first without that route, so that the routes after it,
such as the call route at the dispatcher, decide it; when they reject it too, the rejection is the
first one. A body that reads through its once cell a closed term whose body is a small `Int`
literal, which the routes evaluate under the inline-closure header (`intInitSeen` is set), is
decided again from the start without that flag when that decision rejects it or runs out of
heartbeats, in the environment and with the costs before it and without counting the heartbeats
of the first decision (counting them under `certified.sharedHeartbeats`, `skipHeartbeats`); the
verdict is then the one of that second decision. Such a body that
the first decision certifies with a claim at a reached memory (`refines_reached`), or with a
cold claim (`refines_cold`) and no claim from the initial memory of the once route, and without
the claim from the cells stored (`refines_initial_cells`, which the initializers of nested cells
can miss at the inline-closure header) is decided again without the flag too, and the verdict is
the first one, in its environment, extended when the second decision states that claim: its claims
that the first lacks among its principal claim, the claim at the reached memories of that one and
the claim from the cells stored are added with every constant they use (`graft`, each checked
again by the kernel), and their axioms are audited. No constant of the first environment is
removed or replaced: a constant of the second decision is the constant of its name of the first
only when the two have the same kind, universe parameters and type and, for a definition or an
opaque constant, the same value; any other is added under `ns.again` (so a grafted claim states
its facts of `ns.again.program`, `ns.again.function`, ... where the second decision's differ). The
verdict keeps the first's other claims (its cold and published claims), its total, its returns
and its costs, and adds the axioms and kernel heartbeats of the grafted claims; when the second
decision's principal claim is among the grafted ones, the verdict's principal claim, fragment and
kind are the second's (a claim about `ns.again.*` where the two differ). When the second decision
rejects the body, the graft fails or the audit rejects a grafted claim (other than by an
interrupt), the verdict is the first one as it is, in the first environment and with the first
costs.

At the pass `last?` (`Verdict.Last`) of `certifyRecordedWithMembers` the routes take that pass, and
the decision marks the passes in `seen?` (each with its test), which a pass does not set.
-/
def certifyRecordedCostingWithMembers (spent : IO.Ref (Nat × Array StepCost)) (f : Name)
    (recording : Recording) (counts : List (Option Nat)) (optionParameter : Bool)
    (closeResidual? : Option (MVarId → TermElabM Bool) := none)
    (noTotal? : Option String := none) (memberRoots : List Name := [])
    (last? : Option Verdict.Last := none) (seen? : Option Verdict.Last.Seen := none) :
    DecisionM Certified := do
  let entry ← Before.now
  let env := entry.env
  let ns := certileanNamespace env f
  -- The report keeps why an attempt does not stand when another one takes its place.
  let dropped (attempt : String) (why : Rejection) : BaseIO Unit :=
    noteDropped (ns.str attempt) why.summary
  let before ← spent.get
  -- A reader of a closed small `Int` literal that the decision under the inline-closure header
  -- rejects or that runs out of heartbeats (`intInitSeen` is set) is decided again from the start
  -- without that flag.
  let intInitSeen ← IO.mkRef false
  let decision (intInit : Bool) : DecisionM Certified := do
    let taken ← IO.mkRef false
    let casesLast ← IO.mkRef false
    let callsFailure ← IO.mkRef none
    let runCasesSeen ← IO.mkRef false
    let contractSeen ← IO.mkRef false
    -- After a failed call route, a rejection or an error of the line route (other than an
    -- interrupt) is the call route's rejection.
    let run (shaped runCases : Bool) (contractModule : Bool := true) : DecisionM Certified :=
      tryCatchThe Rejection
        (tryCatchThe Exception
          (certifyRecordedCostingWithRoots shaped taken casesLast callsFailure runCases runCasesSeen spent
            f recording counts optionParameter closeResidual? noTotal? (some contractSeen)
            contractModule memberRoots intInit (some intInitSeen) last? seen?)
          fun error => do
            let some rejection ← callsFailure.get | throw error
            if error.isInterrupt || error.isRuntime then throw error
            stepFails (ns.str "line route after the call route") error
            throwThe Rejection rejection)
        fun rejection => do
          let some calls ← callsFailure.get | throwThe Rejection rejection
          if rejection.summary != calls.summary then
            dropped "line route after the call route" rejection
          throwThe Rejection calls
    -- Explicit members must be certified together; no retry may drop them for another route.
    unless memberRoots.isEmpty do return ← run true false
    -- The rejection without the shaped routes keeps the contract module error of `first?`.
    let fallback (first? : Option String) : DecisionM Certified := do
      taken.set false
      callsFailure.set none
      entry.restore
      spent.set before
      tryCatchThe Rejection (run false false) fun rejection =>
        throwThe Rejection { rejection with
          reason := ContractModule.keptFailure first? rejection.reason }
    let firstWith (contractModule : Bool) : DecisionM Certified :=
      tryCatchThe Rejection
        (tryCatchThe Exception (run true false contractModule)
          fun error => do
            if ← taken.get then
              stepFails (ns.str "routes at the inline-closure header") error
              fallback none
            else throw error)
        fun rejection => do
          if ← taken.get then
            trace[CertiLean.kernel] "certilean {f}: decided again under Config.lp64 \
              after {rejection.reason}"
            dropped "routes at the inline-closure header" rejection
            fallback (some rejection.reason)
          else throwThe Rejection rejection
    -- `decided`, and when it rejects `f` and `seen` is set, `attempt` in the environment and with the
    -- costs before the first attempt; when `attempt` does not certify `f` either, the rejection of
    -- `decided`. `route` names `attempt` in the report.
    let again (route : String) (decided : DecisionM Certified) (seen : IO.Ref Bool)
        (attempt : DecisionM Certified) : DecisionM Certified :=
      tryCatchThe Rejection decided fun rejection => do
        unless ← seen.get do throwThe Rejection rejection
        let failed ← Before.now
        let failedSpent ← spent.get
        let kept : DecisionM Certified := do
          failed.restore
          spent.set failedSpent
          throwThe Rejection rejection
        dropped s!"routes before {route}" rejection
        taken.set false
        callsFailure.set none
        entry.restore
        spent.set before
        tryCatchThe Rejection
          (tryCatchThe Exception attempt fun error => do
            if error.isInterrupt || error.isRuntime then throw error
            stepFails (ns.str route) error
            kept)
          fun why => do
            if why.summary != rejection.summary then dropped route why
            kept
    -- A candidate of the contract module route without that route, with the first rejection; the
    -- covered route for object `cases` or after owned reads after the other routes, with the first
    -- rejection; then the run-check route for a body of object `cases`, with the rejection before it.
    let first := again "the routes without the contract module" (firstWith true) contractSeen
      (casesLast.set false *> firstWith false)
    let certified ← again "the run-check route"
      (again "the covered route" first casesLast (run true false)) runCasesSeen
      (casesLast.set false *> run true true)
    unless certified.fragment == "ground" && closeResidual?.isNone && (← casesLast.get) do
      return certified
    let charged ← spent.get
    spent.set before
    let result ← keepCoveredRead entry ns certified (run true false)
    spent.set charged
    return result
  unless memberRoots.isEmpty do
    let certified ← decision false
    return ← inPhase "C (retained helpers)" <| withOptions (maxRecDepth.set · recordingRecDepth)
      (RetainedHelper.add f recording memberRoots certified)
  let start ← IO.getNumHeartbeats
  let firstTry : TermElabM (Option (Except Rejection Certified)) :=
    attemptOr (some <$> (decision true).run) fun error => do
      unless ← intInitSeen.get do throw error
      stepFails (ns.str "decision at the inline-closure header") error
      pure none
  match ← firstTry with
  | some (.ok certified) =>
    -- A reader whose claim at a reached memory or cold claim has no claim from the cells stored
    -- at the inline-closure header (the initializers of its nested cells are certified at the
    -- header of the reader) takes that claim from the second decision when that one states it.
    let firstState ← Before.now
    let firstEnv := firstState.env
    unless ← intInitSeen.get do return certified
    let premised := firstEnv.contains (ns ++ `refines_reached) ||
      firstEnv.contains (ns ++ `refines_cold) &&
        ![`refines_initial_closed, `refines_initial_nested].any (firstEnv.contains <| ns ++ ·)
    unless premised && !firstEnv.contains (ns ++ `refines_initial_cells) do return certified
    let firstSpent ← spent.get
    trace[CertiLean.kernel] "certilean {f}: decided again without the inline-closure \
      header for the claim from its cells stored"
    entry.restore
    spent.set before
    let skipped := (← IO.getNumHeartbeats) - start
    -- An interrupt is the error of the whole decision; any other error of the second decision
    -- keeps the first verdict, with the messages of the first decision only.
    let againTry : TermElabM (Option (Except Rejection Certified)) :=
      attemptOr (some <$> withTheReader Core.Context (skipHeartbeats skipped)
        (decision false).run)
        fun error => do
          stepFails (ns.str "decision without the inline-closure header") error
          pure none
    let second? ← againTry
    if let some (.error why) := second? then
      dropped "decision without the inline-closure header" why
    if let some (.ok second) := second? then
      -- The claims of the second decision that the first lacks among its principal claim, the
      -- claim at the reached memories of that one and the claim from the cells stored are added
      -- to the first environment with what they use (`graft`); the constants of the second
      -- decision that the first states otherwise are renamed under `ns.again`.
      let secondEnv ← getEnv
      let claims := [second.refines, second.refines.appendAfter "_reached",
        ns ++ `refines_initial_cells].eraseDups.filter fun claim =>
          secondEnv.contains claim && !firstEnv.contains claim
      if secondEnv.contains (ns ++ `refines_initial_cells) then
        firstState.restore
        -- A failure of the graft or of the audit of its axioms (other than an interrupt), or a
        -- rejection of the audit, keeps the first verdict.
        if let some axioms ← withTheReader Core.Context (skipHeartbeats skipped)
            (graftAudited secondEnv env ns claims) then
          spent.set firstSpent
          let axioms := certified.axioms ++ axioms.filter (!certified.axioms.contains ·)
          let kernelHeartbeats := certified.kernelHeartbeats ++
            second.kernelHeartbeats.filter fun (step, _) => claims.contains (ns ++ step.toName)
          let extended := { certified with axioms := axioms, kernelHeartbeats := kernelHeartbeats }
          return if claims.contains second.refines then
            { extended with
              refines := second.refines, fragment := second.fragment, kind := second.kind }
          else extended
    firstState.restore
    spent.set firstSpent
    return certified
  | some (.error rejection) =>
    unless ← intInitSeen.get do throwThe Rejection rejection
    dropped "decision at the inline-closure header" rejection
  | none => pure ()
  trace[CertiLean.kernel] "certilean {f}: decided again without the inline-closure \
    header of its closed small Int literal reads"
  entry.restore
  spent.set before
  let skipped := (← IO.getNumHeartbeats) - start
  ExceptT.mk <| withTheReader Core.Context (skipHeartbeats skipped) (decision false).run

/--
The principal claims that state the run of the C function from the arguments of the parameters of
the declaration that are not void (`nonvoidEntries`): `ModuleCallRefinesAt` and its instances
`ModuleCallRefines` and `CallRefines`, and the counted claims `EntryCountedRefines`,
`ModuleEntryCountedRefinesAt`, `ModuleEntryCountedRefinesWith`, `ModuleEntryCountedRefines` and
`CountedShapedModuleCallRefines`, and the claims of the closure counted route
`ModuleEntryClosureCountedRefinesWith`, `ModuleEntryClosureOwnedRefines`,
`ModuleEntryClosureSpinesRefines`, `ModuleEntryClosureSpinesRefinesTo`,
`ModuleEntryClosureOwnedInitialRefines`, `ModuleEntryClosureSpinesInitialRefines` and
`ModuleEntryClosureCountedInitialRefines`, and the claims of the array route `ArrayCallRefines`,
`ArrayCallRefinesAt`, `ArrayModuleCallRefines`, `ArrayModuleCallRefinesAt`,
`CountedArrayCallRefines` and `CountedArrayModuleCallRefines`, and at statics
`ArrayGroundCallRefines`, `ArrayStaticCallRefines`, `ArrayStaticModuleCallRefines` and
`CountedArrayStaticModuleCallRefines`, stated
at every address or value of the statics (the claim is the head of the statement past its
binders), and from the initial memory `ArrayGroundStringInitialRuns` and
`ArrayGroundValueInitialRuns`, and the claims of the calls of
the exported `Nat` runtime functions `NatCallRefines`, `NatModuleCallRefines` and
`ModelCallRefinesAt`, the claims of the reads of a byte array `ByteArrayCallRefines` and
`ByteArrayModuleCallRefines`, and the claims of the modules with checked drops, which are
`CountedDropsModuleCallRefinesAtPrims` or `ContractModuleCallRefinesOn` at some arguments:
`CountedDropsModuleCallRefines`, `HeaderCountedDropsModuleCallRefines`,
`Closing.Input.CountedDropsNatArithModuleCallRefines`,
`HeaderCountedDropsNatArithModuleCallRefines`, `Closing.Input.CountedDropsNatCallModuleCallRefines`,
`Closing.Input.CountedDropsIntArithModuleCallRefines`,
`Closing.Input.CountedDropsNatIntArithModuleCallRefines`,
`Closing.Input.CountedDropsNatCallIntArithModuleCallRefines`,
`DeepSetsModuleCallRefines`, `HeaderDeepSetsModuleCallRefines`,
`DeepSetsNatArithModuleCallRefines` and `HeaderDeepSetsNatArithModuleCallRefines`, and with ground
statics and once cells `CountedDropsTablesModuleCallRefines`,
`CountedDropsNatArithTablesModuleCallRefines`, `CountedDropsIntArithTablesModuleCallRefines`,
`HeaderCountedDropsIntArithTablesModuleCallRefines`, `CountedDropsNatAbsTablesModuleCallRefines`,
`CountedDropsNatArithNatAbsTablesModuleCallRefines` and
`CountedDropsNatIntArithTablesModuleCallRefines`, which are
`CountedDropsWarmModuleCallRefinesAtPrims` at every map of values of the cells, and at a marking
`CountedMarkedIntArithTablesModuleCallRefines` and
`HeaderCountedMarkedIntArithTablesModuleCallRefines`, which are
`CountedDropsWarmModuleCallRefinesOn` at every map of values of the cells, and the claim of the
covered route with reset blocks at the arguments of the parameters that are not void
`CoveredJoinsPresentEntryRefines` and its scalar form `CoveredScalarJoinsPresentEntryRefines`, and
the claim of the covered read routes `ReadCallRefines`, whose outcome `CoveredCallAbove` runs the
C function from the arguments of the parameters that are not void, and the claims of the modules
that release owned objects of any kind `ReleasedModuleCallRefines` and
`HeaderReleasedModuleCallRefines`, and the claims of the counted route
`HeaderLinearModuleCallRefines`, `HeaderRouteModuleCallRefines`, `HeaderRouteTablesModuleCallRefines`,
`HeaderRouteBuiltModuleCallRefines` and `HeaderRouteClosuresModuleCallRefines`. For claims
after initialization, `afterCellsEntry?` checks the continuation and `mapsNonvoid` the argument map.
The debug claims use `GraphCalls`, `RouteWarmModuleCallRefinesAt` or
`CheckedTable.File.AtGraph`, all with `nonvoidEntries`.
Claims that relate the argument values of the C function to the arguments of all of the
parameters are vacuous at a void parameter. The emitter omits that parameter
(`emitDefinitionParameters`), so no argument values can meet the premise.
-/
def nonvoidClaims : List Name :=
  [``GraphRuns, ``StaticGraphRuns, ``CompCert.V318.Concrete.Runtime.StdStream.Runs,
    ``CompCert.V318.Concrete.Runtime.StdStream.ProgramRuns,
    ``CompCert.V318.Concrete.Runtime.Debug.ProgramRuns,
    ``CompCert.V318.Concrete.Runtime.Debug.ThunkRuns,
    ``CompCert.V318.Concrete.Runtime.Debug.Header.Runs,
    ``HeaderLinearModuleCallRefines, ``HeaderRouteModuleCallRefines, ``HeaderRouteTablesModuleCallRefines,
    ``HeaderRouteBuiltModuleCallRefines, ``HeaderRouteClosuresModuleCallRefines,
    ``ReleasedModuleCallRefines, ``HeaderReleasedModuleCallRefines,
    ``ModuleCallRefinesAt, ``ModuleCallRefines, ``CallRefines, ``EntryCountedRefines,
    ``ModuleEntryCountedRefinesAt, ``ModuleEntryCountedRefinesWith, ``ModuleEntryCountedRefines,
    ``CompCert.V318.Concrete.Runtime.CountedShapedModuleCallRefines,
    ``ModuleEntryClosureCountedRefinesWith, ``ModuleEntryClosureOwnedRefines,
    ``ModuleEntryClosureSpinesRefines, ``ModuleEntryClosureSpinesRefinesTo,
    ``ModuleEntryClosureOwnedInitialRefines, ``ModuleEntryClosureSpinesInitialRefines,
    ``ModuleEntryClosureCountedInitialRefines, ``ModuleEntryClosureOwnedReachedRefines,
    ``ModuleEntryClosureSpinesReachedRefines, ``ModuleEntryClosureCountedReachedRefines,
    ``ModuleEntryClosureOwnedUnkeptRefines, ``ModuleEntryClosureSpinesUnkeptRefines,
    ``ModuleEntryClosureOwnedRootsRefines, ``ModuleEntryClosureSpinesRootsRefines,
    ``ClosureWrapperRefines, ``ScalarWrapperRefines, ``AccumulatorWrapperRefines, ``ArrayCallRefines,
    ``ArrayCallRefinesAt, ``ArrayModuleCallRefines, ``ArrayModuleCallRefinesAt,
    ``CountedArrayCallRefines, ``CountedArrayModuleCallRefines, ``ArrayGroundCallRefines,
    ``ArrayStaticCallRefines, ``ArrayGroundStringInitialRuns, ``ArrayGroundValueInitialRuns,
    ``ArrayStaticModuleCallRefines, ``CountedArrayStaticModuleCallRefines,
    ``NatCallRefines, ``NatModuleCallRefines, ``ModelCallRefinesAt, ``ByteArrayCallRefines,
    ``ByteArrayModuleCallRefines, ``CountedDropsModuleCallRefines,
    ``HeaderCountedDropsModuleCallRefines, ``Closing.Input.CountedDropsNatArithModuleCallRefines,
    ``HeaderCountedDropsNatArithModuleCallRefines,
    ``Closing.Input.CountedDropsNatAbsCallRefines,
    ``Closing.Input.CountedDropsNatCallModuleCallRefines,
    ``Closing.Input.CountedDropsIntArithModuleCallRefines,
    ``Closing.Input.CountedDropsNatIntArithModuleCallRefines,
    ``Closing.Input.CountedDropsNatCallIntArithModuleCallRefines, ``DeepSetsModuleCallRefines,
    ``HeaderDeepSetsModuleCallRefines, ``DeepSetsNatArithModuleCallRefines,
    ``HeaderDeepSetsNatArithModuleCallRefines, ``CountedDropsTablesModuleCallRefines,
    ``CountedDropsNatArithTablesModuleCallRefines, ``CountedDropsNatAbsTablesModuleCallRefines,
    ``CountedDropsNatArithNatAbsTablesModuleCallRefines,
    ``CountedDropsIntArithTablesModuleCallRefines,
    ``HeaderCountedDropsIntArithTablesModuleCallRefines,
    ``CountedMarkedNatAbsTables,
    ``CountedMarkedIntArithTablesModuleCallRefines,
    ``HeaderCountedMarkedIntArithTablesModuleCallRefines,
    ``CountedDropsNatIntArithTablesModuleCallRefines,
    ``CompCert.V318.Concrete.Runtime.CoveredJoinsPresentEntryRefines,
    ``CompCert.V318.Concrete.Runtime.CoveredScalarJoinsPresentEntryRefines,
    ``CompCert.V318.Concrete.Runtime.ReadCallRefines]

/-- Recover the call after initialization. The two counted forms fix the continuation
to `AfterCells.tables`. For the others the predicate alone says nothing about the call,
so inspect the actual continuation, including the code-indexed reader of `BuilderRuns`.
The recognized readers all use `RunsAfterAt`, which passes `nonvoidEntries` to the C
function. An arbitrary continuation gives no guarantee about the arguments. -/
def afterCellsEntry? (head : Name) (arguments : Array Expr) : Option (Name × Array Expr) := do
  if head == ``CountedFilledCellRuns || head == ``CountedEvaluatedCellRuns then
    return (head, arguments)
  let after := (← arguments.back?).consumeMData
  let form ← after.getAppFn.constName?
  if (CountedRoute.builderGraphs.lookup head).isSome then
    guard ([``ReaderAtCodes.plain, ``ReaderAtCodes.applications].contains form)
  else
    guard ((initializedClaimHeads false).contains head || (initializedClaimHeads true).contains head)
    guard ([``AfterCells.tables, ``AfterCells.built, ``AfterCells.closures].contains form)
  return (form, after.getAppArgs)

/--
The head constant of the claim `type` of a refinement theorem: past its binders and premises, past
an existential (`∃ x, body` names the head of `body`) and past the conjuncts before the last one
(`a ∧ b` names the head of `b`). The claim of the covered read route is
`∀ value, cells → ∃ signature, ... ∧ ReadCallRefines ...`, named `ReadCallRefines`.
-/
partial def claimHead (type : Expr) : Option Name :=
  let body := type.getForallBody.consumeMData
  match body.getAppFn.constName?, body.getAppArgs with
  | some ``Exists, #[_, .lam _ _ inner _] => claimHead inner
  | some ``And, #[_, right] => claimHead right
  | head, _ => head

/-- The claims after the stores of once cells and static objects that state the map from the source
arguments to those of the C function, each with the position of this map among its arguments. -/
private def argumentMaps : List (Name × Nat) :=
  [(``CountedStaticReachedRunsAt, 5), (``CountedClosedCellRuns, 4), (``CountedNestedCellRuns, 6)]

/-- Whether the claim `head arguments` states that the C function takes the arguments of the
parameters that are not void (`argumentMaps`). At another map it says nothing about them. -/
private def mapsNonvoid (head : Name) (arguments : Array Expr) : Bool :=
  ((argumentMaps.lookup head).bind (arguments[·]?)).any fun map =>
    map.getAppFn.isConstOf ``CompCert.V318.Concrete.Runtime.nonvoidEntries

/-- Both trace endpoints use `CheckedTable.File.AtGraph`, whose target
arguments are the nonvoid entries. Require the entire statement for the
original member and its own checked file, without any extra premises. -/
def nonvoidTrace (ns : Name) (type : Expr) : Bool :=
  let input := mkConst (ns ++ `input)
  let file := mkConst (ns ++ `checkedFile)
  [``CompCert.V318.Concrete.Runtime.Debug.Print.ProgramRuns,
    ``CompCert.V318.Concrete.Runtime.Debug.Print.ReachedRuns].any fun claim =>
      type.consumeMData == mkApp3 (mkConst claim) input file input

/--
`certified`, when the declaration `f` of `recording` has no void parameter or `certified` is a
refinement theorem whose claim (`claimHead`: past its binders, existentials and all conjuncts but
the last) is one of `nonvoidClaims`, whose call after initialization is recognized by
`afterCellsEntry?`, whose trace omits void arguments (`nonvoidTrace`) or whose argument map
leaves the void ones out (`mapsNonvoid`), with no other certificate. Otherwise the rejection
in S names the void parameter and the claim of the route (`voidParameter`).
-/
def voidParameterCheck (f : Name) (recording : Recording) (certified : Certified) :
    DecisionM Certified := do
  unless recording.localDeclarations.any fun declaration =>
      declaration.name == f && declaration.params.any (·.type.isVoid) do
    return certified
  let type := (← getConstInfo certified.refines).type
  let body := type.getForallBody.consumeMData
  let claim := body.getAppFn.constName?
  let after := claim.any fun head =>
    (afterCellsEntry? head body.getAppArgs).isSome || mapsNonvoid head body.getAppArgs
  let trace := nonvoidTrace (certified.refines.modifyBase Name.getPrefix) type
  if certified.kind == .refines && ((claimHead type).any nonvoidClaims.contains || after || trace) &&
      certified.returns?.isNone &&
      certified.returnsAtCalls?.isNone && certified.returnsValue?.isNone &&
      certified.total?.isNone then
    return certified
  reject "S (selection)" s!"voidParameter: {f} has a void parameter, and the claim \
    {claim.getD certified.refines} of the {certified.fragment} route relates the argument values of \
    its C function to the arguments of all of its parameters, which that function, with no C \
    parameter at a void one, does not take. Only {nonvoidClaims}, checked traces and recognized \
    calls after initialization state the run from the arguments of the parameters that are not void"

/-- What `certifyRecordedWithMembers` decides: the decision before the last passes and, when it
rejects the body, the passes (`whole`); that decision alone, marking the passes in `seen` (`old`);
or the passes alone that `seen` marks (`passes`). With `cells` the decision before the passes adds
the claim from the filled once cells (`withFilledCells`), as at `whole`. With `keepApplied` the
applied pass goes first to reproduce its claim alongside the counted one.
The separate `imports` stage is only requested after all closed proofs fail. -/
inductive Verdict.Last.Stage where
  | whole
  | old (seen : Verdict.Last.Seen) (cells : Bool := true)
  | passes (seen : Verdict.Last.Seen) (keepApplied : Bool := false)
  | imports

/-- The claims that start at the initial memory of the program and fill the once cells that the
function reads. -/
def filledClaims : List Name :=
  [`refines_initial_cells, `refines_initial_closed, `refines_initial_nested]

register_option certified.openCalls : Bool := {
  defValue := false
  descr := "also allow a caller proof conditional on separate external implementations"
}

register_option certified.deferCached : Bool := {
  defValue := false
  descr := "defer proofs about the source value of a cached getter until after file selection"
}

register_option certified.cellsHeartbeats : Nat := {
  defValue := 4000000
  descr := "the limit, in thousands of heartbeats, of the step that adds counted claims, \
    counted from the start of the step, the kernel's checks and \
    the attempts that fail included, and never above the limit of the decision (0: that limit alone). \
    A step past its limit adds no claim. Neither the limit nor the cost of the decision counts the step"
}

/-- Additional claims of the counted route and their names beside an earlier certificate.
The general claim supplies the premises at other memories for the reached claims. -/
def countedClaims : List (Name × Name) :=
  [(`refines, `refines_counted), (`refines_reached, `refines_counted_reached),
   (`refines_reached_complete, `refines_counted_reached_complete),
   (`refines_initial_statics, `refines_counted_initial_statics),
   (`refines_initial_cells, `refines_counted_initial_cells),
   (`refines_initial_cells_reached, `refines_counted_initial_cells_reached),
   (`refines_graph, `refines_graph)]

/-- Supplemental claims from the counted retry and the entry switch check. -/
def countedNames : List Name :=
  List.map Prod.snd countedClaims ++ [`refines_counted_images, `refines_counted_paths, `refines_counted_source,
    `refines_selected, `refines_layout_paths]

/-- The claims beside `f.certified.refines` that can take its place in a report (`countedNames`), with those that the
counted route has from another validator: `refines_any_memory` of a body that needs no premise on the heap
(`CountedRoute.addAnyMemory`), and `computes` of a function on scalars and small numbers (`CountedRoute.addCallsTotal`). -/
def besideNames : List Name :=
  countedNames ++ [`refines_any_memory, `computes, `refines_digits]

/-- Whether a report asks for the counted claims, which it does when its chosen theorem has premises. `none`
when no report follows, as after the command `certilean`. A stated assumption counts as a premise here. -/
abbrev TryCounted := Environment → Certified → TermElabM (Option Bool)

/-- The name of the step `addCountedClaims` among the claims that a limit stopped (`noteStopped`). -/
private def countedStep : String := "counted claims"

/-- The name of the step `step` (`StepCost.notAdded?`) of the certificate `ns` among the claims that a limit
stopped: the theorem of that name, or `step` as one component when it is none. -/
private def stopName (ns : Name) (step : String) : Name :=
  if step.toName.isAnonymous then ns.str step else ns ++ step.toName

/-- Whether the certificate under `ns` in `env` has what the step `step` adds (`StepCost.notAdded?`): the
theorem of that name, or a counted claim for the step that adds these. -/
def hasStep (env : Environment) (ns : Name) (step : String) : Bool :=
  env.contains (stopName ns step) || step == countedStep && countedNames.any (env.contains <| ns ++ ·)

/-- Why the command `certilean` does not add a claim that the second decision of `addCountedClaims` proves
(`TryCounted`). A decision that fills once cells keeps its theorems, and the certificate has the claim as
`kept?`. -/
def unrequestedReason (kept? : Option Name) : String :=
  let kept := (kept?.map fun name => s!" (`{name}`)").getD ""
  s!"the counted route proves it{kept}, but only `lake exe certify` adds it, when the claim of its report \
    has a premise or a stated assumption"

/-- Check the selected statements in the original reader namespace. The
proofs at `again` have already passed the kernel and the axiom audit. Sharing
them keeps the kernel from evaluating the same initializer sequence twice. When a claim is missing or
the audit rejects one, the report gets the reason and the result is `none`. -/
private def shareCounted (ns scope : Name) (claims : List (Name × Name)) :
    TermElabM (Option (Array Name)) := do
  let mut added := []
  for (source, target) in claims do
    let proof := source.replacePrefix ns scope
    let some (.thmInfo info) := (← getEnv).find? proof
      | noteDropped target s!"unknown constant {proof}"
        return none
    let doc := (← findDocString? (← getEnv) proof).getD ""
    discard <| addTheorem target info.type (mkConst proof) doc
    added := target :: added
  match ← (auditedAxioms added).run with
  | .ok axioms => return some axioms
  | .error why =>
    noteDropped (ns.str "claims of another decision") why.summary
    return none

/-- Size of the declarations retained beside the original decision. -/
private def additionalSize (original : Environment) : CoreM Nat := do
  let added := (← getEnv).constants.map₂.foldl (init := []) fun names name _ =>
    if original.contains name then names else name :: names
  declarationSize added

/-- Keep the principal proof. Check each initializer once alongside it when a
sequence is available. For an independent reader, only import the selected
claims from the second decision and the declarations on which they depend. -/
private def countedClaims? (entry decided : Before Term.SavedState) (f ns : Name)
    (recording : Recording) (certified : Certified) (retry : TryCounted) (filled requestedOnly : Bool) :
    TermElabM (Option (Array Name × KernelCost × Nat)) := do
  let source := [`typed_reached_assumed, `refines_reached_assumed].findSome? fun suffix =>
    let name := ns ++ suffix
    if (reachedSource? decided.env name).isSome then some name else none
  let asked ← retry entry.env certified
  let more := asked.getD false
  if requestedOnly && !more then return none
  let cells := ns ++ `refines_initial_cells
  let fill := !filled && CountedRoute.fills f recording
  let built := ns ++ `refines_built
  unless more || fill do
    if decided.env.contains built then return none
    unless ← Assumed.takesArrays f do
      -- A claim only from startup can miss even constructor and closure arguments.
      let starts := filledClaims.any (decided.env.contains <| ns ++ ·) ||
        decided.env.contains (ns ++ `refines_initial_statics)
      if !starts && decided.env.contains (ns ++ `refines_reached) then return none
      if let some signature ← getImpureSignature? f then
        unless signature.params.any fun parameter =>
            parameter.type == ImpureType.object || parameter.type == ImpureType.tobject do
          return none
    if let some why := CountedRoute.untaken? f recording then
      noteDropped (ns.str countedStep) s!"the counted route: {why}"
      return none
  Core.checkMaxHeartbeats "additional counted claims"
  -- Both evaluations refer to the same recorded program. The alternative
  -- header and its dependency declarations get their own reserved namespace.
  let scope := if fill then ns ++ `again else ns
  if fill then
    let record := mkConst (ns ++ `record)
    addDefinition (scope ++ `record) (← inferType record) record
      "The original recording used by the counted initializer checks."
  else entry.restore
  let second ← match ← (withStopped scope do
      voidParameterCheck f recording (← CountedRoute.buildAt f scope recording [])).run with
    | .ok second => pure second
    | .error rejection =>
      trace[CertiLean.kernel] "certilean {f}: no additional counted claim: {rejection.reason}"
      noteDropped (ns.str countedStep) rejection.summary
      -- The report asks for these claims when its theorem has premises, so it says why they stay.
      if more || rejection.timedOut then noteStopped (ns.str countedStep) rejection.reason
      return none
  -- What the second decision could not add is missing here too.
  for cost in second.costs do
    if let some (step, reason) := cost.notAdded? then noteStopped (stopName ns step) reason
  let checked ← getEnv
  unless fill do decided.restore
  let available (name : Name) :=
    let proof := name.replacePrefix ns scope
    checked.contains proof && !entry.env.contains proof && (!fill || !decided.env.contains proof)
  let starts := fill && available cells && !decided.env.contains cells
  -- A cell proof can also supply the reader's reached-memory theorem.
  -- Keep these dependencies at their public names, just as grafting the
  -- initializer first does. Reserve counted names for independent claims.
  let dependencies := match checked.find? (scope ++ `refines_initial_cells) with
    | some (.thmInfo info) => if starts then info.value.getUsedConstants else #[]
    | _ => #[]
  -- An evaluated initializer can run the reader directly instead of invoking its
  -- reached corollary. Publish the latter when both proofs use that same reader.
  let sharesReader := dependencies.contains (scope ++ `refines) &&
    (checked.find? (scope ++ `refines_initial_cells)).any (fun info =>
      info.type.getForallBody.isAppOf ``CertiLean.EndToEnd.CountedEvaluatedCellRuns) &&
    match checked.find? (scope ++ `refines_reached) with
    | some (.thmInfo info) => info.value.getUsedConstants.contains (scope ++ `refines)
    | _ => false
  let shared := countedClaims.filterMap fun (old, _) => do
    let name := ns ++ old
    guard (available name && !decided.env.contains name)
    guard (dependencies.contains (scope ++ old) || old == `refines_reached && sharesReader)
    return name
  let names := if more then countedClaims.filterMap fun (old, fresh) => do
      let source := ns ++ old
      guard (available source && (!starts || source != cells) && !shared.contains source)
      return (source, ns ++ fresh)
    else []
  -- A report decides whether it needs the other claims of the second decision. Without one the verdict names
  -- those that it does not add.
  if asked.isNone then
    for (old, _) in countedClaims do
      let name := ns ++ old
      if available name && !decided.env.contains name && !shared.contains name && !(starts && name == cells) then
        noteStopped name (unrequestedReason (if fill then some (`again ++ old) else none))
  let secondary := [built, ns ++ `refines_built_cells, ns ++ `refines_trees,
      ns ++ `refines_direct_built,
      ns ++ `refines_initial_cells_lp64, ns ++ `refines_graph_lp64,
      ns ++ `refines_word_cells, ns ++ `refines_word_graph].filter fun name =>
    available name && !decided.env.contains name
  let wanted := names.map (·.1) ++ secondary
  let preferred (name : Name) :=
    if !more && name == ns ++ `refines_reached && !decided.env.contains name then
      ns ++ `again.refines_reached
    else (names.lookup name).getD name
  let selected := if starts then cells :: shared else []
  if selected.isEmpty && wanted.isEmpty then
    noteDropped (ns.str countedStep) "the counted route proves no claim that the certificate lacks"
    return none
  -- Without a result the report has the reason already.
  let some used ← withOptions (maxRecDepth.set · recordingRecDepth) do
      if fill then
        shareCounted ns scope (selected.map (fun n => (n, n)) ++ wanted.map fun n => (n, preferred n))
      else graftAudited checked entry.env ns wanted preferred
    | return none
  -- A shaped claim can reuse the same source transfer on an existing retry.
  let reached := ns ++ `refines_reached
  let source := source.orElse fun _ =>
    if hasReachedShape decided.env reached then some reached else none
  let derived ← if let some name := source then
      if names.contains (ns ++ `refines_reached, ns ++ `refines_counted_reached) then
        countedSource? name (ns ++ `refines_counted_reached) (ns ++ `refines_counted_source)
      else pure none
    else if names.contains (ns ++ `refines, ns ++ `refines_counted) then
      countedImages? certified.refines (ns ++ `refines_counted) (ns ++ `refines_counted_images)
    else pure none
  let (cost, derivedAxioms) := derived.getD ({}, #[])
  let kernel := (StepCost.total second.costs).kernel
  let axioms := (used ++ derivedAxioms).toList.eraseDups.toArray
  let size ← additionalSize decided.env
  Core.checkMaxHeartbeats "additional counted claims"
  return some (axioms, ⟨kernel.heartbeats + cost.heartbeats,
    kernel.milliseconds + cost.milliseconds⟩, size)

/-- Check the counted module at the inline header without scheduling optional
claims. In particular, skip the derivation of the total from the call route
that the principal decision has already checked. Use `Forward.checkMembers`
at the ordinary call input, with the mandatory body and reached-memory checks
of `CountedRoute.certify`. -/
private def inlineRefinement (f ns : Name) (recording : Recording) : DecisionM Certified := do
  let .ok evaluation := evaluate Config.lp64InlineClosure recording
    | reject "K (kernel evaluation)" "the inline-closure evaluation failed"
  let members ← match CountedRoute.candidate f recording evaluation with
    | .ok members => pure members
    | .error why => reject "S (selection)" why
  let total ← IO.mkRef (.error "the principal computation is already checked" :
    Except String TotalScope)
  let (axioms, kernelHeartbeats, costs) ←
    Forward.checkMembers f ns "G (counted route)" evaluation members
      (fun hooks _ context input =>
        CountedRoute.certify hooks (fun _ _ => pure ()) context recording input total)
  return {
    fragment := "contract", refines := ns ++ `refines, returns? := none
    axioms, kernelHeartbeats, costs }

/-- Prefer the ordinary name unless a checked alternative header already
uses it. Keep that theorem at its original name, even though the two programs
may have different global definitions for the same emitted function. -/
private def directTarget? (env : Environment) (ns : Name) : Option Name := do
  let prior := [`refines, `refines_counted].filterMap fun suffix => env.find? (ns ++ suffix)
  if prior.isEmpty then return ns ++ `refines
  guard (env.contains (ns ++ `again.program))
  let uses (suffix : Name) := prior.any fun info => info.type.getUsedConstants.contains (ns ++ suffix)
  guard (uses `again.program && !uses `program)
  return ns ++ `refines_program

/-- The call route has already checked the evaluation and the inputs of the
reachable functions. For joined modules reuse these definitions in place.
Every name already present must be the exact definition requested by the
module route. Check each new proof and audit the resulting refinement. -/
private def joinedRefinement? (decided : Before Term.SavedState) (f ns : Name)
    (recording : Recording) : TermElabM (Option (KernelCost × Array Name × Nat)) := do
  unless recording.localDeclarations.any fun d => match d.value with
    | .code body => !CompCert.V318.Concrete.Runtime.CodeJoinFree.check body
    | .extern _ => false
  do return none
  let .ok evaluation := evaluate Config.lp64 recording | return none
  let some index := evaluation.definitions.findIdx? (·.declaration.name == f) | return none
  let some members := Module.members? evaluation index | return none
  unless members.any fun j => evaluation.definitions[j]?.any
      (hasJoinPoint ·.declaration.name evaluation) do return none
  let cost ← IO.mkRef ({} : KernelCost)
  let hooks : Module.Hooks := {
    addDefinition := fun name type value doc => do
      match (← getEnv).find? name with
      | none => addDefinition name type value doc
      | some (.defnInfo info) =>
        unless info.type == type && info.value == value do
          throwError "different definition at {name}"
      | some _ => throwError "expected a definition at {name}"
    addTheorem := fun name type value doc => do
      let k ← addTheorem name type value doc
      cost.modify fun c => ⟨c.heartbeats + k.heartbeats, c.milliseconds + k.milliseconds⟩
      return k.heartbeats }
  withOptions (maxRecDepth.set · recordingRecDepth) do
    JoinedModule.atCallInput hooks f evaluation index members
  let name := ns ++ `refines
  let check : DecisionM Certified := do
    let axioms ← auditedAxioms [name]
    voidParameterCheck f recording {
      fragment := "joinCalls", refines := name, returns? := none, axioms, kernelHeartbeats := #[] }
  let result ← match ← check.run with
    | .ok result => pure result
    | .error why =>
      noteDropped name why.summary
      return none
  let size ← additionalSize decided.env
  Core.checkMaxHeartbeats "joined module at the call input"
  return some (← cost.get, result.axioms, size)

/-- A direct proof of the Lean result leaves the impure body unchecked. After the
ordinary supplemental proofs, try the body checker for the same header, without
asking the call route for another total. Keep only the refinement and its
reached-memory corollary, with their dependencies checked again by the kernel.
The original computation, total, and return statements stay in place. -/
private def directRefinement? (entry decided : Before Term.SavedState) (f ns target : Name)
    (recording : Recording) : TermElabM (Option (KernelCost × Array Name × Nat)) := do
  let name := ns ++ `refines
  let reached := ns ++ `refines_reached
  let input := ns ++ `input
  unless (decided.env.find? input).any (·.type.isConstOf ``Closing.Input) do return none
  let inline ← Module.inputInline (mkConst input)
  if !inline && target == name then
    let joined ← attemptOr (keep := Option.isSome)
      (joinedRefinement? decided f ns recording)
      fun error => do stepFails (ns.str "joined module at the call input") error; return none
    if joined.isSome then return joined
  entry.restore
  let check : DecisionM Certified := do
    let result ← if inline then inlineRefinement f ns recording
      else
        certifyRecordedCostingWithMembers (← IO.mkRef (0, #[])) f recording
          (← constructorCounts f) false none (some "checking the recorded body")
    voidParameterCheck f recording result
  let second ← match ← (withStopped ns check).run with
    | .ok result => pure result
    | .error why =>
      noteDropped target why.summary
      if why.timedOut then noteStopped target why.reason
      return none
  let checked ← getEnv
  decided.restore
  unless second.kind == .refines && checked.contains name do return none
  let claims := if target == name && checked.contains reached && !decided.env.contains reached then
      [name, reached] else [name]
  let preferred (claim : Name) := if claim == name then target else claim
  let some (used, names) ← withOptions (maxRecDepth.set · recordingRecDepth) do
      graftNamed checked entry.env ns claims preferred
    | return none
  -- A second header can also give a valid proof about a different generated
  -- program. Only publish a direct companion for the original input.
  unless [`input, `program, `function].all fun suffix =>
      let original := ns ++ suffix
      names.find? original == some original do
    noteDropped target "the body check uses another input or program"
    return none
  let size ← additionalSize decided.env
  Core.checkMaxHeartbeats "refinement of the recorded body"
  return some ((StepCost.total second.costs).kernel, used, size)

/-- Add the counted claims requested by the report or the claim from filled once cells.
Failure, including exhaustion of `certified.cellsHeartbeats`, leaves the verdict unchanged.

The step is on an account of its own (`withOwnAccount`), the evaluation that looks for once cells
included: the heartbeats of the thread after it are those of the decision, so the limit of the
decision, the allowance of a linked retry and the costs of the verdict (`Certified.costs`,
`Certified.kernelHeartbeats`) are what they are without the step. Its cost is `Certified.cells?`. -/
private def addCountedClaims (entry : Before Term.SavedState) (f : Name) (recording : Recording)
    (certified : Certified) (retry : TryCounted) (requestedOnly : Bool) : DecisionM Certified := do
  let decided ← Before.now
  let ns := certileanNamespace entry.env f
  let filled := filledClaims.any (decided.env.contains <| ns ++ ·)
  let started ← IO.monoMsNow
  let limit := 1000 * CertiLean.Tactic.Certify.certified.cellsHeartbeats.get (← getOptions)
  let step : TermElabM (Option (Array Name × KernelCost × Nat)) := do
    let extra ← attemptOr (keep := Option.isSome)
      (countedClaims? entry decided f ns recording certified retry filled requestedOnly)
      fun error => do claimFails (ns.str countedStep) error; return none
    -- Derive the missing shapes from the allocated graph, forwarded roots or a direct switch.
    -- Retain the earlier claims, including optional representation claims.
    let checked ← if decided.env.contains (ns ++ `refines_assumed) then
        arrayImage? (ns ++ `refines_assumed) (ns ++ `refines_array_image)
      else if let some proof ← headerReplay? ns then pure (some proof)
      else if let some proof ← numberReplay? ns then pure (some proof)
      else if decided.env.contains (ns ++ `refines_reached) then
        let paths ← countedPaths? certified.refines (ns ++ `refines_counted_paths)
        if paths.isSome then pure paths
        else if let some proof ← laterSpines? ns then pure (some proof)
        else selectedSwitch? (ns ++ `refines) (ns ++ `refines_selected)
      else if let some proof ← layoutPaths? certified.refines (ns ++ `refines_layout_paths) then
        pure (some proof)
      else selectedSwitch? (ns ++ `refines) (ns ++ `refines_selected)
    let checked ← if checked.isSome || requestedOnly || certified.kind != .computes then
        pure checked
      else do
        let current ← Before.now
        let some target := directTarget? current.env ns | pure none
        attemptOr (keep := Option.isSome)
          (directRefinement? entry current f ns target recording)
          fun error => do claimFails target error; return none
    let some (cost, used, proofSize) := checked | return extra
    let (axioms, kernel, size) := extra.getD (#[], {}, 0)
    return some ((axioms ++ used).toList.eraseDups.toArray,
      ⟨kernel.heartbeats + cost.heartbeats, kernel.milliseconds + cost.milliseconds⟩,
      size + proofSize)
  let (claim?, heartbeats) ← withOwnAccount limit step
  if requestedOnly && claim?.isNone then return certified
  let (axioms, kernel, size) := claim?.getD (#[], {}, 0)
  let env ← getEnv
  let stepName := if env.contains (ns ++ `refines_program) then "refines_program"
    else if env.contains (ns ++ `refines_array_image) then "argument graph and additional claims"
    else if env.contains (ns ++ `refines_numbers) then "reached arithmetic calls and additional claims"
    else if env.contains (ns ++ `refines_layout_paths) then "layout paths and additional claims"
    else if env.contains (ns ++ `refines_selected) || env.contains (ns ++ `refines_tag) then
      "entry switch and additional claims"
    else if env.contains (ns ++ `refines_counted) || env.contains (ns ++ `refines_counted_paths) ||
      [`refines_built, `refines_trees, `refines_direct_built].any (fun suffix =>
        env.contains (ns ++ suffix) && !decided.env.contains (ns ++ suffix)) then
      "counted claims"
    else if certified.kind == .computes && env.contains (ns ++ `refines) then "refines"
    else "refines_initial_cells"
  return { certified with
    axioms := certified.axioms ++ axioms.filter (!certified.axioms.contains ·)
    cells? := some {
      step := stepName, milliseconds := (← IO.monoMsNow) - started
      heartbeats := heartbeats / 1000, kernel, size } }

/-- Add filled cells and held claims beside the decision before the last passes. -/
def withFilledCells (entry : Before Term.SavedState) (f : Name) (recording : Recording)
    (certified : Certified) (retry : TryCounted := fun _ _ => pure none) : DecisionM Certified :=
  addCountedClaims entry f recording certified retry false

/-- Does following partial applications introduce reads of closed terms? In that case
the closure application proof can cover callers before any cell is initialized. -/
private def closureAddsReads (f : Name) (recording : Recording) : Bool := Id.run do
  let .ok evaluation := evaluate Config.lp64InlineClosure recording | return false
  let some index := evaluation.definitions.findIdx? (·.declaration.name == f) | return false
  let direct := (Module.members? evaluation index true).getD [index]
  unless (CountedRoute.readsOf recording evaluation direct).isEmpty do return false
  let expanded := CountedRoute.membersOf evaluation index
  return expanded != direct && !(CountedRoute.readsOf recording evaluation expanded).isEmpty

/--
`certifyRecordedCostingWithMembers`, with the nodes of the impure LCNF body and the
costs of the steps in the result, or in the rejection when `f` is not
certified. When `optionParameter` holds and the object-tag route does not take
the body (the rejection in S starts with `objectTagRejection`), the other
routes decide under `Config.lp64` (`certifyRecordedCostingWithMembers` with
`optionParameter` false) in the environment before the first attempt; the
reason of a rejection of theirs in S ends with the reason of the object-tag
route. A declaration with a void parameter is certified only by a claim of
`nonvoidClaims` (`voidParameterCheck`). The verdict of the ground route on a simple ground
declaration (`groundVerdict?`) comes first; when the route does not certify it, a rejection in S
ends with the reason of the route.

That is the decision before the last passes (`Verdict.Last`), which marks the passes it would
take in `seen` (each with its test). At the stage `.whole`, a body that it rejects is decided again
at each pass that it marked with a test that holds (the test is evaluated only then), in their
order: the shaped candidate at `fieldMembers` (`Shaped.candidate?`), the contract module route at
the `ofNat` and `ofInt` conversions of the registry, the contract route at the reads
of the `Array` table at header rows, those conversions and a body that the array route leaves to
the residual, the counted route (`CountedRoute.build`) for a module that it may take
(`CountedRoute.untaken?`), with the requested members and without a residual tactic, first with the
functions of the closures in its closed terms when its claims ask the same of a caller with them
(`RouteClosedTerms.further`), and the older counted route with closure applications between the other
nodes of the bodies (`applied`). When expanding partial applications would introduce reads of closed
terms, try `applied` before `counted` so that the caller need not supply warm cells. A pass is the
decision of the routes above (with the retry under `Config.lp64`,
without the ground, forwarding and constructor-index routes, which do not depend on it) at that
pass, which marks nothing, in the environment before the first decision, with its messages dropped
when it does not certify the body, and without counting the heartbeats since its start (counting
them under `certified.sharedHeartbeats`); the verdict is the one of the first pass that certifies
the body, and when none does (a rejection or an error other than an interrupt), the rejection is the
first one, with the reason of every marked pass that does not take the body and of every pass that
ran (`Rejection.passes`). At `.old seen` it is the decision before the passes alone, marking them in
`seen`; at `.passes seen` it is the passes alone that `seen` marks. A caller with a fallback after
the decision runs `.old`, its fallbacks, and `.passes` only when they rejected the body: certify for
every function it decides, those of its report and the auxiliaries of `--blockers`, after the rerun
of `generateVerdict` with the module's proof of the residual and, for a function of its report, the
linked retry (`decideLast`), and `certified_decide` after its replay (`checkedTotals`). The callers
at `.whole`, the `certilean` command, `Imported.certifyImported` and the diagnostics of
`calleeVerdicts`, have no fallback after the decision. So for every caller a function that the
decision before the passes, with the fallbacks of its caller, certifies keeps that verdict, and
those routes run with the heartbeats they have without the passes: the passes run only after all of
them rejected it.

A verdict of the decision before the passes can get more claims at `.whole` and at `.old` with
`cells`, without requested members or a residual tactic: the claim that starts at the initial memory
and fills the once cells the function reads, by the counted route, when no claim of the verdict does
(`withFilledCells`), held claims for missing caller objects and the counted claims requested
by `retry`. For a computation with no body theorem at its own program, `directRefinement?`
checks the same input, preserving any theorem for another header. When an earlier pass succeeds
before a marked counted pass, only a request from the report can trigger the extra step.
The verdict keeps its principal claim, limit and costs. The step has an account of its own (`Certified.cells?`).
`certified_decide` and the auxiliaries of `--blockers`, which show no claim, ask for none.
-/
def certifyRecordedWithMembers (f : Name) (recording : Recording) (counts : List (Option Nat))
    (optionParameter : Bool) (closeResidual? : Option (MVarId → TermElabM Bool) := none)
    (noTotal? : Option String := none) (memberRoots : List Name := [])
    (stage : Verdict.Last.Stage := .whole)
    (retry : TryCounted := fun _ _ => pure none) :
    DecisionM Certified := do
  let entry ← Before.now
  let original := entry.env
  let dropped (attempt : String) (why : Rejection) : BaseIO Unit :=
    noteDropped ((certileanNamespace original f).str attempt) why.summary
  let start ← IO.getNumHeartbeats
  let seen : Verdict.Last.Seen ← match stage with
    | .whole | .imports => IO.mkRef []
    | .old seen _ | .passes seen _ => pure seen
  -- The other routes, at the pass `last?`.
  let routes (last? : Option Verdict.Last) : DecisionM Certified := do
    let attempt (object : Bool) : DecisionM Certified := do
      let spent ← IO.mkRef (0, #[])
      tryCatchThe Rejection
        (certifyRecordedCostingWithMembers spent f recording counts object closeResidual? noTotal?
          memberRoots last? (if last?.isNone then some seen else none))
        fun rejection => do
          let (nodes, costs) ← spent.get
          throwThe Rejection { rejection with nodes, costs := rejection.costs ++ costs }
    unless optionParameter do
      return ← voidParameterCheck f recording (← attempt false)
    let before ← Before.now
    let certified ← tryCatchThe Rejection (attempt true) fun rejection => do
      unless rejection.phase == "S (selection)" && rejection.reason.startsWith objectTagRejection do
        throwThe Rejection rejection
      -- The object-tag route does not take the body: the other routes under `Config.lp64`.
      dropped "object-tag route" rejection
      before.restore
      tryCatchThe Rejection (attempt false) fun other => do
        if other.phase == "S (selection)" then
          throwThe Rejection { other with reason := s!"{other.reason}\n  {rejection.reason}" }
        throwThe Rejection other
    voidParameterCheck f recording certified
  let old : DecisionM Certified := do
    if closeResidual?.isNone then
      Verdict.Last.seeUnless (some seen) .counted fun _ =>
        TableRoute.untaken? f recording memberRoots
    let ground ← if memberRoots.isEmpty then groundVerdict? f recording else pure none
    if let some (.ok certified) := ground then return certified
    -- The other routes; a rejection of theirs in S ends with the reason of the ground route.
    let previous : DecisionM Certified := do
      let some (.error reason) := ground | routes none
      noteDropped ((certileanNamespace original f).str "ground route") reason
      tryCatchThe Rejection (routes none) fun rejection => do
        if rejection.phase == "S (selection)" then
          throwThe Rejection { rejection with reason := s!"{rejection.reason}; {reason}" }
        throwThe Rejection rejection
    unless memberRoots.isEmpty do return ← previous
    -- Keep stronger results when available. Only retry an unresolved call into
    -- a recorded loop, and leave explicit residual tactics in control.
    let previous := tryCatchThe Rejection previous fun rejection => do
      unless closeResidual?.isNone && rejection.phase == "G (residual)" do
        throwThe Rejection rejection
      let some (target, nodes) := Forward.candidate? f recording | throwThe Rejection rejection
      let .ok e := evaluate Config.lp64InlineClosure recording | throwThe Rejection rejection
      dropped "routes before the forwarding route" rejection
      entry.restore
      voidParameterCheck f recording (← Forward.build f target e nodes)
    let spec := specName original f
    unless ctorIdxImplementation? original spec == some f do return ← previous
    let boxed := hasBoxedIndexBody recording f
    unless boxed || (byteEnumeration? original spec.getPrefix).isSome do return ← previous
    tryCatchThe Rejection previous fun rejection => do
      if rejection.phase == "A (audit)" then throwThe Rejection rejection
      dropped "routes before the constructor index" rejection
      entry.restore
      tryCatchThe Rejection (if boxed then objectIndexRoute spec f else byteIndexRoute spec f)
        fun error => do
          entry.restore
          throwThe Rejection { error with reason := s!"{error.reason}\n  Other routes: {rejection.reason}" }
  -- The passes that `seen` marks with a test that holds; `rejection` when none certifies `f`, with
  -- the reason of each marked pass that does not take the body, and of each pass that ran.
  let passes (rejection : Rejection) : DecisionM Certified := do
    let failed ← Before.now
    let marks ← seen.get
    let mut tried : Array PassRejection := #[]
    -- Keep the reached-memory theorem when closing over a supplied function
    -- would require warm memory. A rejection still falls back to the full module.
    let marked (last : Verdict.Last) := marks.any fun mark => mark.1 == last && mark.holds
    let closureFirst := marked .applied && marked .counted &&
      ((stage matches .passes _ true) || closureAddsReads f recording)
    let tail : List Verdict.Last :=
      if closureFirst then [.applied, .counted] else [.counted, .applied]
    for last in .fieldMembers :: .registry :: .arrays :: tail do
      unless marked last do continue
      -- With the functions of the closures in the closed terms one certificate serves all claims. When
      -- it fails, the pass is the one without them.
      let further :=
        if last == .counted && memberRoots.isEmpty then RouteClosedTerms.further f recording else []
      for roots in (if further.isEmpty then [memberRoots] else [further, memberRoots]) do
        entry.restore
        let skipped := (← IO.getNumHeartbeats) - start
        let pass : TermElabM (Except Rejection Certified) :=
          attemptOr (withTheReader Core.Context (skipHeartbeats skipped)
              (if last == .counted then do
                voidParameterCheck f recording (← TableRoute.build f recording roots)
              else routes (some last)).run) fun error =>
            .error <$> Rejection.ofError "X (runtime exception)" error
        match ← (liftM pass : DecisionM (Except Rejection Certified)) with
        | .ok certified =>
          if let .whole := stage then dropped "routes before the last passes" rejection
          for why in tried do noteDropped ((certileanNamespace original f).str why.pass) why.summary
          -- An applied pass that wins first can still require runs of closures it built.
          -- Let the report request the marked counted pass only if it has yet to run.
          if last != .counted && (last != .applied || closureFirst) && memberRoots.isEmpty &&
              closeResidual?.isNone && marks.any (·.1 == .counted) then
            return ← addCountedClaims entry f recording certified retry true
          return certified
        | .error why =>
          if roots == memberRoots then
            tried := tried.push {
              pass := last.text, phase := why.phase, reason := why.reason, timedOut := why.timedOut }
          else dropped s!"{last.text} with the functions of the closures" why
    failed.restore
    throwThe Rejection { rejection with
      passes := rejection.passes ++ Verdict.Last.untaken marks ++ tried }
  let filled : DecisionM Certified := do
    let certified ← old
    unless memberRoots.isEmpty && closeResidual?.isNone do return certified
    withFilledCells entry f recording certified retry
  let separated : DecisionM Certified := do
    entry.restore
    voidParameterCheck f recording (← TableRoute.openCaller f recording memberRoots)
  let result ← reusingChecks <| withStopped (certileanNamespace original f) <| match stage with
    | .imports => separated
    | .whole => tryCatchThe Rejection (tryCatchThe Rejection filled passes) fun original => do
      unless certified.openCalls.get (← getOptions) && original.phase != "A (audit)" &&
          original.passes.all (·.phase != "A (audit)") do throwThe Rejection original
      let failed ← Before.now
      tryCatchThe Rejection (do
        let caller ← separated
        dropped "before separately checked imports" original
        return caller) fun err => do
          if err.phase == "A (audit)" then throwThe Rejection err
          failed.restore
          dropped "separate imports" err
          throwThe Rejection original
    | .old _ cells => if cells then filled else old
    | .passes _ _ => passes { phase := "S (selection)", reason := s!"no last pass certifies {f}" }
  -- An explicit member list can change the proof for the root. Only extend a
  -- standalone claim, whether the recording comes from the local command or a file.
  if !memberRoots.isEmpty then return result
  if result.fragment == "objectIndex" && noTotal?.isNone then
    return ← objectIndexTotal (specName (← getEnv) f) result
  if noTotal?.isSome then return result
  let spec := specName (← getEnv) f
  if result.total?.isSome then return ← widerNumericTotal spec f recording result
  let result ← if result.fragment == "shaped" then
    objectTestTotal spec f recording result
  else pure result
  if result.total?.isSome then return result
  let result ← independentTotal spec f recording result
  if result.total?.isSome then return result
  let result ← retainTotal spec f recording result
  if result.total?.isSome then return result
  let result ← Stored.total spec f recording result
  if result.total?.isSome then return result
  let result ← Getter.total spec f recording result
  if result.total?.isSome then return result
  let result ← partialTotal spec f recording result
  if result.total?.isSome then return result
  let result ← callbackTotal spec f recording result
  if result.total?.isSome then return result
  let result ← directCallTotal spec f recording result
  let result ← stateTotal spec f recording result
  -- Preserve specialized source results, including unbounded numeric fields,
  -- before attempting generic tree representations.
  if result.total?.isSome then return result
  let result ← Project.total spec f recording result
  if result.total?.isSome then return result
  let result ← Fresh.total spec f recording result
  let result ← NamedCall.total spec f recording result
  if result.total?.isSome || certified.deferCached.get (← getOptions) then return result
  CachedRoute.total spec f recording result

/-- The original entry point, with no explicitly requested members. -/
def certifyRecorded (f : Name) (recording : Recording) (counts : List (Option Nat))
    (optionParameter : Bool) (closeResidual? : Option (MVarId → TermElabM Bool) := none)
    (noTotal? : Option String := none) (stage : Verdict.Last.Stage := .whole)
    (retry : TryCounted := fun _ _ => pure none) :
    DecisionM Certified := do
  certifyRecordedWithMembers f recording counts optionParameter closeResidual? noTotal? []
    stage retry

/-- The constants under `f.certified` that `certifyDeclaration f` adds, in the order it adds them;
`sections`, `sections_render`, `params`, `declaration`, `parameter`, `links`, `statics` (the ground
route), `holes`, `residual`, `body_ready`, `returns`, `computes` and `total` only in some cases, and
the claims from the reached memories, each named after its source claim `n` as `n_reached`
(`refines_reached`, `typed_reached`, `refines_initial_closed_reached`,
`refines_initial_nested_reached`), and those from the initial memory as `n_reached_initial`
(`refines_reached_initial`, `typed_reached_initial`) and from argument trees as `refines_trees` or
`typed_layout`, and the reported claim `m` under the assumption on the arguments as `m_assumed`
(`Assumed.sources`), only in some cases. Every name of the list is reserved: certify rejects a
function one of whose names exists already. The call route (`certifyCalls`) also adds
`callee.g.input` and `callee.g.computes` for each callee `g` of `f`, and the module route
(`Module.certify`) `callee.g.input`, `callee.g.ready` and `callee.g.body_ready`. The joined module
route shares one call table `joined_table` across the member body checks. The contract module
route adds the claim `released` with releases of owned objects of any kind beside its other claims,
with its body facts `released_ready` and `callee.g.released_ready` (`ReleasedRoute`). The tables of
the ground statics and the once cells that a module reads are `module_statics` and `cells`, or
`tables_statics` and `tables_cells` on the routes of `WarmModule` and `CountedRead`. `static_plan`
is the plan of the static objects that the closed terms of a module of the counted route reach, for
its claim `refines_initial_statics` (`StaticInitial.add`), and `static_checks` are the checks of this
plan (`StaticInitial.applied`). The counted route also states
`refines_built` at held heaps and `refines_built_cells` after initialization when available, and
`refines_any_memory` when the body needs no premise on the counts and tags of the whole heap
(`CountedRoute.addAnyMemory`), with the checks `line_ready`, `plain_ready` and `shape_ready` of the
module there. Its joint member checks are `entries_ready` and `bodies_ready`, `in_place` is the
check of the setters and the deletions of a module that applies closures, its table checks are
`table_functions` and `externs_ready`, `body_ready_everywhere` has the body of a module that applies closures in every
program that contains the program of the certificate, and `initializer_runs` is the shared proof of
the initialization sequence. A source proof for a nullary object getter records the checked
`cached_read` and the initializer replay `cached_replay`. Its `cached_readback` supplies the
entry placement for `total` and the value returned to every compatible caller for `total_warm`.
The linked initializer checks under `stored` establish `total_after_cells`, the same getter
started in the very memory reached by the calls and stores.
-/
def certificateSuffixes : List Name :=
  [`record, `evaluation, `evaluation_eq, `valid, `sections, `sections_eq, `sections_render,
    `checks, `input, `ready, `program, `function, `params, `declaration, `code, `parameter,
    `links, `statics, `holes, `residual, `body_ready, `body_at_ghost, `body_ready_everywhere, `forward, `refines,
    `returns, `computes, `total, `total_warm, `total_after_cells,
    `cached_read, `cached_replay, `cached_readback,
    `released, `released_ready, `entries_ready, `bodies_ready, `in_place, `table_functions, `externs_ready, `linked, `member,
    `refines_reached, `refines_reached_complete, `refines_any_memory, `refines_digits,
    `line_ready, `plain_ready, `shape_ready, `joined_table,
    `refines_built, `refines_built_cells,
    `refines_trees, `refines_fresh, `refines_placed,
    `body_ready_direct, `body_ready_direct_built, `refines_direct, `refines_direct_built,
    `refines_initial_cells, `refines_initial_cells_lp64, `refines_graph_lp64, `refines_initial_cells_reached,
    `refines_word_cells, `refines_word_graph, `word_plan, `initializer_words, `refines_address_graph,
    `refines_defined_graph, `refines_supplied_graph, `refines_persistent_graph,
    `refines_supplied_persistent_graph, `refines_stderr,
    `static_plan, `static_checks, `refines_initial_statics,
    `refines_caller, `typed_reached, `typed_layout, `refines_initial_closed_reached,
    `refines_initial_closures, `refines_initial_closures_reached,
    `refines_published, `refines_published_static, `refines_published_chain,
    `refines_published_tagged, `refines_published_array, `refines_packed,
    `refines_initial_nested_reached, `refines_reached_initial, `typed_reached_initial,
    `initializers, `initializers_eq, `byteIndex, `byteIndexBody, `byteIndexRuns, `byteIndexEncoding,
    `objectIndex, `objectIndexLayout, `objectIndexClosure, `objectIndexCallRun, `runtime,
    `returnsValue, `module_statics, `cells, `tables_statics, `tables_cells, `refines_cold,
    `body_ready_cold, `initializer_plan, `initializer_runs, `initializer_numbers,
    `direct_units, `once_members, `once_statics, `once_units, `once_inits] ++
      countedNames ++ [`refines_program, `refines_array_image, `refines_array_steps, `refines_forwarded,
        `refines_header, `refines_numbers, `refines_tag, `refines_tags, `refines_later, `refines_fields] ++
      Assumed.sources.map (·.appendAfter "_assumed")

/-- The constants under `f.certified` that `certilean_world f` adds after the certificate of `f`
(`RouteWorld.addWorld`). -/
def localWorldSuffixes : List Name :=
  [`members_refine, `world_code, `world, `refines_world, `refines_world_reached,
    `refines_world_reached_complete]

/-- The constants of the claims over worlds that are not in the certificate of `f` itself: those of
`localWorldSuffixes`, those that `certilean_everywhere f` adds for `f` and, below
`f.certified.callee`, for the other functions of its module (`RouteEverywhere.addClaims`), and those
that only the executable adds, for its world of a whole module (`RouteWorld.certifyWorld`,
`RouteWorld.sharedCaller`, `RouteWorld.sharedStatic`). `certilean f` adds none of them. -/
def worldSuffixes : List Name :=
  localWorldSuffixes ++
    [`route_function, `members_refine_in, `certifies_built, `refines_in, `refines_over_worlds,
      `refines_over_every_world, `runs_in, `runs_over_worlds, `certified_in] ++
    [`refines_world_graph, `refines_world_program_runs, `refines_world_static]

/-- The components below `f.certified` under which the certification of `f` puts the constants of a
part of its module: those of a member `g` (`callee.g`), of the initializers of once cells (`init`,
`initAt`, `nested`, `arrayInit`, `literal`), of an initializer with its helper (`initializer`, `pack`)
and of a chain of initializers (`chain`) that publish a value, of the claim from the initial memory of a
body of object `cases` (`cases`), and those that a second decision adds beside other constants of their
names (`again`). The executable also has the local claims that it keeps beside those of a linked retry
(`unlinked`), the claims over the world of the module of `f` (`localWorld`) and the second certificate
for the claims over all worlds (`worlds`), which `certilean_everywhere f` adds too. The constants of a
ground batch (`batch`) are those of several functions. -/
def certificateParts : List Name :=
  [`callee, `init, `initAt, `nested, `arrayInit, `literal, `initializer, `pack, `chain, `cases, `again,
    `stored, `unlinked, `localWorld, `worlds]

/--
The function `f` when `name`, without a private prefix, is named like a constant that
`certifyDeclaration f`, `certilean_record f`, `certilean_world f`, `certilean_everywhere f` or the
executable adds: `f.certified.s` for `s` in `certificateSuffixes` or `worldSuffixes`, or a name below
`f.certified.p` for a part `p` of `certificateParts`, such as `f.certified.callee.g.input`
(`Module.certify`) and `f.certified.initAt.c.certified.input` (`ContractCells.add`). This includes the
stages of `evaluation_eq` and `groundEvaluation_eq` and the numbered groups of a definitions stage
or of `entries`. The names that the
elaborator gives to the auxiliary constants of a declaration (`_proof_1`, `eq_1`) and that of
`certilean_in_module` (`in_module`), which no report names, are not among them. `f` is never anonymous,
so a declaration named `certified` or `A.certified` is not named like a certificate. For a name of
several of these forms the first `certified` that has one gives `f`: the names below a part belong to
the function whose certification adds them, whatever the names `g` and `c` are. The executable
validates every constant of the module named like a certificate of one of its functions
(`checkCertificate`), and lists a definition so named as a function unless it is the constant that the
certification of `f` generates under its name. A name with macro scopes is matched without them
(`Name.append` puts `certified.total` before the scopes), and `f` gets them back, so that `f` is the
hygienic name of the function.
-/
def certificateOwner? (name : Name) : Option Name :=
  let user := privateToUserName name
  if user.hasMacroScopes then
    let view := extractMacroScopes user
    (plainOwner? view.name).map fun owner => { view with name := owner }.review
  else plainOwner? user
where
  /-- `certificateOwner?` for a name without a private prefix and without macro scopes. -/
  plainOwner? (name : Name) : Option Name :=
    let components := name.components
    (List.range components.length).findSome? fun i =>
      match components.drop i with
      | `certified :: below@(_ :: _) =>
          if i != 0 && isBelow below then some ((components.take i).foldl (· ++ ·) .anonymous)
          else none
      | _ => none
  /-- Whether the certification of `f` names a constant `f.certified.below`. -/
  isBelow : List Name → Bool
    | [suffix] => certificateSuffixes.contains suffix || worldSuffixes.contains suffix
    | [`evaluation_eq, phase] | [`groundEvaluation_eq, phase] => evaluationParts.contains phase
    | [`entries, .num .anonymous _]
    | [`evaluation_eq, `definitions, .num .anonymous _]
    | [`groundEvaluation_eq, `definitions, .num .anonymous _] => true
    | part :: inner =>
        let last := inner.getLast?.getD .anonymous
        part ∈ certificateParts && !last.isInternalDetail && last != `eq_def && last != `in_module
    | [] => false

/--
The suffix `s` of a constant `f.certified.s` for `ns = f.certified`, read without the private
prefixes and the macro scopes of both (`Name.append` puts `s` before the scopes of `f`), so that
the suffix of a certificate of a private function, under its private prefix, is `s` too.
-/
def certificateSuffix (ns name : Name) : Name :=
  (privateToUserName name).eraseMacroScopes.replacePrefix (privateToUserName ns).eraseMacroScopes
    .anonymous

/-- Record and bridge the declaration once. The returned action runs the general
routes on that recording at a stage of the last passes (`certifyRecordedWithMembers`), so closed
decisions can choose the order of proof search. -/
def prepareDeclaration (f : Name) (closeResidual? : Option (MVarId → TermElabM Bool) := none)
    (memberSpecs : List Name := []) :
    DecisionM (Name × Recording × (Verdict.Last.Stage → DecisionM Certified)) := do
  let env ← getEnv
  unless memberSpecs.isEmpty do
    for spec in (f :: memberSpecs).eraseDups do
      if (env.getModuleIdxFor? spec).isSome || isExtern env spec then
        reject "R (record)" s!"with_members requires current-module non-extern roots: {spec}"
  let f := codeName env f
  let memberRoots := ((memberSpecs.map (codeName env)).eraseDups).filter (· != f)
  if !memberSpecs.isEmpty && memberRoots.isEmpty then
    reject "R (record)" "with_members needs a member distinct from the primary root"
  if !memberRoots.isEmpty && closeResidual?.isSome then
    reject "R (record)" "with_members does not accept a residual tactic"
  let ns := certileanNamespace env f
  let recordName := ns ++ `record
  let start ← Mark.now
  -- R
  for suffix in certificateSuffixes.tail do
    if (← getEnv).contains (ns ++ suffix) then
      reject "R (record)" s!"{ns ++ suffix} exists already; certilean adds it"
  let recording ← recordDeclarationWithRoots f memberRoots
  let (recordName, recording) ← match (← getEnv).find? recordName with
    | none => addRecorded recording recordName
    | some info => do
        let quoted ← match quoteRecording recording with
          | .ok quoted => pure quoted
          | .error message => reject "R (record)" s!"cannot quote the recording: {message}"
        match info with
        | .defnInfo definition =>
            unless definition.type == mkConst ``Recording && definition.value == quoted do
              reject "R (record)" s!"{recordName} exists but is not the recording of {f}"
        | _ => reject "R (record)" s!"{recordName} exists but is not a definition"
        pure (recordName, recording)
  let recordCost ← StepCost.since start "record" [recordName]
  let start ← Mark.now
  -- B
  bridgeRecorded recordName recording
  let bridgeCost ← StepCost.since start "bridge" []
  return (recordName, recording, fun stage => do
    let certified ← tryCatchThe Rejection
      (certifyRecordedWithMembers f recording (← constructorCounts f) (← optionParameter f) closeResidual?
        (← noTotalReason? (specName env f)) memberRoots stage)
      fun rejection => throwThe Rejection
        { rejection with costs := #[recordCost, bridgeCost] ++ rejection.costs }
    return { certified with costs := #[recordCost, bridgeCost] ++ certified.costs })

/--
Decide whether the C code of the declaration `f` of the current module is
certified, adding the declarations under `f.certified` that certify it. None of
them may exist already, except `f.certified.record` when its value is the
recording `recordDeclaration f` computes.
-/
def certifyDeclarationWithMembers (f : Name) (closeResidual? : Option (MVarId → TermElabM Bool) := none)
    (memberSpecs : List Name := [])
    (afterBridge : Name → Recording → TermElabM Unit := fun _ _ => pure ()) :
    DecisionM Certified := do
  let (name, recording, certify) ← prepareDeclaration f closeResidual? memberSpecs
  liftM (afterBridge name recording)
  certify .whole

/-- The original entry point, with no explicitly requested members. -/
def certifyDeclaration (f : Name) (closeResidual? : Option (MVarId → TermElabM Bool) := none) :
    DecisionM Certified :=
  certifyDeclarationWithMembers f closeResidual? []

/-- The functions of `lean.h` that the C code of a declaration calls (`headerCallsOf`). -/
structure HeaderCalls where
  /-- Those that the function section calls and neither defines nor declares. -/
  functionSection : Array String := #[]
  /-- Those that only the module initializer calls. -/
  initializer : Array String := #[]
  /-- The functions of `EmitC.UIntHeaderClight.definitions` that the function section declares
  and that the lowering defines by their table body (`ToClight.headerBodies`). -/
  tableBodies : Array String := #[]
  /-- The `dec` wrappers of the comparisons (`EmitC.NatCompareClight.comparisons`, such as
  `lean_nat_dec_eq`) that the function section declares and that the lowering defines by their
  bodies (`ToClight.natCompareBodies`, `EmitC.NatCompareClight.definitionsIn`). -/
  natCompareBodies : Array String := #[]
  /-- The `ofNat` and `ofInt` conversions of `lean.h` (`lean_uint8_of_nat` to `lean_usize_of_nat`,
  then `lean_int8_of_nat` to `lean_isize_of_nat`, then `lean_int8_of_int` to `lean_isize_of_int`,
  then `lean_nat_to_int`), then the `Int` arithmetic (`lean_int_neg`, `lean_int_add`,
  `lean_int_sub`, `lean_int_mul`), then the conversions `lean_int8_to_int` to `lean_int32_to_int`,
  that the function section declares and that the lowering
  defines by their bodies (`ToClight.ofNatBodies`, `EmitC.OfNatClight.definition`,
  `ToClight.intOfNatBodies`, `EmitC.OfNatClight.intDefinition`, `ToClight.ofIntBodies`,
  `EmitC.OfNatClight.ofIntDefinition`, `ToClight.natToIntDefinitions`,
  `ToClight.intArithBodies`, `EmitC.IntArithClight.definitionsIn`, `ToClight.toIntBodies`,
  `EmitC.IntArithClight.toIntDefinitionsIn`). -/
  ofNatBodies : Array String := #[]
  /-- The once reads of `lean.h` that the lowering defines as internal helpers of the lowered
  program for the once cells of the unit (`ToClight.onceDefinitions`, `Once.definedReads`) and that
  the C calls: `lean_obj_once` (`EmitC.OnceHeaderClight.clight1Function`, `lean.h` lines
  3821-3826) and `lean_uint8_once` to `lean_float_once`
  (`EmitC.OnceHeaderClight.clight1TypedFunction` at the type of the slot, lines 3828-3889), when
  the unit defines a once cell (`ToClight.isOnceCellDefinition`). -/
  onceBodies : Array String := #[]
  /-- The functions that the bodies of `onceBodies` call and the lowered program does not define:
  the cold path of each (`lean_obj_once_cold`, `lean_uint8_once_cold` to `lean_float_once_cold`),
  which its once read calls only for a cell whose state is not 1, declared external
  (`RuntimeHeaderClight.onceColdSpec`, `RuntimeHeaderClight.scalarOnceColdSpec`). -/
  onceDependencies : Array String := #[]

/--
The functions of `lean.h` that the C code of the declaration `f` of the current module calls, and
that of the module's declarations it calls: the functions that the transparent emitter's function
section for them (`recordingFor`, `Resolve.FunctionSection.emit`), with the `_init_` functions of
the constants among them, and the module initializer for them (`InitializationClight.build`, the
initializer of each phase, which runs the `_init_` functions and marks the values persistent)
call and neither define nor declare (`Surface.TranslationUnit.undeclaredCalls`), such as
`lean_alloc_ctor` and `lean_mark_persistent`, except the initializers of the imported modules,
which the initializer declares apart (`InitializationClight.Program.importedDeclarations`); or
why the emitter or the initializer builder fails. `functionSection` holds those that the function
section calls (`Surface.TranslationUnit.calledFunctions`), `initializer` those that only the
module initializer calls, each in the order of its first call, and `tableBodies` the functions
that the function section declares and whose bodies the lowering takes from
`UIntHeaderClight.definitions` (`ToClight.headerBodies`), such as `lean_uint32_add`,
`natCompareBodies` the `dec` wrappers of the comparisons that the lowering defines
(`ToClight.natCompareBodies`), such as `lean_nat_dec_eq`, `ofNatBodies` the `ofNat` and `ofInt`
conversions, the `lean_nat_to_int` of `Int.ofNat`, the `Int` arithmetic and the conversions
`lean_intN_to_int` that the lowering defines (`ToClight.ofNatBodies`, `ToClight.intOfNatBodies`,
`ToClight.ofIntBodies`, `ToClight.natToIntDefinitions`, `ToClight.intArithBodies`,
`ToClight.toIntBodies`), such as `lean_uint8_of_nat`, `lean_int8_of_nat`, `lean_int8_of_int`,
`lean_int_add` and `lean_int8_to_int`,
and `onceBodies` the once reads, such as
`lean_obj_once`, that the lowering defines as internal helpers for the once cells of the unit
(`ToClight.onceDefinitions`), which `functionSection` and `initializer` replace by the functions
their bodies call on the cold path (`onceDependencies`), such as `lean_obj_once_cold`, which the
program declares external. The runtime initializer that the initializer declares and calls
(`lean_initialize_runtime_module` or `lean_initialize`, `Initialization.runtimeInitialization?`),
not a function of `lean.h`, is not among them.
-/
def headerCallsOf (f : Name) : CoreM (Except String HeaderCalls) := do
  let f := codeName (← getEnv) f
  -- in `MetaM`: `CoreM` has no state to go back to (`MonadBacktrack`)
  let recording? : Except String Recording ← (attemptOr (m := MetaM) (.ok <$> recordingFor #[f])
    fun error => return .error (← error.toMessageData.toString)).run'
  let recording ← match recording? with
    | .ok recording => pure recording
    | .error message => return .error message
  let resolved ← match recording.resolved with
    | .ok resolved => pure resolved
    | .error message => return .error message
  let unit ← match resolved.emit recording.runtime with
    | .ok unit => pure unit
    | .error error => return .error s!"the function section emitter failed: {reprStr error}"
  let initialization ← match EmitC.InitializationClight.build recording.moduleName
      resolved.environment resolved.localDeclarations with
    | .ok initialization => pure initialization
    | .error error => return .error s!"the initializer builder failed: {reprStr error}"
  let combined : EmitC.Surface.TranslationUnit :=
    { items := unit.items ++ initialization.surfaceUnit.items }
  let calls := combined.undeclaredCalls.filter (!initialization.importedDeclarations.contains ·)
  -- The once reads: a unit that defines a once cell gets the Clight bodies of the once
  -- reads it calls among its definitions (`ToClight.onceDefinitions`), so those calls are to
  -- internal functions, and the external that the cold path of each calls, such as
  -- `lean_obj_once_cold`, takes its place in the list.
  let onceBodies : Array String :=
    if unit.items.any EmitC.ToClight.isOnceCellDefinition then
      (Once.definedReads.map (·.1)).toArray.filter calls.contains
    else #[]
  let coldOf (symbol : String) : Option String :=
    if onceBodies.contains symbol then Once.definedReads.lookup symbol else none
  let onceDependencies : Array String := onceBodies.filterMap coldOf
  let calls := (calls.foldl (init := #[]) fun kept symbol =>
      let symbol := (coldOf symbol).getD symbol
      if kept.contains symbol then kept else kept.push symbol)
  let sectionCalls := unit.calledFunctions
  let inSection (symbol : String) : Bool :=
    sectionCalls.contains symbol ||
      onceBodies.any fun body => sectionCalls.contains body && coldOf body == some symbol
  return .ok { functionSection := calls.filter inSection
               initializer := calls.filter (!inSection ·)
               tableBodies := ((EmitC.ToClight.headerBodies unit.items).map (·.symbol)).toArray
               natCompareBodies :=
                 ((EmitC.ToClight.natCompareBodies unit.items).map (·.dec)).toArray
               ofNatBodies := ((EmitC.ToClight.ofNatBodies unit.items).map (·.symbol) ++
                 (EmitC.ToClight.intOfNatBodies unit.items).map (·.intSymbol) ++
                 (EmitC.ToClight.ofIntBodies unit.items).map (·.ofIntSymbol) ++
                 (if EmitC.ToClight.natToIntBody unit.items then [EmitC.NatToIntClight.symbol]
                   else []) ++
                 (EmitC.ToClight.intArithBodies unit.items).map (·.symbol) ++
                 (EmitC.ToClight.toIntBodies unit.items).map (·.symbol)).toArray
               onceBodies, onceDependencies }

/--
The external C functions the code of the declaration `f` of the current
module calls, the declarations of other modules it calls that are not
external, and the functions of `lean.h` its C calls (`headerCallsOf`), or why they are not known.
When `f` is `extern`, the first array is `f` alone and the others are empty. Otherwise the first
two come from the calls (`fap` and `pap`) of the impure LCNF body of `f`
and, transitively, of the module's declarations it calls; the bodies of other
modules' declarations are not followed. Each external function carries the
symbol Lean's emitter calls, or `none` for an inline C pattern.
-/
def calleesOf (f : Name) :
    CoreM (Array (Name × Option String) × Array Name × Except String HeaderCalls) := do
  let env ← getEnv
  let f := codeName env f
  if isExtern env f then
    return (#[(f, getExternNameFor env `c f)], #[], .ok {})
  if (← getLocalImpureDecl? f).isNone then
    return (#[], #[], .ok {})
  let (locals, signatures) ← collectUsedDecls #[f]
  let mut externs : Array (Name × Option String) := #[]
  let mut others : Array Name := #[]
  for name in locals.map (·.name) do
    if isExtern env name then externs := externs.push (name, getExternNameFor env `c name)
  for name in signatures.map (·.name) do
    if isExtern env name then externs := externs.push (name, getExternNameFor env `c name)
    else others := others.push name
  return (externs, others, ← headerCallsOf f)

end CertiLean.Tactic.Certify
