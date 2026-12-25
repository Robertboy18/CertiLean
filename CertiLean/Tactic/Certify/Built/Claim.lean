/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Closing.Route.ReplayFrom
import CertiLean.Tactic.Certify.Built.Stored
import CertiLean.Tactic.Certify.Built.Statics
import CertiLean.Tactic.Certify.Built.Writes
import CertiLean.Tactic.Certify.Static.Initial

namespace CertiLean.Tactic.Certify.CountedRoute
open Lean Meta Elab
open CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime

/-- Use the plan's checked pointer table for a graph over static objects. With no
static objects, the empty initial world supplies the starting heap. -/
private def onGraph (input : Expr) (start? : Option StaticInitial.Applied)
    (mapProof? : Option Expr) (claim proof : Expr) : MetaM Expr := do
  if let some start := start? then
    let some mapProof := mapProof? | throwError "missing program code map"
    let coded ← mkAppM ``StaticPlan.Named.codesAt #[start.named, mapProof]
    let rule := if claim.isAppOfArity ``RouteWarmModuleCallRefinesAt 13 then
        ``RouteWarmModuleCallRefinesAt.staticGraphs
      else ``BuiltRuns.staticGraphs
    let args := [(`coded, coded), (`runs, proof)] ++ start.arguments
    return ← mkAppOptM rule ((← StaticInitial.argumentNames rule).map (List.lookup · args))
  let found := mkApp (mkConst ``Closing.Input.emptyInitialWorld) input
  let (rule, warm) ← if claim.isAppOfArity ``BuiltRuns 9 then
      pure (``BuiltRuns.graphRuns, claim.getArg! 2)
    else if claim.isAppOfArity ``RouteWarmModuleCallRefinesAt 13 then
      pure (``RouteWarmModuleCallRefinesAt.graphRuns, claim.getArg! 5)
    else throwError "expected a held heap or warm caller claim"
  let empty ← if warm.isAppOfArity ``Closing.TablesWarm 5 then
      pure (mkApp3 (mkConst ``Closing.emptyTables) (warm.getArg! 0) (warm.getArg! 1)
        (warm.getArg! 4))
    else
      forallBoundedTelescope (← inferType warm) (some 3) fun xs _ =>
        mkLambdaFVars (xs.extract 1 3) (mkConst ``True.intro)
  mkAppM rule #[proof, empty, found]

/-- Construct the caller heap for every source graph. For modules that resolve
code pointers, use the program's map and quantify over the remaining pointers.
The hypothesis on calls of incoming closures stays in the telescope. -/
def addGraph (hooks : Module.Hooks) (ns : Name) (input : Expr)
    (statics : Array (Name × String)) : TermElabM Unit := do
  let start? ← if statics.isEmpty then pure none else
    some <$> StaticInitial.applied ns input statics
  -- Byte writers need the full route configuration, including the storage tie.
  let binders := start?.map (·.binders) |>.getD #[]
  let built ← if (← getEnv).contains (ns ++ `refines_built) then
      pure (mkAppN (mkConst (ns ++ `refines_built)) binders)
    else
      let runs := mkAppN (mkConst (ns ++ `refines)) binders
      match (← inferType runs).getAppFn.constName? with
      | some ``HeaderRouteModuleCallRefines =>
        mkAppM ``RouteModuleCallRefinesOver.warm #[runs]
      | some ``HeaderRouteClosuresModuleCallRefines =>
        mkAppM ``RouteClosuresModuleCallRefines.forGraphs #[runs]
      | some ``HeaderRouteBuiltModuleCallRefines
      | some ``HeaderRouteTablesModuleCallRefines => pure runs
      | _ => throwError "expected a counted module claim"
  let value ← forallBoundedTelescope (← inferType built) (some 1) fun codes tail => do
    let other := codes[0]!
    let required? := match tail with
      | .forallE _ domain _ _ =>
        if domain.isAppOfArity ``CodePointers 3 then
          some (domain.getArg! 0, domain.getArg! 1)
        else none
      | _ => none
    let mapping? := required? <|> start?.map fun start =>
      (mkApp (mkConst ``Closing.Input.program) input, start.context)
    let (run, mapProof?) := match mapping? with
      | some (program, context) =>
        let pointed := mkApp3 (mkConst ``codePointers_codePointerMap) program context other
        let map := mkApp3 (mkConst ``codePointerMap) program context other
        (if required?.isSome then mkApp2 built map pointed else mkApp built map, some pointed)
      | none => (mkApp built other, none)
    forallTelescope (← inferType run) fun rest claim => do
      let proof ← onGraph input start? mapProof? claim (mkAppN run rest)
      mkLambdaFVars (codes ++ rest) (← instantiateMVars proof)
  discard <| hooks.addTheorem (ns ++ `refines_graph) (← inferType value) value
    "Every source graph over the initialized program has a corresponding target heap from \
      which the certified calls run, including shared arrays, strings and big numbers."


/-- Check every reader switch against the layout actually established by initialization. -/
private def layoutProof (more need : Expr) : MetaM Expr := do
  let rule := mkConst ``RouteNeeds.Extends.mk
  let mut proof := mkApp2 rule more need
  for _ in [:9] do
    let .forallE _ type _ _ ← inferType proof | throwError "expected a layout field"
    proof := mkApp proof (← mkDecideProof type)
  return proof

/-- Specialize the reader to the initialized values. Keep the program's own
code pointers when the reader constructs closures. -/
private def cellReader (reader more other : Expr) (fixed? : Option Expr := none) : MetaM Expr := do
  forallBoundedTelescope (← inferType reader) (some 2) fun xs _ => do
    let applied := mkAppN reader xs
    let withCodes := mkApp applied (fixed?.getD other)
    let proof ← match ← inferType withCodes with
      | .forallE _ domain _ _ =>
        unless domain.isAppOfArity ``CodePointers 3 do throwError "expected code pointers"
        let program := domain.getArg! 0
        let context := domain.getArg! 1
        pure (mkApp2 applied (mkApp3 (mkConst ``codePointerMap) program context other)
          (mkApp3 (mkConst ``codePointers_codePointerMap) program context other))
      | _ => pure withCodes
    let claim ← inferType proof
    if claim.isForall then
      let source := mkConst (reader.constName!.getPrefix ++ `refines)
      let header ← inferType (mkAppN source xs)
      unless header.isAppOfArity ``HeaderRouteClosuresModuleCallRefines 15 do
        throwError "expected a reader with closure calls"
      let le ← layoutProof more ((header.getArg! 0).getArg! 0)
      let rule := if fixed?.isSome then ``AfterCells.atCodes.closureGraphs
        else ``AfterCells.builtMemory.closureGraphs
      return ← mkAppM rule #[le, proof.appArg!, source]
    unless claim.isAppOfArity ``BuiltRuns 9 do throwError "expected a held reader"
    let prims ← mkLambdaFVars #[xs[0]!] (claim.getArg! 5)
    let le ← layoutProof more (claim.getArg! 0)
    let rule := if fixed?.isSome then ``AfterCells.atCodes.graphs else ``AfterCells.builtMemory.graphs
    let args := [(`prims, prims), (`le, le), (`runs, ← mkLambdaFVars xs proof)]
    mkAppOptM rule ((← StaticInitial.argumentNames rule).map (List.lookup · args))

/-- Use the same source evaluation and C initialization checks with the graph
postcondition. An unevaluated sequence cannot supply this claim. -/
def addCellGraph (hooks : Module.Hooks) (ns f : Name) : TermElabM Unit := do
  let env ← getEnv
  let some (.thmInfo initial) := env.find? (ns ++ `refines_initial_cells) | return
  let reader := ns ++ `initAt ++ f ++ `certified.refines_built
  let reader := mkConst (if env.contains reader then reader else ns ++ `refines_built)
  -- A builder may have installed closures at the program pointers. Preserve the
  -- map for those closures even when the reader is itself independent of it.
  let ordered := initial.type.isAppOf ``OrderedBuilderRuns
  if ordered || initial.type.isAppOf ``BuilderRuns then
    let more := initial.type.getArg! 15
    let proof ← forallBoundedTelescope (← inferType reader) (some 3) fun xs _ => do
      let other := xs[2]!
      let codes := mkApp3 (mkConst ``codePointerMap) (initial.type.getArg! 1)
        (initial.type.getArg! 9) other
      let step ← cellReader reader (more.getArg! 0) other (some codes)
      let rule := if ordered then ``OrderedBuilderRuns.onGraph else ``BuilderRuns.onGraph
      let proof ← mkAppM rule #[mkConst initial.name, other, step]
      mkLambdaFVars #[other] (← instantiateMVars proof)
    discard <| hooks.addTheorem (ns ++ `refines_graph) (← inferType proof) proof
      "Caller graphs extend the initialized heap at the code pointers used by its closures."
    return
  let start := mkConst (ns ++ `refines_built_cells)
  unless env.contains start.constName! do return
  let evaluation := initial.value
  let some rule := evaluation.getAppFn.constName? | return
  unless [``FilledCellRuns.evaluated, ``FilledCellRuns.replay, ``FilledCellRuns.replayFrom,
      ``StaticFilledRuns.replay,
      ``FilledConstantRuns.replay, ``StaticConstantRuns.replay, ``OrderedRuns.replay].contains rule do
    return
  let type ← inferType start
  let more := type.getAppArgs.back!.getArg! 0
  let map := type.getAppFn.constName! ++ `mapFinal
  let (statement, proof) ← forallBoundedTelescope (← inferType reader) (some 3) fun xs _ => do
    let step ← cellReader reader more xs[2]!
    let mapped ← mkAppM map #[step, start]
    let after := (← inferType mapped).getAppArgs.back!
    -- A static plan fixes the starting state independently of the target
    -- allocation. Reuse the checked run instead of reducing the replay twice.
    let (claim, proof) ← if [``StaticFilledRuns.replay, ``StaticConstantRuns.replay,
        ``OrderedRuns.replay].contains rule then do
      let ran ← mkAppM ``And.right #[mkConst initial.name]
      pure (mkApp initial.type.appFn! after, ← mkAppM ``And.intro #[mapped, ran])
    else do
      -- Ground starts quantify over the addresses picked by the initializer
      -- proof. Apply its source check to precisely those addresses.
      let names ← StaticInitial.argumentNames rule
      let replay := mkAppN (mkConst rule) (evaluation.getAppArgs.mapIdx fun i arg =>
        if names[i]! == `after then after else if names[i]! == `claim then mapped else arg)
      pure (← inferType replay, replay)
    return (← mkForallFVars #[xs[2]!] (← instantiateMVars claim),
      ← mkLambdaFVars #[xs[2]!] (← instantiateMVars proof))
  discard <| hooks.addTheorem (ns ++ `refines_graph) statement proof
    "After checked initialization every caller graph has a target heap for the reader. \
      Calls of incoming closures retain their execution condition."

/-- Independent cell stores already carry the typed initializer witnesses.
Specialize the reader to their actual values and any caller code map. -/
def addStoredGraph (hooks : Module.Hooks) (ns : Name) : TermElabM Unit := do
  let env ← getEnv
  let some (.thmInfo initial) := env.find? (ns ++ `refines_initial_cells) | return
  unless initial.type.isAppOf ``CountedClosedCellRuns &&
      initial.value.isAppOfArity ``And.intro 4 && env.contains (ns ++ `refines_built) do return
  let stores := initial.value.getArg! 2
  unless stores.isAppOf ``CountedStaticReachedRuns.cellInitialRuns do return
  let some typed ← StaticInitial.argument? stores `typed | return
  let reader := mkConst (ns ++ `refines_built)
  let proof ← forallBoundedTelescope (← inferType reader) (some 3) fun xs _ => do
    let runs ← mkLambdaFVars (xs.extract 0 2) (mkAppN reader xs)
    let graphs ← mkAppM ``CountedClosedCellRuns.graphs
      #[mkConst initial.name, typed, runs, ← mkEqRefl (mkConst ``Bool.false)]
    mkLambdaFVars #[xs[2]!] (← instantiateMVars graphs)
  discard <| hooks.addTheorem (ns ++ `refines_graph) (← inferType proof) proof
    "After storing the values returned by the checked initializers, every caller graph has a \
      target layout for the reader."

end CertiLean.Tactic.Certify.CountedRoute
