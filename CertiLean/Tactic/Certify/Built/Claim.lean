/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Route.ReplayFrom
public import CertiLean.Tactic.Certify.Answers
public import CertiLean.Tactic.Certify.Built.Statics
public import CertiLean.Tactic.Certify.Built.Stored
public import CertiLean.Tactic.Certify.Built.WriterCells
public import CertiLean.Tactic.Certify.Route.Numbers.Runs
public import CertiLean.Tactic.Certify.Static.Initial

/-!
# Reader claims for a static layout

Specialize a reader proof to its cell layout and lift the resulting claim
to calls on graphs.
-/

public meta section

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
    return ← StaticInitial.atChosen rule args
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
    some <$> StaticInitial.applied hooks ns input statics
  -- Byte writers need the full route configuration, including the storage tie.
  let binders := start?.map (·.binders) |>.getD #[]
  let built ← if (← getEnv).contains (ns ++ `refines_built) then
      pure (mkAppN (← Answers.constE (ns ++ `refines_built)) binders)
    else
      let claim := mkAppN (← Answers.constE (ns ++ `refines)) binders
      let runs ← Answers.atRuntime claim
      match (← inferType claim).getAppFn.constName? with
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
  for _ in getStructureFields (← getEnv) ``RouteNeeds.Extends do
    let .forallE _ type _ _ ← inferType proof | throwError "expected a layout field"
    proof := mkApp proof (← mkDecideProof type)
  return proof

/-- Instantiate the graph theorem directly from the reader's counted
proof. The permission implication is checked at both actual layouts. -/
private def writerStep (reader more : Expr) (xs : Array Expr) (proof claim : Expr) : MetaM Expr := do
  let header ← inferType (mkAppN reader xs)
  let need := header.getArg! 0
  let le ← layoutProof (more.getArg! 0) (need.getArg! 0)
  let on := mkConst ``Bool.true
  let writes ← mkDecideProof (← mkArrow (← mkEq (need.getArg! 1) on) (← mkEq (more.getArg! 1) on))
  let (rule, rest) ← if header.isAppOf ``RouteClosuresModuleCallRefines then
      pure (``AfterCells.tied.closureGraphs, [(`pointed, proof.appArg!), (`runs, reader)])
    else do
      unless claim.isAppOfArity ``RouteWarmModuleCallRefinesAt 13 do
        throwError "expected a counted reader over the initialized tables"
      let prims ← mkLambdaFVars #[xs[0]!] (claim.getArg! 4)
      pure (``AfterCells.tied.graphs, [(`prims, prims), (`runs, ← mkLambdaFVars xs proof)])
  let args := [(`more, more), (`need, need), (`le, le), (`writes, writes)] ++ rest
  mkAppOptM rule ((← StaticInitial.argumentNames rule).map (List.lookup · args))

/-- Specialize the reader to the initialized values. Keep the program's own
code pointers when the reader constructs closures. -/
def cellReader (reader more other : Expr) (fixed? : Option Expr := none)
    (writer := false) : MetaM Expr := do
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
    if writer then return ← writerStep reader more xs proof claim
    if claim.isForall then
      let source ← Answers.valuesAt (reader.getAppFn.constName!.modifyBase Name.getPrefix ++ `refines)
      let header ← inferType (mkAppN source xs)
      unless header.isAppOf ``RouteClosuresModuleCallRefines do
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
    StaticInitial.atChosen rule args

/-- Retain the tie from the checked initializer sequence, then give
the graph step the exact tables read by the module. -/
private def writerFinal (reader start type other : Expr) : MetaM Expr := do
  let .forallE _ _ (.forallE _ tie _ _) _ := type | throwError "expected the final initializer tie"
  let full := tie.getArg! 1
  let step ← cellReader reader full other none true
  let tied := (← inferType step).getArg! 4
  let fromTie := mkAppN (mkConst ``AfterCells.tied_fromTie)
    #[tied.getArg! 1, tied.getArg! 2, tied.getArg! 4, full, tied.getArg! 3]
  let first := mkApp2 start tied fromTie
  let kind := (← inferType first).getAppFn.constName!
  mkAppM (kind ++ `mapWarm) #[step, first]

/-- The claims after initializers that build closures, each with the theorem that extends its final
heap with caller graphs. -/
def builderGraphs : List (Name × Name) :=
  [(``BuilderRuns, ``BuilderRuns.onGraph), (``OrderedBuilderRuns, ``OrderedBuilderRuns.onGraph),
    (``DecimalBuilderRuns, ``DecimalBuilderRuns.onGraph),
    (``BuilderRunsOver, ``BuilderRunsOver.onGraph),
    (``StartupBuilderRunsOver, ``StartupBuilderRunsOver.onGraph)]

/-- The full name of a member within a certificate. The caller and its initializer or
callee may both carry macro scopes. Append every component of the member before restoring
the caller's scopes, so distinct generated members keep distinct names. -/
def certificateChild (ns member : Name) : Name :=
  ns.modifyBase (·.appendCore member)

/-- The claims after initializers that build no closure, with a source run of these initializers
(`evaluated`) or for every terminating one. -/
def _root_.CertiLean.Tactic.Certify.initializedClaimHeads (evaluated : Bool) : List Name :=
  if evaluated then
    [``CountedEvaluatedCellRuns, ``EvaluatedCellRuns, ``EvaluatedConstantRuns,
     ``EvaluatedStaticRuns, ``EvaluatedStaticConstantRuns, ``EvaluatedOrderedRuns, ``DecimalRuns,
     ``NumberInit.Runs]
  else
    [``CountedFilledCellRuns, ``FilledCellRuns, ``StaticFilledRuns, ``FilledConstantRuns,
     ``StaticConstantRuns, ``OrderedRuns, ``DecimalStarts]

/-- A theorem that adds a source run of the initializers to such a claim. -/
structure ReplayRule where
  rule : Name
  /-- The theorem that changes the postcondition of the claim without the source run. -/
  mapFinal : Name
  /-- Whether the run starts in the fixed state of a static plan. It is a part of the claim by itself then.
  Any other one starts at the addresses that the proof of the initializer calls picks, so the rule has to
  be applied again to another postcondition. -/
  fixedStart : Bool := false

/-- All of them. -/
def replayRules : List ReplayRule :=
  [⟨``FilledCellRuns.evaluated, ``FilledCellRuns.mapFinal, false⟩,
    ⟨``FilledCellRuns.replay, ``FilledCellRuns.mapFinal, false⟩,
    ⟨``FilledCellRuns.replayFrom, ``FilledCellRuns.mapFinal, false⟩,
    ⟨``FilledCellRuns.replayGround, ``FilledCellRuns.mapFinal, false⟩,
    ⟨``FilledConstantRuns.replay, ``FilledConstantRuns.mapFinal, false⟩,
    ⟨``StaticFilledRuns.replay, ``StaticFilledRuns.mapFinal, true⟩,
    ⟨``StaticConstantRuns.replay, ``StaticConstantRuns.mapFinal, true⟩,
    ⟨``OrderedRuns.replay, ``OrderedRuns.mapFinal, true⟩,
    ⟨``DecimalStarts.replay, ``DecimalStarts.mapFinal, true⟩]

/-- A graph requires either the held heap or the full tie with write permissions. -/
def noHeldClaim : MessageData :=
  "missing the initialized heap or its storage permissions for caller graphs"

/-- Prefer an actual checked replay to a claim assuming the initializers terminate.
The LP64 proof is produced only when there was no portable replay. -/
def graphInitial? (env : Environment) (ns : Name) (word : Bool := false) : Option (TheoremVal × Bool) := do
  if word then
    let some (.thmInfo info) := env.find? (ns ++ `refines_word_cells) | none
    return (info, false)
  if let some (.thmInfo info) := env.find? (ns ++ `refines_initial_cells_lp64) then
    if let .forallE _ width _ _ := Answers.opened info.type then
      if CertiLean.Tactic.Header.isPlatformPremise width then return (info, true)
  let some (.thmInfo info) := env.find? (ns ++ `refines_initial_cells) | none
  return (info, false)

/-- Use the same source evaluation and C initialization checks with the graph
postcondition. An unevaluated sequence cannot supply this claim. The graph
keeps the same platform premise when only an LP64 replay is available. -/
def addCellGraph (hooks : Module.Hooks) (ns f : Name) (word : Bool := false) : TermElabM Unit := do
  let env ← getEnv
  let some (initial, target) := graphInitial? env ns word | return
  Answers.scopeOf initial.name do
  let (type, value) ← Answers.theoremAt initial
  forallBoundedTelescope type (some (if target then 1 else 0)) fun extra initialType => do
  let initialE := mkAppN (← Answers.constE initial.name) extra
  let evaluation := value.beta extra
  let save (statement proof : Expr) (doc : String) := do
    let graph := ns ++ (if word then `refines_word_graph
      else if target then `refines_graph_lp64 else `refines_graph)
    discard <| hooks.addTheorem graph (← mkForallFVars extra statement)
      (← mkLambdaFVars extra proof) doc
  let atInit := certificateChild (ns ++ `initAt) f ++ `certified.refines
  -- A retied reader may have only its original proof. Check for the exact
  -- declaration required by this graph before falling back to the main reader.
  let getReader (writer : Bool) : MetaM Expr := do
    let select (name : Name) := if writer then name else name.appendAfter "_built"
    let name := if env.contains (select atInit) then select atInit else select (ns ++ `refines)
    unless env.contains name do throwError noHeldClaim
    if writer then Answers.valuesAt name else Answers.constE name
  if initialType.isAppOf ``NumberInit.Runs && env.contains (ns ++ `initializer_numbers) then
    let starts ← Answers.constE (ns ++ `initializer_numbers)
    let .forallE _ _ (.forallE _ tie _ _) _ ← inferType starts
      | throwError "expected a numeric initialization proof"
    let full := tie.getArg! 1
    let writer := full.appArg!.isConstOf ``Bool.true
    let reader ← getReader writer
    let proof ← forallBoundedTelescope (← inferType reader) (some 3) fun xs _ => do
      let step ← cellReader reader (if writer then full else full.getArg! 0) xs[2]! none writer
      let rule := if writer then ``NumberInit.mapWarm else ``NumberInit.onGraph
      let proof ← mkAppM rule #[starts, step]
      mkLambdaFVars #[xs[2]!] (← instantiateMVars proof)
    save (← inferType proof) proof
      "The initialized heap supports caller graphs, including arbitrary integers."
    return
  -- A builder may have installed closures at the program pointers. Preserve the
  -- map for those closures even when the reader is itself independent of it.
  if let some (kind, rule) := builderGraphs.find? (initialType.isAppOf ·.1) then
    let full := initialType.appFn!.appArg!
    let writer := full.appArg!.isConstOf ``Bool.true
    let reader ← getReader writer
    let proof ← forallBoundedTelescope (← inferType reader) (some 3) fun xs _ => do
      let other := xs[2]!
      -- The general forms also carry the leaf evaluator and, for mixed stores, the call relation.
      let offset := if kind == ``StartupBuilderRunsOver then 2 else (kind == ``BuilderRunsOver).toNat
      let codes := mkApp3 (mkConst ``codePointerMap) (initialType.getArg! (offset + 1))
        (initialType.getArg! (offset + 9)) other
      let step ← cellReader reader (if writer then full else full.getArg! 0) other (some codes) writer
      let proof ← mkAppM (if writer then kind ++ `mapWarm else rule) #[initialE, other, step]
      mkLambdaFVars #[other] (← instantiateMVars proof)
    save (← inferType proof) proof
      "Caller graphs extend the initialized heap at the code pointers used by its closures."
    return
  let held := ns ++ `refines_built_cells
  let writer := !env.contains held
  let starts := if writer then ns ++ `initializer_runs else held
  unless env.contains starts do throwError noHeldClaim
  let start ← Answers.constE starts
  if (initializedClaimHeads false).any initialType.isAppOf then
    throwError "the claim after the initializers assumes that they terminate in the source"
  let some rule := evaluation.getAppFn.constName? | throwError "expected a source run"
  let some { mapFinal, fixedStart, .. } := replayRules.find? (·.rule == rule)
    | throwError "{rule} is not among the rules for a source run of the initializers (`replayRules`)"
  let reader ← getReader writer
  let type ← inferType start
  let (statement, proof) ← forallBoundedTelescope (← inferType reader) (some 3) fun xs _ => do
    let mapped ← if writer then writerFinal reader start type xs[2]! else do
      let step ← cellReader reader (type.getAppArgs.back!.getArg! 0) xs[2]!
      mkAppM mapFinal #[step, start]
    let after := (← inferType mapped).getAppArgs.back!
    -- A static plan fixes the starting state independently of the target
    -- allocation. Reuse the checked run instead of reducing the replay twice.
    let (claim, proof) ← if fixedStart then do
      let ran ← mkAppM ``And.right #[initialE]
      pure (mkApp initialType.appFn! after, ← mkAppM ``And.intro #[mapped, ran])
    else do
      -- Ground starts quantify over the addresses picked by the initializer
      -- proof. Apply its source check to precisely those addresses.
      let names ← StaticInitial.argumentNames rule
      let replay := mkAppN (mkConst rule) (evaluation.getAppArgs.mapIdx fun i arg =>
        if names[i]! == `after then after else if names[i]! == `claim then mapped else arg)
      pure (← inferType replay, replay)
    return (← mkForallFVars #[xs[2]!] (← instantiateMVars claim),
      ← mkLambdaFVars #[xs[2]!] (← instantiateMVars proof))
  save statement proof
    "After checked initialization every caller graph has a target heap for the reader. \
      Calls of incoming closures retain their execution condition."

/-- Independent cell stores already carry the typed initializer witnesses.
Specialize the reader to their actual values and any caller code map. -/
def addStoredGraph (hooks : Module.Hooks) (ns : Name) : TermElabM Unit := do
  let env ← getEnv
  let some (.thmInfo initial) := env.find? (ns ++ `refines_initial_cells) | return
  Answers.scopeOf initial.name do
  let (initialType, stored) ← Answers.theoremAt initial
  unless initialType.isAppOf ``CountedClosedCellRuns &&
      stored.isAppOfArity ``And.intro 4 && env.contains (ns ++ `refines_built) do return
  let stores := stored.getArg! 2
  unless stores.isAppOf ``CountedStaticReachedRuns.cellInitialRuns do return
  let some typed ← StaticInitial.argument? stores `typed | return
  let reader ← Answers.constE (ns ++ `refines_built)
  let proof ← forallBoundedTelescope (← inferType reader) (some 3) fun xs _ => do
    let runs ← mkLambdaFVars (xs.extract 0 2) (mkAppN reader xs)
    let graphs ← mkAppM ``CountedClosedCellRuns.graphs
      #[← Answers.constE initial.name, typed, runs, ← mkEqRefl (mkConst ``Bool.false)]
    mkLambdaFVars #[xs[2]!] (← instantiateMVars graphs)
  discard <| hooks.addTheorem (ns ++ `refines_graph) (← inferType proof) proof
    "After storing the values returned by the checked initializers, every caller graph has a \
      target layout for the reader."

end CertiLean.Tactic.Certify.CountedRoute
