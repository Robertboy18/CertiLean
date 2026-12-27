/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Counted.AfterStores
public import CertiLean.EndToEnd.Contract.TablesCellInitial
public import CertiLean.EndToEnd.Rows.IntBuilderFresh
public import CertiLean.Tactic.Certify.Answers
public import CertiLean.Tactic.Certify.Arithmetic.TotalRoute
public import CertiLean.Tactic.Certify.DropsInitialClaim
public import CertiLean.Tactic.Certify.Warm.Module

/-!
# The claim from the initial memory with the once cells stored, on the contract module route

On the contract module route (`Tactic.Certify.ContractModule`) a module whose members read once
cells and no ground static has the claim `f.certified.refines`: for every map `value` of values of
the IR types of the cells, `ContractOnceModuleCallRefinesOver false` at the projection identifiers
and the once statics of the cells with `value`, over the base runtime of the route
(`ContractOnceModuleCallRefines` over the dispatcher, `IntArithOnceModuleCallRefines` over the
`Int` arithmetic runtime). The single-declaration route of a body with once reads has the claim
`ContractOnceCallRefinesOver` (`ContractOnce.refinesClaim`, at the dispatcher identifiers or at
those of the generated-main header), which is that claim at the module of the declaration alone. When the call route certifies the initializer of every cell to compute
a scalar or a tagged scalar object (`WarmModule.closedCells`) and the kernel passes the checks of
the cells, `add` adds `f.certified.refines_initial_closed`: the run from the initial memory of the
program with the value of each closed term stored in its cell, paired with the run of each
initializer that returns that value (`ContractOnceClosedCellRuns`, from
`ContractOnceModuleCallRefinesOver.cellInitialRuns` at `f.certified.refines`), with no premise about
the caller world. The initializers run at the dispatcher there; where the call route rejects one
at the dispatcher but takes it at the runtime interfaces of the claim, with the contracts it
calls (the initializer of a small `Int` literal under the LP64 header calls `lean_nat_to_int`,
whose `lean_unbox` has a contract), the claim is `ContractOnceClosedCellRunsAt`: the same run,
paired with the run of each initializer at the runtime map of the claim (`CellsInitializedAt`).

A module with checked drops and reads of a table of ground statics or once cells has instead the
claim `f.certified.refines_reached` (`DropsInitialClaim.addReached`): for every such map `value`,
`CountedStaticReachedRuns` at the caller premise `Closing.TablesWarm` with `value`. When the call
route certifies the initializer of every cell and the kernel passes the checks of the statics and
the cells, `addCounted` adds `f.certified.refines_initial_cells`: a memory reached from an initial
world with statics where the tables are warm at the values of the closed terms, with that run at
those values, paired with the run of each initializer that returns its value
(`CountedClosedCellRuns`, from `CountedStaticReachedRuns.cellInitialRuns` at
`f.certified.refines_reached`): the premise left is that of the claim on its arguments.
-/

public meta section

namespace CertiLean.Tactic.Certify.ContractCells

open Lean Meta Elab
open CertiLean.EmitC
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The base runtime, the projection identifiers, the declarations of the members, the function,
the declaration and the code of the claim `type` of `f.certified.refines`, when under its two binders
`value` and `typed` it unfolds to `ContractOnceModuleCallRefinesOver false` (the contract module
route) or to `ContractOnceCallRefinesOver` (the single-declaration route, whose module is the
declaration alone: `ContractOnceModuleCallRefinesOver false` at it by definition) and none of these
arguments reads the binders; `none` otherwise. -/
def onceArguments? (type : Expr) : MetaM (Option (Array Expr)) :=
  forallBoundedTelescope type (some 2) fun binders body => do
    unless binders.size == 2 do return none
    let kept ← match ←
        DropsInitialClaim.unfoldedArguments? ``ContractOnceModuleCallRefinesOver 9 body with
      | some arguments =>
        unless arguments[0]!.isConstOf ``Bool.false do return none
        pure #[arguments[1]!, arguments[3]!, arguments[5]!, arguments[6]!, arguments[7]!,
          arguments[8]!]
      | none =>
        let some arguments ←
            DropsInitialClaim.unfoldedArguments? ``ContractOnceCallRefinesOver 7 body
          | return none
        let declaration := arguments[5]!
        pure #[arguments[0]!, arguments[2]!, ← mkListLit (← inferType declaration) [declaration],
          arguments[4]!, declaration, arguments[6]!]
    if kept.any (·.hasAnyFVar fun id => binders.any (·.fvarId! == id)) then return none
    return some kept

/-- The docstring of the claim `ContractOnceClosedCellRuns` of the declaration `f` under `ns`
(`add`), at the claim `refinesName` and the once cells `cellsName`; with `atClaim`, of the claim
`ContractOnceClosedCellRunsAt`, whose initializers run at the runtime interfaces of the claim. -/
def doc (ns f refinesName cellsName : Name) (atClaim : Bool) : String :=
  let (head, scope, runs) := if atClaim then
      ("ContractOnceClosedCellRunsAt", ns ++ `initAt,
        "returns that value from every source state at every runtime interface of the claim \
        (`EndToEnd.OnceInitRefinesAt`")
    else ("ContractOnceClosedCellRuns", ns ++ `init,
      "returns that value from every source state (`EndToEnd.OnceInitRefines`")
  let component := if atClaim then "the name `<c>` of its closed term"
    else "the last component `<c>` of its closed term"
  s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` refines the impure \
    LCNF body `{ns ++ `code}` of the declaration of `{f}` with the calls of the module of `{f}` \
    closed, over the base runtime of the claim `{refinesName}`, from the initial memory of the \
    program with the value of each closed term of the once cells `{cellsName}` stored in its \
    cell (`EndToEnd.{head}`, compiler IR → C refinement, by \
    `EndToEnd.ContractOnceModuleCallRefinesOver.cellInitialRuns` at `{refinesName}`): the program \
    has an initial memory and a world of it; some memory with its frontier that agrees with it \
    at every block that is no slot or cell block of the cells has the cells warm with those \
    values; from that memory every terminating source run of the body from typed arguments \
    gives a Clight run of the call (`EndToEnd.ContractTablesCallRefinesFromOver`); and the \
    initializer of each cell, `{scope}.<c>.certified.function` at {component}, is defined in the \
    program, has no parameter and {runs}, from `{scope}.<c>.certified.computes` of \
    the call route). A call refinement from that memory, not the startup of the program."

/-- `attempt`, the addition of a claim of the once cells of a function or a reading of its form, with
half of the heartbeats left, `scale` times over for an attempt that certifies `scale - 1` initializers
of its own, and at most three quarters of them, so that the decision that runs it keeps a quarter for
its own steps; with all of the heartbeats left when `whole`: its result, or `none` with the
environment and the messages of before (an error that an elaboration within it logged instead of
throwing does not stay), after `dropped` at the error, when it throws anything but an interrupt (a
closed term with no meaning, an initializer that the call route rejects, a rejection by the kernel, the
end of its heartbeats). -/
def boundedOr {α : Type} (attempt : TermElabM α) (dropped : Exception → TermElabM Unit)
    (scale : Nat := 1) (whole : Bool := false) : TermElabM (Option α) := do
  let share := boundedHeartbeats (← IO.getNumHeartbeats) fun rest =>
    if whole then rest else min (scale * (rest / 2)) (rest - rest / 4)
  attempt? (withTheReader Core.Context share attempt) dropped

/-- `boundedOr` for the theorem `claim`: `attempt` adds it, or reads the form of the claim that it
follows from. The end of the heartbeats is recorded for `claim` (`claimFails`), so the report says
nothing of it when another attempt adds the theorem. A reading (`onceArguments?`, `reachedArguments?`,
`NestedCells.nestedClosure?`) runs as an attempt of its own with `whole`, as it ran within the decision
before it was bounded, before the attempt of the claim, whose share is then computed from the
heartbeats left after the reading: a reading that fits in the heartbeats left is never cut short, and
one that does not adds nothing and throws nothing but an interrupt. -/
def bounded {α : Type} (claim : Name) (attempt : TermElabM α) (scale : Nat := 1)
    (whole : Bool := false) : TermElabM (Option α) :=
  boundedOr attempt (claimFails claim ·) scale whole

/--
The claim `f.certified.refines_initial_closed` of the contract module route, or of the
single-declaration route at the module of the declaration alone, for the declaration of
`context.f` whose members read the once cells of `reads` (the definition `f.certified.cells`), at
the input `inputE` of `f`, when the claim `f.certified.refines` has the form of `onceArguments?`:
`ContractOnceClosedCellRuns` at its base runtime, by
`ContractOnceModuleCallRefinesOver.cellInitialRuns` at the values of the cells
(`WarmModule.closedCells`), with the kernel's decision that the slot and cell identifiers are
distinct and its check of the cells (`Eq.refl true`), paired with `Closing.CellsInitialized`.
When that fails, `ContractOnceClosedCellRunsAt`: the same run, paired with `CellsInitializedAt`
at the runtime map of the claim (`ContractLayer.extend (base ghost) ghost` at the ghost
`MpzGhost.withWord entry entryHeap`), where the call route takes the initializers with the
contracts they call (`WarmModule.closedCells` with `runtime?`), as that of a small `Int` literal
under the LP64 header. Its name with the kernel's heartbeats; nothing when `refines` has another
form or when its form cannot be read within the heartbeats left, or when, at
both maps, a closed term has no meaning, the call route rejects an initializer or the kernel
rejects the claim (with half of the heartbeats left at each, and the environment of before then).
-/
def add (hooks : Module.Hooks) (context : Module.Context) (reads : List Once.Read)
    (inputE : Expr) : TermElabM (Array (Name × Nat)) := do
  let ns := context.f ++ `certified
  let refinesName := ns ++ `refines
  let closedName := ns ++ `refines_initial_closed
  if reads.isEmpty then return #[]
  let some info := (← getEnv).find? refinesName | return #[]
  let some (some kept) ← bounded closedName (onceArguments? info.type) (whole := true)
    | noteOtherForm closedName (toString refinesName) info.type
        [``HeaderContractOnceShapedModuleCallRefines, ``CountedNatArithOnceModuleCallRefines,
          ``HeaderCountedNatArithOnceModuleCallRefines]
      return #[]
  let (baseE, idsE, declarationsE, functionE, declarationE, codeE) :=
    (kept[0]!, kept[1]!, kept[2]!, kept[3]!, kept[4]!, kept[5]!)
  if (← getEnv).contains closedName then
    throwError "{closedName} exists already; certify adds it as the claim {refinesName} from the \
      initial memory with the once cells stored"
  -- The runtime map of the claim: the contract layer of the ghost of each entry world and entry
  -- heap over the base runtime of that ghost.
  let runtimeE ← withLocalDeclD `entry (mkConst ``BlockAllocation) fun entry => do
    withLocalDeclD `entryHeap (mkConst ``CertiLean.Runtime.Heap) fun entryHeap => do
      let ghost := mkApp2 (mkConst ``MpzGhost.withWord) entry entryHeap
      mkLambdaFVars #[entry, entryHeap]
        (mkApp2 (mkConst ``ContractLayer.extend) (mkApp baseE ghost) ghost)
  let attempt (runtime? : Option Expr) : TermElabM Nat := do
    let programE := mkConst (ns ++ `program)
    let cellsValue ← Once.cellsE reads
    let cells ← WarmModule.closedCells context ns reads inputE programE cellsValue
      (runtime? := runtime?)
    let checked := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
    let leading := #[baseE, inputE, cellsValue, cells.valueE, cells.chunkE]
    let theoremName := ``ContractOnceModuleCallRefinesOver.cellInitialRuns
    let theoremType ← inferType (mkConst theoremName)
    let .forallE _ fitsType _ _ ← Meta.instantiateForall theoremType leading
      | throwError "unexpected statement of {theoremName}"
    let fits ← WarmModule.chunkFits fitsType
    let .forallE _ distinctType _ _ ←
        Meta.instantiateForall theoremType (leading ++ #[fits, checked])
      | throwError "unexpected statement of {theoremName}"
    let distinct ← mkDecideProof distinctType
    let initialProof := mkAppN (mkConst theoremName)
      (leading ++ #[fits, checked, distinct, cells.targetsE, cells.typedE, idsE, declarationsE,
        functionE, declarationE, codeE, mkConst refinesName])
    let recordedE ← mkAppM ``Array.toList #[mkApp
      (mkConst ``CertiLean.EmitC.Resolve.InternalizedDeclarations.declarations)
      (mkApp (mkConst ``Recording.internalized) context.recordE)]
    let arguments := #[baseE, programE, recordedE, cellsValue, cells.initsE, cells.valueE,
      declarationsE, functionE, declarationE, codeE]
    let head := if runtime?.isSome then ``ContractOnceClosedCellRunsAt
      else ``ContractOnceClosedCellRuns
    let type := mkAppN (mkConst head) arguments
    let body := ((← getConstInfo head).instantiateValueLevelParams! []).beta arguments
    unless body.isAppOfArity ``And 2 do throwError "unexpected {head}"
    hooks.addTheorem closedName type
      (mkApp4 (mkConst ``And.intro) (body.getArg! 0) (body.getArg! 1) initialProof
        cells.initializedE)
      (doc ns context.f refinesName (ns ++ `cells) (runtime?.isSome))
  -- The initializers at the dispatcher first; where the call route rejects one there (an
  -- initializer that calls a contract, as `lean_nat_to_int` under the LP64 header), at the
  -- runtime interfaces of the claim.
  if let some heartbeats ← bounded closedName (attempt none) then
    let claims := #[(closedName, heartbeats)]
    -- A failed source equation or unexpected body leaves the checked warm claim intact.
    let warm := ns ++ `returns_warm
    let some (some extra) ← bounded warm (Lean.Elab.Term.withoutErrToSorry do
        let some (type, proof) ← Scale.build? context closedName | return none
        let cost ← hooks.addTheorem warm type proof
          s!"In one warm memory of the program of `{context.f}`, each input in the tagged \
             range for this operation has a Clight execution returning the projected source result. \
             This is an existence claim under the contract runtime."
        return some (warm, cost)) | return claims
    let claims := claims.push extra
    -- A warm execution remains available when the dispatcher cannot rule out other outcomes.
    let total := ns ++ `total_warm
    let some (some strong) ← bounded total (do
        let some proof ← Scale.totalProof? context inputE reads warm | return none
        let cost ← hooks.addTheorem total (← inferType proof) proof
          s!"From the same initialized memory for every input in the tagged domain, all \
             executions of `{context.f}` at the dispatcher terminate and return the Lean result."
        return some (total, cost)) | return claims
    return claims.push strong
  return match ← bounded closedName (attempt (some runtimeE)) with
    | some heartbeats => #[(closedName, heartbeats)]
    | none => #[]

/-- The arguments of the claim `type` of `f.certified.refines_reached` of a module with checked drops
and table reads, when under its two binders `value` and `typed` it is `CountedStaticReachedRuns`
at the caller premise `Closing.TablesWarm members input pointers cells value`, and only its source
primitives read `value` and nothing reads `typed`: the program, the runtime map, the projection
identifiers, the source primitives as a function of `value`, the argument map, the members, the
statics, the cells, the function, the declaration, the code and the premise on the arguments;
`none` otherwise. -/
def reachedArguments? (type : Expr) : MetaM (Option (Array Expr)) :=
  forallBoundedTelescope type (some 2) fun binders body => do
    unless binders.size == 2 do return none
    let body := body.consumeMData
    unless body.isAppOfArity ``CountedStaticReachedRuns 10 do return none
    let arguments := body.getAppArgs
    let warm := arguments[5]!.consumeMData
    unless warm.isAppOfArity ``Closing.TablesWarm 5 && warm.getArg! 4 == binders[0]! do
      return none
    let reads (e : Expr) := e.hasAnyFVar fun id => binders.any (·.fvarId! == id)
    let before := #[arguments[0]!, arguments[1]!, arguments[2]!]
    let after := #[arguments[4]!, warm.getArg! 0, warm.getArg! 2, warm.getArg! 3, arguments[6]!,
      arguments[7]!, arguments[8]!, arguments[9]!]
    if (before ++ after).any reads || arguments[3]!.hasAnyFVar (· == binders[1]!.fvarId!) then
      return none
    return some (before.push (← mkLambdaFVars #[binders[0]!] arguments[3]!) ++ after)

/-- The docstring of the claim `CountedClosedCellRuns` of the declaration `f` under `ns`
(`addCounted`), at the claim `reachedName` and the once cells `cellsName`. -/
def countedDoc (ns f reachedName cellsName : Name) : String :=
  s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` refines the impure \
    LCNF body `{ns ++ `code}` of the declaration of `{f}` with the calls of the module of `{f}` \
    closed, from a memory reached from an initial world with statics with the value of each \
    closed term of the once cells `{cellsName}` stored in its cell \
    (`EndToEnd.CountedClosedCellRuns`, by `EndToEnd.CountedStaticReachedRuns.cellInitialRuns` at \
    `{reachedName}`): some memory reached at every code map by the stores of the cells has the \
    statics placed and the cells warm at those values (`Closing.TablesWarm`), and the run of \
    `{reachedName}` from every reached memory where they are warm holds at those values, so its \
    caller premise holds at that memory and the premise left is that of the claim on its \
    arguments; and the initializer of each cell, `{ns ++ `initAt}.<c>.certified.function` at the \
    name `<c>` of its closed term, is defined in the program, has no parameter and \
    returns that value from every source state at every runtime interface of the claim \
    (`EndToEnd.OnceInitRefinesAt`, from `{ns ++ `initAt}.<c>.certified.computes` of the call \
    route). A call refinement from that memory, not the startup of the program."

/-- The proof of `CountedCellInitialRuns` at the arguments `kept` of the claim `reachedName`
(`reachedArguments?`) of a declaration of the input `inputE` that reads the ground statics
`statics` (with the strings `strings`) and the once cells of the list literal `cellsValue` with the
value map `valueE`, its chunks `chunkE` and the proofs `targetsE` and `typedE` of
`WarmModule.cellFacts`: `CountedStaticReachedRuns.cellInitialRuns`, with the kernel's decision
that the slot and cell identifiers are distinct and its checks of the statics and the cells
(`Eq.refl true`). -/
def cellInitialProof (statics : Array (Name × String)) (strings : List (Name × String))
    (inputE : Expr) (kept : Array Expr) (reachedName : Name)
    (cellsValue valueE chunkE targetsE typedE : Expr) : MetaM Expr := do
  let checked := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  let staticsE := kept[6]!
  let tableE := mkApp2 (mkConst ``Eq.refl [Level.one]) (← inferType staticsE) staticsE
  let leading := #[inputE, staticsE, toExpr statics.toList, tableE, checked, toExpr strings,
    checked, kept[5]!, checked, cellsValue, valueE, chunkE]
  let theoremName := ``CountedStaticReachedRuns.cellInitialRuns
  let theoremType ← inferType (mkConst theoremName)
  let .forallE _ fitsType _ _ ← Meta.instantiateForall theoremType leading
    | throwError "unexpected statement of {theoremName}"
  let fits ← WarmModule.chunkFits fitsType
  let .forallE _ distinctType _ _ ←
      Meta.instantiateForall theoremType (leading ++ #[fits, checked])
    | throwError "unexpected statement of {theoremName}"
  let distinct ← mkDecideProof distinctType
  return mkAppN (mkConst theoremName)
    (leading ++ #[fits, checked, distinct, checked, targetsE, typedE, kept[1]!, kept[2]!,
      kept[3]!, kept[4]!, kept[8]!, kept[9]!, kept[10]!, kept[11]!, ← Answers.constE reachedName])

/--
The claim `f.certified.refines_initial_cells` of the contract module route for the declaration of
`context.f` with checked drops whose members read the ground statics `statics` (names and C names,
with the strings `strings` of those whose globals hold one) and the once cells of `reads`, at the
input `inputE` of `f`, when `f.certified.refines_reached` has the form of `reachedArguments?`:
`CountedClosedCellRuns` at its arguments, by `CountedStaticReachedRuns.cellInitialRuns` at the
values of the cells (`WarmModule.closedCells` at the runtime map of the claim), with the kernel's
decision that the slot and cell identifiers are distinct and its checks of the statics and the
cells (`Eq.refl true`), paired with `CellsInitializedAt` at that map (the initializers run at the
runtime interfaces of the claim, whose contracts they call). Without `contracts` an initializer may
not call a function with a contract. A claim for every base runtime then asks for the contracts of
`f.certified.refines_reached` only, else also for those of the registry. Its name with the kernel's
heartbeats; nothing when
`refines_reached` is missing or has another form, or when `bounded` fails (at the reading of that
form or at the claim), or when there is neither a cell nor a static. When an evaluated startup theorem
already exists, keep it and prove the post-store claim from the separately checked closed cells.
With statics and no cell the
memory is that of the initial world with the statics, so the premise that they are placed is gone.
-/
def addCounted (hooks : Module.Hooks) (context : Module.Context) (reads : List Once.Read)
    (statics : Array (Name × String)) (strings : List (Name × String)) (inputE : Expr)
    (contracts : Bool := true) : TermElabM (Array (Name × Nat)) := do
  let ns := context.recordE.constName!.modifyBase Name.getPrefix
  let reachedName := ns ++ `refines_reached
  let initial := ns ++ `refines_initial_cells
  let later := initial.appendAfter "_reached"
  -- An evaluated initializer establishes its own run. It does not replace the
  -- theorem for arbitrary caller actions following the stores.
  let extra := (← getEnv).contains initial
  if extra && (← getEnv).contains later then return #[]
  let cellsName := if extra then ns ++ `refines_closed_cells else initial
  if reads.isEmpty && statics.isEmpty then return #[]
  unless (← getEnv).contains reachedName do
    noteDropped cellsName s!"there is no {reachedName}"
    return #[]
  let more := if contracts && (← Answers.runtime?).isSome then #[mkConst ``Contract.registry] else #[]
  Answers.widened more fun _ => do
  let reachedType ← inferType (← Answers.constE reachedName)
  let some (some kept) ← bounded cellsName (reachedArguments? reachedType) (whole := true)
    | noteOtherForm cellsName (toString reachedName) reachedType
      return #[]
  if (← getEnv).contains cellsName then
    throwError "{cellsName} exists already; certify adds it as the claim {reachedName} at a \
      reached memory with the once cells stored"
  let attempt : TermElabM (Nat × WarmModule.ClosedCells) := do
    let programE := mkConst (ns ++ `program)
    let cellsValue ← Once.cellsE reads
    -- The evaluated initializer already owns the declarations under initAt.
    let scope := if extra then ns ++ `afterStores else ns
    let cells ← WarmModule.closedCells context scope reads inputE programE cellsValue
      (runtime? := some kept[1]!) (contracts := contracts)
    let initialProof ← cellInitialProof statics strings inputE kept reachedName cellsValue
      cells.valueE cells.chunkE cells.targetsE cells.typedE
    let arguments := #[programE] ++ kept.extract 1 7 ++ #[cellsValue, cells.initsE, cells.valueE] ++
      kept.extract 8 12
    let type := mkAppN (mkConst ``CountedClosedCellRuns) arguments
    let body := ((← getConstInfo ``CountedClosedCellRuns).instantiateValueLevelParams!
      []).beta arguments
    unless body.isAppOfArity ``And 2 do throwError "unexpected CountedClosedCellRuns"
    let beats ← hooks.addTheorem cellsName type
      (mkApp4 (mkConst ``And.intro) (body.getArg! 0) (body.getArg! 1) initialProof
        cells.initializedE)
      (countedDoc ns context.f reachedName (ns ++ `cells))
    return (beats, cells)
  let some (beats, cells) ← bounded cellsName attempt | return #[]
  let cost ← bounded later (do
    let proof ← mkAppM ``CountedClosedCellRuns.afterStores #[← Answers.constE cellsName]
    hooks.addTheorem later (← inferType proof) proof
      s!"After the cell stores of `{cellsName}`, the tables remain warm and the call refines \
        from every memory reached by placing closures and constructors and writing scalar fields.")
  let costs := #[(cellsName, beats)] ++ cost.toArray.map (later, ·)
  -- Object-only builders admit a direct call from the memory after the cell stores.
  -- Reuse the checked cell typing and representation proofs without repeating initialization.
  let name := ns ++ `refines
  if extra then return costs
  unless kept[11]!.isConstOf ``UnsharedImageEntry do return costs
  let fresh := ns ++ `refines_fresh
  let some cost ← bounded fresh (do
      let proof ← mkAppM ``IntBuilderCallRefines.freshCells
        #[← Answers.constE name, ← Answers.constE cellsName, ← mkEqRefl kept[1]!, cells.typedE,
          cells.targetsE, ← mkEqRefl (mkConst ``Bool.true)]
      hooks.addTheorem fresh (← inferType proof) proof
        "Every fresh argument forest of the declared arity can be placed after the checked \
          cell stores. The parameter binding and ABI casts hold, and the Clight call \
          simulates every terminating source run.") | return costs
  return costs.push (fresh, cost)

end CertiLean.Tactic.Certify.ContractCells
