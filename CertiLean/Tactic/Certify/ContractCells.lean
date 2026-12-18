/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.Contract.TablesCellInitial
import CertiLean.Tactic.Certify.DropsInitialClaim
import CertiLean.Tactic.Certify.WarmModule

/-!
# The claim from the initial memory with the once cells stored, on the contract module route

On the contract module route (`Tactic.Certify.ContractModule`) a module whose members read once
cells and no ground static has the claim `f.certified.refines`: for every map `value` of values of
the IR types of the cells, `ContractOnceModuleCallRefinesOver false` at the identifiers
`dispatcherIds` and the once statics of the cells with `value`, over the base runtime of the route
(`ContractOnceModuleCallRefines` over the dispatcher, `IntArithOnceModuleCallRefines` over the
`Int` arithmetic runtime). When the call route certifies the initializer of every cell to compute
a scalar or a tagged scalar object (`WarmModule.closedCells`) and the kernel passes the checks of
the cells, `add` adds `f.certified.refines_initial_closed`: the run from the initial memory of the
program with the value of each closed term stored in its cell, paired with the run of each
initializer that returns that value (`ContractOnceClosedCellRuns`, from
`ContractOnceModuleCallRefinesOver.cellInitialRuns` at `f.certified.refines`), with no premise about
the caller world.
-/

namespace CertiLean.Tactic.Certify.ContractCells

open Lean Meta Elab
open CertiLean.EmitC
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The base runtime, the declarations of the members, the function, the declaration and the code
of the claim `type` of `f.certified.refines` on the contract module route, when under its two binders
`value` and `typed` it unfolds to `ContractOnceModuleCallRefinesOver false` at `dispatcherIds` and
none of these arguments reads the binders; `none` otherwise. -/
def onceArguments? (type : Expr) : MetaM (Option (Array Expr)) :=
  forallBoundedTelescope type (some 2) fun binders body => do
    unless binders.size == 2 do return none
    let some arguments ←
        DropsInitialClaim.unfoldedArguments? ``ContractOnceModuleCallRefinesOver 9 body
      | return none
    unless arguments[0]!.isConstOf ``Bool.false && arguments[3]!.isConstOf ``dispatcherIds do
      return none
    let kept := #[arguments[1]!, arguments[5]!, arguments[6]!, arguments[7]!, arguments[8]!]
    if kept.any (·.hasAnyFVar fun id => binders.any (·.fvarId! == id)) then return none
    return some kept

/-- The docstring of the claim `ContractOnceClosedCellRuns` of the declaration `f` under `ns`
(`add`), at the claim `refinesName` and the once cells `cellsName`. -/
def doc (ns f refinesName cellsName : Name) : String :=
  s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` refines the impure \
    LCNF body `{ns ++ `code}` of the declaration of `{f}` with the calls of the module of `{f}` \
    closed, over the base runtime of the claim `{refinesName}`, from the initial memory of the \
    program with the value of each closed term of the once cells `{cellsName}` stored in its \
    cell (`EndToEnd.ContractOnceClosedCellRuns`, claim level 1, by \
    `EndToEnd.ContractOnceModuleCallRefinesOver.cellInitialRuns` at `{refinesName}`): the program \
    has an initial memory and a world of it; some memory with its frontier that agrees with it \
    at every block that is no slot or cell block of the cells has the cells warm with those \
    values; from that memory every terminating source run of the body from typed arguments \
    gives a Clight run of the call (`EndToEnd.ContractTablesCallRefinesFromOver`); and the \
    initializer of each cell, `{ns ++ `init}.<c>.certified.function` at the last component `<c>` \
    of its closed term, is defined in the program, has no parameter and returns that value from \
    every source state (`EndToEnd.OnceInitRefines`, from `{ns ++ `init}.<c>.certified.computes` of \
    the call route). A call refinement from that memory, not the startup of the program."

/--
The claim `f.certified.refines_initial_closed` of the contract module route for the declaration of
`context.f` whose members read the once cells of `reads` (the definition `f.certified.cells`), at
the input `inputE` of `f`, when the claim `f.certified.refines` has the form of `onceArguments?`:
`ContractOnceClosedCellRuns` at its base runtime, by
`ContractOnceModuleCallRefinesOver.cellInitialRuns` at the values of the cells
(`WarmModule.closedCells`), with the kernel's decision that the slot and cell identifiers are
distinct and its check of the cells (`Eq.refl true`), paired with `Closing.CellsInitialized`. Its
name with the kernel's heartbeats; nothing when `refines` has another form, or when a closed term
has no meaning, the call route rejects an initializer or the kernel rejects the claim (with half
of the heartbeats left, and the environment of before then).
-/
def add (hooks : Module.Hooks) (context : Module.Context) (reads : List Once.Read)
    (inputE : Expr) : TermElabM (Array (Name × Nat)) := do
  let ns := context.f ++ `certified
  let refinesName := ns ++ `refines
  let closedName := ns ++ `refines_initial_closed
  if reads.isEmpty then return #[]
  let some info := (← getEnv).find? refinesName | return #[]
  let some kept ← onceArguments? info.type | return #[]
  let (baseE, declarationsE, functionE, declarationE, codeE) :=
    (kept[0]!, kept[1]!, kept[2]!, kept[3]!, kept[4]!)
  if (← getEnv).contains closedName then
    throwError "{closedName} exists already; certify adds it as the claim {refinesName} from the \
      initial memory with the once cells stored"
  let env ← getEnv
  let now ← IO.getNumHeartbeats
  let core ← readThe Core.Context
  let used := now - core.initHeartbeats
  let bounded (ctx : Core.Context) : Core.Context :=
    if ctx.maxHeartbeats == 0 then ctx
    else { ctx with initHeartbeats := now, maxHeartbeats := (ctx.maxHeartbeats - used) / 2 }
  let attempt : TermElabM Nat := do
    let programE := mkConst (ns ++ `program)
    let cellsValue ← Once.cellsE reads
    let cells ← WarmModule.closedCells context ns reads inputE programE cellsValue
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
      (leading ++ #[fits, checked, distinct, cells.targetsE, cells.typedE, declarationsE,
        functionE, declarationE, codeE, mkConst refinesName])
    let recordedE ← mkAppM ``Array.toList #[mkApp
      (mkConst ``CertiLean.EmitC.Resolve.InternalizedDeclarations.declarations)
      (mkApp (mkConst ``Recording.internalized) context.recordE)]
    let arguments := #[baseE, programE, recordedE, cellsValue, cells.initsE, cells.valueE,
      declarationsE, functionE, declarationE, codeE]
    let type := mkAppN (mkConst ``ContractOnceClosedCellRuns) arguments
    let body := ((← getConstInfo ``ContractOnceClosedCellRuns).instantiateValueLevelParams!
      []).beta arguments
    unless body.isAppOfArity ``And 2 do throwError "unexpected ContractOnceClosedCellRuns"
    hooks.addTheorem closedName type
      (mkApp4 (mkConst ``And.intro) (body.getArg! 0) (body.getArg! 1) initialProof
        cells.initializedE)
      (doc ns context.f refinesName (ns ++ `cells))
  let closed ← tryCatchRuntimeEx (some <$> withTheReader Core.Context bounded attempt)
    fun e => do
      setEnv env
      trace[CertiLean.kernel] "no closed cells claim of {context.f}: {e.toMessageData}"
      pure none
  return match closed with
    | some heartbeats => #[(closedName, heartbeats)]
    | none => #[]

end CertiLean.Tactic.Certify.ContractCells
