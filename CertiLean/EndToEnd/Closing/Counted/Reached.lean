/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Closure.HeapPlaced

/-!
# The counted claims at reached memories

The counted claims (`EntryCountedRefines`, `ModuleEntryCountedRefines`,
`ModuleEntryCountedRefinesAt` and `ModuleEntryCountedRefinesWith`, all at headroom 0) conclude an
`EntryCountedCallRun`, whose caller conditions (`AllocationStateRelation` and `CountsReady 0`)
are premises at the memory of a caller. Every memory reached from the initial memory of the
program by emitted closure placements and constructor objects (`ClosureEntryReached`) meets both
(`ClosureEntryReached.ready`), so each counted claim gives the same run from every such memory,
where those conditions are derived for these construction histories, not assumed:

* `CountedReachedRun`: the Clight call of a function from every reached memory, at the runtime
  that a runtime map gives at the world and source heap of that memory, with the arguments related
  in its world and cast to the parameter types, back to the caller's frame with the result related,
  in an extended world whose final memory is related to the final source state;
  `CountedReachedRun.of_countedRun` gives it at the constant map of a runtime from the counted run
  at headroom 0;
* `CountedReachedRuns`: `CountedReachedRun` at every typed terminating source run of a body in a
  source model whose arguments and source state meet a premise (`True` by default), from the
  Clight arguments that a map gives for the source arguments;
* `EntryCountedRefines.reachedRuns`, `ModuleEntryCountedRefinesWith.reachedRuns`,
  `ModuleEntryCountedRefinesAt.reachedRuns` and `ModuleEntryCountedRefines.reachedRuns`: each
  counted claim at headroom 0 gives `CountedReachedRuns` in its source model, at the constant map
  of its runtime and from the arguments of the parameters that are not void.

The counted contract claims give the same family at the runtime map of the ghost of the caller's
world and heap (`CountedReachedRuns.of_contract`), and the claims of the modules with checked drops
at the premise of their big arguments (`CountedReachedRuns.of_drops`). All of this holds for every
program, runtime, projection identifiers, function and body. The initial memory of every program
with an initial world of no statics, which every closing input has
(`Closing.Input.emptyInitialWorld`), is reached (`ClosureEntryReached.initial`). Memories reached through other emitted code are not covered: from
them the counted claim, under `CountsReady 0`, is the statement.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/--
`CountedReachedRun program runtime projectionIds function resultTyped arguments state finalState
result`: from every code map, world and memory reached with the source state `state` from the
initial memory of `program` by emitted closure placements and constructor objects
(`ClosureEntryReached`), with argument values related to `arguments` in that world and cast to the
parameter types of `function`, the Clight call of `function` steps from every caller frame back to
the caller with the result in the
temporary, in a world extending that one whose final memory is related to `finalState`
(`AllocationStateRelation` at `projectionIds`), with the result value related to `result`, and
`resultTyped result` holds. Its premise on the caller's memory is that the memory is reached
(`ClosureEntryReached`): the relation and the counts, the caller conditions of the counted claims,
are derived for those construction histories (`ClosureEntryReached.ready`), not assumed. The world
is `allocation`, and the Clight call runs in `clightModel program (runtime allocation state.heap)`.
-/
def CountedReachedRun (program : CheckedProgram)
    (runtime : BlockAllocation → CertiLean.Runtime.Heap → Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (function : Clight.Function)
    (resultTyped : CertiLean.Runtime.Value → Prop) (arguments : List CertiLean.Runtime.Value)
    (state finalState : CertiLean.Runtime.State) (result : CertiLean.Runtime.Value) : Prop :=
  ∀ (code : Name → Value) (allocation : BlockAllocation) (memory : Memory.State)
    (argumentValues : List Value),
    ClosureEntryReached program code allocation state memory →
    allocation.ArgumentsRelation arguments argumentValues →
    ArgumentsCasted program (runtime allocation state.heap) memory
      (function.parameters.map Prod.snd) argumentValues →
    ∀ (caller : Clight.Function)
      (callerLocals : ClightSemantics.LocalEnvironment
        (clightModel program (runtime allocation state.heap)))
      (callerTemps : ClightSemantics.TempEnvironment
        (clightModel program (runtime allocation state.heap)))
      (continuation : ClightSemantics.Continuation
        (clightModel program (runtime allocation state.heap)))
      (temporary : Clight.Ident),
      ∃ resultValue finalMemory finalAllocation traces,
        ClightSemantics.Steps (clightModel program (runtime allocation state.heap))
          (Clight1FunctionEntry program (runtime allocation state.heap))
          (.calling (.internal function) argumentValues
            (.call (some temporary) caller callerLocals callerTemps continuation) memory)
          traces
          (.executing caller .skip continuation callerLocals
            (callerTemps.set temporary resultValue) finalMemory) ∧
        allocation.Extends finalAllocation ∧
        AllocationStateRelation projectionIds (fun _ => False) finalAllocation finalState
          finalMemory ∧
        finalAllocation.ValueRelation result resultValue ∧ resultTyped result

/-- **Every counted run at headroom 0 runs from every reached memory.** At a reached code map,
world, source state and memory, `ClosureEntryReached.ready` gives `AllocationStateRelation` with no
reserved block and `CountsReady 0`, the caller conditions of `EntryCountedCallRun` at headroom 0;
the run is at the constant runtime map of `runtime`. For every program, runtime, projection
identifiers and function. -/
theorem CountedReachedRun.of_countedRun {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {function : Clight.Function} {resultTyped : CertiLean.Runtime.Value → Prop}
    {arguments : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (run : EntryCountedCallRun program runtime projectionIds function resultTyped 0 arguments
      state finalState result) :
    CountedReachedRun program (fun _ _ => runtime) projectionIds function resultTyped arguments
      state finalState result := by
  intro code allocation memory argumentValues reached related casted caller callerLocals
    callerTemps continuation temporary
  obtain ⟨relation, counts, -⟩ := reached.ready projectionIds
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, -, finalRelation,
      value, typed⟩ :=
    run (fun _ => False) allocation memory argumentValues caller callerLocals callerTemps
      continuation temporary relation counts (fun _ => False.elim) related casted
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, finalRelation, value,
    typed⟩

/--
`CountedReachedRuns program runtime projectionIds primitives entries function declaration code
pre`: every terminating run of `code` in the model of `primitives`, entered with arguments
`arguments` of the parameter types of `declaration` that meet `pre arguments state` (by default
`True`, no premise) bound in the frame `Source.Model.enter state`, to `result`
in `bodyState`, gives `CountedReachedRun` of `function` at the runtime map `runtime` and
`projectionIds`, from the Clight arguments `entries arguments`, from `state` to
`Source.Model.leave state bodyState` with `result`, which has the generated type of the result
type of `declaration`: the run from every memory reached from the initial memory by emitted closure
placements and constructor objects, where the relation and the counts are derived for those
construction histories (`ClosureEntryReached.ready`).
-/
def CountedReachedRuns (program : CheckedProgram)
    (runtime : BlockAllocation → CertiLean.Runtime.Heap → Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : CertiLean.Runtime.Primitives)
    (entries : List CertiLean.Runtime.Value → List CertiLean.Runtime.Value)
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure)
    (pre : List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop := fun _ _ => True) :
    Prop :=
  ∀ arguments state entryState result bodyState,
    ParametersTyped declaration.params.toList arguments →
    pre arguments state →
    bindParams (CertiLean.Runtime.model primitives) declaration.params.toList arguments
        (Source.Model.enter state) = some entryState →
    Exec (CertiLean.Runtime.model primitives) .empty entryState code
        (.returned result bodyState) →
    CountedReachedRun program runtime projectionIds function
      (GeneratedValueType · declaration.type) (entries arguments) state
      (Source.Model.leave state bodyState) result

/-- An uncounted module call runs from every reached memory, in the same runtime and source
model. Its call run needs no count premise, so in particular it holds at headroom zero. -/
theorem ModuleCallRefinesAt.reachedRuns {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {members : List (Decl .impure)} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure}
    (refines : ModuleCallRefinesAt program runtime projectionIds members function declaration code) :
    CountedReachedRuns program (fun _ _ => runtime) projectionIds
      (Source.Model.prims.closeCalls members) (nonvoidEntries declaration.params.toList)
      function declaration code :=
  fun arguments state entryState result bodyState typed _ bound execution =>
    CountedReachedRun.of_countedRun (ClightCallRun.entryCountedCallRun 0
      (refines arguments state entryState result bodyState typed bound execution))

/-- **The counted claim at reached memories.** `EntryCountedRefines` at headroom 0 gives
`CountedReachedRuns` in its model, the top-half primitives with the partial applications at
`globals`, at the constant map of the runtime `dispatcher program` and `dispatcherIds`, from the
arguments of the parameters that are not void. For every program, function and body. -/
theorem EntryCountedRefines.reachedRuns {program : CheckedProgram} {function : Clight.Function}
    {declaration : Decl .impure} {code : Code .impure} {globals : GlobalInfo}
    (refines : EntryCountedRefines program function declaration code 0 globals) :
    CountedReachedRuns program (fun _ _ => dispatcher program) dispatcherIds
      ((Source.Model.prims.withPartialApply globals).withApplyClosure
        Source.Model.prims.applyClosure)
      (nonvoidEntries declaration.params.toList) function declaration code :=
  fun arguments state entryState result bodyState typed _ bound execution =>
    CountedReachedRun.of_countedRun
      (refines arguments state entryState result bodyState typed bound execution)

/-- **The module claim with the arities of the partial applications at reached memories.**
`ModuleEntryCountedRefinesWith` at headroom 0 gives `CountedReachedRuns` in its model
`Source.Model.prims.closeCallsAt globals P`, at the constant map of its runtime, from the arguments
of the parameters that are not void. For every program, runtime, projection identifiers, module,
function and body. -/
theorem ModuleEntryCountedRefinesWith.reachedRuns {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {globals : GlobalInfo} {P : List (Decl .impure)} {function : Clight.Function}
    {declaration : Decl .impure} {code : Code .impure}
    (refines : ModuleEntryCountedRefinesWith program runtime projectionIds globals P function
      declaration code 0) :
    CountedReachedRuns program (fun _ _ => runtime) projectionIds
      (Source.Model.prims.closeCallsAt globals P) (nonvoidEntries declaration.params.toList)
      function declaration code :=
  fun arguments state entryState result bodyState typed _ bound execution =>
    CountedReachedRun.of_countedRun
      (refines arguments state entryState result bodyState typed bound execution)

/-- **The module claim at reached memories.** `ModuleEntryCountedRefinesAt` at headroom 0 gives
`CountedReachedRuns` in its model `Source.Model.prims.closeCalls P`, at the constant map of its
runtime, from the arguments of the parameters that are not void. For every program, runtime,
projection identifiers, module, function and body. -/
theorem ModuleEntryCountedRefinesAt.reachedRuns {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure}
    (refines : ModuleEntryCountedRefinesAt program runtime projectionIds P function declaration
      code 0) :
    CountedReachedRuns program (fun _ _ => runtime) projectionIds
      (Source.Model.prims.closeCalls P) (nonvoidEntries declaration.params.toList) function
      declaration code :=
  fun arguments state entryState result bodyState typed _ bound execution =>
    CountedReachedRun.of_countedRun
      (refines arguments state entryState result bodyState typed bound execution)

/-- **The module claim of the dispatcher at reached memories.** `ModuleEntryCountedRefines` at
headroom 0 gives `CountedReachedRuns` at the constant map of the runtime `dispatcher program` and
`dispatcherIds` (`ModuleEntryCountedRefinesAt.reachedRuns`). For every program, module, function
and body. -/
theorem ModuleEntryCountedRefines.reachedRuns {program : CheckedProgram}
    {P : List (Decl .impure)} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure}
    (refines : ModuleEntryCountedRefines program P function declaration code 0) :
    CountedReachedRuns program (fun _ _ => dispatcher program) dispatcherIds
      (Source.Model.prims.closeCalls P) (nonvoidEntries declaration.params.toList) function
      declaration code :=
  ModuleEntryCountedRefinesAt.reachedRuns refines

end CertiLean.EndToEnd
