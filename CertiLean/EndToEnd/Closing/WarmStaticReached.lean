/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.ClosureStaticReached
import CertiLean.EndToEnd.Closing.CountedRead
import CertiLean.EndToEnd.Closing.OnceCounted

/-!
# The counted warm claims at memories reached from an initial world with statics

`WarmCountedRefinesAt` (`EndToEnd/Closing/OnceCounted.lean`) runs a function from every caller
memory at reserved blocks `reserved` that is related to the source state, has its counts
(`CountsReady 0`), holds the reserved blocks as valid blocks and meets the caller's `premise`.
This module states the same run from every memory reached from an initial world with statics by
emitted closure placements, constructor objects and stores into the reserved blocks
(`ClosureStaticReached`), at reserved blocks that are pointer blocks of the statics or valid
blocks of no object of the world, such as the slots and cells of once cells, where the relation,
the counts and the validity are proved (`ClosureStaticReached.ready`); only `premise` stays a
premise on that memory, and `Closing.Input.cellStaticReached` gives such a memory where the warm
tables hold:

* `WarmCountedStaticReachedAt`: the run from every such memory;
* `WarmCountedRefinesAt.staticReached`: every `WarmCountedRefinesAt` gives it, for every program,
  runtime, projection identifiers, stored values, caller premise, function and body;
  `WarmCountedRefines.staticReached`: the same at `EndToEnd.dispatcher program` and
  `dispatcherIds`;
* `Closing.WarmModuleCountedStaticReachedAt` and `Closing.WarmModuleCountedRefinesAt.staticReached`:
  the same for the counted module claims of the counted read route
  (`Closing.WarmModuleCountedRefinesAt`, `EndToEnd/Closing/CountedRead.lean`), whose caller premise
  is `warm` and whose calls of the module are closed.
-/

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement

/--
`WarmCountedStaticReachedAt program runtime projectionIds stored premise function declaration
code`: in the model of the top-half primitives whose calls of the names with a stored value in
`stored` return it and whose calls of `declaration` run its body, every terminating run of `code`
entered with arguments of the parameter types of `declaration`, bound in the frame
`Source.Model.enter state`, to `result` in `bodyState` gives the Clight call of `function` in
`clightModel program runtime` from every code map, reserved set `reserved`, world and memory reached
from an initial world with statics at the reserved set `reserved`
(`ClosureStaticReached`) that meet `premise`, with argument values related to the arguments and
cast to the parameter types, at every caller frame: it steps back to the caller with the result
in the temporary, in a world extending the caller's whose final memory keeps the `reserved`
blocks and is related to `Source.Model.leave state bodyState` at `reserved`, with the result value
related to `result` of the generated type of the result type of `declaration`. It has no premise
on the counts or the relation of the caller's memory.
-/
def WarmCountedStaticReachedAt (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (stored : Name → Option SourceValue)
    (premise : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ arguments state entryState result bodyState,
    ParametersTyped declaration.params.toList arguments →
    bindParams
        (CertiLean.Runtime.model
          ((Source.Model.prims.withWarmCells stored).closeCalls [declaration]))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec
        (CertiLean.Runtime.model
          ((Source.Model.prims.withWarmCells stored).closeCalls [declaration]))
        .empty entryState code (.returned result bodyState) →
    ∀ (codeMap : Name → Value) (reserved : Block → Prop) (allocation : BlockAllocation)
      (memory : Memory.State) (argumentValues : List Value) (caller : Clight.Function)
      (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
      (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
      (continuation : ClightSemantics.Continuation (clightModel program runtime))
      (temporary : Clight.Ident),
      ClosureStaticReached program codeMap reserved allocation state memory →
      premise reserved allocation memory →
      allocation.ArgumentsRelation arguments argumentValues →
      ArgumentsCasted program runtime memory (function.parameters.map Prod.snd)
        argumentValues →
      ∃ resultValue finalMemory finalAllocation traces,
        ClightSemantics.Steps (clightModel program runtime)
          (Clight1FunctionEntry program runtime)
          (.calling (.internal function) argumentValues
            (.call (some temporary) caller callerLocals callerTemps continuation) memory)
          traces
          (.executing caller .skip continuation callerLocals
            (callerTemps.set temporary resultValue) finalMemory) ∧
        allocation.Extends finalAllocation ∧
        memory.PreservesReservedBlocks reserved finalMemory ∧
        AllocationStateRelation projectionIds reserved finalAllocation
          (Source.Model.leave state bodyState) finalMemory ∧
        finalAllocation.ValueRelation result resultValue ∧
        GeneratedValueType result declaration.type

/-- **The counted warm claim at memories reached from a world with statics.** Every
`WarmCountedRefinesAt` gives `WarmCountedStaticReachedAt`: at a reached memory,
`ClosureStaticReached.ready` gives `AllocationStateRelation` at the reserved blocks, `CountsReady 0`
and the validity of the reserved blocks, the caller conditions of `WarmCountedRefinesAt`. For every
program, runtime, projection identifiers, stored values, caller premise, function and body. -/
theorem WarmCountedRefinesAt.staticReached {program : CheckedProgram}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {stored : Name → Option SourceValue}
    {premise : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    (refines : WarmCountedRefinesAt program runtime projectionIds stored premise function
      declaration code) :
    WarmCountedStaticReachedAt program runtime projectionIds stored premise function declaration
      code := by
  intro arguments state entryState result bodyState typed bound exec codeMap reserved allocation
    memory argumentValues caller callerLocals callerTemps continuation temporary reached held
    related casted
  obtain ⟨⟨relation, counts, -⟩, valid⟩ := reached.ready projectionIds
  exact refines arguments state entryState result bodyState typed bound exec reserved allocation
    memory argumentValues caller callerLocals callerTemps continuation temporary relation counts
    valid held related casted

/-- **The counted warm claim at the dispatcher at memories reached from a world with statics.**
Every `WarmCountedRefines` (`WarmCountedRefinesAt` at `EndToEnd.dispatcher program` and
`dispatcherIds`) gives `WarmCountedStaticReachedAt` at the same runtime and identifiers
(`WarmCountedRefinesAt.staticReached`). For every program, stored values, caller premise,
function and body. -/
theorem WarmCountedRefines.staticReached {program : CheckedProgram}
    {stored : Name → Option SourceValue}
    {premise : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    (refines : WarmCountedRefines program stored premise function declaration code) :
    WarmCountedStaticReachedAt program (dispatcher program) dispatcherIds stored premise function
      declaration code :=
  WarmCountedRefinesAt.staticReached refines

/--
`Closing.WarmModuleCountedStaticReachedAt warm program runtime projectionIds globals stored P
function declaration code`: in the model of the top-half primitives whose calls of the names with
a stored value in `stored` return it and whose calls of the declarations of `P` run their bodies,
with the partial applications at the arities `globals`, every terminating run of `code` entered
with arguments of the parameter types of `declaration`, bound in the frame
`Source.Model.enter state`, to `result` in `bodyState` gives the Clight call of `function` in
`clightModel program runtime` from every code map, reserved set `reserved`, world and memory reached
from an initial world with statics at the reserved set `reserved`
(`ClosureStaticReached`) that satisfy `warm`, with argument values related to the arguments and
cast to the parameter types, at every caller frame: it steps back to the caller with the result in
the temporary, in a world extending the caller's whose final memory keeps the `reserved` blocks, is
related to `Source.Model.leave state bodyState` at `reserved` and has its counts
(`CountsReady 0`), with the result value related to `result` of the generated type of the result
type of `declaration`. It has no premise on the counts or the relation of the caller's memory.
-/
def Closing.WarmModuleCountedStaticReachedAt
    (warm : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (globals : GlobalInfo)
    (stored : Name → Option SourceValue) (P : List (Decl .impure)) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ arguments state entryState result bodyState,
    ParametersTyped declaration.params.toList arguments →
    bindParams
        (CertiLean.Runtime.model
          ((Source.Model.prims.withWarmCells stored).closeCallsAt globals P))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec
        (CertiLean.Runtime.model
          ((Source.Model.prims.withWarmCells stored).closeCallsAt globals P))
        .empty entryState code (.returned result bodyState) →
    ∀ (codeMap : Name → Value) (reserved : Block → Prop) (allocation : BlockAllocation)
      (memory : Memory.State) (argumentValues : List Value) (caller : Clight.Function)
      (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
      (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
      (continuation : ClightSemantics.Continuation (clightModel program runtime))
      (temporary : Clight.Ident),
      ClosureStaticReached program codeMap reserved allocation state memory →
      warm reserved allocation memory →
      allocation.ArgumentsRelation arguments argumentValues →
      ArgumentsCasted program runtime memory (function.parameters.map Prod.snd)
        argumentValues →
      ∃ resultValue finalMemory finalAllocation traces,
        ClightSemantics.Steps (clightModel program runtime)
          (Clight1FunctionEntry program runtime)
          (.calling (.internal function) argumentValues
            (.call (some temporary) caller callerLocals callerTemps continuation) memory)
          traces
          (.executing caller .skip continuation callerLocals
            (callerTemps.set temporary resultValue) finalMemory) ∧
        allocation.Extends finalAllocation ∧
        memory.PreservesReservedBlocks reserved finalMemory ∧
        AllocationStateRelation projectionIds reserved finalAllocation
          (Source.Model.leave state bodyState) finalMemory ∧
        CountsReady 0 finalAllocation (Source.Model.leave state bodyState) finalMemory ∧
        finalAllocation.ValueRelation result resultValue ∧
        GeneratedValueType result declaration.type

/-- **The counted module claim at memories reached from a world with statics.** Every
`Closing.WarmModuleCountedRefinesAt` gives `Closing.WarmModuleCountedStaticReachedAt`: at a reached
memory, `ClosureStaticReached.ready` gives `AllocationStateRelation` at the reserved blocks,
`CountsReady 0` and the validity of the reserved blocks, the caller conditions of the counted run
(`CountedClightCallRunAbove warm`). For every caller premise, program, runtime, projection
identifiers, arities, stored values, module, function and body. -/
theorem Closing.WarmModuleCountedRefinesAt.staticReached
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {globals : GlobalInfo}
    {stored : Name → Option SourceValue} {P : List (Decl .impure)} {function : Clight.Function}
    {declaration : Decl .impure} {code : Code .impure}
    (refines : Closing.WarmModuleCountedRefinesAt warm program runtime projectionIds globals stored
      P function declaration code) :
    Closing.WarmModuleCountedStaticReachedAt warm program runtime projectionIds globals stored P
      function declaration code := by
  intro arguments state entryState result bodyState typed bound exec codeMap reserved allocation
    memory argumentValues caller callerLocals callerTemps continuation temporary reached held
    related casted
  obtain ⟨⟨relation, counts, -⟩, valid⟩ := reached.ready projectionIds
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final,
      finalCounts, -, valueRelated, resultTyped⟩ :=
    refines arguments state entryState result bodyState typed bound exec reserved allocation
      memory argumentValues caller callerLocals callerTemps continuation temporary held relation
      counts trivial valid related casted
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final,
    finalCounts, valueRelated, resultTyped⟩

end CertiLean.EndToEnd
