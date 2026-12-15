/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Body.ScalarShaped

/-!
# Calls of bodies with scalar and `size_t` field reads

A body certified by `ScalarShapedReadyWith … counted` (`Body/ScalarShaped.lean`) reads the scalar
and `size_t` areas of constructor objects through the entry premise `ScalarHeapReady`, and at
`counted = true` also has `CountsReady 0` at its entry (`scalarEntryPremises counted`). Its call is
a `ReadyCallRun` at `ScalarCallReady counted`: a `ClightCallRun` from the callers whose world,
source state and memory satisfy the premise. `ScalarShapedReady` is the instance at `false`.

* `ReadyCallRun … ready function …`: the call run of `function` from the callers that satisfy
  `ready`, with no fact after the return.
* `ScalarHeapReady.of_bindParams`, `ScalarCallReady.of_bindParams`: the premise of the caller
  reaches the callee's entry, as binding the parameters keeps the heap and the function entry
  preserves every existing block.
* `ReadyCallRun.of_scalarHeapRecursive`: the call of a generated callee whose body has a framed
  simulation on the states of an invariant, from every located entry with the entry premises
  `scalarEntryPremises counted`.
* `lower_scalarHeapCallRun`: every terminating run of a body certified by `ScalarShapedReadyWith`,
  in the closed calls of its module, is such a call run.
* `ScalarShapedCallRefinesWith … counted P …` is the claim in the closed calls of a module `P`
  (claim level 1), and `ScalarShapedCallRefines` its instance at `false`;
  `ScalarShapedReady.scalarShapedCallRefines` proves it at every module `P` with the empty call
  table (the body's own module `[callee.declaration]` is one instance), and
  `ScalarShapedReady.moduleCallRefines` over a module of ready callees.

The results hold for every program, runtime, primitives, shape context, claim context and generated
callee.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap (ShapeContext ParametersShaped ClaimContext FieldInvariant
  ParametersClaimed)

/--
`ReadyCallRun program runtime projectionIds ready function resultTyped arguments state finalState
result`: `ClightCallRun` from the callers whose world, source state `state` and memory also satisfy
`ready`, with no fact after the return. For every set `reserved` of caller blocks, world
`allocation` and memory `memory` with `AllocationStateRelation` between `state` and `memory` in
`allocation` avoiding `reserved` and `ready allocation state memory`, every `reserved` block valid
in `memory`, argument values related to `arguments` in `allocation` and fixed by the cast to the
parameter type of `function` at their position, and every caller frame, the call of `function`
steps from the calling state to the caller's frame with the result in the temporary, in a memory
`finalMemory` with the contents and permissions of every `reserved` block of `memory`, related to
`finalState` in a world extending `allocation`, with the result value related to `result` in that
world, and `result` satisfies `resultTyped`.
-/
def ReadyCallRun
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (ready : BlockAllocation → Runtime.State → Memory.State → Prop)
    (function : Clight.Function)
    (resultTyped : Runtime.Value → Prop)
    (arguments : List Runtime.Value)
    (state finalState : Runtime.State)
    (result : Runtime.Value) : Prop :=
  ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State)
    (argumentValues : List Value) (caller : Clight.Function)
    (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (continuation : ClightSemantics.Continuation (clightModel program runtime))
    (temporary : Clight.Ident),
    AllocationStateRelation projectionIds reserved allocation state memory →
    ready allocation state memory →
    (∀ block, reserved block → memory.validBlock block) →
    allocation.ArgumentsRelation arguments argumentValues →
    ArgumentsCasted program runtime memory (function.parameters.map Prod.snd) argumentValues →
    ∃ resultValue finalMemory finalAllocation traces,
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.calling (.internal function) argumentValues
          (.call (some temporary) caller callerLocals callerTemps continuation) memory)
        traces
        (.executing caller .skip continuation callerLocals
          (callerTemps.set temporary resultValue) finalMemory) ∧
      allocation.Extends finalAllocation ∧
      memory.PreservesReservedBlocks reserved finalMemory ∧
      AllocationStateRelation projectionIds reserved finalAllocation finalState finalMemory ∧
      finalAllocation.ValueRelation result resultValue ∧
      resultTyped result

/-- A `ClightCallRun` is a `ReadyCallRun` at every premise: it ignores the premise. -/
theorem ClightCallRun.readyCallRun
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped : Runtime.Value → Prop}
    {arguments : List Runtime.Value} {state finalState : Runtime.State} {result : Runtime.Value}
    (ready : BlockAllocation → Runtime.State → Memory.State → Prop)
    (run :
      ClightCallRun program runtime projectionIds function resultTyped arguments state finalState
        result) :
    ReadyCallRun program runtime projectionIds ready function resultTyped arguments state
      finalState result :=
  fun reserved allocation memory argumentValues caller callerLocals callerTemps continuation temporary
      relation _ =>
    run reserved allocation memory argumentValues caller callerLocals callerTemps continuation
      temporary relation

/-- `ScalarHeapReady` reaches the entry of a call: binding the parameters in the frame
`Source.Model.enter state` keeps the heap (`Runtime.State.heap_next_of_bindParams`), and the
premise survives a world extending the caller's and a memory preserving every existing block
(`ScalarHeapReady.keepsPreserveTarget`). -/
theorem ScalarHeapReady.of_bindParams
    {projectionIds : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {primitives : Runtime.Primitives} {parameters : List (Param .impure)}
    {arguments : List Runtime.Value}
    {allocation entryAllocation : BlockAllocation} {state entryState : Runtime.State}
    {memory entryMemory : Memory.State}
    (scalarHeap : ScalarHeapReady allocation state memory)
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (bound :
      bindParams (Runtime.model primitives) parameters arguments (Source.Model.enter state) =
        some entryState)
    (extension : allocation.Extends entryAllocation)
    (preservation : memory.PreservesExistingBlocks entryMemory) :
    ScalarHeapReady entryAllocation entryState entryMemory := by
  have kept := ScalarHeapReady.keepsPreserveTarget relation extension preservation scalarHeap
  unfold ScalarHeapReady at kept ⊢
  rw [(Runtime.State.heap_next_of_bindParams bound).1]
  exact kept

/-- `ScalarCallReady counted` reaches the entry of a call: `ScalarHeapReady.of_bindParams`, and
`CountsReady.of_bindParams` for the counts at `counted = true`. -/
theorem ScalarCallReady.of_bindParams
    {projectionIds : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {primitives : Runtime.Primitives} {parameters : List (Param .impure)}
    {arguments : List Runtime.Value} {counted : Bool}
    {allocation entryAllocation : BlockAllocation} {state entryState : Runtime.State}
    {memory entryMemory : Memory.State}
    (ready : ScalarCallReady counted allocation state memory)
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (bound :
      bindParams (Runtime.model primitives) parameters arguments (Source.Model.enter state) =
        some entryState)
    (extension : allocation.Extends entryAllocation)
    (preservation : memory.PreservesExistingBlocks entryMemory) :
    ScalarCallReady counted entryAllocation entryState entryMemory := by
  cases counted
  · exact ScalarHeapReady.of_bindParams ready relation bound extension preservation
  · exact ⟨ready.1.of_bindParams relation bound extension preservation,
      ready.2.of_bindParams relation bound extension preservation⟩

/-- `ScalarCallReady counted` gives every entry premise of the scalar route
(`scalarEntryPremises counted`): the converse of `ScalarCallReady.of_premises`. -/
theorem ScalarCallReady.premises {counted : Bool} {allocation : BlockAllocation}
    {state : Runtime.State} {memory : Memory.State}
    (ready : ScalarCallReady counted allocation state memory) :
    ∀ premise ∈ scalarEntryPremises counted, premise allocation state memory := by
  intro premise member
  cases counted with
  | false =>
      rw [List.mem_singleton.mp member]
      exact ready
  | true =>
      rcases List.mem_cons.mp member with rfl | member
      · exact ready.1
      · rw [List.mem_singleton.mp member]
        exact ready.2

/--
**The internal call of a generated function whose body reads the scalar areas of the heap.**

Let `callee` be a generated function whose body `callee.code` has a framed located recursive
simulation called with `stop` on the source states that satisfy `invariant`, from every located
entry with the entry premises `scalarEntryPremises counted`, for every entry locals allocated by the
function entry of `callee.lowered.function`, root world, `reserved` blocks and root memory, of the
source run to `.returned result bodyState`, with returned values of the declaration's result type.
When `bindParams` binds the parameters of `callee.declaration` to `arguments` in the frame
`Source.Model.enter state`, giving a source state typed by the body's context that satisfies
`invariant`, and the body runs from it to `result` in `bodyState`, the Clight function
`callee.lowered.function` has a `ReadyCallRun` at `ScalarCallReady counted` from `state` to
`Source.Model.leave state bodyState` with `result`, which has the generated type
`callee.declaration.type`: the premise of the caller reaches the callee's entry
(`ScalarCallReady.of_bindParams`) and gives the entry premises (`ScalarCallReady.premises`). It is
`GeneratedCallee.callRun_of_bodyRecursiveWith` at the premise `ScalarCallReady counted` and the fact
`invariant`.
-/
theorem ReadyCallRun.of_scalarHeapRecursive
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (callee : GeneratedCallee program runtime)
    {primitives : Runtime.Primitives} {counted : Bool}
    {invariant : Runtime.State → Prop}
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (recursive :
      ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)),
        ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
            callee.lowered.function entryLocals →
        ∀ (rootAllocation : BlockAllocation) (reserved : Block → Prop) (rootMemory : Memory.State),
          LocatedRecursiveWith (some ⟨reserved, rootMemory, callee.declaration.type⟩)
            (some invariant) program runtime primitives projectionIds callee.directContext
            callee.lowered .stop .stop entryLocals rootAllocation JoinEnv.empty
            (.returned result bodyState)
            (RootFrame.resultRelation (some ⟨reserved, rootMemory, callee.declaration.type⟩)
              (ResultRelation program runtime primitives projectionIds .stop entryLocals
                rootAllocation))
            callee.code (entryPremises := scalarEntryPremises counted))
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (entryInvariant : invariant entryState)
    (execution :
      Exec (Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState)) :
    ReadyCallRun program runtime projectionIds (ScalarCallReady counted) callee.lowered.function
      (GeneratedValueType · callee.declaration.type) arguments state
      (Source.Model.leave state bodyState) result :=
  fun reserved allocation memory argumentValues caller callerLocals callerTemps continuation
      temporary relation callReady valid related casted =>
    callee.callRun_of_bodyRecursiveWith (ready := ScalarCallReady counted) (fact := invariant)
      (by
        intro entryLocals allocated rootAllocation reserved rootMemory valid avoids frontier
          disjoint _ _ _ _ _ entry entryReady entryFact entryTyped extension preservation run
        exact withEntryPremises_iff.mp
          (recursive entryLocals allocated rootAllocation reserved rootMemory valid avoids
            frontier disjoint entry)
          (ScalarCallReady.premises entryReady) entryTyped entryFact extension preservation run)
      bound typed entryInvariant execution reserved allocation memory argumentValues caller
      callerLocals callerTemps continuation temporary relation
      (fun _ _ => ScalarCallReady.of_bindParams callReady relation bound) valid
      (related.nonvoid (bindParams_length_eq_of_some bound) callee.parameters_length casted) casted

/--
**A body with scalar and `size_t` field reads over a module whose callees are ready (claim
level 1).**

Under the premises of `lower_refines_of_callsRefine` (the checked program `program` assembled from
`certified`, every declaration of the module `P` a `ReadyCallee` of `functions` over the primitives
`primitives` with the partial applications at the arities of `P`, and the typed primitive calls of
`primitives` refining over `functions`, `CallsRefine`), let `callee` be a generated callee emitted
in the context of the function section `resolved` whose body `callee.code` is `ScalarShapedReadyWith
… counted` over `P` at the shapes `shapes` and the claims `claims`. Then every terminating run of
`callee.code` in the model `closeCalls P primitives`, the closed calls of `P`, entered with
arguments of the parameter types bound in the frame `Source.Model.enter state` at an entry state
that meets `FieldInvariant shapes claims`, to `result` in `bodyState`, is a `ReadyCallRun` at
`ScalarCallReady counted` of `callee.lowered.function` from `state` to `Source.Model.leave state
bodyState` with `result`, which has the generated type of the declaration's result type.
-/
theorem lower_scalarHeapCallRun
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    (checkedProgramInput : program.input = certified.program)
    (callees :
      ∀ d ∈ P,
        ReadyCallee certified program runtime projectionIds P
          (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions d)
    (outside :
      ∀ name arguments state finalState result,
        primitives.call name arguments state finalState result → ∀ d ∈ P, d.name ≠ name)
    (primitiveRuns : CallsRefine program runtime projectionIds P functions primitives.call)
    (callee : GeneratedCallee program runtime)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {shapes : ShapeContext} {claims : ClaimContext} {counted : Bool}
    (ready :
      ScalarShapedReadyWith certified program runtime projectionIds P
        (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions callee shapes claims counted
        callee.code)
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (bound :
      bindParams (Runtime.model (primitives.closeCalls P)) callee.declaration.params.toList
        arguments (Source.Model.enter state) = some entryState)
    (entryShapes : FieldInvariant shapes claims entryState)
    (execution :
      Exec (Runtime.model (primitives.closeCalls P)) .empty entryState callee.code
        (.returned result bodyState)) :
    ReadyCallRun program runtime projectionIds (ScalarCallReady counted)
      callee.lowered.function
      (GeneratedValueType · callee.declaration.type) arguments state
      (Source.Model.leave state bodyState) result := by
  have refined := (lower_refines_of_callsRefine checkedProgramInput callees outside primitiveRuns).1
  have entries := callsRefineEntries_of_entriesCallees outside primitiveRuns fun d member =>
    (callees d member).entriesCallee checkedProgramInput
  have entryTyped : SourceStateTyped callee.directContext entryState :=
    SourceStateTyped.of_bindParams callee.parameterTypes typed
      (SourceStateTyped.enter callee.directContext state) bound
  exact ReadyCallRun.of_scalarHeapRecursive callee
    (primitives := primitives.closeCalls P)
    (fun _ allocated _ _ _ =>
      ready.scalarHeapRecursive checkedProgramInput baseContext_eq
        (fun _ _ _ _ _ call => call) refined entries callee.returnTypesReady allocated)
    bound entryTyped entryShapes execution

/-- `ClightCallRun.of_heapBelowNext` for the call runs from caller memories with `ready`. -/
theorem ReadyCallRun.of_heapBelowNext {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {ready : BlockAllocation → Runtime.State → Memory.State → Prop} {function : Clight.Function}
    {resultTyped : Runtime.Value → Prop} {arguments : List Runtime.Value}
    {state finalState : Runtime.State} {result : Runtime.Value}
    (run : state.HeapBelowNext →
      ReadyCallRun program runtime projectionIds ready function resultTyped arguments state
        finalState result) :
    ReadyCallRun program runtime projectionIds ready function resultTyped arguments state
      finalState result := by
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary relation
  exact run relation.sourceWellFormed.heapBelowNext reserved allocation memory argumentValues
    caller callerLocals callerTemps continuation temporary relation

/--
`ScalarShapedCallRefinesWith program runtime projectionIds primitives shapes claims counted P
function declaration code`: for every list of arguments `arguments` with the generated types of the
parameters of `declaration`, the parameter shapes `shapes` gives and the parameter claims of
`claims` (`ParametersClaimed`), in the heap of a source state `state`,
every binding `entryState` of the parameters to `arguments` in the
frame `Source.Model.enter state` and every run of `code` from `entryState` to `result` in
`bodyState`, both in the model of the closed calls of the module `P` over `primitives`, give a
`ReadyCallRun` of `function` at `ScalarCallReady counted` from `state` to
`Source.Model.leave state bodyState` with `result`, which has the generated type of
`declaration.type`: from every caller memory that relates the scalar and `size_t` areas of every
constructor object of the source heap, with the counts of `CountsReady 0` at `counted = true`.
-/
def ScalarShapedCallRefinesWith
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : Runtime.Primitives)
    (shapes : ShapeContext)
    (claims : ClaimContext)
    (counted : Bool)
    (P : List (Decl .impure))
    (function : Clight.Function)
    (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ∀ (arguments : List Runtime.Value) (state entryState bodyState : Runtime.State)
    (result : Runtime.Value),
    ParametersTyped declaration.params.toList arguments →
    ParametersShaped shapes state.heap declaration.params.toList arguments →
    ParametersClaimed claims state.heap declaration.params.toList arguments →
    bindParams (Runtime.model (primitives.closeCalls P)) declaration.params.toList
        arguments (Source.Model.enter state) = some entryState →
    Exec (Runtime.model (primitives.closeCalls P)) JoinEnv.empty entryState code
        (.returned result bodyState) →
    ReadyCallRun program runtime projectionIds (ScalarCallReady counted) function
      (GeneratedValueType · declaration.type) arguments state
      (Source.Model.leave state bodyState) result

/-- `ScalarShapedCallRefines`: `ScalarShapedCallRefinesWith` at `counted = false`, the call runs
from every caller memory with `ScalarHeapReady` (`ScalarCallReady false`). -/
abbrev ScalarShapedCallRefines
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : Runtime.Primitives)
    (shapes : ShapeContext)
    (claims : ClaimContext)
    (P : List (Decl .impure))
    (function : Clight.Function)
    (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ScalarShapedCallRefinesWith program runtime projectionIds primitives shapes claims false P
    function declaration code

namespace ScalarShapedReady

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers}
  {primitives : Runtime.Primitives} {shapes : ShapeContext} {claims : ClaimContext}
  {counted : Bool}

/--
**The call of a generated function whose body with scalar and `size_t` field reads is certified
for a module, in the model of its closed calls (claim level 1).** When the body of `callee` is
certified by `ScalarShapedReadyWith … counted` for the module `P` over `primitives` with the partial
applications at the arities of `P` and the call table `functions` (`ready`),
the closed calls of the module refine over `functions` from all the arguments and from the
arguments that the functions take (`refined`, `entries`), the
arguments `arguments` have the generated parameter types (`typedArguments`) and the parameter
shapes of `shapes` and the parameter claims of `claims` in the heap of `state` (`shaped`,
`claimed`), and that heap lies below its allocation
frontier (`below`), every binding `entryState` of the parameters and every run of the body from it
to `result` in `bodyState`, in the model of `primitives.closeCalls P`, give a
`ReadyCallRun` at `ScalarCallReady counted` of `callee.lowered.function` from `state` to
`Source.Model.leave state bodyState` with `result`.

The call relation is that of the closed-call model, so it is bounded by the closed calls of the
module. For the empty table `fun _ => none`, `refined` and `entries` hold because no name maps to
a Clight function (`scalarShapedCallRefines`). The declaration of `callee` need not be one of
`P`; its own module `[callee.declaration]` is one instance.
-/
theorem closedCallRun
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    (callee : GeneratedCallee program runtime)
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (ready :
      ScalarShapedReadyWith certified program runtime projectionIds P
        (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions
        callee shapes claims counted callee.code)
    (refined :
      CallsRefine program runtime projectionIds P functions
        (primitives.closeCalls P).call)
    (entries :
      CallsRefineEntries program runtime projectionIds P functions
        (primitives.closeCalls P).call)
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (typedArguments : ParametersTyped callee.declaration.params.toList arguments)
    (shaped : ParametersShaped shapes state.heap callee.declaration.params.toList arguments)
    (claimed : ParametersClaimed claims state.heap callee.declaration.params.toList arguments)
    (below : state.HeapBelowNext)
    (bound :
      bindParams (Runtime.model (primitives.closeCalls P))
        callee.declaration.params.toList arguments (Source.Model.enter state) = some entryState)
    (execution :
      Exec (Runtime.model (primitives.closeCalls P)) JoinEnv.empty entryState
        callee.code (.returned result bodyState)) :
    ReadyCallRun program runtime projectionIds (ScalarCallReady counted)
      callee.lowered.function
      (GeneratedValueType · callee.declaration.type) arguments state
      (Source.Model.leave state bodyState) result :=
  ReadyCallRun.of_scalarHeapRecursive callee
    (primitives := primitives.closeCalls P)
    (fun _ allocated _ _ _ =>
      ready.scalarHeapRecursive checkedProgramInput baseContext_eq
        (R := (primitives.closeCalls P).call) (fun _ _ _ _ _ call => call)
        refined entries callee.returnTypesReady allocated)
    bound
    (SourceStateTyped.of_bindParams callee.parameterTypes typedArguments
      (SourceStateTyped.enter _ _) bound)
    (FieldInvariant.bindParams_enter shaped claimed below bound) execution

/--
**The claim of a call-free body with scalar and `size_t` field reads (claim level 1).** A body of
the generated function `callee` certified by `ScalarShapedReadyWith … counted` for a module `P` with
the empty call table (`ready`) refines in the model of the closed calls of `P`:
`ScalarShapedCallRefinesWith … counted` of `callee.lowered.function` at `P`, by `closedCallRun`. At
`P = [callee.declaration]` it is the claim of the body for its own module.
-/
theorem scalarShapedCallRefines
    {P : List (Decl .impure)}
    (callee : GeneratedCallee program runtime)
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (ready :
      ScalarShapedReadyWith certified program runtime projectionIds P
        (primitives.withPartialApply (GlobalInfo.ofDecls P)) (fun _ => none)
        callee shapes claims counted callee.code) :
    ScalarShapedCallRefinesWith program runtime projectionIds primitives shapes claims counted
      P callee.lowered.function callee.declaration callee.code :=
  fun _ _ _ _ _ typedArguments shaped claimed bound execution =>
    ReadyCallRun.of_heapBelowNext fun below =>
    closedCallRun callee checkedProgramInput baseContext_eq ready
      (fun _ _ _ _ _ _ _ mapped => by cases mapped) (fun _ _ _ _ _ _ _ mapped => by cases mapped)
      typedArguments shaped claimed below bound execution

/--
**The claim of a body with scalar and `size_t` field reads over a module of ready callees (claim
level 1).** Let every declaration of the module `P` be a `ReadyCallee` of `functions` over
`primitives` with the partial applications at the arities of `P` (`callees`), and the calls of
`primitives` refine (`primitiveRuns`). When the body of the generated function `callee` is
certified by `ScalarShapedReadyWith … counted` over the same module (`ready`),
`callee.lowered.function` refines the body in the model of the closed calls of `P`
(`ScalarShapedCallRefinesWith … counted` at `P`): its
run is `lower_scalarHeapCallRun`, from the field invariant of the entry
(`FieldInvariant.bindParams_enter`). The declaration of `callee` need not be one of `P`.
-/
theorem moduleCallRefines
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    (callee : GeneratedCallee program runtime)
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (callees :
      ∀ d ∈ P,
        ReadyCallee certified program runtime projectionIds P
          (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions d)
    (outside :
      ∀ name arguments state finalState result,
        primitives.call name arguments state finalState result → ∀ d ∈ P, d.name ≠ name)
    (primitiveRuns : CallsRefine program runtime projectionIds P functions primitives.call)
    (ready :
      ScalarShapedReadyWith certified program runtime projectionIds P
        (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions callee shapes claims counted
        callee.code) :
    ScalarShapedCallRefinesWith program runtime projectionIds primitives shapes claims counted
      P callee.lowered.function callee.declaration callee.code :=
  fun _ _ _ _ _ typedArguments shaped claimed bound execution =>
    ReadyCallRun.of_heapBelowNext fun below =>
    lower_scalarHeapCallRun checkedProgramInput callees outside primitiveRuns callee
      baseContext_eq ready
      typedArguments bound
      (FieldInvariant.bindParams_enter shaped claimed below bound)
      execution

end ScalarShapedReady

end CertiLean.CompCert.V318.Concrete.Runtime
