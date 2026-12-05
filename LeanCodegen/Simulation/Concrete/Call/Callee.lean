/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.CompCert.V318.Semantics.Rebase
import LeanCodegen.Simulation.Concrete.Call.Framed
import LeanCodegen.Simulation.Concrete.Call.Module
import LeanCodegen.Simulation.Concrete.RootEntry
import LeanCodegen.Simulation.Entry.Ordinary

/-!
# The internal call of a generated function, from its body simulation

`ClightCallRun.of_framedLocatedRecursive` turns the framed located recursive simulation
(`FramedLocatedRecursive`) of the body of a generated function into a `ClightCallRun` of that
function: the call, from any caller frame, steps back to the caller with the result in the call's
temporary. The function is described by a `GeneratedCallee`: the emitted placement of its body,
the compiler readiness facts that `RootEnvironment.toLocatedEntry` consumes and the
origins of its parameters. The simulation keeps every block reserved by the caller, so the body
may call and allocate.

`ClightCallRun.of_framedLocatedRecursiveOn` is the same for a simulation on the source states of
an invariant (`FramedLocatedRecursiveOn`), given the invariant at the entry state; its
simulation may also use that the entry locals are allocated by the function entry of the callee
(`FunctionEntry1LocalAllocation`), so that no local shadows a runtime helper. It is the case of
every caller world of `GeneratedCallee.callRun_at`, the call at one caller world from a simulation
at the roots of that caller only (its reserved blocks and memory, and the worlds extending its
world). `GeneratedCallee.callRun_kept` is that call for a simulation whose result
relation keeps only a part `kept` of the caller's blocks (the body of a once read of a cold cell
writes its slot and its cell); `GeneratedCallee.callRun_at` is its case `kept := reserved`.

The proof is shared with the counted calls of `Body/Counted.lean` and `Heap/Run.lean`:
`GeneratedCallee.BodyRecursiveWith … ready fact resultRelation result bodyState` is the body
premise of all of them, with an entry premise `ready` on the world, source state and target
memory, the fact `fact` on the source state and the result relation `resultRelation`.
`GeneratedCallee.returning_of_bodyRecursiveWith` runs the call with continuation `stop` to a
return to `stop`, and `GeneratedCallee.callRun_of_bodyRecursiveWith` rebases it onto every caller
frame at `ResultRelation`; `CountsReady.of_bindParams` carries the counts of the caller's memory
to the entry of the callee. The proof enters the callee in four steps.

* Function entry (`Laws.functionEntry_nonempty`) allocates the callee's locals at or beyond the
  caller's frontier (`functionEntry1_frame`), so the caller's `AllocationStateRelation` becomes the
  callee's `GeneratedFunctionStateRelation` in a world extending the caller's.
* Each parameter is read from its local (`ScopedCapturedReadBoundary.nonempty_of_bindParams`):
  `bindParams` writes the arguments in the order of the parameters, and function entry stores the
  argument values in the same order (`FunctionEntry1.parameterDereference`).
* The located root, the exact body certificate (`LocatedRoot.body_of_located`) and the
  internal execution (`BodyCertificate.internalExecution`) run the body called with `stop`
  to a return state related to the source result.
* The framed simulation keeps the caller's reserved blocks, which lie below the callee's locals,
  and its returned value has the declaration's result type (`FramedResultRelation`);
  `Steps.callReturn` rebases the run onto the caller frame. Every source address of the final
  world is either an address of the caller's world, which avoids the caller's blocks, or one
  allocated since, whose block lies at or beyond the caller's frontier
  (`BlockEmbedding.Extends.fresh`), above every valid caller block.

`GeneratedCallee.functionNames` is the emitted-function certificate of a callee, which the
straight-line steps of its body consume.

`bodiesRefine_of_moduleCallees` is the module theorem: if every declaration of a module `P` is a
`ModuleCallee` (a `GeneratedCallee` with the framed located simulation of its body under every
call relation contained in the closed calls of `P` whose calls refine), the bodies of `P` refine
(`BodiesRefine`). The arguments of a call have the LCNF parameter types (`ParametersTyped`), so
binding them keeps the entry state typed (`SourceStateTyped.of_bindParams`).
-/

namespace LeanCodegen.Runtime

open Lean.Compiler.LCNF

/-- Binding parameters keeps the heap and the next address. -/
theorem State.heap_next_of_bindParams {primitives : Primitives} :
    ∀ {parameters : List (Param .impure)} {arguments : List Value} {state boundState : State},
      bindParams (model primitives) parameters arguments state = some boundState →
        boundState.heap = state.heap ∧ boundState.next = state.next
  | [], [], _, _, bound => by
      cases Option.some.inj bound
      exact ⟨rfl, rfl⟩
  | [], _ :: _, _, _, bound => by simp [bindParams] at bound
  | _ :: _, [], _, _, bound => by simp [bindParams] at bound
  | _ :: _, _ :: _, _, _, bound => by
      simp only [bindParams] at bound
      have bound := State.heap_next_of_bindParams bound
      exact bound

end LeanCodegen.Runtime

namespace LeanCodegen.EmitC.Simulation

open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318

/-- The Clight parameters of a generated function, read off the checked bindings of its source
parameters, in order. -/
def ParameterVariableData.clightParameters
    {directContext : Direct.Context} {clightContext : ToClight.Context}
    {loweringState : ToClight.State} :
    {parameters : List (Param .impure)} →
      ParameterVariableData
          (LocalBindingOrigin directContext clightContext loweringState)
          parameters →
        List (Clight.Ident × Clight.CType)
  | _, .nil => []
  | _, .cons head tail => (head.binding.identifier, head.binding.type) :: tail.clightParameters

end LeanCodegen.EmitC.Simulation

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation

/-- Cast-fixed argument values match their types in number. -/
theorem ArgumentsCasted.length_eq {program : CheckedProgram} {runtime : Runtime.Interface}
    {memory : Memory.State} {types : List Clight.CType} {values : List Value}
    (casted : ArgumentsCasted program runtime memory types values) :
    types.length = values.length := by
  induction casted with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Related argument lists stay related in an extending world. -/
theorem BlockAllocation.ArgumentsRelation.transport {earlier later : BlockAllocation}
    (extension : earlier.Extends later) {sources : List Runtime.Value} {targets : List Value}
    (related : earlier.ArgumentsRelation sources targets) :
    later.ArgumentsRelation sources targets := by
  induction related with
  | nil => exact .nil
  | cons head _ ih => exact .cons (head.transport extension) ih

/-- A by-value variable local designates itself, undecayed. -/
private theorem decayArray_localExpr_of_byValue {binding : ToClight.LocalBinding}
    (kind : binding.kind = .variable) (byValue : ClightSemantics.ByValueType binding.type) :
    ToClight.decayArray (ToClight.localExpr binding) =
      .variable binding.identifier binding.type := by
  cases binding with
  | mk sourceName identifier type bindingKind =>
      simp only at kind byValue ⊢
      subst kind
      cases byValue <;> rfl

/-- After `bindParams` binds `parameters` to `arguments` in `state`, a variable holds either its
value in `state` or the argument of the last parameter of its name, which is read from that
parameter's local: the related argument value, fixed by the cast to the parameter's type, stored
in the local's block by function entry. -/
theorem capturedRead_of_bindParams
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {directContext : Direct.Context} {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation} {memory castMemory : Memory.State} {parameters : List (Param .impure)}
    (origins :
      ParameterVariableData
        (LocalBindingOrigin directContext LP64ClightContext.context loweringState)
        parameters) :
    ∀ {arguments : List Runtime.Value} {argumentValues : List Value}
      {state boundState : Runtime.State},
      bindParams (Runtime.model primitives) parameters arguments state = some boundState →
      allocation.ArgumentsRelation arguments argumentValues →
      ArgumentsCasted program runtime castMemory (origins.clightParameters.map Prod.snd)
        argumentValues →
      (∀ parameter ∈ origins.clightParameters, ClightSemantics.ByValueType parameter.2) →
      (∀ {identifier : Clight.Ident} {type : Clight.CType} {value : Value},
        ClightSemantics.ParameterValueMember (model := clightModel program runtime) identifier
            type value origins.clightParameters argumentValues →
          ClightSemantics.AssignmentReadback (clightModel program runtime) type value →
          ∃ block, targetLocals identifier = some (block, type) ∧
            (clightModel program runtime).dereference type memory block
              (clightModel program runtime).zeroOffset
              (clightModel program runtime).fullBitfield value) →
      ∀ {fvarId : FVarId} {sourceValue : Runtime.Value},
        boundState.read fvarId = some sourceValue →
          state.read fvarId = some sourceValue ∨
            Nonempty
              (AllocationCapturedLocalRead program runtime directContext loweringState targetLocals
                targetTemps allocation memory fvarId sourceValue) := by
  induction origins with
  | nil =>
      intro arguments argumentValues state boundState bound _ _ _ _ fvarId sourceValue read
      cases arguments with
      | nil =>
          cases Option.some.inj bound
          exact .inl read
      | cons => simp [bindParams] at bound
  | @cons parameter parameters head tail ih =>
      intro arguments argumentValues state boundState bound related casted byValue dereference
        fvarId sourceValue read
      cases arguments with
      | nil => simp [bindParams] at bound
      | cons argument arguments =>
          simp only [bindParams] at bound
          cases related with
          | cons headRelated tailRelated =>
              rename_i argumentValue argumentValues
              cases casted with
              | cons headCast tailCast =>
                  rcases ih bound tailRelated tailCast
                      (fun parameter member => byValue parameter (List.mem_cons_of_mem _ member))
                      (fun member readback => dereference (.tail _ _ _ member) readback) read with
                    written | captured
                  · by_cases same : fvarId.name = parameter.fvarId.name
                    · have fvarId_eq : fvarId = parameter.fvarId := by
                        cases fvarId
                        cases h : parameter.fvarId
                        rw [h] at same
                        simp only at same
                        rw [same]
                      subst fvarId_eq
                      have value_eq : argument = sourceValue := by
                        simpa [LeanCodegen.Runtime.model, Runtime.State.write,
                          Runtime.State.read] using written
                      subst value_eq
                      have headByValue :
                          ClightSemantics.ByValueType head.binding.type :=
                        byValue _ List.mem_cons_self
                      have headCasted :=
                        (Laws.byValueAssignment program runtime).castedAfterCast headCast
                      obtain ⟨block, lookup, stored⟩ :=
                        dereference (.head _ _)
                          ((Laws.byValueAssignment program runtime).byValueReadback headByValue
                            headCasted)
                      refine .inr ⟨{
                        sourceName := head.sourceName
                        sourceSurfaceType := head.sourceSurfaceType
                        sourceBinding := head.binding
                        readBlock := block
                        targetValue := argumentValue
                        argumentEmission := head.localEmission
                        sourceBindingLookup := head.bindingLookup
                        sourceTypeTranslation := head.typeTranslation
                        sourceKind := head.variableKind
                        sourceLocalLookup := lookup
                        valueRelated := headRelated
                        targetObjectCasted := fun _ => headCasted
                        evaluation := by
                          rw [decayArray_localExpr_of_byValue head.variableKind headByValue]
                          exact .lvalue (.local lookup) stored }⟩
                    · exact .inl (by
                        simpa [LeanCodegen.Runtime.model, Runtime.State.write,
                          Runtime.State.read, same] using written)
                  · exact .inr captured

/-- At the entry of a generated function whose parameters are bound by `bindParams` in a frame
without locals, every variable of the parameter scope is read from its local. -/
theorem ScopedCapturedReadBoundary.nonempty_of_bindParams
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {directContext : Direct.Context} {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation} {memory castMemory : Memory.State} {parameters : List (Param .impure)}
    (origins :
      ParameterVariableData
        (LocalBindingOrigin directContext LP64ClightContext.context loweringState)
        parameters)
    {arguments : List Runtime.Value} {argumentValues : List Value}
    {state entryState : Runtime.State}
    (bound :
      bindParams (Runtime.model primitives) parameters arguments (Source.Model.enter state) =
        some entryState)
    (related : allocation.ArgumentsRelation arguments argumentValues)
    (casted :
      ArgumentsCasted program runtime castMemory (origins.clightParameters.map Prod.snd)
        argumentValues)
    (byValue : ∀ parameter ∈ origins.clightParameters, ClightSemantics.ByValueType parameter.2)
    (dereference :
      ∀ {identifier : Clight.Ident} {type : Clight.CType} {value : Value},
        ClightSemantics.ParameterValueMember (model := clightModel program runtime) identifier
            type value origins.clightParameters argumentValues →
          ClightSemantics.AssignmentReadback (clightModel program runtime) type value →
          ∃ block, targetLocals identifier = some (block, type) ∧
            (clightModel program runtime).dereference type memory block
              (clightModel program runtime).zeroOffset
              (clightModel program runtime).fullBitfield value) :
    Nonempty
      (ScopedCapturedReadBoundary program runtime directContext
        (Scope.empty.addParams parameters) loweringState targetLocals targetTemps allocation memory
        entryState) :=
  ⟨{ capture := fun {_ _} _ read =>
      Classical.choice (by
        rcases capturedRead_of_bindParams origins bound related casted byValue dereference
            read with
          entered | captured
        · simp [Source.Model.enter, Runtime.State.read] at entered
        · exact captured) }⟩

/--
A generated function of a recorded module, with the facts the internal call of it needs:

* `declaration` is the internalized declaration with body `code`, `baseContext` the context its
  module is emitted in, `info` the function information `baseContext` holds for it, and
  `directContext` the context of its body (`context_eq`);
* `placement` is the emitted placement of the body in the Clight function `lowered.function`,
  with no statement before `_start` (`outerEmpty`) and no join point (`joinPoints`);
* the readiness facts of the body that `RootEnvironment.toLocatedEntry` consumes,
  the globals the body calls (`globals`, `globalsCovered`) and the compiler readiness `ready` of
  the body in the scope of its parameters;
* `origins`, the checked binding of each source parameter at `_start`, whose Clight
  parameters are those of `lowered.function` (`parameters_eq`), with duplicate-free names and
  by-value types (`namesNodup`, `parametersByValue`), and the facts `loweringIdentifiers` and
  `localNamesInjective` of the body's locals;
* `parameterTypes`: `directContext` types the local of each parameter at the parameter's LCNF
  type.
-/
structure GeneratedCallee (program : CheckedProgram) (runtime : Runtime.Interface) : Type where
  baseContext : Direct.Context
  directContext : Direct.Context
  declaration : Decl .impure
  code : Code .impure
  info : Direct.FunctionInfo
  lowered : ToClight.LoweredFunction
  placement :
    EmittedFunctionStartPlacement directContext code LP64ClightContext.context lowered
      (.stop : ClightSemantics.Continuation (clightModel program runtime))
  outerEmpty : placement.surfaceOuterBefore = []
  joinPoints : Direct.emitJoinPoints directContext code = .ok []
  context_eq :
    directContext = {
      baseContext with
      currentFunction := declaration.name
      currentParameters := declaration.params
    }
  functionInfo : Direct.requireFunction baseContext declaration.name = .ok info
  active : ¬(info.hasInitAttribute || info.declarationMode = .simpleGround)
  value : declaration.value = .code code
  functionEmission :
    Direct.emitFunctionDefinition baseContext declaration = .ok (some placement.definition)
  parametersReady :
    NameReadiness.JoinParametersResolverReady directContext declaration.params.toList
  boxedParametersReady : NameReadiness.BoxedEntryParametersReady baseContext declaration
  labelsUnique : GeneratedLabelReadiness.Code.GeneratedLabelsUnique directContext code
  cNamesReady : NameReadiness.CodeCNamesReady directContext code
  joinResolutionReady : Nonempty (JoinResolutionReadiness.CodeReady directContext code)
  jumpTypesReady : Readiness.CodeJumpTypesReady directContext code
  selfCallsReady :
    Readiness.CodeSelfCallsReady directContext.currentFunction
      directContext.currentParameters.toList code
  partialApplicationsReady :
    Nonempty
      (PartialApplicationReadiness.CodeReady (clightModel program runtime)
        directContext LP64ClightContext.context code)
  objectRepresentationsReady : ObjectRepresentationReadiness.CodeReady directContext code
  scalarBoxingReady : ScalarBoxingReadiness.CodeReady code
  returnTypesReady : ReturnTypeReadiness.CodeReady directContext declaration.type code
  partialApplicationLocalsReady :
    PartialApplicationLocalReadiness.Environment directContext
      LP64ClightContext.context lowered.function JoinEnv.empty code
  globals : GlobalInfo
  globalsCovered : Readiness.ContextCoversGlobals directContext globals
  ready :
    CodeReady globals RuntimeLimits.lean64 (Scope.empty.addParams declaration.params.toList) code
  origins :
    ParameterVariableData
      (LocalBindingOrigin directContext LP64ClightContext.context
        placement.bodyInitialLoweringState)
      declaration.params.toList
  parameters_eq : lowered.function.parameters = origins.clightParameters
  namesNodup :
    ((lowered.function.parameters ++ lowered.function.variables).map Prod.fst).Nodup
  parametersByValue :
    ∀ parameter ∈ lowered.function.parameters, ClightSemantics.ByValueType parameter.2
  loweringIdentifiers :
    placement.bodyInitialLoweringState.SourceIdentifiersAgree LP64ClightContext.context
  localNamesInjective : LocalNamesInjective directContext
  parameterTypes :
    ∀ parameter ∈ declaration.params.toList,
      directContext.localType parameter.fvarId = some parameter.type

/-- The emitted-function certificate of a generated callee, from which the separation of its
identifiers from the runtime helper names is derived. -/
def GeneratedCallee.functionNames {program : CheckedProgram} {runtime : Runtime.Interface}
    (callee : GeneratedCallee program runtime) :
    OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
      (model := clightModel program runtime) (clightContext := LP64ClightContext.context)
      callee.directContext callee.lowered.function where
  code := callee.code
  lowered := callee.lowered
  continuation := .stop
  placement := callee.placement
  function_eq := rfl
  baseContext := callee.baseContext
  declaration := callee.declaration
  info := callee.info
  sourceIdentifiersInjective := LP64ClightContext.sourceIdentifiersInjective
  requireFunction := callee.functionInfo
  active := callee.active
  value_eq := callee.value
  emission := callee.functionEmission

/-- Entering a generated callee under the continuation `continuation`: function entry from a
caller memory related to `state`, with argument values related to `arguments` and cast to the
parameter types, gives the callee's locals, temporaries and memory, which preserves every block of
the caller's memory and puts the locals at or beyond the caller's frontier, and the located root
of the body under `continuation`, at the placement of the callee rebased to it, in a world
extending the caller's. -/
theorem GeneratedCallee.locatedRootAt
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (callee : GeneratedCallee program runtime)
    (continuation : ClightSemantics.Continuation (clightModel program runtime))
    {primitives : Runtime.Primitives}
    {arguments : List Runtime.Value} {state entryState : Runtime.State}
    {reserved : Block → Prop} {allocation : BlockAllocation} {memory : Memory.State}
    {argumentValues : List Value}
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (related : allocation.ArgumentsRelation arguments argumentValues)
    (casted :
      ArgumentsCasted program runtime memory
        (callee.lowered.function.parameters.map Prod.snd) argumentValues) :
    ∃ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
      (entryTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
      (entryMemory : Memory.State) (entryAllocation : BlockAllocation),
      ClightSemantics.FunctionEntry1 (clightModel program runtime) (allocator program runtime)
          callee.lowered.function argumentValues memory entryLocals entryTemps entryMemory ∧
        memory.PreservesExistingBlocks entryMemory ∧
        (∀ {block : Block}, LocalBlock entryLocals block →
          memory.nextBlock.toNat ≤ block.toNat) ∧
        allocation.Extends entryAllocation ∧
        Nonempty
          (LocatedRoot program runtime projectionIds callee.directContext
            callee.lowered continuation entryLocals entryTemps entryAllocation entryMemory
            JoinEnv.empty entryState callee.code
            (callee.placement.rebaseContinuation continuation)) := by
  have length_eq :
      callee.lowered.function.parameters.length = argumentValues.length := by
    simpa using casted.length_eq
  obtain ⟨entryLocals, entryTemps, entryMemory, entry⟩ :=
    Laws.functionEntry_nonempty program runtime callee.lowered.function argumentValues memory
      callee.namesNodup callee.parametersByValue length_eq
  obtain ⟨preservation, fresh⟩ := functionEntry1_frame entry
  obtain ⟨entryHeap, entryNext⟩ := Runtime.State.heap_next_of_bindParams bound
  obtain ⟨entryAllocation, entryExtension, -, later⟩ :=
    (relation.reserveFrontier.ofSameHeap entryHeap entryNext).preserveTarget preservation
  have stateRelation :
      GeneratedFunctionStateRelation projectionIds program.composites entryLocals
        entryAllocation entryState entryMemory :=
    { runtime :=
        { later with
          avoidsReserved := fun address below owned =>
            later.avoidsReserved address below (fresh owned) }
      callerLocals := Memory.functionEntry_localAllocationInvariant program runtime entry }
  have parametersCasted :
      ArgumentsCasted program runtime memory (callee.origins.clightParameters.map Prod.snd)
        argumentValues := by
    rw [← callee.parameters_eq]
    exact casted
  obtain ⟨reads⟩ :=
    ScopedCapturedReadBoundary.nonempty_of_bindParams (targetTemps := entryTemps)
      (memory := entryMemory)
      callee.origins bound (related.transport entryExtension) parametersCasted
      (by
        rw [← callee.parameters_eq]
        exact callee.parametersByValue)
      (fun member readback =>
        entry.parameterDereference (Laws.assignmentSeparation program runtime)
          (Laws.functionEntryLocalBlocksInjective program runtime entry)
          (by rw [callee.parameters_eq]; exact member) readback)
  have invariant :=
    AllocationRootRuntimeInvariant.ofFunctionEntry callee.declaration.params.toList
      stateRelation callee.globals callee.globalsCovered callee.ready callee.origins reads
      { loweringIdentifiers := callee.loweringIdentifiers
        localNamesInjective := callee.localNamesInjective
        localBlocksInjective := Laws.functionEntryLocalBlocksInjective program runtime entry
        functionAllocation :=
          ⟨allocator program runtime, argumentValues, memory, entryTemps, entryMemory, entry⟩ }
  have environment :
      RootEnvironment program runtime projectionIds callee.directContext
        callee.lowered continuation entryLocals entryTemps entryAllocation JoinEnv.empty
        entryState callee.code (callee.placement.rebaseContinuation continuation)
        (fun outerMemory => outerMemory = entryMemory) :=
    ⟨fun _ atEntry => by
      subst atEntry
      exact invariant⟩
  obtain ⟨root⟩ :=
    environment.toLocatedEntry rfl callee.context_eq callee.functionInfo callee.active
      callee.value callee.functionEmission callee.parametersReady callee.boxedParametersReady
      callee.labelsUnique LP64ClightContext.sourceIdentifiersInjective callee.cNamesReady
      callee.joinResolutionReady callee.jumpTypesReady callee.selfCallsReady
      callee.partialApplicationsReady callee.objectRepresentationsReady
      callee.scalarBoxingReady callee.returnTypesReady callee.partialApplicationLocalsReady
  exact
    ⟨entryLocals, entryTemps, entryMemory, entryAllocation, entry, preservation, fresh,
      entryExtension, ⟨root⟩⟩

/-- Entering a generated callee: `GeneratedCallee.locatedRootAt` under `.stop`, the
continuation of the placement of the callee. -/
theorem GeneratedCallee.locatedRoot
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (callee : GeneratedCallee program runtime)
    {primitives : Runtime.Primitives}
    {arguments : List Runtime.Value} {state entryState : Runtime.State}
    {reserved : Block → Prop} {allocation : BlockAllocation} {memory : Memory.State}
    {argumentValues : List Value}
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (related : allocation.ArgumentsRelation arguments argumentValues)
    (casted :
      ArgumentsCasted program runtime memory
        (callee.lowered.function.parameters.map Prod.snd) argumentValues) :
    ∃ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
      (entryTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
      (entryMemory : Memory.State) (entryAllocation : BlockAllocation),
      ClightSemantics.FunctionEntry1 (clightModel program runtime) (allocator program runtime)
          callee.lowered.function argumentValues memory entryLocals entryTemps entryMemory ∧
        memory.PreservesExistingBlocks entryMemory ∧
        (∀ {block : Block}, LocalBlock entryLocals block →
          memory.nextBlock.toNat ≤ block.toNat) ∧
        allocation.Extends entryAllocation ∧
        Nonempty
          (LocatedRoot program runtime projectionIds callee.directContext
            callee.lowered .stop entryLocals entryTemps entryAllocation entryMemory JoinEnv.empty
            entryState callee.code callee.placement) :=
  callee.locatedRootAt .stop bound relation related casted

/-- Every source address of a world extending the caller's world avoids the caller's `reserved`
blocks, which are valid in the caller's memory: an address of the caller's world keeps its block,
and one allocated since has a block at or beyond the caller's frontier
(`BlockAllocation.Extends.avoids`). -/
theorem AllocationStateRelation.avoidsReserved_of_extends
    {projectionIds : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {allocation finalAllocation : BlockAllocation} {state : Runtime.State} {memory : Memory.State}
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (reservedValid : ∀ block, reserved block → memory.validBlock block)
    (callerExtension : allocation.Extends finalAllocation) :
    finalAllocation.embedding.Avoids reserved :=
  callerExtension.avoids relation.avoidsReserved fun block isReserved => by
    rw [← relation.targetNext_eq]
    exact reservedValid block isReserved

/-- The frame `Source.Model.enter state` has no locals, so every context types it. -/
theorem SourceStateTyped.enter (directContext : Direct.Context)
    (state : Runtime.State) :
    SourceStateTyped directContext (Source.Model.enter state) := by
  intro localId sourceValue read
  simp [Source.Model.enter, Runtime.State.read] at read

/-- Binding parameters whose locals `directContext` types at their LCNF types to arguments of
those types (`ParametersTyped`) keeps a source state typed. -/
theorem SourceStateTyped.of_bindParams
    {directContext : Direct.Context} {primitives : Runtime.Primitives} :
    ∀ {parameters : List (Param .impure)} {arguments : List Runtime.Value}
      {state boundState : Runtime.State},
      (∀ parameter ∈ parameters,
        directContext.localType parameter.fvarId = some parameter.type) →
      ParametersTyped parameters arguments →
      SourceStateTyped directContext state →
      bindParams (Runtime.model primitives) parameters arguments state = some boundState →
      SourceStateTyped directContext boundState
  | _, _, _, _, _, .nil, typed, bound => by
      cases Option.some.inj bound
      exact typed
  | parameter :: _, _ :: _, _, _, types, .cons head tail, typed, bound =>
      of_bindParams (fun other member => types other (List.mem_cons_of_mem parameter member))
        tail (typed.write (types parameter List.mem_cons_self) head) bound

/-- `CountsReady` reaches the entry of a call: binding the parameters in the frame
`Source.Model.enter state` keeps the heap (`Runtime.State.heap_next_of_bindParams`), and the
counts survive a world extending the caller's and a memory preserving every existing block
(`CountsReady.preserveTarget`). -/
theorem CountsReady.of_bindParams
    {projectionIds : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {primitives : Runtime.Primitives} {parameters : List (Param .impure)}
    {arguments : List Runtime.Value} {headroom : Nat}
    {allocation entryAllocation : BlockAllocation} {state entryState : Runtime.State}
    {memory entryMemory : Memory.State}
    (counts : CountsReady headroom allocation state memory)
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (bound :
      bindParams (Runtime.model primitives) parameters arguments (Source.Model.enter state) =
        some entryState)
    (extension : allocation.Extends entryAllocation)
    (preservation : memory.PreservesExistingBlocks entryMemory) :
    CountsReady headroom entryAllocation entryState entryMemory :=
  fun address object lookup =>
    counts.preserveTarget relation extension preservation address object
      (by rw [(Runtime.State.heap_next_of_bindParams bound).1] at lookup; exact lookup)

/--
`callee.BodyRecursiveWith projectionIds primitives ready fact resultRelation result bodyState`:
for every entry locals `entryLocals` allocated by the function entry of `callee.lowered.function`
(`FunctionEntry1LocalAllocation`), root world `rootAllocation`, `reserved` blocks and root memory
`rootMemory`, under the root premises on them (the `reserved` blocks are valid in `rootMemory`,
`rootAllocation` avoids them, the frontier of `rootMemory` is at most the target frontier of
`rootAllocation`, and no entry local has a `reserved` block), from every located entry of
`callee.code` called with `stop` whose world, source state and target memory satisfy `ready`, with
a source state that satisfies `fact` and is typed by `callee.directContext`, a world that
`rootAllocation` extends and a memory that preserves the `reserved` blocks of `rootMemory`, every
source run of the body to `.returned result bodyState` has a recursive simulation whose result
relation is `FramedResultRelation reserved rootMemory callee.declaration.type
(resultRelation entryLocals rootAllocation)` pinned to that result.

It is the body premise of `ClightCallRun.of_framedLocatedRecursiveOn` (`FramedLocatedRecursiveOn`,
with `ready` true and `fact` the invariant), of `EntryCountedCallRun.of_countedFramedLocatedRecursive`
(`CountedFramedLocatedRecursive`, with `ready` the counts `CountsReady headroom`) and of
`CountedClightCallReturn.of_countedReturnRecursive` (`CountedReturnRecursive`, with the result
relation `CountedResultRelation`), with the premises in the order of `CountedLocatedRecursiveWith`.
-/
def GeneratedCallee.BodyRecursiveWith
    {program : CheckedProgram} {runtime : Runtime.Interface}
    (callee : GeneratedCallee program runtime)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : Runtime.Primitives)
    (ready : BlockAllocation → Runtime.State → Memory.State → Prop)
    (fact : Runtime.State → Prop)
    (resultRelation :
      ClightSemantics.LocalEnvironment (clightModel program runtime) → BlockAllocation →
        ExecResult (Runtime.model primitives) →
          ClightSemantics.State (clightModel program runtime) → Prop)
    (result : Runtime.Value) (bodyState : Runtime.State) : Prop :=
  ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)),
    ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
        callee.lowered.function entryLocals →
    ∀ (rootAllocation : BlockAllocation) (reserved : Block → Prop) (rootMemory : Memory.State),
      (∀ block, reserved block → rootMemory.validBlock block) →
      rootAllocation.embedding.Avoids reserved →
      rootMemory.nextBlock.toNat ≤ rootAllocation.targetNext.toNat →
      (∀ {identifier block type}, entryLocals identifier = some (block, type) → ¬ reserved block) →
      ∀ {loweringState : ToClight.State}
        {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
        {allocation : BlockAllocation} {targetMemory : Memory.State} {sourceState : Runtime.State},
        LocatedEntryRelation program runtime projectionIds callee.directContext
            callee.lowered.function callee.lowered.stringTable .stop loweringState entryLocals
            targetTemps allocation targetMemory JoinEnv.empty sourceState callee.code [] →
        ready allocation sourceState targetMemory →
        fact sourceState →
        SourceStateTyped callee.directContext sourceState →
        rootAllocation.Extends allocation →
        rootMemory.PreservesReservedBlocks reserved targetMemory →
        Exec (Runtime.model primitives) JoinEnv.empty sourceState callee.code
            (.returned result bodyState) →
        Nonempty
          (RecursiveSimulation.RecursiveBasicBlockSimulation
            (PinnedResultRelation
              (FramedResultRelation reserved rootMemory callee.declaration.type
                (resultRelation entryLocals rootAllocation))
              (.returned result bodyState))
            callee.directContext LP64ClightContext.context loweringState
            (Clight1FunctionEntry program runtime) callee.lowered.function .stop entryLocals
            targetTemps targetMemory JoinEnv.empty sourceState callee.code
            (.returned result bodyState) [])

/--
**The call of a generated function with continuation `stop`, from its body simulation.**

Let `callee` be a generated function whose body `callee.code` satisfies
`callee.BodyRecursiveWith projectionIds primitives ready fact resultRelation result bodyState`,
where every Clight state that `resultRelation entryLocals rootAllocation` relates to
`.returned result bodyState` is a return to `stop` in a final world extending `rootAllocation`
in which `AllocationStateRelation` relates `bodyState` to the final memory at the blocks of
`entryLocals`, `final` holds of the final world and memory, and the returned value is related to
`result` (`returned`). When `bindParams` binds the parameters of `callee.declaration` to
`arguments` in the frame `Source.Model.enter state`, giving a source state typed by the body's
context that satisfies `fact`, and the body runs from it to `result` in `bodyState`, then for
every `reserved` blocks, caller world `allocation` and memory `memory` with
`AllocationStateRelation` between `state` and `memory` in `allocation`, such that `ready` holds at
the entry state for every world extending `allocation` and every memory preserving the blocks of
`memory`, with every `reserved` block valid in `memory` and argument values related to `arguments`
in `allocation` and fixed by the cast to the parameter types of `callee.lowered.function`, the call
of `callee.lowered.function` with continuation `stop` steps to a return to `stop` in a memory that
keeps the `reserved` blocks of `memory`, in a world extending `allocation` in which
`AllocationStateRelation` relates `Source.Model.leave state bodyState` to the final memory and
`final` holds, with the returned value related to `result`, and `result` has the generated type
`callee.declaration.type`.

The proof enters the callee (`GeneratedCallee.locatedRoot`), takes the body certificate of
the located root (`LocatedRoot.body_of_located`) and its internal execution
(`BodyCertificate.internalExecution`), and leaves the callee's frame
(`AllocationStateRelation.leave`).
-/
theorem GeneratedCallee.returning_of_bodyRecursiveWith
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (callee : GeneratedCallee program runtime)
    {primitives : Runtime.Primitives}
    {ready : BlockAllocation → Runtime.State → Memory.State → Prop}
    {fact : Runtime.State → Prop}
    {resultRelation :
      ClightSemantics.LocalEnvironment (clightModel program runtime) → BlockAllocation →
        ExecResult (Runtime.model primitives) →
          ClightSemantics.State (clightModel program runtime) → Prop}
    {final : BlockAllocation → Memory.State → Prop}
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (recursive :
      callee.BodyRecursiveWith projectionIds primitives ready fact resultRelation result bodyState)
    (returned :
      ∀ entryLocals rootAllocation target,
        resultRelation entryLocals rootAllocation (.returned result bodyState) target →
          ∃ resultValue finalMemory finalAllocation,
            target = .returning resultValue .stop finalMemory ∧
              rootAllocation.Extends finalAllocation ∧
              AllocationStateRelation projectionIds (LocalBlock entryLocals) finalAllocation
                bodyState finalMemory ∧
              final finalAllocation finalMemory ∧
              finalAllocation.ValueRelation result resultValue)
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (entryFact : fact entryState)
    (execution :
      Exec (Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState)) :
    ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State)
      (argumentValues : List Value),
      AllocationStateRelation projectionIds reserved allocation state memory →
      (∀ entryAllocation entryMemory, allocation.Extends entryAllocation →
        memory.PreservesExistingBlocks entryMemory → ready entryAllocation entryState entryMemory) →
      (∀ block, reserved block → memory.validBlock block) →
      allocation.ArgumentsRelation arguments argumentValues →
      ArgumentsCasted program runtime memory (callee.lowered.function.parameters.map Prod.snd)
        argumentValues →
      ∃ resultValue finalMemory finalAllocation traces,
        ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.calling (.internal callee.lowered.function) argumentValues .stop memory) traces
          (.returning resultValue .stop finalMemory) ∧
        allocation.Extends finalAllocation ∧
        memory.PreservesReservedBlocks reserved finalMemory ∧
        AllocationStateRelation projectionIds reserved finalAllocation
          (Source.Model.leave state bodyState) finalMemory ∧
        final finalAllocation finalMemory ∧
        finalAllocation.ValueRelation result resultValue ∧
        GeneratedValueType result callee.declaration.type := by
  intro reserved allocation memory argumentValues relation entryReady reservedValid related casted
  obtain ⟨entryLocals, entryTemps, entryMemory, entryAllocation, entry, preservation, fresh,
      entryExtension, ⟨root⟩⟩ :=
    callee.locatedRoot bound relation related casted
  obtain ⟨certificate⟩ :=
    root.body_of_located callee.joinPoints fun located =>
      recursive entryLocals ⟨allocator program runtime, _, _, entryTemps, entryMemory, entry⟩
        entryAllocation reserved memory reservedValid
        (relation.avoidsReserved_of_extends reservedValid entryExtension)
        (by
          rw [relation.targetNext_eq]
          exact BlockEmbedding.Extends.targetBound entryExtension)
        (fun lookup isReserved =>
          Nat.lt_irrefl _
            (Nat.lt_of_lt_of_le (reservedValid _ isReserved) (fresh ⟨_, _, lookup⟩)))
        located (entryReady _ _ entryExtension preservation) entryFact typed
        (BlockAllocation.Extends.refl _) (preservation.preservesReservedBlocks reservedValid)
        execution
  obtain ⟨traces, steps⟩ := certificate.internalExecution callee.outerEmpty entry
  obtain ⟨resultRelated, frame, resultTyped⟩ := certificate.resultRelated
  obtain ⟨resultValue, finalMemory, finalAllocation, target_eq, extension, finalRelation, holds,
      valueRelated⟩ := returned _ _ _ resultRelated
  rw [target_eq] at steps
  have callerExtension : allocation.Extends finalAllocation := entryExtension.trans extension
  exact
    ⟨resultValue, finalMemory, finalAllocation, _, steps, callerExtension,
      frame _ _ _ target_eq,
      AllocationStateRelation.leave
        { finalRelation with
          avoidsReserved := relation.avoidsReserved_of_extends reservedValid callerExtension }
        state,
      holds, valueRelated, resultTyped _ _ rfl⟩

/--
**The call of a generated function from every caller frame, from its body simulation.**

`GeneratedCallee.returning_of_bodyRecursiveWith` at the result relation `ResultRelation` of a
return to `stop`, rebased onto every caller frame (`Steps.callReturn`): let `callee` be a
generated function whose body `callee.code` satisfies
`callee.BodyRecursiveWith projectionIds primitives ready fact (ResultRelation … .stop) result
bodyState`. When `bindParams` binds the parameters of `callee.declaration` to `arguments` in the
frame `Source.Model.enter state`, giving a source state typed by the body's context that satisfies
`fact`, and the body runs from it to `result` in `bodyState`, then for every `reserved` blocks,
caller world `allocation`, memory `memory`, argument values and caller frame, with
`AllocationStateRelation` between `state` and `memory` in `allocation`, such that `ready` holds at
the entry state for every world extending `allocation` and every memory preserving the blocks of
`memory`, with every `reserved` block valid in `memory` and argument values related to `arguments`
in `allocation` and fixed by the cast to the parameter types of `callee.lowered.function`, the call
of `callee.lowered.function` steps from the calling state to the caller's frame with the result in
the temporary, in a memory that keeps the `reserved` blocks of `memory`, in a world extending
`allocation` in which `AllocationStateRelation` relates `Source.Model.leave state bodyState` to the
final memory, with the returned value related to `result`, and `result` has the generated type
`callee.declaration.type`.
-/
theorem GeneratedCallee.callRun_of_bodyRecursiveWith
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (callee : GeneratedCallee program runtime)
    {primitives : Runtime.Primitives}
    {ready : BlockAllocation → Runtime.State → Memory.State → Prop}
    {fact : Runtime.State → Prop}
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (recursive :
      callee.BodyRecursiveWith projectionIds primitives ready fact
        (ResultRelation program runtime primitives projectionIds .stop) result bodyState)
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (entryFact : fact entryState)
    (execution :
      Exec (Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState)) :
    ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State)
      (argumentValues : List Value) (caller : Clight.Function)
      (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
      (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
      (continuation : ClightSemantics.Continuation (clightModel program runtime))
      (temporary : Clight.Ident),
      AllocationStateRelation projectionIds reserved allocation state memory →
      (∀ entryAllocation entryMemory, allocation.Extends entryAllocation →
        memory.PreservesExistingBlocks entryMemory → ready entryAllocation entryState entryMemory) →
      (∀ block, reserved block → memory.validBlock block) →
      allocation.ArgumentsRelation arguments argumentValues →
      ArgumentsCasted program runtime memory (callee.lowered.function.parameters.map Prod.snd)
        argumentValues →
      ∃ resultValue finalMemory finalAllocation traces,
        ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.calling (.internal callee.lowered.function) argumentValues
            (.call (some temporary) caller callerLocals callerTemps continuation) memory)
          traces
          (.executing caller .skip continuation callerLocals
            (callerTemps.set temporary resultValue) finalMemory) ∧
        allocation.Extends finalAllocation ∧
        memory.PreservesReservedBlocks reserved finalMemory ∧
        AllocationStateRelation projectionIds reserved finalAllocation
          (Source.Model.leave state bodyState) finalMemory ∧
        finalAllocation.ValueRelation result resultValue ∧
        GeneratedValueType result callee.declaration.type := by
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary relation entryReady reservedValid related casted
  obtain ⟨resultValue, finalMemory, finalAllocation, _, steps, extension, frame, finalRelation, -,
      valueRelated, resultTyped⟩ :=
    callee.returning_of_bodyRecursiveWith (final := fun _ _ => True) recursive
      (fun _ _ target resultRelated => by
        cases target with
        | returning resultValue returnContinuation finalMemory =>
            obtain ⟨rfl, finalAllocation, extension, finalRelation, valueRelated⟩ := resultRelated
            exact
              ⟨resultValue, finalMemory, finalAllocation, rfl, extension, finalRelation, trivial,
                valueRelated⟩
        | _ => cases resultRelated)
      bound typed entryFact execution reserved allocation memory argumentValues relation
      entryReady reservedValid related casted
  exact
    ⟨resultValue, finalMemory, finalAllocation, _,
      steps.callReturn (some temporary) caller callerLocals callerTemps continuation, extension,
      frame, finalRelation, valueRelated, resultTyped⟩

/--
**The internal call of a generated function at one caller world, whose body simulation keeps a
part `kept` of the caller's blocks.**

Let `callee` be a generated function, and let `reserved`, `allocation` and `memory` be the reserved
blocks, world and memory of one caller, with `AllocationStateRelation` between the source state
`state` and `memory` in `allocation`, every `reserved` block valid in `memory`, and argument values
related to `arguments` in `allocation` and fixed by the cast to the parameter types of
`callee.lowered.function`. Suppose the body `callee.code` has a located recursive simulation
called with `stop` on the source states that satisfy `invariant` (`LocatedRecursiveWith`) at the
roots of this caller only: for every entry locals allocated by the function entry and every root
world extending `allocation`, at the root frame `⟨reserved, memory, callee.declaration.type⟩`, of
the source run to `.returned result bodyState`, with the result relation at the root frame
`⟨kept, memory, callee.declaration.type⟩` of a set `kept` of blocks. When `bindParams` binds the
parameters of `callee.declaration` to `arguments` in the frame `Source.Model.enter state`, giving
a source state typed by the body's context that satisfies `invariant`, and the body runs from it
to `result` in `bodyState`, then the call of `callee.lowered.function` steps from the calling
state to the caller's frame with the result in the temporary, in a memory that keeps the `kept`
blocks of `memory`, in a world extending `allocation` in which `AllocationStateRelation` relates
`Source.Model.leave state bodyState` to the final memory at `reserved`, with the returned value
related to `result`, and `result` has the generated type `callee.declaration.type`.

At `kept := reserved` it is `GeneratedCallee.callRun_at`. The body of a once read of a cold cell
keeps the caller's blocks outside the slot and the cell of the read, which it writes
(`LocatedRecursiveWith.onceColdReadLet`, `Closing.Input.CalleeEntryReady.onceColdCallRefines`).
-/
theorem GeneratedCallee.callRun_kept
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (callee : GeneratedCallee program runtime)
    {primitives : LeanCodegen.Runtime.Primitives}
    {invariant : LeanCodegen.Runtime.State → Prop}
    {arguments : List LeanCodegen.Runtime.Value}
    {state entryState bodyState : LeanCodegen.Runtime.State}
    {result : LeanCodegen.Runtime.Value}
    {reserved kept : Block → Prop} {allocation : BlockAllocation} {memory : Memory.State}
    {argumentValues : List Value} (caller : Clight.Function)
    (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (continuation : ClightSemantics.Continuation (clightModel program runtime))
    (temporary : Clight.Ident)
    (recursive :
      ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)),
        ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
            callee.lowered.function entryLocals →
        ∀ (rootAllocation : BlockAllocation), allocation.Extends rootAllocation →
          LocatedRecursiveWith (some ⟨reserved, memory, callee.declaration.type⟩)
            (some invariant) program runtime primitives projectionIds callee.directContext
            callee.lowered .stop .stop entryLocals rootAllocation JoinEnv.empty
            (.returned result bodyState)
            (RootFrame.resultRelation (some ⟨kept, memory, callee.declaration.type⟩)
              (ResultRelation program runtime primitives projectionIds
                (ClightSemantics.Continuation.stop).callContinuation entryLocals rootAllocation))
            callee.code)
    (bound :
      bindParams (LeanCodegen.Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (entryInvariant : invariant entryState)
    (execution :
      Exec (LeanCodegen.Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState))
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (reservedValid : ∀ block, reserved block → memory.validBlock block)
    (related : allocation.ArgumentsRelation arguments argumentValues)
    (casted :
      ArgumentsCasted program runtime memory (callee.lowered.function.parameters.map Prod.snd)
        argumentValues) :
    ∃ resultValue finalMemory finalAllocation traces,
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.calling (.internal callee.lowered.function) argumentValues
          (.call (some temporary) caller callerLocals callerTemps continuation) memory)
        traces
        (.executing caller .skip continuation callerLocals
          (callerTemps.set temporary resultValue) finalMemory) ∧
      allocation.Extends finalAllocation ∧
      memory.PreservesReservedBlocks kept finalMemory ∧
      AllocationStateRelation projectionIds reserved finalAllocation
        (Source.Model.leave state bodyState) finalMemory ∧
      finalAllocation.ValueRelation result resultValue ∧
      GeneratedValueType result callee.declaration.type := by
  obtain ⟨entryLocals, entryTemps, entryMemory, entryAllocation, entry, preservation, fresh,
      entryExtension, ⟨root⟩⟩ :=
    callee.locatedRoot bound relation related casted
  obtain ⟨certificate⟩ :=
    root.body_of_located callee.joinPoints fun located =>
      (recursive entryLocals
        ⟨allocator program runtime, _, _, entryTemps, entryMemory, entry⟩
        entryAllocation entryExtension).elim
        ⟨reservedValid,
          relation.avoidsReserved_of_extends reservedValid entryExtension,
          by
            rw [relation.targetNext_eq]
            exact BlockEmbedding.Extends.targetBound entryExtension,
          fun lookup isReserved =>
            Nat.lt_irrefl _
              (Nat.lt_of_lt_of_le (reservedValid _ isReserved) (fresh ⟨_, _, lookup⟩))⟩
        located typed entryInvariant (BlockAllocation.Extends.refl _)
        (preservation.preservesReservedBlocks reservedValid)
        execution
  obtain ⟨traces, steps⟩ := certificate.internalExecution callee.outerEmpty entry
  have resultRelated := certificate.resultRelated
  generalize certificate.recursive.simulation.targetState = target at steps resultRelated
  cases target with
  | returning resultValue returnContinuation finalMemory =>
      obtain ⟨⟨continuation_eq, finalAllocation, extension, final, valueRelated⟩, frame, typed⟩ :=
        resultRelated
      simp only [ClightSemantics.Continuation.callContinuation] at continuation_eq
      subst continuation_eq
      have callerExtension : allocation.Extends finalAllocation := entryExtension.trans extension
      exact
        ⟨resultValue, finalMemory, finalAllocation, _,
          steps.callReturn (some temporary) caller callerLocals callerTemps continuation,
          callerExtension, frame _ _ _ rfl,
          AllocationStateRelation.leave
            { final with
              avoidsReserved := relation.avoidsReserved_of_extends reservedValid callerExtension }
            state,
          valueRelated, typed _ _ rfl⟩
  | _ =>
      obtain ⟨impossible, -⟩ := resultRelated
      cases impossible

/--
**The internal call of a generated function at one caller world.** `GeneratedCallee.callRun_kept`
at `kept := reserved`: when the body `callee.code` has a framed located recursive simulation called
with `stop` on the source states that satisfy `invariant` (`FramedLocatedRecursiveOn`) at the roots
of this caller only, the call of `callee.lowered.function` steps back to the caller's frame in a
memory that keeps the `reserved` blocks of `memory`: the conclusion of `ClightCallRun` at this
caller.

It generalizes `ClightCallRun.of_framedLocatedRecursiveOn`, whose simulation holds at every root,
to a simulation at the roots of one caller; that theorem is its corollary.
-/
theorem GeneratedCallee.callRun_at
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (callee : GeneratedCallee program runtime)
    {primitives : LeanCodegen.Runtime.Primitives}
    {invariant : LeanCodegen.Runtime.State → Prop}
    {arguments : List LeanCodegen.Runtime.Value}
    {state entryState bodyState : LeanCodegen.Runtime.State}
    {result : LeanCodegen.Runtime.Value}
    {reserved : Block → Prop} {allocation : BlockAllocation} {memory : Memory.State}
    {argumentValues : List Value} (caller : Clight.Function)
    (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (continuation : ClightSemantics.Continuation (clightModel program runtime))
    (temporary : Clight.Ident)
    (recursive :
      ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)),
        ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
            callee.lowered.function entryLocals →
        ∀ (rootAllocation : BlockAllocation), allocation.Extends rootAllocation →
          FramedLocatedRecursiveOn invariant program runtime primitives projectionIds
            callee.directContext callee.lowered .stop .stop entryLocals rootAllocation reserved
            memory callee.declaration.type JoinEnv.empty (.returned result bodyState)
            callee.code)
    (bound :
      bindParams (LeanCodegen.Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (entryInvariant : invariant entryState)
    (execution :
      Exec (LeanCodegen.Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState))
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (reservedValid : ∀ block, reserved block → memory.validBlock block)
    (related : allocation.ArgumentsRelation arguments argumentValues)
    (casted :
      ArgumentsCasted program runtime memory (callee.lowered.function.parameters.map Prod.snd)
        argumentValues) :
    ∃ resultValue finalMemory finalAllocation traces,
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.calling (.internal callee.lowered.function) argumentValues
          (.call (some temporary) caller callerLocals callerTemps continuation) memory)
        traces
        (.executing caller .skip continuation callerLocals
          (callerTemps.set temporary resultValue) finalMemory) ∧
      allocation.Extends finalAllocation ∧
      memory.PreservesReservedBlocks reserved finalMemory ∧
      AllocationStateRelation projectionIds reserved finalAllocation
        (Source.Model.leave state bodyState) finalMemory ∧
      finalAllocation.ValueRelation result resultValue ∧
      GeneratedValueType result callee.declaration.type :=
  callee.callRun_kept (kept := reserved) caller callerLocals callerTemps continuation temporary
    recursive bound typed entryInvariant execution relation reservedValid related casted

/--
**The internal call of a generated function whose body simulation keeps the caller's blocks,
on the source states of an invariant.**

Let `callee` be a generated function whose body `callee.code` has a framed located recursive
simulation called with `stop` on the source states that satisfy `invariant`
(`FramedLocatedRecursiveOn`), for every entry locals allocated by the function entry of
`callee.lowered.function` (`FunctionEntry1LocalAllocation`), root world, `reserved` blocks and
root memory, of the source run to `.returned result bodyState`, with returned values of the
declaration's result type. When `bindParams` binds the parameters of `callee.declaration` to
`arguments` in the frame `Source.Model.enter state`, giving a source state typed by the body's
context that satisfies `invariant`, and the body runs from it to `result` in `bodyState`, the
Clight function `callee.lowered.function` has a `ClightCallRun` from `state` to
`Source.Model.leave state bodyState` with `result`, which has the generated type
`callee.declaration.type`. It is `GeneratedCallee.callRun_at` at every caller world.
-/
theorem ClightCallRun.of_framedLocatedRecursiveOn
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (callee : GeneratedCallee program runtime)
    {primitives : Runtime.Primitives}
    {invariant : Runtime.State → Prop}
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (recursive :
      ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)),
        ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
            callee.lowered.function entryLocals →
        ∀ (rootAllocation : BlockAllocation) (reserved : Block → Prop) (rootMemory : Memory.State),
          FramedLocatedRecursiveOn invariant program runtime primitives projectionIds
            callee.directContext callee.lowered .stop .stop entryLocals rootAllocation reserved
            rootMemory callee.declaration.type JoinEnv.empty (.returned result bodyState)
            callee.code)
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (entryInvariant : invariant entryState)
    (execution :
      Exec (Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState)) :
    ClightCallRun program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) arguments state
      (Source.Model.leave state bodyState) result :=
  fun reserved _ memory _ caller callerLocals callerTemps continuation temporary relation =>
    callee.callRun_at caller callerLocals callerTemps continuation temporary
      (fun entryLocals allocated rootAllocation _ =>
        recursive entryLocals allocated rootAllocation reserved memory)
      bound typed entryInvariant execution relation

/--
**The internal call of a generated function whose body simulation keeps the caller's blocks.**

Let `callee` be a generated function whose body `callee.code` has a framed located recursive
simulation called with `stop` (`FramedLocatedRecursive`), for every entry locals, root world,
`reserved` blocks and root memory, of the source run to `.returned result bodyState`, with returned
values of the declaration's result type. When `bindParams` binds the parameters of
`callee.declaration` to `arguments` in the frame `Source.Model.enter state`, giving a source state
typed by the body's context, and the body runs from it to `result` in `bodyState`, the Clight
function `callee.lowered.function` has a `ClightCallRun` from `state` to
`Source.Model.leave state bodyState` with `result`, which has the generated type
`callee.declaration.type`. The body may call functions and allocate: the frame of the call comes
from the simulation.
-/
theorem ClightCallRun.of_framedLocatedRecursive
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (callee : GeneratedCallee program runtime)
    {primitives : Runtime.Primitives}
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (recursive :
      ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
        (rootAllocation : BlockAllocation) (reserved : Block → Prop) (rootMemory : Memory.State),
        FramedLocatedRecursive program runtime primitives projectionIds callee.directContext
          callee.lowered .stop .stop entryLocals rootAllocation reserved rootMemory
          callee.declaration.type JoinEnv.empty (.returned result bodyState) callee.code)
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (execution :
      Exec (Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState)) :
    ClightCallRun program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) arguments state
      (Source.Model.leave state bodyState) result :=
  ClightCallRun.of_framedLocatedRecursiveOn (invariant := fun _ => True) callee
    (fun entryLocals _ rootAllocation reserved rootMemory =>
      (recursive entryLocals rootAllocation reserved rootMemory).on _)
    bound typed trivial execution

/--
A declaration `declaration` of the module `P`, compiled to a generated function of `functions`:
its `GeneratedCallee` `callee`, whose declaration is `declaration` and whose lowered function is
the one `functions` maps `declaration.name` to, and the framed located recursive simulation of its
body called with `stop` (`FramedLocatedRecursive`) at the declaration's result type for every
terminating source run, over the
primitives whose calls are any relation `R` contained in the closed calls of `P` whose calls
refine (`CallsRefine P functions R`). The calls of the body to declarations of `P` are answered by
`R`, so the simulation of a calling body takes the `ClightCallRun` of each callee from
`CallsRefine` (`LocatedRecursiveWith.callLet`), and the knot (`bodiesRefine_of_moduleCallees`,
`moduleCallRun_of_closedCall`) supplies it.
-/
structure ModuleCallee (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (P : List (Decl .impure))
    (primitives : Runtime.Primitives) (functions : Name → Option Clight.Function)
    (declaration : Decl .impure) : Type where
  callee : GeneratedCallee program runtime
  declaration_eq : callee.declaration = declaration
  functionLookup : functions declaration.name = some callee.lowered.function
  recursive :
    ∀ R : Source.CallRel (Runtime.model primitives),
      (∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result) →
      CallsRefine program runtime projectionIds P functions R →
      ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
        (rootAllocation : BlockAllocation) (reserved : Block → Prop) (rootMemory : Memory.State)
        (result : Runtime.Value) (bodyState : Runtime.State),
        FramedLocatedRecursive program runtime { primitives with call := R } projectionIds
          callee.directContext callee.lowered .stop .stop entryLocals rootAllocation reserved rootMemory
          declaration.type JoinEnv.empty (.returned result bodyState) callee.code

/--
**The module theorem.** If every declaration of the module `P` is a `ModuleCallee` of
`functions`, the bodies of `P` refine (`BodiesRefine`): every terminating run of a body under a
call relation `R` contained in the closed calls of `P` whose calls refine, entered with arguments
of the parameter types, is a `ClightCallRun` of the declaration's lowered function whose result has
the declaration's result type. With
`callsRefine_closeCalls` this gives `CallsRefine` for the closed calls of `P`.
-/
theorem bodiesRefine_of_moduleCallees
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    (callees : ∀ d ∈ P, ModuleCallee program runtime projectionIds P primitives functions d) :
    BodiesRefine program runtime projectionIds P primitives functions := by
  intro R closed refined d member body value function mapped arguments state entryState result
    bodyState typed bound execution
  obtain ⟨callee, rfl, functionLookup, recursive⟩ := callees d member
  cases Option.some.inj (functionLookup.symm.trans mapped)
  cases value.symm.trans callee.value
  have entryTyped : SourceStateTyped callee.directContext entryState :=
    SourceStateTyped.of_bindParams callee.parameterTypes typed
      (SourceStateTyped.enter callee.directContext state) bound
  have boundWithCall :
      bindParams (Runtime.model { primitives with call := R })
          callee.declaration.params.toList arguments (Source.Model.enter state) =
        some entryState :=
    (Source.bindParams_withCall (rt := Runtime.model primitives) R _ _ _).trans bound
  exact ClightCallRun.of_framedLocatedRecursive callee
    (primitives := { primitives with call := R })
    (fun entryLocals rootAllocation reserved rootMemory =>
      recursive R closed refined entryLocals rootAllocation reserved rootMemory result bodyState)
    boundWithCall entryTyped execution

end LeanCodegen.CompCert.V318.Concrete.Runtime

/- Realized here, once, for the modules that use them (each would otherwise realize its own copy): the equation
lemmas of the definitions below (`eq_<n>`, with the `else_eq` lemmas of their `_sparseCasesOn_<n>` definitions) and
the `eq_def` lemmas below. -/
attribute [local simp] LeanCodegen.EmitC.Simulation.ParameterVariableData.clightParameters
  LeanCodegen.EmitC.Simulation.ParameterVariableData.clightParameters.eq_def
