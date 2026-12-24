/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Jump.Edge
import CertiLean.Simulation.SelfTail.Edge
import CertiLean.Simulation.Concrete.StraightLine

/-!
# The located step of a self tail call

`Direct.isTailCall` selects `let r := f args; return r` when `f` is the function being emitted.
The emitter turns it into assignments of the changed non-`void` parameters followed by
`goto _start`, in the same Clight frame. This module gives that block's simulation at one located
entry for any result relation, `LocatedEntryRelation.selfTailSimulation`, and its
located step at every root frame, invariant, list of entry premises and result relation,
`LocatedRecursiveWith.selfTailLetWith` (`LocatedRecursiveWith.selfTailLet` at no entry premise and
the result relation of the frame).

* The assignments run as the jump arguments of `allocationJumpArguments`. Their destinations
  are the C parameters of the current function (`AllocationJumpDestination.ofFunctionParameter`).
* The emitted assignment list is the list `refinedJumpAssignments` executed there
  (`filterMapM_emitTailAssignment_eq`), when the emitter took the branch without temporaries
  (`SelfTailSite.noOverwrite`).
* After the `goto`, the body restarts at `_start` from the rebound frame. The restart is the
  hypothesis `restart` (`SelfTailRestartWith`), a statement about the source call of the current
  function from any target frame after the assignments that `SelfTailAssigned` describes, of
  which the jump arguments give one (`AllocationJumpArgumentsResult.toSelfTailAssigned`).
  `SelfTailFunction.recursiveUnder` discharges it by induction on the closed calls of the module.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-! ## The assigned parameters -/

/-- The parameter and argument pairs of a self tail call whose parameter is not `void`, the
pairs `TailCallEmission.pairs` of the emitter. -/
def selfTailNonvoidPairs (directContext : Direct.Context) (argumentArray : Array (Arg .impure)) :
    List (Param .impure × Arg .impure) :=
  (directContext.currentParameters.toList.zip argumentArray.toList).filter
    fun (parameter, _) => !parameter.type.isVoid

/-- The pairs of a self tail call that the emitter assigns: the non-`void` parameters whose
argument is not the parameter itself. -/
def selfTailAssignedPairs (directContext : Direct.Context) (argumentArray : Array (Arg .impure)) :
    List (Param .impure × Arg .impure) :=
  (selfTailNonvoidPairs directContext argumentArray).filter
    fun (parameter, argument) => !Direct.parameterEqualsArgument parameter argument

/-- At every `void` parameter of the current function, the self tail call with the arguments
`argumentArray` passes the erased argument, and the type of the parameter is emitted as a Lean
object pointer. The emitter assigns no C parameter at a `void` parameter; the source call binds
it to the erased value, which has the generated type of the parameter. -/
def SelfTailVoidErased (directContext : Direct.Context) (argumentArray : Array (Arg .impure)) :
    Prop :=
  ∀ pair ∈ directContext.currentParameters.toList.zip argumentArray.toList,
    pair.1.type.isVoid = true →
      pair.2 = .erased ∧ Direct.ofImpureType pair.1.type = .ok Surface.CType.leanObjectPointer

/-- Whether every `void` parameter of the current function takes the erased argument in the self
tail call with the arguments `argumentArray`, at a type emitted as a Lean object pointer
(`SelfTailVoidErased`): one pass over the parameters. -/
def selfTailVoidErasedCheck (directContext : Direct.Context)
    (argumentArray : Array (Arg .impure)) : Bool :=
  (directContext.currentParameters.toList.zip argumentArray.toList).all fun pair =>
    !pair.1.type.isVoid ||
      ((pair.2 matches .erased) &&
        decide (Direct.ofImpureType? pair.1.type = some Surface.CType.leanObjectPointer))

/-- `selfTailVoidErasedCheck` decides `SelfTailVoidErased`. -/
theorem selfTailVoidErased_of_check {directContext : Direct.Context}
    {argumentArray : Array (Arg .impure)}
    (checked : selfTailVoidErasedCheck directContext argumentArray = true) :
    SelfTailVoidErased directContext argumentArray := by
  intro pair member isVoid
  have kept := List.all_eq_true.mp checked pair member
  rw [isVoid, Bool.not_true, Bool.false_or, Bool.and_eq_true] at kept
  obtain ⟨erased, emitted⟩ := kept
  refine ⟨?_, ?_⟩
  · obtain ⟨parameter, argument⟩ := pair
    cases argument with
    | erased => rfl
    | fvar _ => simp at erased
    | type _ impure => cases impure
  · rw [Direct.ofImpureType, of_decide_eq_true emitted]

/-- A filter of a list of pairs keeps the source evaluation of the second components, with the
filtered value list. -/
theorem evalArgs_filter_map_snd {rt : RuntimeModel} {sourceState : rt.State}
    (keep : Param .impure × Arg .impure → Bool) :
    ∀ {pairs : List (Param .impure × Arg .impure)} {values : List rt.Value},
      EvalArgs rt sourceState (pairs.map Prod.snd) values →
        ∃ keptValues,
          EvalArgs rt sourceState ((pairs.filter keep).map Prod.snd) keptValues
  | [], _, _ => ⟨[], .nil⟩
  | pair :: pairs, _, evaluation => by
      cases evaluation with
      | cons head tail =>
          obtain ⟨keptValues, kept⟩ := evalArgs_filter_map_snd keep tail
          cases keepPair : keep pair with
          | false =>
              exact ⟨keptValues, by simpa [List.filter_cons, keepPair] using kept⟩
          | true =>
              exact ⟨_, by simpa [List.filter_cons, keepPair] using EvalArgs.cons head kept⟩

/-- A filter of a list of pairs keeps a property of every second component. -/
theorem every_filter_map_snd {predicate : Arg .impure → Prop}
    (keep : Param .impure × Arg .impure → Bool) :
    ∀ {pairs : List (Param .impure × Arg .impure)},
      Every predicate (pairs.map Prod.snd) →
        Every predicate ((pairs.filter keep).map Prod.snd)
  | [], _ => trivial
  | pair :: pairs, ready => by
      change predicate pair.2 ∧ Every predicate (pairs.map Prod.snd) at ready
      have tail := every_filter_map_snd keep ready.2
      cases keepPair : keep pair with
      | false => simpa [List.filter_cons, keepPair] using tail
      | true =>
          simp only [List.filter_cons, keepPair, ite_true, List.map_cons]
          exact ⟨ready.1, tail⟩

/-- The second components of the non-`void` pairs of an argument array evaluate when the array
does. -/
theorem selfTailNonvoidPairs_evalArgs {rt : RuntimeModel} {sourceState : rt.State}
    {directContext : Direct.Context} {argumentArray : Array (Arg .impure)}
    {values : List rt.Value}
    (arity : directContext.currentParameters.toList.length = argumentArray.toList.length)
    (evaluation : EvalArgs rt sourceState argumentArray.toList values) :
    ∃ nonvoidValues,
      EvalArgs rt sourceState
        ((selfTailNonvoidPairs directContext argumentArray).map Prod.snd) nonvoidValues :=
  evalArgs_filterVoid arity evaluation

/-- The parameters of the pairs a self tail call assigns are non-`void` current parameters. -/
theorem selfTailAssignedPairs_fst_mem {directContext : Direct.Context}
    {argumentArray : Array (Arg .impure)} {parameter : Param .impure}
    (member : parameter ∈ (selfTailAssignedPairs directContext argumentArray).map Prod.fst) :
    parameter ∈
      directContext.currentParameters.toList.filter fun parameter => !parameter.type.isVoid := by
  obtain ⟨pair, pairMember, rfl⟩ := List.mem_map.mp member
  have nonvoidMember := (List.mem_filter.mp pairMember).1
  obtain ⟨zipped, nonvoid⟩ := List.mem_filter.mp nonvoidMember
  exact List.mem_filter.mpr ⟨(List.of_mem_zip zipped).1, by simpa using nonvoid⟩

/-! ## The emitted assignments -/

/--
The assignments the emitter keeps for the pairs `pairs` of a self tail call are the jump
assignments `refinedJumpAssignments` of the assigned parameters to the emitted arguments of the
assigned pairs.
-/
theorem filterMapM_emitTailAssignment_eq {directContext : Direct.Context} :
    ∀ {pairs : List (Param .impure × Arg .impure)} {surfaceValues assignedValues : List Surface.Expr}
      {assignments : List Surface.Statement},
      (pairs.map Prod.snd).mapM (Direct.emitArg directContext) = .ok surfaceValues →
      (((pairs.filter fun (parameter, argument) =>
            !Direct.parameterEqualsArgument parameter argument).map Prod.snd).mapM
          (Direct.emitArg directContext) = .ok assignedValues) →
      (((pairs.map Prod.fst).zip (pairs.map Prod.snd)).zip surfaceValues).filterMapM
          ConstructorCorrespondence.emitTailAssignment = .ok assignments →
      assignments =
        refinedJumpAssignments
          ((pairs.filter fun (parameter, argument) =>
            !Direct.parameterEqualsArgument parameter argument).map Prod.fst)
          assignedValues
  | [], surfaceValues, assignedValues, assignments, surfaceEmission, assignedEmission,
      emission => by
      simp only [List.map_nil, List.mapM_nil, List.filter_nil] at surfaceEmission assignedEmission
      cases surfaceEmission
      cases assignedEmission
      simp only [List.map_nil, List.zip_nil_left, List.filterMapM_nil] at emission
      cases emission
      rfl
  | (parameter, argument) :: pairs, surfaceValues, assignedValues, assignments,
      surfaceEmission, assignedEmission, emission => by
      obtain ⟨surfaceValue, surfaceRest, rfl, headEmission, restEmission⟩ :=
        Readiness.mapM_cons_ok (by simpa only [List.map_cons] using surfaceEmission)
      simp only [List.map_cons, List.zip_cons_cons] at emission
      rw [List.filterMapM_cons] at emission
      cases same : Direct.parameterEqualsArgument parameter argument with
      | true =>
          rw [ConstructorCorrespondence.emitTailAssignment_same same] at emission
          simp only [bind, Except.bind] at emission
          have assignedEmission' :
              (((pairs.filter fun (parameter, argument) =>
                  !Direct.parameterEqualsArgument parameter argument).map Prod.snd).mapM
                (Direct.emitArg directContext) = .ok assignedValues) := by
            simpa [List.filter_cons, same] using assignedEmission
          have := filterMapM_emitTailAssignment_eq restEmission assignedEmission' emission
          simpa [List.filter_cons, same] using this
      | false =>
          cases parameterEmission : Direct.parameterExpression parameter with
          | error error =>
              have failed :
                  ConstructorCorrespondence.emitTailAssignment
                      ((parameter, argument), surfaceValue) = .error error := by
                simp only [ConstructorCorrespondence.emitTailAssignment, same,
                  Bool.false_eq_true, ↓reduceIte, parameterEmission, bind, Except.bind]
              rw [failed] at emission
              cases emission
          | ok surfaceParameter =>
              rw [ConstructorCorrespondence.emitTailAssignment_changed same parameterEmission]
                at emission
              simp only [bind, Except.bind] at emission
              cases restAssignments :
                  (((pairs.map Prod.fst).zip (pairs.map Prod.snd)).zip surfaceRest).filterMapM
                    ConstructorCorrespondence.emitTailAssignment with
              | error error =>
                  rw [restAssignments] at emission
                  cases emission
              | ok restStatements =>
                  rw [restAssignments] at emission
                  simp only [pure, Except.pure] at emission
                  cases emission
                  have assignedEmission' :
                      ((argument :: ((pairs.filter fun (parameter, argument) =>
                          !Direct.parameterEqualsArgument parameter argument).map Prod.snd)).mapM
                        (Direct.emitArg directContext) = .ok assignedValues) := by
                    simpa [List.filter_cons, same] using assignedEmission
                  obtain ⟨assignedValue, assignedRest, rfl, assignedHead, assignedTail⟩ :=
                    Readiness.mapM_cons_ok assignedEmission'
                  rw [headEmission] at assignedHead
                  cases assignedHead
                  have tail :=
                    filterMapM_emitTailAssignment_eq restEmission assignedTail restAssignments
                  subst tail
                  simp [same, refinedJumpAssignments, parameterEmission]


/-! ## Readiness and binding of the assigned arguments -/

/-- A property of every member of a list holds for `Every` member. -/
theorem every_of_forall_mem {α : Type} {predicate : α → Prop} :
    ∀ {values : List α}, (∀ value ∈ values, predicate value) → Every predicate values
  | [], _ => trivial
  | value :: values, all =>
      ⟨all value (by simp), every_of_forall_mem fun other member => all other (by simp [member])⟩

/-- The arguments of the pairs a self tail call assigns are arguments of the call. -/
theorem selfTailAssignedPairs_snd_mem {directContext : Direct.Context}
    {argumentArray : Array (Arg .impure)} {argument : Arg .impure}
    (member : argument ∈ (selfTailAssignedPairs directContext argumentArray).map Prod.snd) :
    argument ∈ argumentArray.toList := by
  obtain ⟨pair, pairMember, rfl⟩ := List.mem_map.mp member
  have nonvoidMember := (List.mem_filter.mp pairMember).1
  obtain ⟨zipped, _⟩ := List.mem_filter.mp nonvoidMember
  exact (List.of_mem_zip zipped).2

/-- Source parameter binding succeeds on lists of the same length. -/
theorem bindParams_exists_of_length_eq {rt : RuntimeModel} :
    ∀ {parameters : List (Param .impure)} {values : List rt.Value} {sourceState : rt.State},
      parameters.length = values.length →
        ∃ finalState, bindParams rt parameters values sourceState = some finalState
  | [], [], _, _ => ⟨_, rfl⟩
  | [], _ :: _, _, length => by simp at length
  | _ :: _, [], _, length => by simp at length
  | _ :: _, _ :: _, _, length => by
      simp only [bindParams]
      exact bindParams_exists_of_length_eq (by simpa using length)

/-! ## The located step -/

/--
A self tail call `let r := f args; return r` of the function being emitted, as the emitter
lowers it. `Direct.isTailCall` selects the block (`selected`), the emitter takes the branch that
assigns the parameters in place, without temporaries (`noOverwrite`), the assigned
parameters and their arguments meet the name and type conditions of the jump arguments of
`allocationJumpArguments` (`stable`, `typesReady`), and every `void` parameter takes the erased
argument (`voidErased`). Every field is a decidable fact about the source code and the
emitter's context.
-/
structure SelfTailSite (directContext : Direct.Context)
    (declaration : LetDecl .impure) (next : Code .impure) : Type where
  /-- The arguments of the call. -/
  argumentArray : Array (Arg .impure)
  value_eq : declaration.value = .fap directContext.currentFunction argumentArray
  selected : Direct.isTailCall directContext (.let declaration next) = true
  noOverwrite :
    Direct.overwritesLaterParameter
        ((selfTailNonvoidPairs directContext argumentArray).map Prod.fst)
        ((selfTailNonvoidPairs directContext argumentArray).map Prod.snd) = false
  stable :
    NameReadiness.JumpCNamesStable directContext
      ((selfTailAssignedPairs directContext argumentArray).map Prod.fst)
      ((selfTailAssignedPairs directContext argumentArray).map Prod.snd)
  typesReady :
    Readiness.JumpArgumentTypesReady directContext
      ((selfTailAssignedPairs directContext argumentArray).map Prod.fst)
      ((selfTailAssignedPairs directContext argumentArray).map Prod.snd)
  /-- Every `void` parameter takes the erased argument, at a type emitted as a Lean object
  pointer. -/
  voidErased : SelfTailVoidErased directContext argumentArray

/-- A self tail call assigned in place, allowing reads of parameters that
are written only after the read. The original emitter branch test still applies. -/
structure OrderedTail (directContext : Direct.Context)
    (declaration : LetDecl .impure) (next : Code .impure) : Type where
  /-- The arguments of the call. -/
  argumentArray : Array (Arg .impure)
  value_eq : declaration.value = .fap directContext.currentFunction argumentArray
  selected : Direct.isTailCall directContext (.let declaration next) = true
  noOverwrite :
    Direct.overwritesLaterParameter
        ((selfTailNonvoidPairs directContext argumentArray).map Prod.fst)
        ((selfTailNonvoidPairs directContext argumentArray).map Prod.snd) = false
  stable :
    OrderedReads directContext
      ((selfTailAssignedPairs directContext argumentArray).map Prod.fst)
      ((selfTailAssignedPairs directContext argumentArray).map Prod.snd)
  typesReady :
    Readiness.JumpArgumentTypesReady directContext
      ((selfTailAssignedPairs directContext argumentArray).map Prod.fst)
      ((selfTailAssignedPairs directContext argumentArray).map Prod.snd)
  /-- Every `void` parameter takes the erased argument, at a type emitted as a Lean object
  pointer. -/
  voidErased : SelfTailVoidErased directContext argumentArray

/-- The pairwise name check suffices for the ordered check. -/
def SelfTailSite.ordered {ctx : Direct.Context} {d : LetDecl .impure} {k : Code .impure}
    (site : SelfTailSite ctx d k) : OrderedTail ctx d k :=
  { site with stable := .ofStable site.stable }

/--
The target frame after the assignments of the parameters `parameters` of a self tail call, at
the source state `boundState` that binds them: the temporaries, the allocation world and the
memory after the assignments, with the extension of the world `allocation` before them, the
state relation at `boundState`, its typing, the reads of the variables of `scope` and of
`parameters`, the local allocation at the lowering state `finalLoweringState`, and the
preservation of every set of valid blocks disjoint from the local blocks from `targetMemory`.
Only these facts are read after the jump to `_start` (`SelfTailRestart`), whatever statements
made the assignments.
-/
structure SelfTailAssigned (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (directContext : Direct.Context)
    {scope : Scope} (function : Clight.Function) (parameters : List (Param .impure))
    (boundState : Runtime.State)
    (targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (allocation : BlockAllocation) (targetMemory : Memory.State) : Type where
  finalLoweringState : ToClight.State
  finalTemps : ClightSemantics.TempEnvironment (clightModel program runtime)
  finalAllocation : BlockAllocation
  finalMemory : Memory.State
  allocationExtension : allocation.Extends finalAllocation
  finalRelation :
    GeneratedFunctionStateRelation projectionIds program.composites targetLocals finalAllocation
      boundState finalMemory
  finalTyped : SourceStateTyped directContext boundState
  finalReads :
    ScopedCapturedReadBoundary program runtime directContext (scope.addParams parameters)
      finalLoweringState targetLocals finalTemps finalAllocation finalMemory boundState
  finalLocalEntry :
    JumpLocalEntry (clightModel program runtime) LP64ClightContext.context directContext function
      finalLoweringState targetLocals
  reservedPreservation :
    ∀ {reserved : Block → Prop} {earlier : Memory.State},
      (∀ block, reserved block → earlier.validBlock block) →
      (∀ {identifier block type},
        targetLocals identifier = some (block, type) → ¬ reserved block) →
      earlier.PreservesReservedBlocks reserved targetMemory →
      earlier.PreservesReservedBlocks reserved finalMemory

/-- The target frame after the jump arguments `jump`, as a frame after the assignments of a self
tail call. -/
def AllocationJumpArgumentsResult.toSelfTailAssigned {program : CheckedProgram}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context} {scope : Scope} {function : Clight.Function}
    {continuation : ClightSemantics.Continuation (clightModel program runtime)}
    {clightSuffix : List Clight.Statement} {parameters : List (Param .impure)}
    {arguments : List (Arg .impure)} {sourceValues : List Runtime.Value}
    {sourceState boundState : Runtime.State} {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation} {targetMemory : Memory.State}
    (jump :
      AllocationJumpArgumentsResult (scope := scope) program runtime projectionIds directContext
        function continuation clightSuffix parameters arguments sourceValues sourceState
        boundState loweringState targetLocals targetTemps allocation targetMemory) :
    SelfTailAssigned (scope := scope) program runtime projectionIds directContext function
      parameters boundState targetLocals allocation targetMemory where
  finalLoweringState := jump.finalLoweringState
  finalTemps := jump.finalTemps
  finalAllocation := jump.finalAllocation
  finalMemory := jump.finalMemory
  allocationExtension := jump.allocationExtension
  finalRelation := jump.finalRelation
  finalTyped := jump.finalTyped
  finalReads := jump.finalReads
  finalLocalEntry := jump.finalLocalEntry
  reservedPreservation := jump.reservedPreservation

/--
The restart of a self tail call with arguments `argumentArray` whose result is bound to
`resultId`, whatever Clight statements follow it, in the frame of `targetLocals`, at the root
frame `frame`, the entry premises `entryPremises` and the result relation `resultRelation`: under
the root premises of `frame` (`RootFrame.withPremises`), at an entry world that `rootAllocation`
extends, at which the source state is related to the target frame (`GeneratedFunctionStateRelation`)
and the members of `entryPremises` hold on the entry world, source state and target memory
(`withEntryPremises`), from the target frame after the assignments of the changed
parameters (`assigned`), whose memory preserves the reserved blocks of `frame`
(`RootFrame.withPreserves`), with as many arguments as parameters of the current function,
the erased one at every `void` parameter (`SelfTailVoidErased`), evaluated to `values`, and the
source call of the current function on `values` returning `result`
in `callState`, the body at `_start` of `placement` runs to a state related by `resultRelation`
to the source result of the `let`.
-/
def SelfTailRestartWith {program : CheckedProgram} {runtime : Runtime.Interface}
    (frame : Option RootFrame)
    (primitives : Runtime.Primitives) (projectionIds : ProjectionHeaderClight.Identifiers)
    {directContext : Direct.Context} {lowered : ToClight.LoweredFunction}
    {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    (targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (rootAllocation : BlockAllocation) {rootCode : Code .impure}
    (placement :
      EmittedFunctionStartPlacement directContext rootCode LP64ClightContext.context lowered
        executionContinuation)
    (argumentArray : Array (Arg .impure)) (resultId : FVarId)
    (entryPremises : List (BlockAllocation → Runtime.State → Memory.State → Prop))
    (resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop) : Prop :=
  RootFrame.withPremises frame targetLocals rootAllocation <|
  ∀ {allocation : BlockAllocation} {targetMemory : Memory.State} {sourceState : Runtime.State}
    {scope : Scope} {values : List Runtime.Value} {callState : Runtime.State}
    {result : Runtime.Value} {assignedValues : List Runtime.Value} {boundState : Runtime.State},
    directContext.currentParameters.toList.length = argumentArray.toList.length →
    SelfTailVoidErased directContext argumentArray →
    rootAllocation.Extends allocation →
    GeneratedFunctionStateRelation projectionIds program.composites targetLocals allocation
      sourceState targetMemory →
    withEntryPremises entryPremises allocation sourceState targetMemory
      (Every (ArgReady scope) argumentArray.toList →
      EvalArgs (Runtime.model primitives) sourceState argumentArray.toList values →
      (Runtime.model primitives).call directContext.currentFunction values sourceState
        callState result →
      EvalArgs (Runtime.model primitives) sourceState
        ((selfTailAssignedPairs directContext argumentArray).map Prod.snd) assignedValues →
      bindParams (Runtime.model primitives)
          ((selfTailAssignedPairs directContext argumentArray).map Prod.fst) assignedValues
          sourceState =
        some boundState →
      ∀ (assigned :
          SelfTailAssigned (scope := scope) program runtime projectionIds directContext
            lowered.function ((selfTailAssignedPairs directContext argumentArray).map Prod.fst)
            boundState targetLocals allocation targetMemory),
        RootFrame.withPreserves frame assigned.finalMemory <|
        ∃ traces targetState,
          ClightSemantics.Steps (clightModel program runtime)
              (Clight1FunctionEntry program runtime)
              (.executing lowered.function
                (Clight.Statement.sourceSeq placement.bodyStatements)
                (ClightSemantics.Continuation.afterSourceSeq
                  placement.toStartLabelPlacement.outerAfter
                  executionContinuation.callContinuation)
                targetLocals assigned.finalTemps assigned.finalMemory)
              traces targetState ∧
            resultRelation
              (.returned result ((Runtime.model primitives).write callState resultId result))
              targetState)

/--
The restart of a self tail call at the root frame `frame` (`SelfTailRestartWith`) at no entry
premise and the result relation of `frame` over the world-indexed result relation rooted at
`rootAllocation` (`RootFrame.resultRelation`: at `some ⟨reserved, rootMemory, returnType⟩` the
memory of a return state preserves the `reserved` blocks of `rootMemory`, and `result` has the
generated type `returnType`).
-/
abbrev SelfTailRestart {program : CheckedProgram} {runtime : Runtime.Interface}
    (frame : Option RootFrame)
    (primitives : Runtime.Primitives) (projectionIds : ProjectionHeaderClight.Identifiers)
    {directContext : Direct.Context} {lowered : ToClight.LoweredFunction}
    {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    (targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (rootAllocation : BlockAllocation) {rootCode : Code .impure}
    (placement :
      EmittedFunctionStartPlacement directContext rootCode LP64ClightContext.context lowered
        executionContinuation)
    (argumentArray : Array (Arg .impure)) (resultId : FVarId) : Prop :=
  SelfTailRestartWith frame primitives projectionIds targetLocals rootAllocation placement
    argumentArray resultId []
    (RootFrame.resultRelation frame
      (ResultRelation program runtime primitives projectionIds
        executionContinuation.callContinuation targetLocals rootAllocation))

/-- The in-place self tail simulation with separation only from later reads. -/
theorem LocatedEntryRelation.selfTailSimulationOrdered
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {declaration : LetDecl .impure}
    {next rootCode : Code .impure}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    {loweringState : ToClight.State}
    {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation} {targetMemory : Memory.State} {sourceState : Runtime.State}
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (site : OrderedTail directContext declaration next)
    (placement :
      EmittedFunctionStartPlacement directContext rootCode LP64ClightContext.context
        lowered executionContinuation)
    (entryName_eq : placement.entryName = "_start")
    (located :
      LocatedEntryRelation program runtime projectionIds directContext
        lowered.function lowered.stringTable functionContinuation loweringState targetLocals
        targetTemps allocation targetMemory sourceJoins sourceState (.let declaration next)
        clightTail root)
    (sourceTyped : SourceStateTyped directContext sourceState)
    (execution :
      Exec (Runtime.model primitives) sourceJoins sourceState (.let declaration next)
        sourceResult)
    (restart :
      ∀ {scope : Scope} {values : List Runtime.Value} {callState : Runtime.State}
        {result : Runtime.Value} {assignedValues : List Runtime.Value}
        {boundState : Runtime.State},
        directContext.currentParameters.toList.length = site.argumentArray.toList.length →
        Every (ArgReady scope) site.argumentArray.toList →
        EvalArgs (Runtime.model primitives) sourceState site.argumentArray.toList values →
        (Runtime.model primitives).call directContext.currentFunction values sourceState
          callState result →
        EvalArgs (Runtime.model primitives) sourceState
          ((selfTailAssignedPairs directContext site.argumentArray).map Prod.snd)
          assignedValues →
        bindParams (Runtime.model primitives)
            ((selfTailAssignedPairs directContext site.argumentArray).map Prod.fst)
            assignedValues sourceState =
          some boundState →
        ∀ (assigned :
            SelfTailAssigned (scope := scope) program runtime projectionIds directContext
              lowered.function
              ((selfTailAssignedPairs directContext site.argumentArray).map Prod.fst)
              boundState targetLocals allocation targetMemory),
          ∃ traces targetState,
            ClightSemantics.Steps (clightModel program runtime)
                (Clight1FunctionEntry program runtime)
                (.executing lowered.function
                  (Clight.Statement.sourceSeq placement.bodyStatements)
                  (ClightSemantics.Continuation.afterSourceSeq
                    placement.toStartLabelPlacement.outerAfter
                    executionContinuation.callContinuation)
                  targetLocals assigned.finalTemps assigned.finalMemory)
                traces targetState ∧
              resultRelation
                (.returned result
                  ((Runtime.model primitives).write callState declaration.fvarId result))
                targetState) :
    Nonempty
      (RecursiveSimulation.RecursiveBasicBlockSimulation
        (PinnedResultRelation resultRelation sourceResult)
        directContext LP64ClightContext.context loweringState
        (Clight1FunctionEntry program runtime) lowered.function
        executionContinuation targetLocals targetTemps targetMemory
        sourceJoins sourceState (.let declaration next) sourceResult clightTail) := by
  rcases located.entry.checkedLowering with ⟨certificate⟩
  let emission :=
    emitBasicBlock_tailCall_decompose site.selected certificate.emission
  obtain ⟨evaluatedState, sourceValue, valueStep, nextExecution⟩ :=
    (Exec.let_iff _ _ _ _ _ _).mp execution
  have writeReadback :
      (Runtime.model primitives).read
          ((Runtime.model primitives).write evaluatedState declaration.fvarId
            sourceValue)
          declaration.fvarId =
        some sourceValue := by
    change
      Runtime.State.read
          (Runtime.State.write evaluatedState declaration.fvarId sourceValue)
          declaration.fvarId =
        some sourceValue
    simp [Runtime.State.read, Runtime.State.write] <;> rfl
  obtain ⟨sourceExecution, rfl⟩ :=
    SelfTailCallSourceExecution.ofEvalLetAndNext
      (emission := emission) valueStep nextExecution writeReadback
  rcases located.entry.invariant.lexicalEntry with ⟨lexicalEntry⟩
  have argumentsReady : Every (ArgReady lexicalEntry.scope) site.argumentArray.toList := by
    have letReady := CertiLean.CodeReady.letDecl_value lexicalEntry.ready
    rw [site.value_eq] at letReady
    exact letReady.2
  have selection_eq : emission.selection.argumentArray = site.argumentArray := by
    have value := emission.selection.declarationValue
    rw [site.value_eq] at value
    injection value with _ arrays
    exact arrays.symm
  have arrays_eq : emission.tailCall.argumentArray = site.argumentArray :=
    (selfTailCall_argumentArray_eq emission).trans selection_eq
  have valuesEvaluated :
      EvalArgs (Runtime.model primitives) sourceState site.argumentArray.toList
        sourceExecution.values := by
    rw [← selection_eq]
    exact sourceExecution.arguments
  have arity :
      directContext.currentParameters.toList.length = site.argumentArray.toList.length := by
    rw [← arrays_eq]
    exact emission.tailCall.arity
  obtain ⟨_, nonvoidEvaluated⟩ := selfTailNonvoidPairs_evalArgs arity valuesEvaluated
  obtain ⟨assignedValues, assignedEvaluated⟩ :
      ∃ assignedValues,
        EvalArgs (Runtime.model primitives) sourceState
          ((selfTailAssignedPairs directContext site.argumentArray).map Prod.snd)
          assignedValues :=
    evalArgs_filter_map_snd _ nonvoidEvaluated
  have length :
      ((selfTailAssignedPairs directContext site.argumentArray).map Prod.fst).length =
        assignedValues.length := by
    rw [EvalArgs.length_eq assignedEvaluated]
    simp
  obtain ⟨boundState, binding⟩ :=
    bindParams_exists_of_length_eq (rt := Runtime.model primitives)
      (sourceState := sourceState) length
  have assignedReady :
      Every (ArgReady lexicalEntry.scope)
        ((selfTailAssignedPairs directContext site.argumentArray).map Prod.snd) :=
    every_of_forall_mem fun _ member =>
      Every.of_mem argumentsReady (selfTailAssignedPairs_snd_mem member)
  have destinations :
      AllocationJumpDestinationBoundary directContext lowered.function loweringState
        ((selfTailAssignedPairs directContext site.argumentArray).map Prod.fst) := by
    intro parameter member
    rcases located.entry.invariant.currentParameterLocals parameter
        (selfTailAssignedPairs_fst_mem member) with
      ⟨parameterLocal⟩
    exact ⟨AllocationJumpDestination.ofFunctionParameter parameterLocal⟩
  have suffixNonempty :
      ∀ clightStatements,
        Clight.Statement.sourceSeq
            (clightStatements ++
              Clight.Statement.goto placement.entryLabel :: clightTail) ≠
          .skip := by
    intro clightStatements
    exact
      Clight.Statement.sourceSeq_append_ne_skip_of_right
        clightStatements
        (Clight.Statement.goto placement.entryLabel :: clightTail)
        (Clight.Statement.sourceSeq_cons_ne_skip_of_head
          (Clight.Statement.goto placement.entryLabel) clightTail
          (by
            intro equality
            cases equality))
  rcases
      allocationJumpArgumentsOrdered primitives program runtime header projectionIds
        (continuation := executionContinuation) (environment.jumpArgumentLaws header projectionIds)
        sourceTyped
        assignedEvaluated site.stable site.typesReady binding
        located.entry.invariant.state
        (lexicalEntry.capturedReads.argReads assignedEvaluated assignedReady)
        lexicalEntry.capturedReads destinations
        located.entry.invariant.localEntry suffixNonempty with
    ⟨jump⟩
  have pairs_eq :
      emission.tailCall.pairs = selfTailNonvoidPairs directContext site.argumentArray := by
    rw [emission.tailCall.pairs_eq, arrays_eq]
    rfl
  have prefix_eq :
      emission.tailCall.prefixStatements =
        refinedJumpAssignments
          ((selfTailAssignedPairs directContext site.argumentArray).map Prod.fst)
          jump.surfaceValues := by
    have noOverwrite :
        Direct.overwritesLaterParameter emission.tailCall.parameters
            emission.tailCall.arguments = false := by
      rw [emission.tailCall.parameters_eq, emission.tailCall.arguments_eq, pairs_eq]
      exact site.noOverwrite
    rw [tailCallPrefix_eq_assignments_of_no_overwrite emission.tailCall.prefixEmission
      noOverwrite]
    have surfaceEmission := emission.tailCall.surfaceArgumentsEmission
    rw [emission.tailCall.arguments_eq, pairs_eq] at surfaceEmission
    have assignmentsEmission := emission.tailCall.assignmentsEmission
    rw [emission.tailCall.triples_eq, emission.tailCall.parameters_eq,
      emission.tailCall.arguments_eq, pairs_eq] at assignmentsEmission
    exact filterMapM_emitTailAssignment_eq surfaceEmission jump.argumentsEmission
      assignmentsEmission
  obtain ⟨traces, targetState, bodyExecution, resultRelated⟩ :=
    restart arity argumentsReady valuesEvaluated sourceExecution.call
      assignedEvaluated binding jump.toSelfTailAssigned
  let simulation :=
    BasicBlockSimulation.selfTailCall
      (resultRelation :=
        PinnedResultRelation resultRelation
          (.returned sourceExecution.result
            ((Runtime.model primitives).write sourceExecution.callState
              declaration.fvarId sourceExecution.result)))
      emission sourceExecution placement entryName_eq
      (prefix_eq ▸ jump.prefixExecution) rfl
      { traces := traces
        targetState := targetState
        bodyExecution := bodyExecution
        resultRelated := ⟨rfl, resultRelated⟩ }
  exact ⟨{ simulation := simulation, derivation := .selfTail site.selected simulation }⟩

/--
**The simulation of a self tail call at one located entry**, for any result relation
`resultRelation`. The emitted block assigns the changed non-`void` parameters, run as the jump
arguments of `ErasedLetProgramEnvironment.jumpArguments` with the C
parameters of the function as destinations, then jumps to `_start`. `restart` states what happens
after the jump: from the target frame after the assignments (`assigned`), with as many arguments as
parameters, evaluated to `values`, and the source call of the current function on `values`
returning `result` in `callState`, the body at `_start` runs to a state related by
`resultRelation` to the source result of the `let`.
-/
theorem LocatedEntryRelation.selfTailSimulation
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {declaration : LetDecl .impure}
    {next rootCode : Code .impure}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    {loweringState : ToClight.State}
    {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation} {targetMemory : Memory.State} {sourceState : Runtime.State}
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (site : SelfTailSite directContext declaration next)
    (placement :
      EmittedFunctionStartPlacement directContext rootCode LP64ClightContext.context
        lowered executionContinuation)
    (entryName_eq : placement.entryName = "_start")
    (located :
      LocatedEntryRelation program runtime projectionIds directContext
        lowered.function lowered.stringTable functionContinuation loweringState targetLocals
        targetTemps allocation targetMemory sourceJoins sourceState (.let declaration next)
        clightTail root)
    (sourceTyped : SourceStateTyped directContext sourceState)
    (execution :
      Exec (Runtime.model primitives) sourceJoins sourceState (.let declaration next)
        sourceResult)
    (restart :
      ∀ {scope : Scope} {values : List Runtime.Value} {callState : Runtime.State}
        {result : Runtime.Value} {assignedValues : List Runtime.Value}
        {boundState : Runtime.State},
        directContext.currentParameters.toList.length = site.argumentArray.toList.length →
        Every (ArgReady scope) site.argumentArray.toList →
        EvalArgs (Runtime.model primitives) sourceState site.argumentArray.toList values →
        (Runtime.model primitives).call directContext.currentFunction values sourceState
          callState result →
        EvalArgs (Runtime.model primitives) sourceState
          ((selfTailAssignedPairs directContext site.argumentArray).map Prod.snd)
          assignedValues →
        bindParams (Runtime.model primitives)
            ((selfTailAssignedPairs directContext site.argumentArray).map Prod.fst)
            assignedValues sourceState =
          some boundState →
        ∀ (assigned :
            SelfTailAssigned (scope := scope) program runtime projectionIds directContext
              lowered.function
              ((selfTailAssignedPairs directContext site.argumentArray).map Prod.fst)
              boundState targetLocals allocation targetMemory),
          ∃ traces targetState,
            ClightSemantics.Steps (clightModel program runtime)
                (Clight1FunctionEntry program runtime)
                (.executing lowered.function
                  (Clight.Statement.sourceSeq placement.bodyStatements)
                  (ClightSemantics.Continuation.afterSourceSeq
                    placement.toStartLabelPlacement.outerAfter
                    executionContinuation.callContinuation)
                  targetLocals assigned.finalTemps assigned.finalMemory)
                traces targetState ∧
              resultRelation
                (.returned result
                  ((Runtime.model primitives).write callState declaration.fvarId result))
                targetState) :
    Nonempty
      (RecursiveSimulation.RecursiveBasicBlockSimulation
        (PinnedResultRelation resultRelation sourceResult)
        directContext LP64ClightContext.context loweringState
        (Clight1FunctionEntry program runtime) lowered.function
        executionContinuation targetLocals targetTemps targetMemory
        sourceJoins sourceState (.let declaration next) sourceResult clightTail) :=
  LocatedEntryRelation.selfTailSimulationOrdered environment header site.ordered placement
    entryName_eq located sourceTyped execution restart

section SelfTailLetWith

variable
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {frame : Option RootFrame}
    {invariant : Option (Runtime.State → Prop)}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}

include moduleName declarationNames output resolved runtimeBoundary runtimeHeader main certified
    frame invariant program runtime primitives projectionIds functionDeclaration directContext
    lowered functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
    sourceResult

/-- Restart at the ordered in-place assignments under the same frame and entry premises. -/
theorem LocatedRecursiveWith.selfTailLetWithOrdered
    {entryPremises : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {declaration : LetDecl .impure}
    {next rootCode : Code .impure}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (site : OrderedTail directContext declaration next)
    (placement :
      EmittedFunctionStartPlacement directContext rootCode LP64ClightContext.context
        lowered executionContinuation)
    (entryName_eq : placement.entryName = "_start")
    (restart :
      SelfTailRestartWith frame primitives projectionIds targetLocals rootAllocation placement
        site.argumentArray declaration.fvarId entryPremises resultRelation) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult resultRelation (.let declaration next) clightTail root
      entryPremises := by
  apply LocatedRecursiveWith.introWith
  intro _ _ _ _ _ premises located held sourceTyped _ rootExtension preserved execution
  rcases frame with _ | ⟨reserved, rootMemory, returnType⟩
  · exact
      LocatedEntryRelation.selfTailSimulationOrdered environment header site placement entryName_eq
        located sourceTyped execution
          fun arity ready evaluated call assignedEvaluated binding assigned =>
            withEntryPremises_iff.mp
              (restart arity site.voidErased rootExtension located.entry.invariant.state)
              held ready evaluated call assignedEvaluated binding assigned
  · exact
      LocatedEntryRelation.selfTailSimulationOrdered environment header site placement entryName_eq
        located sourceTyped execution
          fun arity ready evaluated call assignedEvaluated binding assigned =>
            withEntryPremises_iff.mp
              (restart premises.1 premises.2.1 premises.2.2.1 premises.2.2.2 arity
                site.voidErased rootExtension located.entry.invariant.state)
              held ready evaluated call assignedEvaluated binding assigned
              (assigned.reservedPreservation premises.1 premises.2.2.2 preserved)

/--
**The located step of a self tail call, at every root frame, invariant, list of entry premises
and result relation.** In the complete-program environment of the current function, a self tail
call `site` has a recursive simulation `LocatedRecursiveWith` at the root frame `frame`, every
invariant, the entry premises `entryPremises` and the result relation `resultRelation`, followed
by any Clight tail, under the execution continuation of `placement`, at every root.

This is `selfTailSimulation` at `resultRelation`. What happens after the jump is the hypothesis
`restart` (`SelfTailRestartWith` at `frame`, `entryPremises` and `resultRelation`), which is given
the entry premises at the `let`: from the target frame after the assignments, the function body
at `_start` runs to a state related by `resultRelation` to the source result of the `let`. The
jump assignments write only blocks of the function's locals, which are not reserved
(`SelfTailAssigned.reservedPreservation`), so the memory after them preserves the reserved blocks
of `frame`. A module discharges `restart` by induction on its closed calls.
-/
theorem LocatedRecursiveWith.selfTailLetWith
    {entryPremises : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {declaration : LetDecl .impure}
    {next rootCode : Code .impure}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (site : SelfTailSite directContext declaration next)
    (placement :
      EmittedFunctionStartPlacement directContext rootCode LP64ClightContext.context
        lowered executionContinuation)
    (entryName_eq : placement.entryName = "_start")
    (restart :
      SelfTailRestartWith frame primitives projectionIds targetLocals rootAllocation placement
        site.argumentArray declaration.fvarId entryPremises resultRelation) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult resultRelation (.let declaration next) clightTail root
      entryPremises :=
  LocatedRecursiveWith.selfTailLetWithOrdered environment header site.ordered placement
    entryName_eq restart

/--
**The located step of a self tail call, at every root frame and invariant**: `selfTailLetWith`
at no entry premise and the result relation of `frame` over the world-indexed result relation
rooted at `rootAllocation` (`RootFrame.resultRelation`), from `restart` (`SelfTailRestart` at
`frame`).
-/
theorem LocatedRecursiveWith.selfTailLet
    {declaration : LetDecl .impure}
    {next rootCode : Code .impure}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (site : SelfTailSite directContext declaration next)
    (placement :
      EmittedFunctionStartPlacement directContext rootCode LP64ClightContext.context
        lowered executionContinuation)
    (entryName_eq : placement.entryName = "_start")
    (restart :
      SelfTailRestart frame primitives projectionIds targetLocals rootAllocation placement
        site.argumentArray declaration.fvarId) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult
      (RootFrame.resultRelation frame
        (ResultRelation program runtime primitives
          projectionIds executionContinuation.callContinuation targetLocals rootAllocation))
      (.let declaration next) clightTail root :=
  selfTailLetWith environment header site placement entryName_eq restart

end SelfTailLetWith

end CertiLean.CompCert.V318.Concrete.Runtime
