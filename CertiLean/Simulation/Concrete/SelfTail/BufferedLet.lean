/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.SelfTail.BufferedLowering

/-!
# Concrete buffered self tail calls at a located entry

The simulation of a self tail call whose direct assignments would overwrite a parameter that a
later argument still reads, for every program: the emitter saves the changed arguments in
temporaries and copies them into the parameters, inside one block, before the jump to `_start`.

* `TailCallPrefixEmission.buffered_of_overwrite`: when the overwrite check holds, the emitted
  prefix is the block of the emitted declarations and copies;
* `bufferedParameters_zipIdx` and `bufferedParameters_changed`: the parameters that the indexed
  triples copy are the parameters of the changed pairs;
* `AllocationBufferedAssignments.toTailCallPrefixResources`: the two passes as the resources of
  the prefix that a tail call emission records;
* `SelfTailBufferedSite` and `LocatedEntryRelation.selfTailBufferedSimulation`: the simulation of
  the buffered self tail call at one located entry;
* `LocatedRecursiveWith.selfTailBufferedLetWith`: the located step at every root frame, list of
  entry premises and result relation, with the restart at `_start` as a hypothesis;
  `LocatedRecursiveWith.selfTailBufferedLet` is its case at no entry premise and the result
  relation of the frame.
-/

namespace CertiLean.EmitC.SemanticBridge

open Lean
open Lean.Compiler.LCNF

/--
When the overwrite check holds, the emitted prefix of a tail call is the block
`{ declarations; copies }` of the emitted declarations and copies of the indexed triples.
-/
theorem TailCallPrefixEmission.buffered_of_overwrite
    {parameters : List (Param .impure)}
    {arguments : List (Arg .impure)}
    {triples : List ConstructorCorrespondence.TailCallTriple}
    {assignments prefixStatements : List Surface.Statement}
    (prefixEmission :
      TailCallPrefixEmission parameters arguments triples assignments prefixStatements)
    (hoverwrite : Direct.overwritesLaterParameter parameters arguments = true) :
    ∃ declarations copies,
      triples.zipIdx.filterMapM ConstructorCorrespondence.emitTailDeclaration =
          .ok declarations ∧
        triples.zipIdx.filterMapM ConstructorCorrespondence.emitTailCopy = .ok copies ∧
        prefixStatements = [.block (declarations ++ copies)] := by
  cases prefixEmission with
  | direct directOverwrite =>
      rw [hoverwrite] at directOverwrite
      cases directOverwrite
  | buffered declarations copies _ hdeclarations hcopies =>
      exact ⟨declarations, copies, hdeclarations, hcopies, rfl⟩

end CertiLean.EmitC.SemanticBridge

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

/--
The parameters that the indexed triples of the pairs `pairs`, with as many emitted arguments
`surfaceArguments`, copy are the parameters of the pairs whose argument is not the parameter
itself.
-/
theorem bufferedParameters_zipIdx :
    ∀ {pairs : List (Param .impure × Arg .impure)} {surfaceArguments : List Surface.Expr}
      {start : Nat},
      surfaceArguments.length = pairs.length →
      bufferedParameters
          ((((pairs.map Prod.fst).zip (pairs.map Prod.snd)).zip surfaceArguments).zipIdx
            start) =
        (pairs.filter fun pair => !Direct.parameterEqualsArgument pair.1 pair.2).map Prod.fst
  | [], _, _, _ => rfl
  | _ :: _, [], _, length => by cases length
  | (parameter, argument) :: pairs, _ :: surfaceArguments, start, length => by
      have tail :=
        bufferedParameters_zipIdx (pairs := pairs) (surfaceArguments := surfaceArguments)
          (start := start + 1) (by simpa using length)
      cases same : Direct.parameterEqualsArgument parameter argument <;>
        simp [bufferedParameters, same, tail]

/-- Indexed triples that copy some parameter have a triple whose argument is not its
parameter. -/
theorem bufferedParameters_changed :
    ∀ {entries : List ConstructorCorrespondence.IndexedTailCallTriple},
      bufferedParameters entries ≠ [] →
      ∃ entry ∈ entries, Direct.parameterEqualsArgument entry.1.1.1 entry.1.1.2 = false
  | [], nonempty => absurd rfl nonempty
  | (((parameter, argument), _), _) :: entries, nonempty => by
      cases same : Direct.parameterEqualsArgument parameter argument with
      | false => exact ⟨_, List.mem_cons_self, same⟩
      | true =>
          simp only [bufferedParameters, same, ite_true] at nonempty
          obtain ⟨entry, member, changed⟩ := bufferedParameters_changed nonempty
          exact ⟨entry, List.mem_cons_of_mem _ member, changed⟩

/--
The two passes of a buffered self tail call over the indexed triples of the tail call emission
`tailCall`, as the resources of the prefix that `tailCall` records, when its overwrite check
holds and the block is not empty.
-/
def AllocationBufferedAssignments.toTailCallPrefixResources
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {scope : Scope}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {boundState : Runtime.State}
    {memory : Memory.State}
    {declaration : LetDecl .impure}
    {statements : List Surface.Statement}
    {tailCall : TailCallEmission directContext declaration statements}
    (resources :
      AllocationBufferedAssignments program runtime projectionIds directContext function
        scope loweringState targetLocals targetTemps allocation boundState memory
        tailCall.triples.zipIdx)
    (hoverwrite :
      Direct.overwritesLaterParameter tailCall.parameters tailCall.arguments = true)
    (nonempty : resources.declarations ++ resources.copies ≠ []) :
    FilteredTailCallPrefixExecutionResources (clightModel program runtime)
      LP64ClightContext.context tailCall.prefixStatements tailCall.prefixEmission
      loweringState
      { resources.declarationLoweringState with locals := loweringState.locals }
      targetLocals targetLocals targetTemps targetTemps memory resources.finalMemory := by
  have prefix_eq :
      tailCall.prefixStatements = [.block (resources.declarations ++ resources.copies)] :=
    tailCallPrefix_eq_buffered_of_overwrite tailCall.prefixEmission hoverwrite
      resources.declarationStatements.emission resources.copyStatements.emission
  let PrefixFamily := fun prefixStatements =>
    ∀ prefixEmission :
        TailCallPrefixEmission tailCall.parameters tailCall.arguments tailCall.triples
          tailCall.assignments prefixStatements,
      FilteredTailCallPrefixExecutionResources (clightModel program runtime)
        LP64ClightContext.context prefixStatements prefixEmission loweringState
        { resources.declarationLoweringState with locals := loweringState.locals }
        targetLocals targetLocals targetTemps targetTemps memory resources.finalMemory
  have buffered : PrefixFamily [.block (resources.declarations ++ resources.copies)] :=
    fun _ => resources.toPrefixResources hoverwrite nonempty
  exact (Eq.mp (congrArg PrefixFamily prefix_eq.symm) buffered) tailCall.prefixEmission

/--
A buffered self tail call `let declaration := f args; next` of the current function `f`: the
arguments, the selected tail call, the overwrite check of the non-`void` pairs, which selects the
buffered prefix, some changed pair, no erased argument among the changed pairs, the type
readiness of the changed pairs, and the erased argument at every `void` parameter.
-/
structure SelfTailBufferedSite (directContext : Direct.Context)
    (declaration : LetDecl .impure) (next : Code .impure) : Type where
  /-- The arguments of the call. -/
  argumentArray : Array (Arg .impure)
  value_eq : declaration.value = .fap directContext.currentFunction argumentArray
  selected : Direct.isTailCall directContext (.let declaration next) = true
  overwrite :
    Direct.overwritesLaterParameter
        ((selfTailNonvoidPairs directContext argumentArray).map Prod.fst)
        ((selfTailNonvoidPairs directContext argumentArray).map Prod.snd) = true
  changed : selfTailAssignedPairs directContext argumentArray ≠ []
  notErased : ∀ pair ∈ selfTailAssignedPairs directContext argumentArray, pair.2 ≠ .erased
  typesReady :
    Readiness.JumpArgumentTypesReady directContext
      ((selfTailAssignedPairs directContext argumentArray).map Prod.fst)
      ((selfTailAssignedPairs directContext argumentArray).map Prod.snd)
  /-- Every `void` parameter takes the erased argument, at a type emitted as a Lean object
  pointer. -/
  voidErased : SelfTailVoidErased directContext argumentArray

/--
**The simulation of a buffered self tail call at one located entry**, for any result relation
`resultRelation`. The emitted block declares a temporary for every changed non-`void` parameter,
initialized with its argument, copies the temporaries into the C parameters, and jumps to
`_start`. `restart` states what happens after the jump, as in
`LocatedEntryRelation.selfTailSimulation`: from the target frame after the assignments
(`assigned`), with as many arguments as parameters, evaluated to `values`, and the source call of
the current function on `values` returning `result` in `callState`, the body at `_start` runs to a
state related by `resultRelation` to the source result of the `let`.
-/
theorem LocatedEntryRelation.selfTailBufferedSimulation
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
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
    (site : SelfTailBufferedSite directContext declaration next)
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
  rcases located.codeRegion with ⟨⟨_, region⟩⟩
  let emission :=
    emitBasicBlock_tailCall_decompose site.selected region.lowering.emission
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
  have pairs_eq :
      emission.tailCall.pairs = selfTailNonvoidPairs directContext site.argumentArray := by
    rw [emission.tailCall.pairs_eq, arrays_eq]
    rfl
  have hoverwrite :
      Direct.overwritesLaterParameter emission.tailCall.parameters
          emission.tailCall.arguments = true := by
    rw [emission.tailCall.parameters_eq, emission.tailCall.arguments_eq, pairs_eq]
    exact site.overwrite
  obtain ⟨declarations, copies, hdeclarations, _, prefix_eq⟩ :=
    emission.tailCall.prefixEmission.buffered_of_overwrite hoverwrite
  have hlowering := region.lowering.lowering
  rw [emission.tailCall.statements_eq, prefix_eq, List.singleton_append] at hlowering
  have temporaries :=
    ToClight.lowerStatements_bufferedBlock_temporaries hdeclarations hlowering
  have entries_eq :
      emission.tailCall.triples.zipIdx =
        ((((selfTailNonvoidPairs directContext site.argumentArray).map Prod.fst).zip
          ((selfTailNonvoidPairs directContext site.argumentArray).map Prod.snd)).zip
            emission.tailCall.surfaceArguments).zipIdx := by
    rw [emission.tailCall.triples_eq, emission.tailCall.parameters_eq,
      emission.tailCall.arguments_eq, pairs_eq]
  have surfaceEmission :
      ((selfTailNonvoidPairs directContext site.argumentArray).map Prod.snd).mapM
          (Direct.emitArg directContext) =
        .ok emission.tailCall.surfaceArguments := by
    have emitted := emission.tailCall.surfaceArgumentsEmission
    rw [emission.tailCall.arguments_eq, pairs_eq] at emitted
    exact emitted
  have pairMember :
      ∀ {entry : ConstructorCorrespondence.IndexedTailCallTriple},
        entry ∈ emission.tailCall.triples.zipIdx →
          entry.1.1 ∈ selfTailNonvoidPairs directContext site.argumentArray := by
    intro entry member
    rw [entries_eq] at member
    obtain ⟨⟨⟨parameter, argument⟩, surfaceArgument⟩, index⟩ := entry
    have zipped := (List.of_mem_zip (List.fst_mem_of_mem_zipIdx member)).1
    rw [← List.unzip_fst, ← List.unzip_snd, List.zip_unzip] at zipped
    exact zipped
  have pairDestination :
      ∀ pair ∈ selfTailNonvoidPairs directContext site.argumentArray,
        Nonempty
          (AllocationJumpDestination directContext lowered.function loweringState pair.1) := by
    intro pair member
    obtain ⟨zipped, nonvoid⟩ := List.mem_filter.mp member
    rcases located.entry.invariant.currentParameterLocals pair.1
        (List.mem_filter.mpr ⟨(List.of_mem_zip zipped).1, by simpa using nonvoid⟩) with
      ⟨parameterLocal⟩
    exact ⟨AllocationJumpDestination.ofFunctionParameter parameterLocal⟩
  have fresh :
      ∀ entry ∈ emission.tailCall.triples.zipIdx,
        Direct.parameterEqualsArgument entry.1.1.1 entry.1.1.2 = false →
          ToClight.findLocal? ("_tmp_" ++ toString entry.2) loweringState.locals = none := by
    intro entry member changed
    rcases pairDestination _ (pairMember member) with ⟨destination⟩
    exact
      (temporaries entry member changed
        (Direct.parameterExpression_type destination.parameterEmission)).1
  have members :
      ∀ entry ∈
          ((((selfTailNonvoidPairs directContext site.argumentArray).map Prod.fst).zip
            ((selfTailNonvoidPairs directContext site.argumentArray).map Prod.snd)).zip
              emission.tailCall.surfaceArguments).zipIdx,
        Direct.parameterEqualsArgument entry.1.1.1 entry.1.1.2 = false →
        ∀ destination :
          AllocationJumpDestination directContext lowered.function loweringState entry.1.1.1,
          (LP64ClightContext.sourceIdentifier ("_tmp_" ++ toString entry.2),
              destination.generatedLocal.binding.type) ∈ lowered.function.variables := by
    intro entry member changed destination
    rw [← entries_eq] at member
    have declared :=
      (temporaries entry member changed
        (Direct.parameterExpression_type destination.parameterEmission)).2
        (identifier := LP64ClightContext.sourceIdentifier ("_tmp_" ++ toString entry.2))
        rfl destination.generatedLocal.typeTranslation
    apply region.joinFinalVariableMember
    apply
      ToClight.lowerStatements_preservesVariable LP64ClightContext.context
        region.joinLowering.surfaceStatements region.joinInitialState
        region.joinLowering.clightStatements region.joinLowering.finalState _
        region.joinLowering.lowering
    exact region.basicFinalVariableMember _ declared
  have arguments :
      BufferedArguments directContext lowered.function lexicalEntry.scope sourceState
        emission.tailCall.triples.zipIdx assignedValues := by
    rw [entries_eq]
    exact
      BufferedArguments.ofPairs surfaceEmission
        (fun _ member => Every.of_mem argumentsReady
          (List.of_mem_zip (List.mem_filter.mp member).1).2)
        pairDestination
        (fun pair member changed =>
          site.notErased pair (List.mem_filter.mpr ⟨member, by simp [changed]⟩))
        site.typesReady assignedEvaluated members
  have parameters_eq :
      bufferedParameters emission.tailCall.triples.zipIdx =
        (selfTailAssignedPairs directContext site.argumentArray).map Prod.fst := by
    rw [entries_eq]
    exact bufferedParameters_zipIdx
      (by rw [Readiness.mapM_ok_length surfaceEmission, List.length_map])
  have distinct : (emission.tailCall.triples.zipIdx.map Prod.snd).Nodup := by
    rw [List.zipIdx_map_snd]
    exact List.nodup_range'
  rcases bufferedAssignments primitives sourceTyped arguments
      (fun _ member => pairDestination _ (pairMember member))
      (by rw [parameters_eq]; exact binding)
      located.entry.invariant.state lexicalEntry.capturedReads
      located.entry.invariant.localEntry fresh distinct with
    ⟨resources⟩
  have nonempty : resources.declarations ++ resources.copies ≠ [] := by
    have changedParameters : bufferedParameters emission.tailCall.triples.zipIdx ≠ [] := by
      rw [parameters_eq]
      simpa using site.changed
    obtain ⟨⟨⟨⟨parameter, argument⟩, surfaceArgument⟩, index⟩, member, changed⟩ :=
      bufferedParameters_changed changedParameters
    rcases pairDestination _ (pairMember member) with ⟨destination⟩
    have emitted :=
      ConstructorCorrespondence.emitTailDeclaration_changed
        (surfaceArgument := surfaceArgument) (index := index) changed
        (Direct.parameterExpression_type destination.parameterEmission)
    have declared :=
      (filterMapM_ok_mem resources.declarationStatements.emission _).mpr
        ⟨_, member, emitted⟩
    intro empty
    rw [List.append_eq_nil_iff] at empty
    rw [empty.1] at declared
    cases declared
  obtain ⟨assigned, finalTemps_eq, finalMemory_eq⟩ :
      ∃ assigned :
          SelfTailAssigned (scope := lexicalEntry.scope) program runtime projectionIds
            directContext lowered.function
            ((selfTailAssignedPairs directContext site.argumentArray).map Prod.fst)
            boundState targetLocals allocation targetMemory,
        assigned.finalTemps = targetTemps ∧ assigned.finalMemory = resources.finalMemory := by
    have transport :
        ∀ {parameters : List (Param .impure)},
          bufferedParameters emission.tailCall.triples.zipIdx = parameters →
          ∃ assigned :
              SelfTailAssigned (scope := lexicalEntry.scope) program runtime projectionIds
                directContext lowered.function parameters boundState targetLocals allocation
                targetMemory,
            assigned.finalTemps = targetTemps ∧
              assigned.finalMemory = resources.finalMemory := by
      intro parameters equality
      subst equality
      exact ⟨resources.assigned, resources.finalTemps_eq, resources.finalMemory_eq⟩
    exact transport parameters_eq
  obtain ⟨traces, targetState, bodyExecution, resultRelated⟩ :=
    restart arity argumentsReady valuesEvaluated sourceExecution.call
      assignedEvaluated binding assigned
  rw [finalTemps_eq, finalMemory_eq] at bodyExecution
  let simulation :=
    BasicBlockSimulation.selfTailCallFromFilteredStoreResources
      (resultRelation :=
        PinnedResultRelation resultRelation
          (.returned sourceExecution.result
            ((Runtime.model primitives).write sourceExecution.callState
              declaration.fvarId sourceExecution.result)))
      (clightTail := clightTail)
      emission sourceExecution placement entryName_eq
      (resources.toTailCallPrefixResources (tailCall := emission.tailCall) hoverwrite
        nonempty)
      rfl
      { traces := traces
        targetState := targetState
        bodyExecution := bodyExecution
        resultRelated := ⟨rfl, resultRelated⟩ }
  exact ⟨{ simulation := simulation, derivation := .selfTail site.selected simulation }⟩

/--
**The located step of a buffered self tail call, at every root frame, invariant, list of entry
premises and result relation.** A buffered self tail call `site` of the current function has a
recursive simulation `LocatedRecursiveWith` at the root frame `frame`, every invariant, the entry
premises `entryPremises` and the result relation `resultRelation`, followed by any Clight tail,
under the execution continuation of `placement`, at every root.

This is `selfTailBufferedSimulation` at `resultRelation`, with the restart at `_start`
(`SelfTailRestartWith` at `frame`, `entryPremises` and `resultRelation`) as in
`LocatedRecursiveWith.selfTailLetWith`: the assignments write only blocks of the function's
locals, which are not reserved (`SelfTailAssigned.reservedPreservation`).
-/
theorem LocatedRecursiveWith.selfTailBufferedLetWith
    {frame : Option RootFrame}
    {invariant : Option (Runtime.State → Prop)}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {entryPremises : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {declaration : LetDecl .impure}
    {next rootCode : Code .impure}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (site : SelfTailBufferedSite directContext declaration next)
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
      LocatedEntryRelation.selfTailBufferedSimulation site placement entryName_eq
        located sourceTyped execution
          fun arity ready evaluated call assignedEvaluated binding assigned =>
            withEntryPremises_iff.mp
              (restart arity site.voidErased rootExtension located.entry.invariant.state)
              held ready evaluated call assignedEvaluated binding assigned
  · exact
      LocatedEntryRelation.selfTailBufferedSimulation site placement entryName_eq
        located sourceTyped execution
          fun arity ready evaluated call assignedEvaluated binding assigned =>
            withEntryPremises_iff.mp
              (restart premises.1 premises.2.1 premises.2.2.1 premises.2.2.2 arity
                site.voidErased rootExtension located.entry.invariant.state)
              held ready evaluated call assignedEvaluated binding assigned
              (assigned.reservedPreservation premises.1 premises.2.2.2 preserved)

/--
**The located step of a buffered self tail call, at every root frame and invariant**:
`selfTailBufferedLetWith` at no entry premise and the result relation of `frame` over the
world-indexed result relation rooted at `rootAllocation` (`RootFrame.resultRelation`), from
`restart` (`SelfTailRestart` at `frame`).
-/
theorem LocatedRecursiveWith.selfTailBufferedLet
    {frame : Option RootFrame}
    {invariant : Option (Runtime.State → Prop)}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {declaration : LetDecl .impure}
    {next rootCode : Code .impure}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (site : SelfTailBufferedSite directContext declaration next)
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
  selfTailBufferedLetWith site placement entryName_eq restart

end CertiLean.CompCert.V318.Concrete.Runtime
