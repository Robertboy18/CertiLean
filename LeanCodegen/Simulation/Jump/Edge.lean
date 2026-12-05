/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Jump.Args
import LeanCodegen.Simulation.Relation
import LeanCodegen.Simulation.Region

/-!
# The jump edge

A jump in two independently checked halves, the parallel parameter assignments and
the `goto` to the join label located in the enclosing function.
-/

/-!
## Jump-edge assembly

A jump has two independently checkable generated-C components:

* the exact parallel parameter assignments, with the source/runtime relation
  restored after `bindParams`;
* the resolved Clight `goto` into the selected generated join body.

`JumpStructuralSetup` records the exact generated parameter
destinations together with the selected label and body layout.
`JumpEdgeSetup` is then derived by executing the exact per-argument
resources against the actual recursive-entry local environment. The selected
join body's recursive entry invariant is derived from that assignment
certificate, rather than supplied as a whole-edge assumption.
-/

namespace LeanCodegen.EmitC.Simulation

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.EmitC.SemanticBridge

namespace JumpDestinationEmission

/--
Forget the runtime target and retain the exact generated local origin for one
jump parameter.
-/
def toLocalBindingOrigin
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement (Runtime.model primitives) model clightContext}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {parameter : Param .impure}
    (destination :
      JumpDestinationEmission refinement directContext
        loweringState parameter) :
    LocalBindingOrigin directContext clightContext
      loweringState parameter.fvarId where
  sourceName := destination.destinationName
  sourceSurfaceType := destination.destinationSurfaceType
  binding := destination.generatedLocal.binding
  localEmission := destination.parameterLocalEmission
  bindingLookup := destination.generatedLocal.resolves
  typeTranslation := destination.generatedLocal.typeTranslation
  variableKind := destination.generatedLocal.kind

end JumpDestinationEmission

namespace JumpDestinationEmissionBoundary

/--
Collect exact generated local origins aligned with a complete jump parameter
list.
-/
noncomputable def toParameterOrigins
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement (Runtime.model primitives) model clightContext}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {parameters : List (Param .impure)}
    (destinations :
      JumpDestinationEmissionBoundary refinement directContext
        loweringState parameters) :
    ParameterVariableData
      (LocalBindingOrigin directContext clightContext loweringState)
      parameters := by
  induction parameters with
  | nil =>
      exact .nil
  | cons parameter parameters inductionHypothesis =>
      let destination :=
        Classical.choice (destinations parameter (by simp))
      exact
        .cons destination.toLocalBindingOrigin
          (inductionHypothesis
            (fun candidate member =>
              destinations candidate (by simp [member])))

end JumpDestinationEmissionBoundary

/--
The generated-label half of a jump target.

This certificate deliberately excludes the parameter-assignment prefix. The
prefix is supplied by `EmittedProgressiveJumpArgumentsExecution`, so the
complete `JumpTargetExecution` is assembled from two independently checked
pieces instead of being accepted as one premise.
-/
structure JumpBodyPlacement
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context)
    (function : Clight.Function)
    (continuation bodyContinuation :
      ClightSemantics.Continuation model)
    (surfaceLabel : String)
    (label : Clight.Ident)
    (bodyStatements targetStatements : List Clight.Statement) : Type where
  labelResolution :
    clightContext.identifier surfaceLabel = some label
  placement :
    ResolvedLabelPlacement model function continuation bodyContinuation
      label bodyStatements
  bodyShape :
    Clight.Statement.sourceSeq bodyStatements =
      Clight.Statement.sourceSeq targetStatements

namespace JumpBodyPlacement

/--
Combine the exact generated assignment prefix with the independently checked
generated-label placement.
-/
noncomputable def toTargetExecution
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      ErasedJumpRuntimeRefinement
        (Runtime.model primitives) model clightContext}
    {directContext : Direct.Context}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation bodyContinuation :
      ClightSemantics.Continuation model}
    {label : Clight.Ident}
    {clightTail : List Clight.Statement}
    {parameters : List (Param .impure)}
    {arguments : List (Arg .impure)}
    {sourceValues : List Runtime.Value}
    {surfaceValues : List Surface.Expr}
    {callerState sourceState finalSourceState : Runtime.State}
    {initialLoweringState finalLoweringState : ToClight.State}
    {initialLocals finalLocals :
      ClightSemantics.LocalEnvironment model}
    {initialTemps finalTemps :
      ClightSemantics.TempEnvironment model}
    {initialMemory finalMemory : model.Memory}
    {relation :
      refinement.toJumpRuntimeRefinement.StateRelation
        sourceState initialMemory}
    {argumentReads :
      RemainingFVarReads refinement.toJumpRuntimeRefinement
        directContext initialLoweringState initialLocals initialTemps
        initialMemory arguments sourceValues}
    {scope : Scope}
    {entryReads :
      ScopedJumpCapturedReadBoundary refinement.toJumpRuntimeRefinement
        directContext scope initialLoweringState initialLocals initialTemps
        initialMemory sourceState}
    {surfaceLabel : String}
    {bodyStatements targetStatements : List Clight.Statement}
    (bodyPlacement :
      JumpBodyPlacement model clightContext function
        continuation bodyContinuation surfaceLabel label
        bodyStatements targetStatements)
    (assignments :
      EmittedProgressiveJumpArgumentsExecution refinement directContext
        functionEntry function continuation
        (Clight.Statement.goto label :: clightTail)
        parameters arguments sourceValues surfaceValues
        callerState sourceState finalSourceState
        initialLoweringState finalLoweringState initialLocals finalLocals
        initialTemps finalTemps initialMemory finalMemory
        relation argumentReads entryReads) :
    JumpTargetExecution model clightContext
      initialLoweringState finalLoweringState functionEntry function
      continuation bodyContinuation initialLocals finalLocals
      initialTemps finalTemps initialMemory finalMemory
      (refinedJumpAssignments parameters surfaceValues)
      surfaceLabel clightTail bodyStatements targetStatements where
  label := label
  assignments :=
    assignments.execution.execution.assignments.targetExecution
  labelResolution := bodyPlacement.labelResolution
  placement := bodyPlacement.placement
  bodyShape := bodyPlacement.bodyShape

end JumpBodyPlacement

/--
The generated-label and join-body structure needed before the parameter
assignment prefix can be executed.

The final locals, temporaries, and memory are deliberately universally
quantified in `bodyPlacement`: they are produced by the independent recursive
argument theorem rather than chosen by this structural certificate.
-/
structure JumpStructuralSetup
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    (clightContext : ToClight.Context)
    (refinement :
      RuntimeRefinement primitives model clightContext)
    (directContext : Direct.Context)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (lowered : ToClight.LoweredFunction)
    {sourceJoins : JoinEnv}
    {boundState : Runtime.State}
    {fvarId : FVarId}
    {arguments : Array (Arg .impure)}
    {declaration : FunDecl .impure}
    (sourceResult : ExecResult (Runtime.model primitives))
    (initialLoweringState : ToClight.State)
    (continuation : ClightSemantics.Continuation model)
    (clightTail : List Clight.Statement) : Type where
  label : Clight.Ident
  bodyContinuation : ClightSemantics.Continuation model
  joinPlacement :
    LoweredFunctionJoinPlacement (model := model) directContext
      clightContext declaration lowered label
  bodyContinuation_eq :
    bodyContinuation =
      ClightSemantics.Continuation.afterSourceSeq
        (joinPlacement.toJumpLabelPlacement
          (jumpContinuation := continuation)).codeAfter
        (ClightSemantics.Continuation.afterSourceSeq
          (joinPlacement.toJumpLabelPlacement
            (jumpContinuation := continuation)).outerAfter
          continuation.callContinuation)
  declaredJoinPlacement :
    LoweredFunctionDeclaredJoinPlacement joinPlacement
  bodyLowering :
    SingletonEmittedCodeLowering directContext clightContext
      declaration.value joinPlacement.body
      joinPlacement.bodyInitialLoweringState
      joinPlacement.bodyFinalLoweringState
      joinPlacement.labelBodyStatements
  destinations :
    JumpDestinationEmissionBoundary
      refinement.jumpRuntime.toJumpRuntimeRefinement directContext
      initialLoweringState declaration.params.toList
  relocateLocalOrigins :
    ∀ {globals : GlobalInfo}
      {limits : RuntimeLimits}
      {captureScope : Scope}
      {captureJoins : JoinEnv}
      (history :
        JoinHistory globals limits captureScope captureJoins)
      (_origins :
        LocalBindingHistory directContext clightContext
          initialLoweringState history),
      LocalBindingRelocationHistory directContext clightContext
        initialLoweringState joinPlacement.bodyInitialLoweringState history
  relocateJoinLocals :
    ∀ {globals : GlobalInfo}
      {limits : RuntimeLimits}
      {captureScope : Scope}
      {captureJoins : JoinEnv}
      (_history :
        JoinHistory globals limits captureScope captureJoins)
      (_readiness :
        LexicalJoinReadiness model clightContext directContext
          captureScope captureJoins)
      (_locals :
        LexicalJoinParameterLocals clightContext
          initialLoweringState captureScope captureJoins),
      LexicalJoinParameterLocals clightContext
        joinPlacement.bodyInitialLoweringState captureScope captureJoins
  currentParameterLocals :
    FunctionParameterLocalBoundary directContext clightContext
      lowered.function joinPlacement.bodyInitialLoweringState
      (directContext.currentParameters.toList.filter
        fun parameter => !parameter.type.isVoid)
  bodyPlacement :
    ∀ {bodyLocals : ClightSemantics.LocalEnvironment model}
      {bodyTemps : ClightSemantics.TempEnvironment model}
      {bodyMemory : model.Memory}
      (body :
        RecursiveSimulation.RecursiveBasicBlockSimulation
          (PinnedResultRelation
            (refinement.ResultRelation continuation.callContinuation)
            sourceResult)
          directContext clightContext
          bodyLowering.lowering.basicInitialState functionEntry
          lowered.function
          bodyContinuation bodyLocals bodyTemps bodyMemory sourceJoins
          boundState declaration.value sourceResult
          bodyLowering.lowering.clightJoins),
      JumpBodyPlacement model clightContext lowered.function
        continuation bodyContinuation
        (Direct.binderName declaration.binderName) label
        joinPlacement.labelBodyStatements
        (body.simulation.clightStatements ++
          bodyLowering.lowering.clightJoins)

/--
The exact generated assignments and label transfer needed to assemble one
jump edge from a recursive simulation of its selected join body.
-/
structure JumpEdgeSetup
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    (clightContext : ToClight.Context)
    (refinement :
      RuntimeRefinement primitives model clightContext)
    (directContext : Direct.Context)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (function : Clight.Function)
    {sourceJoins : JoinEnv}
    {sourceState boundState : Runtime.State}
    {fvarId : FVarId}
    {arguments : Array (Arg .impure)}
    {declaration : FunDecl .impure}
    {sourceArguments : List Runtime.Value}
    (sourceResult : ExecResult (Runtime.model primitives))
    {initialLoweringState : ToClight.State}
    (continuation : ClightSemantics.Continuation model)
    {initialLocals : ClightSemantics.LocalEnvironment model}
    {initialTemps : ClightSemantics.TempEnvironment model}
    {initialMemory : model.Memory}
    (clightTail : List Clight.Statement)
    {placedBodyLoweringState : ToClight.State}
    {placedBodyTail : List Clight.Statement}
    (sourceJoin : sourceJoins fvarId = some declaration)
    (argumentsEvaluated :
      EvalArgs (Runtime.model primitives) sourceState arguments.toList
        sourceArguments)
    (binding :
      bindParams (Runtime.model primitives) declaration.params.toList
          sourceArguments sourceState =
        some boundState)
    (stateRelation :
      refinement.StateRelation sourceState initialMemory)
    {scope : Scope}
    (argumentReads :
      RemainingFVarReads
        refinement.jumpRuntime.toJumpRuntimeRefinement
        directContext initialLoweringState initialLocals initialTemps
        initialMemory arguments.toList sourceArguments)
    (entryReads :
      ScopedJumpCapturedReadBoundary
        refinement.jumpRuntime.toJumpRuntimeRefinement
        directContext scope initialLoweringState initialLocals initialTemps
        initialMemory sourceState) : Type where
  label : Clight.Ident
  finalLoweringState : ToClight.State
  bodyContinuation : ClightSemantics.Continuation model
  bodyContinuation_callContinuation :
    bodyContinuation.callContinuation = continuation.callContinuation
  bodyLocals : ClightSemantics.LocalEnvironment model
  bodyTemps : ClightSemantics.TempEnvironment model
  bodyMemory : model.Memory
  bodyStoresAvailable :
    ClightSemantics.ByValueLocalStoreAvailable
      model bodyLocals bodyMemory
  bodyTargetLocalsMatch :
    bodyLocals =
      refinement.jumpRuntime.toJumpRuntimeRefinement.TargetLocals
  bodyLocalEntry :
    JumpLocalEntry model clightContext directContext
      function finalLoweringState bodyLocals
  bodySurface : Surface.Statement
  bodyInitialLoweringState : ToClight.State
  bodyInitialIdentifiers :
    bodyInitialLoweringState.SourceIdentifiersAgree clightContext
  bodyCurrentParameterLocals :
    FunctionParameterLocalBoundary directContext clightContext
      function bodyInitialLoweringState
      (directContext.currentParameters.toList.filter
        fun parameter => !parameter.type.isVoid)
  bodyLocalOrigins :
    ∀ {globals : GlobalInfo}
      {limits : RuntimeLimits}
      {captureJoins : JoinEnv}
      (captureHistory :
        JoinHistory globals limits scope captureJoins)
      (_captureOrigins :
        LocalBindingHistory directContext clightContext
          initialLoweringState captureHistory),
      LocalBindingHistory directContext clightContext
        bodyInitialLoweringState
        (captureHistory.addParams declaration.params.toList)
  bodyJoinLocals :
    ∀ {globals : GlobalInfo}
      {limits : RuntimeLimits}
      {captureJoins : JoinEnv}
      (_captureHistory :
        JoinHistory globals limits scope captureJoins)
      (_captureReadiness :
        LexicalJoinReadiness model clightContext directContext
          scope captureJoins)
      (_captureLocals :
        LexicalJoinParameterLocals clightContext
          initialLoweringState scope captureJoins),
      LexicalJoinParameterLocals clightContext
        bodyInitialLoweringState scope captureJoins
  bodyFinalLoweringState : ToClight.State
  surfaceArguments : List Surface.Expr
  bodyStatements : List Clight.Statement
  bodyLowering :
    SingletonEmittedCodeLowering directContext clightContext
      declaration.value bodySurface bodyInitialLoweringState
      bodyFinalLoweringState bodyStatements
  bodyLoweringState_eq :
    bodyLowering.lowering.basicInitialState = placedBodyLoweringState
  bodyTail_eq :
    bodyLowering.lowering.clightJoins = placedBodyTail
  emission :
    Direct.emitBasicBlock directContext (.jmp fvarId arguments) =
      .ok
        (refinedJumpAssignments declaration.params.toList
            surfaceArguments ++
          [Surface.Statement.goto
            (Direct.binderName declaration.binderName)])
  argumentsExecution :
    EmittedProgressiveJumpArgumentsExecution
      refinement.jumpRuntime directContext functionEntry function
      continuation (Clight.Statement.goto label :: clightTail)
      declaration.params.toList arguments.toList sourceArguments
      surfaceArguments sourceState sourceState boundState
      initialLoweringState finalLoweringState initialLocals bodyLocals
      initialTemps bodyTemps initialMemory bodyMemory
      stateRelation
      argumentReads entryReads
  bodyCapturedReadsResolve :
    ∀ {capturedId : FVarId} {sourceValue : Runtime.Value}
        (inScope :
          (scope.addParams declaration.params.toList).variables
            capturedId)
        (sourceRead :
          (Runtime.model primitives).read boundState capturedId =
            some sourceValue),
      let read :=
        argumentsExecution.finalReadBoundary.capture inScope sourceRead
      ToClight.findLocal? read.sourceName
          bodyInitialLoweringState.locals =
        some read.sourceBinding
  bodyPlacement :
    ∀ (body :
        RecursiveSimulation.RecursiveBasicBlockSimulation
          (PinnedResultRelation
            (refinement.ResultRelation continuation.callContinuation)
            sourceResult)
          directContext clightContext
          bodyLowering.lowering.basicInitialState functionEntry function
          bodyContinuation bodyLocals bodyTemps bodyMemory sourceJoins
          boundState declaration.value sourceResult
          bodyLowering.lowering.clightJoins),
      JumpBodyPlacement model clightContext function
        continuation bodyContinuation
        (Direct.binderName declaration.binderName) label bodyStatements
        (body.simulation.clightStatements ++
          bodyLowering.lowering.clightJoins)

/--
Actual argument evaluation and successful parameter binding prove the jump
arity expected by the emitter.
-/
theorem arguments_size_eq_of_bindParams
    {rt : RuntimeModel}
    {sourceState finalState : rt.State}
    {arguments : Array (Arg .impure)}
    {parameters : Array (Param .impure)}
    {values : List rt.Value}
    (argumentsEvaluated :
      EvalArgs rt sourceState arguments.toList values)
    (binding :
      bindParams rt parameters.toList values sourceState =
        some finalState) :
    arguments.size = parameters.size := by
  have argumentLength := EvalArgs.length_eq argumentsEvaluated
  have parameterLength := bindParams_length_eq_of_some binding
  simpa using argumentLength.symm.trans parameterLength.symm

namespace JumpEdgeSetup

/--
Execute the independently supplied per-argument resources and combine their
exact target state with the generated label/body structure.
-/
theorem ofArgumentResources
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      RuntimeRefinement primitives model clightContext}
    {directContext : Direct.Context}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {lowered : ToClight.LoweredFunction}
    {sourceJoins : JoinEnv}
    {sourceState boundState : Runtime.State}
    {fvarId : FVarId}
    {arguments : Array (Arg .impure)}
    {declaration : FunDecl .impure}
    {sourceArguments : List Runtime.Value}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {initialLoweringState : ToClight.State}
    {continuation : ClightSemantics.Continuation model}
    {initialLocals : ClightSemantics.LocalEnvironment model}
    {initialTemps : ClightSemantics.TempEnvironment model}
    {initialMemory : model.Memory}
    {clightTail : List Clight.Statement}
    {sourceJoin : sourceJoins fvarId = some declaration}
    {argumentsEvaluated :
      EvalArgs (Runtime.model primitives) sourceState arguments.toList
        sourceArguments}
    {binding :
      bindParams (Runtime.model primitives) declaration.params.toList
          sourceArguments sourceState =
        some boundState}
    {stateRelation :
      refinement.StateRelation sourceState initialMemory}
    (targetLocalsMatch :
      initialLocals =
        refinement.jumpRuntime.toJumpRuntimeRefinement.TargetLocals)
    {scope : Scope}
    {argumentReads :
      RemainingFVarReads
        refinement.jumpRuntime.toJumpRuntimeRefinement
        directContext initialLoweringState initialLocals initialTemps
        initialMemory arguments.toList sourceArguments}
    {entryReads :
      ScopedJumpCapturedReadBoundary
        refinement.jumpRuntime.toJumpRuntimeRefinement
        directContext scope initialLoweringState initialLocals initialTemps
        initialMemory sourceState}
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    {lexicalJoins : JoinEnv}
    (captureHistory :
      JoinHistory globals limits scope lexicalJoins)
    (captureOrigins :
      LocalBindingHistory directContext clightContext
        initialLoweringState captureHistory)
    (structural :
      JumpStructuralSetup
        (sourceJoins := sourceJoins)
        (boundState := boundState)
        (fvarId := fvarId)
        (arguments := arguments)
        (declaration := declaration)
        clightContext refinement directContext functionEntry lowered
        sourceResult initialLoweringState continuation clightTail)
    (boundary :
      JumpLocalMemoryBoundary model clightContext)
    (memoryLaws :
      JumpAssignmentMemoryLaws model)
    (storePreservation :
      JumpStoreAvailabilityLaws model)
    (castCompatibility :
      JumpValueCastCompatibility
        refinement.jumpRuntime.toJumpRuntimeRefinement)
    (argumentLaws :
      JumpArgumentResourceLaws clightContext
        refinement.jumpRuntime directContext lowered.function)
    (resolution :
      JoinResolutionReadiness.JoinAgreement
        directContext declaration)
    (declarationId :
      declaration.fvarId = fvarId)
    (stable :
      NameReadiness.JumpCNamesStable directContext
        declaration.params.toList arguments.toList)
    (typesReady :
      Readiness.JumpArgumentTypesReady directContext
        declaration.params.toList arguments.toList)
    (storesAvailable :
      ClightSemantics.ByValueLocalStoreAvailable
        model initialLocals initialMemory)
    (localEntry :
      JumpLocalEntry model clightContext directContext
        lowered.function initialLoweringState initialLocals) :
    Nonempty
      (JumpEdgeSetup clightContext refinement directContext
        functionEntry lowered.function sourceResult continuation clightTail
        (placedBodyLoweringState :=
          structural.bodyLowering.lowering.basicInitialState)
        (placedBodyTail :=
          structural.bodyLowering.lowering.clightJoins)
        sourceJoin argumentsEvaluated binding
        stateRelation argumentReads entryReads) := by
  have suffixNonempty :
      ∀ clightStatements,
        Clight.Statement.sourceSeq
          (clightStatements ++
            Clight.Statement.goto structural.label :: clightTail) ≠
          .skip := by
    intro clightStatements
    exact
      Clight.Statement.sourceSeq_append_ne_skip_of_right
        clightStatements
        (Clight.Statement.goto structural.label :: clightTail)
        (Clight.Statement.sourceSeq_cons_ne_skip_of_head
          (Clight.Statement.goto structural.label) clightTail
          (by
            intro equality
            cases equality))
  have destinations :
      JumpDestinationBoundary
        refinement.jumpRuntime.toJumpRuntimeRefinement directContext
        lowered.function initialLoweringState declaration.params.toList := by
    intro parameter parameterMember
    rcases structural.destinations parameter parameterMember with
      ⟨destination⟩
    have functionMember :
        (destination.generatedLocal.binding.identifier,
            destination.generatedLocal.binding.type) ∈
          lowered.function.variables :=
      structural.declaredJoinPlacement.parameterLocalMemberInFunction
        parameterMember destination.parameterEmission
        destination.generatedLocal localEntry.loweringIdentifiers
    exact
      ⟨JumpDestination.ofEmission destination functionMember⟩
  rcases argumentLaws.execute boundary memoryLaws storePreservation
      castCompatibility
      argumentsEvaluated stable typesReady binding
      stateRelation
      targetLocalsMatch
      argumentReads entryReads destinations localEntry storesAvailable
      suffixNonempty with
    ⟨result⟩
  let history :=
    captureHistory.addParams declaration.params.toList
  let initialOrigins :=
    captureOrigins.addParams
      structural.destinations.toParameterOrigins
  let relocations :=
    structural.relocateLocalOrigins history initialOrigins
  exact ⟨{
    label := structural.label
    finalLoweringState := result.finalLoweringState
    bodyContinuation := structural.bodyContinuation
    bodyContinuation_callContinuation := by
      rw [structural.bodyContinuation_eq,
        ClightSemantics.Continuation.callContinuation_afterSourceSeq,
        ClightSemantics.Continuation.callContinuation_afterSourceSeq,
        ClightSemantics.Continuation.callContinuation_callContinuation]
    bodyLocals := result.finalLocals
    bodyTemps := result.finalTemps
    bodyMemory := result.finalMemory
    bodyStoresAvailable := result.finalStoresAvailable
    bodyTargetLocalsMatch := result.finalTargetLocalsMatch
    bodyLocalEntry := result.finalLocalEntry
    bodySurface := structural.joinPlacement.body
    bodyInitialLoweringState :=
      structural.joinPlacement.bodyInitialLoweringState
    bodyInitialIdentifiers :=
      structural.joinPlacement.bodyInitialSourceIdentifiersAgree
    bodyCurrentParameterLocals := structural.currentParameterLocals
    bodyLocalOrigins := by
      intro globals limits captureJoins captureHistory captureOrigins
      exact
        (structural.relocateLocalOrigins
            (captureHistory.addParams declaration.params.toList)
            (captureOrigins.addParams
              structural.destinations.toParameterOrigins)).finalOrigins
    bodyJoinLocals := structural.relocateJoinLocals
    bodyFinalLoweringState :=
      structural.joinPlacement.bodyFinalLoweringState
    surfaceArguments := result.surfaceValues
    bodyStatements := structural.joinPlacement.labelBodyStatements
    bodyLowering := structural.bodyLowering
    bodyLoweringState_eq := rfl
    bodyTail_eq := rfl
    emission := by
      have lexicalArity :
          arguments.size = declaration.params.size :=
        arguments_size_eq_of_bindParams argumentsEvaluated binding
      have resolvedArity :
          arguments.size = resolution.resolved.params.size :=
        lexicalArity.trans resolution.paramsSize_eq.symm
      have resolvedLookup :
          directContext.joinInfo fvarId =
            some resolution.resolved := by
        rw [← declarationId]
        exact resolution.lookup
      have emittedArguments :
          Direct.emitArgs directContext arguments =
            .ok result.surfaceValues := by
        simpa only [Direct.emitArgs] using
          result.execution.execution.execution.argumentsEmitted
      have emittedResolvedAssignments :
          (resolution.resolved.params.toList.zip
              result.surfaceValues).mapM
              (fun assignment => do
                return Surface.Statement.assign
                  (← Direct.parameterExpression assignment.1)
                  assignment.2) =
            .ok
              (refinedJumpAssignments declaration.params.toList
                result.surfaceValues) :=
        (resolution.assignmentEmission_eq result.surfaceValues).trans
          result.execution.execution.execution.assignments.emission
      simpa only [resolution.label] using
        emit_jump resolvedLookup resolvedArity emittedArguments
          emittedResolvedAssignments
    argumentsExecution := result.execution
    bodyCapturedReadsResolve := by
      intro capturedId sourceValue inScope sourceRead
      let read :=
        result.execution.finalReadBoundary.capture inScope sourceRead
      let relocation :=
        Classical.choice (relocations.get inScope)
      have initialBinding_eq :
          relocation.initialOrigin.binding = read.sourceBinding := by
        let finalStateOrigin :
            LocalBindingOrigin directContext clightContext
              result.finalLoweringState capturedId :=
          LocalBindingOrigin.rebase
            (finalState := result.finalLoweringState)
            (fun {name binding} lookup => by
              simpa only [result.execution.finalLocals_eq] using lookup)
            relocation.initialOrigin
        exact finalStateOrigin.capturedBinding_eq read
      have sourceName_eq :
          relocation.finalOrigin.sourceName = read.sourceName := by
        have expression_eq :
            (.local relocation.finalOrigin.sourceName
                relocation.finalOrigin.sourceSurfaceType : Surface.Expr) =
              .local read.sourceName read.sourceSurfaceType :=
          Except.ok.inj
            (relocation.finalOrigin.localEmission.symm.trans
              read.argumentEmission)
        injection expression_eq
      simpa only [sourceName_eq, ← relocation.binding_eq,
        initialBinding_eq] using relocation.finalOrigin.bindingLookup
    bodyPlacement := structural.bodyPlacement
  }⟩

/--
The exact parameter assignments restore the recursive entry
invariant at the selected join body's basic-block lowering state.
-/
theorem bodyEntry
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      RuntimeRefinement primitives model clightContext}
    {directContext : Direct.Context}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {sourceJoins : JoinEnv}
    {sourceState boundState : Runtime.State}
    {fvarId : FVarId}
    {arguments : Array (Arg .impure)}
    {declaration : FunDecl .impure}
    {sourceArguments : List Runtime.Value}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {initialLoweringState : ToClight.State}
    {continuation : ClightSemantics.Continuation model}
    {initialLocals : ClightSemantics.LocalEnvironment model}
    {initialTemps : ClightSemantics.TempEnvironment model}
    {initialMemory : model.Memory}
    {clightTail : List Clight.Statement}
    {placedBodyLoweringState : ToClight.State}
    {placedBodyTail : List Clight.Statement}
    {sourceJoin : sourceJoins fvarId = some declaration}
    {argumentsEvaluated :
      EvalArgs (Runtime.model primitives) sourceState arguments.toList
        sourceArguments}
    {binding :
      bindParams (Runtime.model primitives) declaration.params.toList
          sourceArguments sourceState =
        some boundState}
    {stateRelation :
      refinement.StateRelation sourceState initialMemory}
    (lexicalEntry :
      LexicalEntry
        refinement.jumpRuntime.toJumpRuntimeRefinement directContext
        initialLoweringState initialLocals initialTemps initialMemory
        sourceJoins sourceState (.jmp fvarId arguments))
    (selectedJoin :
      LexicalEntry.SelectedJoin
        (declaration := declaration) lexicalEntry)
    (partialApplicationLocalsReady :
      PartialApplicationLocalReadiness.Environment
        directContext clightContext function sourceJoins
        (.jmp fvarId arguments))
    {argumentReads :
      RemainingFVarReads
        refinement.jumpRuntime.toJumpRuntimeRefinement
        directContext initialLoweringState initialLocals initialTemps
        initialMemory arguments.toList sourceArguments}
    {entryReads :
      ScopedJumpCapturedReadBoundary
        refinement.jumpRuntime.toJumpRuntimeRefinement
        directContext selectedJoin.selection.captureScope
        initialLoweringState initialLocals initialTemps initialMemory
        sourceState}
    (setup :
      JumpEdgeSetup clightContext refinement directContext
        functionEntry function sourceResult continuation clightTail
        (placedBodyLoweringState := placedBodyLoweringState)
        (placedBodyTail := placedBodyTail)
        sourceJoin argumentsEvaluated binding
        stateRelation argumentReads entryReads) :
    refinement.EntryRelation directContext function
      setup.bodyLowering.lowering.basicInitialState
      setup.bodyContinuation setup.bodyLocals setup.bodyTemps
      setup.bodyMemory sourceJoins boundState declaration.value
      sourceResult setup.bodyLowering.lowering.clightJoins := by
  let bodyReads :=
    setup.argumentsExecution.finalReadBoundary.relocateLoweringState
      setup.bodyCapturedReadsResolve
  let bodyLexicalEntry :
      LexicalEntry
        refinement.jumpRuntime.toJumpRuntimeRefinement directContext
        setup.bodyInitialLoweringState setup.bodyLocals setup.bodyTemps
        setup.bodyMemory sourceJoins boundState declaration.value := {
    globals := lexicalEntry.globals
    globalsCovered := lexicalEntry.globalsCovered
    limits := lexicalEntry.limits
    limits_eq_lean64 := lexicalEntry.limits_eq_lean64
    scope :=
      selectedJoin.selection.captureScope.addParams
        declaration.params.toList
    lexicalJoins := selectedJoin.selection.captureJoins
    ready := selectedJoin.selection.bodyReady
    cNamesReady := selectedJoin.bodyCNamesReady
    jumpTypesReady := selectedJoin.bodyJumpTypesReady
    joinResolutionReady := selectedJoin.bodyJoinResolutionReady
    selfCallsReady := selectedJoin.bodySelfCallsReady
    partialApplicationsReady :=
      selectedJoin.bodyPartialApplicationsReady
    objectRepresentationsReady :=
      selectedJoin.bodyObjectRepresentationsReady
    history :=
      selectedJoin.selection.captureHistory.addParams
        declaration.params.toList
    localOrigins :=
      setup.bodyLocalOrigins selectedJoin.selection.captureHistory
        selectedJoin.captureLocalOrigins
    joinsAgree :=
      JoinEnv.AgreesOnLexicalJoins.addParams
        (selectedJoin.selection.captureAgreement.trans
          (lexicalEntry.joinsAgree.restrict
            selectedJoin.selection.captureExtends))
        declaration.params.toList
    joinReadiness :=
      selectedJoin.captureJoinReadiness.addParams
        declaration.params.toList
    joinLocals :=
      (setup.bodyJoinLocals
          selectedJoin.selection.captureHistory
          selectedJoin.captureJoinReadiness
          selectedJoin.captureJoinLocals).addParams
        declaration.params.toList
    capturedReads := bodyReads
  }
  have bodyInvariant :
      RuntimeRefinement.EntryInvariant
        refinement directContext function setup.bodyInitialLoweringState
        setup.bodyLocals setup.bodyTemps setup.bodyMemory sourceJoins
        boundState declaration.value := {
    state :=
      setup.argumentsExecution.finalStateRelation
    targetLocalsMatch := setup.bodyTargetLocalsMatch
    lexicalEntry := ⟨bodyLexicalEntry⟩
    storesAvailable := setup.bodyStoresAvailable
    localEntry :=
      setup.bodyLocalEntry.rebaseLoweringStateWithAgreement
        setup.bodyInitialIdentifiers
    currentParameterLocals := setup.bodyCurrentParameterLocals
    partialApplicationLocalsReady :=
      partialApplicationLocalsReady.enterJoin sourceJoin
  }
  exact setup.bodyLowering.lowering.childEntry bodyInvariant

/-- Assemble the generic checked jump resources from the pieces. -/
noncomputable def toJumpEdgeResources
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      RuntimeRefinement primitives model clightContext}
    {directContext : Direct.Context}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {sourceJoins : JoinEnv}
    {sourceState boundState : Runtime.State}
    {fvarId : FVarId}
    {arguments : Array (Arg .impure)}
    {declaration : FunDecl .impure}
    {sourceArguments : List Runtime.Value}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {initialLoweringState : ToClight.State}
    {continuation : ClightSemantics.Continuation model}
    {initialLocals : ClightSemantics.LocalEnvironment model}
    {initialTemps : ClightSemantics.TempEnvironment model}
    {initialMemory : model.Memory}
    {clightTail : List Clight.Statement}
    {placedBodyLoweringState : ToClight.State}
    {placedBodyTail : List Clight.Statement}
    {sourceJoin : sourceJoins fvarId = some declaration}
    {argumentsEvaluated :
      EvalArgs (Runtime.model primitives) sourceState arguments.toList
        sourceArguments}
    {binding :
      bindParams (Runtime.model primitives) declaration.params.toList
          sourceArguments sourceState =
        some boundState}
    {stateRelation :
      refinement.StateRelation sourceState initialMemory}
    {scope : Scope}
    {argumentReads :
      RemainingFVarReads
        refinement.jumpRuntime.toJumpRuntimeRefinement
        directContext initialLoweringState initialLocals initialTemps
        initialMemory arguments.toList sourceArguments}
    {entryReads :
      ScopedJumpCapturedReadBoundary
        refinement.jumpRuntime.toJumpRuntimeRefinement
        directContext scope initialLoweringState initialLocals initialTemps
        initialMemory sourceState}
    (setup :
      JumpEdgeSetup clightContext refinement directContext
        functionEntry function sourceResult continuation clightTail
        (placedBodyLoweringState := placedBodyLoweringState)
        (placedBodyTail := placedBodyTail)
        sourceJoin argumentsEvaluated binding
        stateRelation argumentReads entryReads)
    (body :
      RecursiveSimulation.RecursiveBasicBlockSimulation
        (PinnedResultRelation
          (refinement.ResultRelation continuation.callContinuation)
          sourceResult)
        directContext clightContext
        setup.bodyLowering.lowering.basicInitialState functionEntry function
        setup.bodyContinuation setup.bodyLocals setup.bodyTemps
        setup.bodyMemory sourceJoins boundState declaration.value sourceResult
        setup.bodyLowering.lowering.clightJoins) :
    JumpEdgeResources
      (refinement.ResultRelation continuation.callContinuation)
      directContext clightContext functionEntry function
      (initialLoweringState := initialLoweringState)
      (continuation := continuation)
      (initialLocals := initialLocals)
      (initialTemps := initialTemps)
      (initialMemory := initialMemory)
      (sourceState := sourceState)
      (fvarId := fvarId)
      (arguments := arguments)
      (sourceArguments := sourceArguments)
      (clightTail := clightTail)
      body where
  finalLoweringState := setup.finalLoweringState
  surfaceArguments := setup.surfaceArguments
  assignments :=
    refinedJumpAssignments declaration.params.toList
      setup.surfaceArguments
  bodyStatements := setup.bodyStatements
  resources := {
    emission := setup.emission
    sourceJoin := sourceJoin
    evaluatedArguments := argumentsEvaluated
    binding := setup.argumentsExecution.sourceBinding
    target :=
      (setup.bodyPlacement body).toTargetExecution
        setup.argumentsExecution
  }

end JumpEdgeSetup

/--
Decomposed resources for one jump edge.

The provider exposes shared Clight memory/cast laws, one operational resource
package per source argument, and only the generated label/body structure
specific to this edge. Static emitted-name and representation conditions come
from the lexical compiler certificate. The complete assignment execution is
derived by
`JumpEdgeSetup.ofArgumentResources`.
-/
structure JumpEdgeProvider
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    (clightContext : ToClight.Context)
    (refinement :
      RuntimeRefinement primitives model clightContext)
    (directContext : Direct.Context)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (lowered : ToClight.LoweredFunction)
    {sourceJoins : JoinEnv}
    {sourceState boundState : Runtime.State}
    {fvarId : FVarId}
    {arguments : Array (Arg .impure)}
    {declaration : FunDecl .impure}
    {sourceArguments : List Runtime.Value}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (sourceJoin : sourceJoins fvarId = some declaration)
    (argumentsEvaluated :
      EvalArgs (Runtime.model primitives) sourceState arguments.toList
        sourceArguments)
    (binding :
      bindParams (Runtime.model primitives) declaration.params.toList
          sourceArguments sourceState =
        some boundState) : Prop where
  localMemoryBoundary :
    JumpLocalMemoryBoundary model clightContext
  assignmentMemoryLaws :
    JumpAssignmentMemoryLaws model
  storeAvailabilityLaws :
    JumpStoreAvailabilityLaws model
  castCompatibility :
    JumpValueCastCompatibility
      refinement.jumpRuntime.toJumpRuntimeRefinement
  argumentResources :
    JumpArgumentResourceLaws clightContext
      refinement.jumpRuntime directContext lowered.function
  structural :
    ∀ {initialLoweringState : ToClight.State}
      {continuation : ClightSemantics.Continuation model}
      {initialLocals : ClightSemantics.LocalEnvironment model}
      {initialTemps : ClightSemantics.TempEnvironment model}
      {initialMemory : model.Memory}
      {clightTail : List Clight.Statement},
    refinement.EntryRelation directContext lowered.function
        initialLoweringState continuation initialLocals initialTemps
        initialMemory sourceJoins sourceState (.jmp fvarId arguments)
        sourceResult clightTail →
    Nonempty
      (JumpStructuralSetup
        (sourceJoins := sourceJoins)
        (boundState := boundState)
        (fvarId := fvarId)
        (arguments := arguments)
        (declaration := declaration)
        clightContext refinement directContext functionEntry lowered
        sourceResult initialLoweringState continuation clightTail)

namespace JumpEdgeProvider

/--
Derive the generic jump induction law from exact generated assignments and
the checked label transfer supplied by the provider.
-/
theorem toJumpEdgeLaw
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      RuntimeRefinement primitives model clightContext}
    {directContext : Direct.Context}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {lowered : ToClight.LoweredFunction}
    {sourceJoins : JoinEnv}
    {sourceState boundState : Runtime.State}
    {fvarId : FVarId}
    {arguments : Array (Arg .impure)}
    {declaration : FunDecl .impure}
    {sourceArguments : List Runtime.Value}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {sourceJoin : sourceJoins fvarId = some declaration}
    {argumentsEvaluated :
      EvalArgs (Runtime.model primitives) sourceState arguments.toList
        sourceArguments}
    {binding :
      bindParams (Runtime.model primitives) declaration.params.toList
          sourceArguments sourceState =
        some boundState}
    (provider :
      JumpEdgeProvider clightContext refinement directContext
        functionEntry lowered (sourceResult := sourceResult)
        sourceJoin argumentsEvaluated binding) :
    JumpEdgeLaw refinement.ResultRelation directContext clightContext
      functionEntry lowered.function
      (refinement.EntryRelation directContext lowered.function)
      (sourceJoins := sourceJoins)
      (sourceState := sourceState)
      (boundState := boundState)
      (fvarId := fvarId)
      (arguments := arguments)
      (declaration := declaration)
      (sourceArguments := sourceArguments)
      (sourceResult := sourceResult) where
  edge := by
    intro initialLoweringState continuation initialLocals initialTemps
      initialMemory clightTail parentEntry
    have stateRelation :=
      RuntimeRefinement.EntryRelation.state parentEntry
    have targetLocalsMatch := parentEntry.1.targetLocalsMatch
    rcases
        RuntimeRefinement.EntryRelation.lexicalEntry parentEntry with
      ⟨lexicalEntry⟩
    rcases lexicalEntry.selectJoin sourceJoin with
      ⟨selectedJoin⟩
    let argumentReads :=
      ScopedJumpCapturedReadBoundary.evalArgsRemainingFVarReads
        selectedJoin.argumentsReady lexicalEntry.capturedReads
        argumentsEvaluated
    let entryReads :=
      ScopedJumpCapturedReadBoundary.restrict
        selectedJoin.selection.captureExtends
        lexicalEntry.capturedReads
    have storesAvailable :
        ClightSemantics.ByValueLocalStoreAvailable
          model initialLocals initialMemory :=
      RuntimeRefinement.EntryRelation.storesAvailable parentEntry
    have localEntry :
      JumpLocalEntry model clightContext directContext
          lowered.function initialLoweringState initialLocals :=
      RuntimeRefinement.EntryRelation.localEntry parentEntry
    rcases provider.structural
        (initialLoweringState := initialLoweringState)
        (continuation := continuation)
        (clightTail := clightTail) parentEntry with
      ⟨structural⟩
    rcases JumpEdgeSetup.ofArgumentResources
        (sourceJoin := sourceJoin)
        (argumentsEvaluated := argumentsEvaluated)
        (binding := binding)
        (stateRelation := stateRelation)
        targetLocalsMatch
        (argumentReads := argumentReads)
        (entryReads := entryReads)
        selectedJoin.selection.captureHistory
        selectedJoin.captureLocalOrigins
        structural provider.localMemoryBoundary
        provider.assignmentMemoryLaws provider.storeAvailabilityLaws
        provider.castCompatibility
        provider.argumentResources
        selectedJoin.resolution
        selectedJoin.selection.declarationId
        selectedJoin.cNamesStable
        selectedJoin.jumpTypesReady
        storesAvailable localEntry with
      ⟨setup⟩
    refine
      ⟨setup.bodyLowering.lowering.basicInitialState,
        setup.bodyContinuation, setup.bodyLocals,
        setup.bodyTemps, setup.bodyMemory,
        setup.bodyLowering.lowering.clightJoins,
        JumpEdgeSetup.bodyEntry lexicalEntry selectedJoin
          parentEntry.1.partialApplicationLocalsReady setup,
        setup.bodyContinuation_callContinuation, ?_⟩
    intro body
    exact ⟨setup.toJumpEdgeResources body⟩

end JumpEdgeProvider

end LeanCodegen.EmitC.Simulation

/-!
## Located jump targets

A jump transfers control to a join label nested inside the
generated function's entry label and emitted-code block. This module locates
that exact join body as a compositional `StatementRegion`, then couples it to
the checked recursive lowering used by the jump edge.
-/

namespace LeanCodegen.EmitC.Simulation

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC.SemanticBridge

/--
The exact body selected by a generated jump label, together with its
continuation and duplicate-free internal label inventory.
-/
structure LocatedJumpLabelBody
    (model : ClightSemantics.Model)
    (function : Clight.Function)
    (functionContinuation : ClightSemantics.Continuation model)
    (label : Clight.Ident)
    (bodyStatements : List Clight.Statement)
    (placement :
      JumpLabelPlacement model function functionContinuation label
        bodyStatements) : Prop where
  occurrence :
    StatementRegion model function functionContinuation
      (ClightSemantics.Continuation.afterSourceSeq placement.codeAfter
        (ClightSemantics.Continuation.afterSourceSeq placement.outerAfter
          functionContinuation.callContinuation))
      (Clight.Statement.sourceSeq bodyStatements)
  bodyLabelsNodup :
    (Clight.StatementList.declaredLabels bodyStatements).Nodup

namespace JumpLabelPlacement

/--
Locate the nested generated join body using the duplicate-free label
inventory of the complete lowered function.
-/
theorem locateBody
    {model : ClightSemantics.Model}
    {function : Clight.Function}
    {functionContinuation : ClightSemantics.Continuation model}
    {label : Clight.Ident}
    {bodyStatements : List Clight.Statement}
    (placement :
      JumpLabelPlacement model function functionContinuation label
        bodyStatements)
    (functionLabelsNodup :
      function.body.declaredLabels.Nodup) :
    LocatedJumpLabelBody model function functionContinuation label
      bodyStatements placement := by
  let targetStatement :=
    Clight.Statement.label label
      (Clight.Statement.sourceSeq bodyStatements)
  let codeStatement :=
    Clight.Statement.sourceSeq
      (placement.codeBefore ++ targetStatement :: placement.codeAfter)
  let entryBody :=
    Clight.Statement.sourceSeq [codeStatement]
  let entryStatement :=
    Clight.Statement.label placement.entryLabel entryBody
  have wholeInventoryNodup :
      ((Clight.StatementList.declaredLabels placement.outerBefore ++
          entryStatement.declaredLabels) ++
        Clight.StatementList.declaredLabels placement.outerAfter).Nodup := by
    rw [placement.functionBody] at functionLabelsNodup
    simpa only [entryStatement, entryBody, codeStatement, targetStatement,
      Clight.Statement.declaredLabels_sourceSeq,
      Clight.StatementList.declaredLabels_append,
      Clight.StatementList.declaredLabels, List.append_assoc] using
        functionLabelsNodup
  have outerEntryNodup :
      (Clight.StatementList.declaredLabels placement.outerBefore ++
        entryStatement.declaredLabels).Nodup :=
    (List.nodup_append.mp wholeInventoryNodup).1
  have outerEntryDisjoint :
      LabelInventoriesDisjoint
        (Clight.StatementList.declaredLabels placement.outerBefore)
        entryStatement.declaredLabels :=
    LabelInventoriesDisjoint.of_nodup_append outerEntryNodup
  have entryStatementLabelsNodup :
      entryStatement.declaredLabels.Nodup :=
    (List.nodup_append.mp outerEntryNodup).2.1
  have entryLabelBodyLabelsNodup :
      (placement.entryLabel :: entryBody.declaredLabels).Nodup := by
    simpa only [entryStatement, Clight.Statement.declaredLabels] using
      entryStatementLabelsNodup
  have entryLabelAbsent :
      entryBody.LabelAbsent placement.entryLabel := by
    rw [Clight.Statement.labelAbsent_iff_not_mem_declaredLabels]
    exact (List.nodup_cons.mp entryLabelBodyLabelsNodup).1
  have entryBodyLabelsNodup :
      entryBody.declaredLabels.Nodup :=
    (List.nodup_cons.mp entryLabelBodyLabelsNodup).2
  have functionRegion :
      StatementRegion model function functionContinuation
        functionContinuation.callContinuation function.body :=
    StatementRegion.ofFunctionBody
  have entryOccurrence :
      StatementRegion model function functionContinuation
        (ClightSemantics.Continuation.afterSourceSeq placement.outerAfter
          functionContinuation.callContinuation)
        entryStatement := by
    apply functionRegion.nest
    rw [placement.functionBody]
    exact
      StatementSubregion.sourceSeqStatement
        placement.outerBefore placement.outerAfter entryStatement
        functionContinuation.callContinuation outerEntryDisjoint
  have entryBodyOccurrence :
      StatementRegion model function functionContinuation
        (ClightSemantics.Continuation.afterSourceSeq placement.outerAfter
          functionContinuation.callContinuation)
        entryBody :=
    entryOccurrence.nest
      (StatementSubregion.labelBody placement.entryLabel entryBody
        (ClightSemantics.Continuation.afterSourceSeq placement.outerAfter
          functionContinuation.callContinuation)
        entryLabelAbsent)
  have codeOccurrence :
      StatementRegion model function functionContinuation
        (ClightSemantics.Continuation.afterSourceSeq placement.outerAfter
          functionContinuation.callContinuation)
        codeStatement := by
    simpa only [entryBody, Clight.Statement.sourceSeq_singleton] using
      entryBodyOccurrence
  have codeStatementLabelsNodup :
      codeStatement.declaredLabels.Nodup := by
    simpa only [entryBody, Clight.Statement.declaredLabels_sourceSeq,
      Clight.StatementList.declaredLabels, List.append_nil] using
        entryBodyLabelsNodup
  have codeInventoryNodup :
      ((Clight.StatementList.declaredLabels placement.codeBefore ++
          targetStatement.declaredLabels) ++
        Clight.StatementList.declaredLabels placement.codeAfter).Nodup := by
    simpa only [codeStatement, targetStatement,
      Clight.Statement.declaredLabels_sourceSeq,
      Clight.StatementList.declaredLabels_append,
      Clight.StatementList.declaredLabels, List.append_assoc] using
        codeStatementLabelsNodup
  have codeTargetNodup :
      (Clight.StatementList.declaredLabels placement.codeBefore ++
        targetStatement.declaredLabels).Nodup :=
    (List.nodup_append.mp codeInventoryNodup).1
  have codeTargetDisjoint :
      LabelInventoriesDisjoint
        (Clight.StatementList.declaredLabels placement.codeBefore)
        targetStatement.declaredLabels :=
    LabelInventoriesDisjoint.of_nodup_append codeTargetNodup
  have targetStatementLabelsNodup :
      targetStatement.declaredLabels.Nodup :=
    (List.nodup_append.mp codeTargetNodup).2.1
  have targetLabelBodyLabelsNodup :
      (label ::
        (Clight.Statement.sourceSeq bodyStatements).declaredLabels).Nodup := by
    simpa only [targetStatement, Clight.Statement.declaredLabels] using
      targetStatementLabelsNodup
  have targetLabelAbsent :
      (Clight.Statement.sourceSeq bodyStatements).LabelAbsent label := by
    rw [Clight.Statement.labelAbsent_iff_not_mem_declaredLabels]
    exact (List.nodup_cons.mp targetLabelBodyLabelsNodup).1
  have bodyLabelsNodup :
      (Clight.StatementList.declaredLabels bodyStatements).Nodup := by
    simpa only [Clight.Statement.declaredLabels_sourceSeq] using
      (List.nodup_cons.mp targetLabelBodyLabelsNodup).2
  have targetOccurrence :
      StatementRegion model function functionContinuation
        (ClightSemantics.Continuation.afterSourceSeq placement.codeAfter
          (ClightSemantics.Continuation.afterSourceSeq placement.outerAfter
            functionContinuation.callContinuation))
        targetStatement := by
    apply codeOccurrence.nest
    exact
      StatementSubregion.sourceSeqStatement
        placement.codeBefore placement.codeAfter targetStatement
        (ClightSemantics.Continuation.afterSourceSeq placement.outerAfter
          functionContinuation.callContinuation)
        codeTargetDisjoint
  exact {
    occurrence :=
      targetOccurrence.nest
        (StatementSubregion.labelBody label
          (Clight.Statement.sourceSeq bodyStatements)
          (ClightSemantics.Continuation.afterSourceSeq placement.codeAfter
            (ClightSemantics.Continuation.afterSourceSeq
              placement.outerAfter
              functionContinuation.callContinuation))
          targetLabelAbsent)
    bodyLabelsNodup := bodyLabelsNodup
  }

end JumpLabelPlacement

namespace LoweredFunctionJoinPlacement

/--
Locate the checked lowering of one declared join body inside its complete
generated function.

This theorem is compiler-only: it depends on the exact join placement, the
singleton body lowering, and uniqueness of generated labels. Runtime-specific
jump relations can therefore share the same occurrence proof.
-/
theorem locatedBodyCodeRegion
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {declaration : FunDecl .impure}
    {lowered : ToClight.LoweredFunction}
    {label : Clight.Ident}
    (joinPlacement :
      LoweredFunctionJoinPlacement (model := model) directContext
        clightContext declaration lowered label)
    (bodyLowering :
      SingletonEmittedCodeLowering directContext clightContext
        declaration.value joinPlacement.body
        joinPlacement.bodyInitialLoweringState
        joinPlacement.bodyFinalLoweringState
        joinPlacement.labelBodyStatements)
    {functionContinuation : ClightSemantics.Continuation model}
    (functionLabelsNodup :
      lowered.function.body.declaredLabels.Nodup) :
    Nonempty
      (Σ regionContinuation : ClightSemantics.Continuation model,
        CodeRegion model directContext clightContext
          lowered.function lowered.stringTable
          bodyLowering.lowering.basicInitialState
          functionContinuation regionContinuation declaration.value
          bodyLowering.lowering.clightJoins) := by
  let labelPlacement :=
    joinPlacement.toJumpLabelPlacement
      (jumpContinuation := functionContinuation)
  let located :=
    LeanCodegen.EmitC.Simulation.JumpLabelPlacement.locateBody
      labelPlacement functionLabelsNodup
  have bodyCodeOccurrence :
      StatementRegion model lowered.function functionContinuation
        (ClightSemantics.Continuation.afterSourceSeq labelPlacement.codeAfter
          (ClightSemantics.Continuation.afterSourceSeq
            labelPlacement.outerAfter
            functionContinuation.callContinuation))
        (Clight.Statement.sourceSeq
          (bodyLowering.lowering.clightBasic ++
            bodyLowering.lowering.clightJoins)) := by
    have occurrence := located.occurrence
    have bodyStatementShape :
        Clight.Statement.sourceSeq joinPlacement.labelBodyStatements =
          Clight.Statement.sourceSeq
            (bodyLowering.lowering.clightBasic ++
              bodyLowering.lowering.clightJoins) := by
      calc
        Clight.Statement.sourceSeq joinPlacement.labelBodyStatements =
            Clight.Statement.sourceSeq [bodyLowering.clightBody] :=
          congrArg Clight.Statement.sourceSeq bodyLowering.bodies_eq
        _ = bodyLowering.clightBody :=
          Clight.Statement.sourceSeq_singleton bodyLowering.clightBody
        _ = Clight.Statement.sourceSeq
              (bodyLowering.lowering.clightBasic ++
                bodyLowering.lowering.clightJoins) :=
          bodyLowering.lowering.clightBodyShape
    rw [bodyStatementShape] at occurrence
    exact occurrence
  have bodyCodeLabelsNodup :
      (Clight.StatementList.declaredLabels
        (bodyLowering.lowering.clightBasic ++
          bodyLowering.lowering.clightJoins)).Nodup := by
    have labels := located.bodyLabelsNodup
    have bodyLabelsShape :
        Clight.StatementList.declaredLabels
            joinPlacement.labelBodyStatements =
          Clight.StatementList.declaredLabels
            (bodyLowering.lowering.clightBasic ++
              bodyLowering.lowering.clightJoins) := by
      calc
        Clight.StatementList.declaredLabels
            joinPlacement.labelBodyStatements =
            Clight.StatementList.declaredLabels [bodyLowering.clightBody] :=
          congrArg Clight.StatementList.declaredLabels
            bodyLowering.bodies_eq
        _ = bodyLowering.clightBody.declaredLabels := by
          simp only [Clight.StatementList.declaredLabels,
            List.append_nil]
        _ = Clight.StatementList.declaredLabels
              (bodyLowering.lowering.clightBasic ++
                bodyLowering.lowering.clightJoins) := by
          calc
            bodyLowering.clightBody.declaredLabels =
                (Clight.Statement.sourceSeq
                  (bodyLowering.lowering.clightBasic ++
                    bodyLowering.lowering.clightJoins)
                ).declaredLabels :=
              congrArg Clight.Statement.declaredLabels
                bodyLowering.lowering.clightBodyShape
            _ = Clight.StatementList.declaredLabels
                  (bodyLowering.lowering.clightBasic ++
                    bodyLowering.lowering.clightJoins) :=
              Clight.Statement.declaredLabels_sourceSeq _
    rw [bodyLabelsShape] at labels
    exact labels
  have bodySplitLabelsNodup :
      (Clight.StatementList.declaredLabels
          bodyLowering.lowering.clightBasic ++
        Clight.StatementList.declaredLabels
          bodyLowering.lowering.clightJoins).Nodup := by
    rw [← Clight.StatementList.declaredLabels_append]
    exact bodyCodeLabelsNodup
  have bodyBasicJoinDisjoint :
      LabelInventoriesDisjoint
        (Clight.StatementList.declaredLabels
          bodyLowering.lowering.clightBasic)
        (Clight.StatementList.declaredLabels
          bodyLowering.lowering.clightJoins) :=
    LabelInventoriesDisjoint.of_nodup_append bodySplitLabelsNodup
  let regionContinuation :=
    ClightSemantics.Continuation.afterSourceSeq labelPlacement.codeAfter
      (ClightSemantics.Continuation.afterSourceSeq
        labelPlacement.outerAfter functionContinuation.callContinuation)
  let bodyRegion :
      CodeRegion model directContext clightContext
        lowered.function lowered.stringTable
        bodyLowering.lowering.basicInitialState
        functionContinuation regionContinuation declaration.value
        bodyLowering.lowering.clightJoins := {
    lowering := {
      surfaceStatements := bodyLowering.lowering.surfaceBasic
      clightStatements := bodyLowering.lowering.clightBasic
      finalState := bodyLowering.lowering.basicFinalState
      emission := bodyLowering.lowering.basicEmission
      lowering := bodyLowering.lowering.basicLowering
    }
    occurrence := bodyCodeOccurrence
    functionLabelsNodup := functionLabelsNodup
    joinInitialState := bodyLowering.lowering.basicFinalState
    basicFinalVariableMember := fun _ member => member
    basicFinalStringEntryMember := fun _ member => member
    joinLowering :=
      JoinTailLoweringCertificate.ofEmittedCode bodyLowering.lowering
    joinOccurrence :=
      bodyCodeOccurrence.sourceSeqSuffix bodyBasicJoinDisjoint
    codeLabelsNodup := bodyCodeLabelsNodup
    joinLabelsNodup :=
      (List.nodup_append.mp bodySplitLabelsNodup).2.1
    joinFinalVariableMember := by
      intro item member
      have bodyFinalMember :
          item ∈ joinPlacement.bodyFinalLoweringState.variables := by
        rw [bodyLowering.lowering.finalStateShape]
        exact member
      have codeAfterMember :
          item ∈ joinPlacement.codeFinalState.variables :=
        ToClight.lowerStatements_preservesVariable clightContext
          joinPlacement.surfaceCodeAfter
          joinPlacement.bodyFinalLoweringState
          joinPlacement.clightCodeAfter
          joinPlacement.codeFinalState item
          joinPlacement.codeAfterLowering bodyFinalMember
      rw [joinPlacement.functionVariables]
      simpa using codeAfterMember
    joinFinalStringEntryMember := by
      intro entry member
      have bodyFinalMember :
          entry ∈ joinPlacement.bodyFinalLoweringState.stringTable.entries := by
        rw [bodyLowering.lowering.finalStateShape]
        exact member
      have codeAfterMember :
          entry ∈ joinPlacement.codeFinalState.stringTable.entries :=
        (ToClight.lowerStatements_preservesStringRegistry
          clightContext joinPlacement.surfaceCodeAfter
          joinPlacement.bodyFinalLoweringState
          joinPlacement.clightCodeAfter joinPlacement.codeFinalState
          joinPlacement.codeAfterLowering).entries entry bodyFinalMember
      rw [joinPlacement.functionStringTable]
      exact codeAfterMember
  }
  exact ⟨⟨regionContinuation, bodyRegion⟩⟩

end LoweredFunctionJoinPlacement

end LeanCodegen.EmitC.Simulation
