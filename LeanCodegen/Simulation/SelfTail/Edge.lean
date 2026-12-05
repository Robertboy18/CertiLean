/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Relation
import LeanCodegen.Simulation.SelfTail.Buffered
import LeanCodegen.Simulation.SelfTail.Direct

/-!
# The self-tail-call edge

Self tail calls emitted as parameter copies and a jump to the function start, in
the direct and filtered forms.
-/

/-!
## Direct self-tail execution

The parameter destinations, the per-argument and per-operation resources, and
the final state of a self-tail call whose arguments are stored directly into the
parameters, in order.
-/

namespace LeanCodegen.EmitC.Simulation

open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC.RuntimeRefinement

/--
The current-function parameter certificate specialized to self-tail
assignment execution.

Current parameters may be represented either by Clight function parameters or
by automatic locals introduced by boxed-entry unpacking.
-/
abbrev SelfTailDestination
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (_refinement :
      JumpRuntimeRefinement (Runtime.model primitives) model clightContext)
    (directContext : Direct.Context)
    (function : Clight.Function)
    (loweringState : ToClight.State)
    (parameter : Param .impure) : Type :=
  FunctionParameterLocal directContext clightContext function
    loweringState parameter

/-- Concrete cast resources for one changed captured self-tail argument. -/
structure SelfTailCapturedStepResources
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (refinement :
      ErasedJumpRuntimeRefinement
        (Runtime.model primitives) model clightContext)
    (directContext : Direct.Context)
    (function : Clight.Function)
    (parameter : Param .impure)
    (loweringState : ToClight.State)
    (destination :
      SelfTailDestination refinement.toJumpRuntimeRefinement
        directContext function loweringState parameter)
    (targetLocals : ClightSemantics.LocalEnvironment model)
    (targetTemps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (argumentId : Lean.FVarId)
    (sourceValue : Runtime.Value)
    (read :
      CapturedLocalRead refinement.toJumpRuntimeRefinement directContext
        loweringState targetLocals targetTemps memory argumentId
        sourceValue) : Type where
  converted : model.Value
  cast :
    model.cast read.targetValue
        (ToClight.decayArray
          (ToClight.localExpr read.sourceBinding)).typeOf
        destination.generatedLocal.binding.type memory =
      some converted

/--
Concrete execution resources for one erased self-tail argument, including the
exact generated `lean_box(0)` call and its cast to the destination local.
-/
structure SelfTailErasedStepResources
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (refinement :
      ErasedJumpRuntimeRefinement
        (Runtime.model primitives) model clightContext)
    (directContext : Direct.Context)
    (function : Clight.Function)
    (parameter : Param .impure)
    (initialLoweringState : ToClight.State)
    (destination :
      SelfTailDestination refinement.toJumpRuntimeRefinement
        directContext function initialLoweringState parameter)
    (targetLocals : ClightSemantics.LocalEnvironment model)
    (targetTemps : ClightSemantics.TempEnvironment model)
    (targetMemory : model.Memory) : Type where
  functionLoweringState : ToClight.State
  argumentLoweringState : ToClight.State
  middleLoweringState : ToClight.State
  callMemory : model.Memory
  surfaceZero : Surface.Expr
  clightFunction : Clight.Expr
  clightArguments : List Clight.Expr
  clightResult : Clight.CType
  result : Clight.Ident
  argumentTypes : List Clight.CType
  convention : Clight.CallingConvention
  external : Clight.ExternalFunction
  functionValue : model.Value
  zeroValue : model.Value
  resultValue : model.Value
  converted : model.Value
  trace : model.Trace
  cast :
    model.cast resultValue clightResult
        destination.generatedLocal.binding.type callMemory =
      some converted
  zeroEmission :
    Direct.natLiteral directContext 0 = .ok surfaceZero
  lowerFunction :
    (ToClight.lowerExpr clightContext
      (Direct.runtimeFunctionWithPrototype
        "lean_box" .leanObjectPointer
        Direct.boxParameterTypes)).run initialLoweringState =
      .ok
        ({ setup := [], value := clightFunction },
          functionLoweringState)
  lowerArguments :
    (ToClight.lowerExprList clightContext [surfaceZero]).run
        functionLoweringState =
      .ok (([], clightArguments), argumentLoweringState)
  lowerResult :
    ToClight.ofType clightContext .leanObjectPointer =
      .ok clightResult
  fresh :
    (ToClight.freshTemporary clightContext clightResult).run
        argumentLoweringState =
      .ok (result, middleLoweringState)
  classify :
    model.classifyFunction clightFunction.typeOf =
      some (argumentTypes, clightResult, convention)
  evalFunction :
    ClightSemantics.EvalExpr model targetLocals targetTemps targetMemory
      clightFunction functionValue
  evalArguments :
    ClightSemantics.EvalExprList model targetLocals targetTemps targetMemory
      clightArguments argumentTypes [zeroValue]
  findFunction :
    model.findFunction functionValue =
      some (.external external argumentTypes clightResult convention)
  externalName :
    NamedExternal clightContext "lean_box" external
  externalCall :
    model.externalCall external [zeroValue] targetMemory trace resultValue
      callMemory

/--
Per-operation runtime resources for direct self-tail assignment execution.
The interface contains no whole-prefix execution assumption.
-/
structure SelfTailDirectResourceLaws
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    (clightContext : ToClight.Context)
    (refinement :
      ErasedJumpRuntimeRefinement
        (Runtime.model primitives) model clightContext)
    (directContext : Direct.Context)
    (function : Clight.Function) : Prop where
  captured :
    ∀ {parameter : Param .impure}
      {loweringState : ToClight.State}
      {targetLocals : ClightSemantics.LocalEnvironment model}
      {targetTemps : ClightSemantics.TempEnvironment model}
      {memory : model.Memory}
      {argumentId : Lean.FVarId}
      {sourceValue : Runtime.Value}
      (destination :
        SelfTailDestination refinement.toJumpRuntimeRefinement
          directContext function loweringState parameter)
      (read :
        CapturedLocalRead refinement.toJumpRuntimeRefinement directContext
          loweringState targetLocals targetTemps memory argumentId
          sourceValue),
      Nonempty
        (SelfTailCapturedStepResources refinement directContext
          function parameter loweringState destination targetLocals
          targetTemps memory argumentId sourceValue read)
  erased :
    ∀ {parameter : Param .impure}
      {initialLoweringState : ToClight.State}
      {targetLocals : ClightSemantics.LocalEnvironment model}
      {targetTemps : ClightSemantics.TempEnvironment model}
      {targetMemory : model.Memory}
      (destination :
        SelfTailDestination refinement.toJumpRuntimeRefinement
          directContext function initialLoweringState parameter),
      Nonempty
        (SelfTailErasedStepResources refinement directContext
          function parameter initialLoweringState destination targetLocals
          targetTemps targetMemory)

/-- Final exact state and generated lists of the direct self-tail pass. -/
structure SelfTailDirectResult
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (refinement :
      ErasedJumpRuntimeRefinement
        (Runtime.model primitives) model clightContext)
    (boundary :
      JumpLocalMemoryBoundary model clightContext)
    (directContext : Direct.Context)
    (function : Clight.Function)
    (parameters : List (Param .impure))
    (arguments : List (Arg .impure))
    (sourceValues : List Runtime.Value)
    (initialLoweringState : ToClight.State)
    (targetLocals : ClightSemantics.LocalEnvironment model)
    (initialTemps : ClightSemantics.TempEnvironment model)
    (initialMemory : model.Memory)
    (reads :
      RemainingFVarReads refinement.toJumpRuntimeRefinement directContext
        initialLoweringState targetLocals initialTemps initialMemory
        arguments sourceValues) : Type where
  finalLoweringState : ToClight.State
  finalTemps : ClightSemantics.TempEnvironment model
  finalMemory : model.Memory
  surfaceValues : List Surface.Expr
  surfaceStatements : List Surface.Statement
  surfaceValuesEmission :
    arguments.mapM (Direct.emitArg directContext) = .ok surfaceValues
  finalStoresAvailable :
    ClightSemantics.ByValueLocalStoreAvailable
      model targetLocals finalMemory
  finalLocalEntry :
    JumpLocalEntry model clightContext directContext
      function finalLoweringState targetLocals
  execution :
    DirectTailCallStatementExecution refinement boundary directContext
      targetLocals parameters arguments sourceValues surfaceValues
      initialLoweringState finalLoweringState initialTemps finalTemps
      initialMemory finalMemory surfaceStatements reads

/--
Final direct execution re-indexed to the literal expression and assignment
lists stored by a successful tail-call decomposition.
-/
structure SelfTailDirectEmissionResult
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (refinement :
      ErasedJumpRuntimeRefinement
        (Runtime.model primitives) model clightContext)
    (boundary :
      JumpLocalMemoryBoundary model clightContext)
    (directContext : Direct.Context)
    (function : Clight.Function)
    {declaration : LetDecl .impure}
    {tailStatements : List Surface.Statement}
    (tailCall :
      LeanCodegen.EmitC.SemanticBridge.TailCallEmission
        directContext declaration tailStatements)
    (sourceValues : List Runtime.Value)
    (initialLoweringState : ToClight.State)
    (targetLocals : ClightSemantics.LocalEnvironment model)
    (initialTemps : ClightSemantics.TempEnvironment model)
    (initialMemory : model.Memory)
    (reads :
      RemainingFVarReads refinement.toJumpRuntimeRefinement directContext
        initialLoweringState targetLocals initialTemps initialMemory
        tailCall.arguments sourceValues) : Type where
  finalLoweringState : ToClight.State
  finalTemps : ClightSemantics.TempEnvironment model
  finalMemory : model.Memory
  finalStoresAvailable :
    ClightSemantics.ByValueLocalStoreAvailable
      model targetLocals finalMemory
  finalLocalEntry :
    JumpLocalEntry model clightContext directContext
      function finalLoweringState targetLocals
  execution :
    DirectTailCallStatementExecution refinement boundary directContext
      targetLocals tailCall.parameters tailCall.arguments sourceValues
      tailCall.surfaceArguments initialLoweringState finalLoweringState
      initialTemps finalTemps initialMemory finalMemory
      tailCall.assignments reads

namespace SelfTailDirectResourceLaws

end SelfTailDirectResourceLaws

end LeanCodegen.EmitC.Simulation

/-!
## Source filtering for self-tail calls

Self-tail emission removes parameter/argument pairs whose parameter
has impure `void` type. This module transports the actual source `EvalArgs`
derivation and lexical-read boundary through that exact filter.
-/

namespace LeanCodegen.EmitC.Simulation

open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.EmitC.SemanticBridge

/-- The two decompositions of one selected self-call use one array. -/
theorem selfTailCall_argumentArray_eq
    {directContext : Direct.Context}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {surfaceStatements : List Surface.Statement}
    (emission :
      SelfTailCallBasicBlockEmission directContext declaration next
        surfaceStatements) :
    emission.tailCall.argumentArray =
      emission.selection.argumentArray := by
  have declarationValues :
      LetValue.fap emission.tailCall.functionName
          emission.tailCall.argumentArray =
        LetValue.fap directContext.currentFunction
          emission.selection.argumentArray :=
    emission.tailCall.declarationValue.symm.trans
      emission.selection.declarationValue
  injection declarationValues

/--
Filtering parameter/argument pairs by non-void parameters transports the
corresponding source evaluation and filters the value list in lockstep.
-/
theorem evalArgs_filterVoid
    {rt : RuntimeModel}
    {sourceState : rt.State}
    {parameters : List (Param .impure)}
    {arguments : List (Arg .impure)}
    {sourceValues : List rt.Value}
    (arity : parameters.length = arguments.length)
    (evaluation :
      EvalArgs rt sourceState arguments sourceValues) :
    ∃ filteredValues,
      EvalArgs rt sourceState
        (((parameters.zip arguments).filter
          fun (parameter, _) => !parameter.type.isVoid).map Prod.snd)
        filteredValues := by
  induction evaluation generalizing parameters with
  | nil =>
      cases parameters with
      | nil =>
          exact ⟨[], .nil⟩
      | cons parameter parameters =>
          simp at arity
  | @cons argument value arguments values head tail induction =>
      cases parameters with
      | nil =>
          simp at arity
      | cons parameter parameters =>
          have tailArity : parameters.length = arguments.length :=
            Nat.succ.inj arity
          rcases induction tailArity with ⟨filteredValues, filteredEvaluation⟩
          cases parameterVoid : parameter.type.isVoid with
          | false =>
              exact
                ⟨value :: filteredValues, by
                  simpa [parameterVoid] using
                    EvalArgs.cons head filteredEvaluation⟩
          | true =>
              exact
                ⟨filteredValues, by
                  simpa [parameterVoid] using filteredEvaluation⟩

/-- Filtered values and generated-local reads for one source self-call. -/
structure SelfTailFilteredSource
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (refinement :
      JumpRuntimeRefinement
        (Runtime.model primitives) model clightContext)
    (directContext : Direct.Context)
    {sourceState : Runtime.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {surfaceStatements : List Surface.Statement}
    (emission :
      SelfTailCallBasicBlockEmission directContext declaration next
        surfaceStatements)
    (loweringState : ToClight.State)
    (targetLocals : ClightSemantics.LocalEnvironment model)
    (targetTemps : ClightSemantics.TempEnvironment model)
    (targetMemory : model.Memory) : Type where
  sourceValues : List Runtime.Value
  evaluation :
    EvalArgs (Runtime.model primitives) sourceState
      emission.tailCall.arguments sourceValues
  reads :
    RemainingFVarReads refinement directContext loweringState targetLocals
      targetTemps targetMemory emission.tailCall.arguments sourceValues

namespace SelfTailFilteredSource

end SelfTailFilteredSource

end LeanCodegen.EmitC.Simulation

/-!
## Self-tail execution

The emitter replaces a full application of the current function
followed by an immediate return with one of two exact generated-C prefixes:

* direct assignments into the current function parameters; or
* temporary declarations followed by a copy pass when assignments overlap.

Both branches end in `goto _start`. This module derives the source-call
certificate, exact tail-call decomposition, static readiness, branch
selection, and generated-function placement from the recursive
entry. The environment retains only the concrete Clight operations for the
selected prefix and the semantic adequacy of executing the resumed body.
-/

namespace LeanCodegen.EmitC.Simulation

open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.EmitC.SemanticBridge

/--
Occurrence-specific resources for the no-overwrite self-tail branch.

The retained source values are indexed by the emitter's post-void-filter
argument list. Operation laws, function-entry allocation, and writable
storage are supplied independently at the function or recursive-entry level.
-/
structure SelfTailDirectResources
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {directContext : Direct.Context}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {rootCode : Code .impure}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    {refinement :
      RuntimeRefinement primitives model clightContext}
    (boundary : JumpLocalMemoryBoundary model clightContext)
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {surfaceStatements : List Surface.Statement}
    (emission :
      SelfTailCallBasicBlockEmission directContext declaration next
        surfaceStatements)
    (sourceExecution :
      SelfTailCallSourceExecution (Runtime.model primitives) directContext
        declaration next surfaceStatements emission sourceJoins sourceState)
    (placement :
      EmittedFunctionStartPlacement directContext rootCode clightContext
        lowered continuation)
    (initialLoweringState : ToClight.State)
    (targetLocals : ClightSemantics.LocalEnvironment model)
    (initialTemps : ClightSemantics.TempEnvironment model)
    (initialMemory : model.Memory) : Type where
  noOverwrite :
    Direct.overwritesLaterParameter
        emission.tailCall.parameters emission.tailCall.arguments =
      false
  bodyRefinement :
    ∀ {sourceValues : List Runtime.Value}
        {reads :
          RemainingFVarReads refinement.jumpRuntime.toJumpRuntimeRefinement
            directContext initialLoweringState targetLocals initialTemps
            initialMemory emission.tailCall.arguments sourceValues}
        (result :
        SelfTailDirectEmissionResult refinement.jumpRuntime boundary
          directContext lowered.function emission.tailCall sourceValues
          initialLoweringState targetLocals initialTemps initialMemory reads),
      SelfTailCallBodyRefinement
        (PinnedResultRelation
          (refinement.ResultRelation continuation.callContinuation)
          (.returned sourceExecution.result
            ((Runtime.model primitives).write sourceExecution.callState
              declaration.fvarId sourceExecution.result)))
        sourceExecution functionEntry lowered.function
        (ClightSemantics.Continuation.afterSourceSeq
          (placement.toStartLabelPlacement).outerAfter
          continuation.callContinuation)
        targetLocals result.finalTemps result.finalMemory
        placement.bodyStatements

/--
Concrete execution resources for the overlap-buffered self-tail branch.

The declaration pass establishes readable generated temporaries; the copy pass
then transfers those values into the original parameter locals before the
generated jump re-enters the function body.
-/
structure SelfTailBufferedResources
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {directContext : Direct.Context}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {rootCode : Code .impure}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    {refinement :
      RuntimeRefinement primitives model clightContext}
    (boundary : JumpLocalMemoryBoundary model clightContext)
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {surfaceStatements : List Surface.Statement}
    (emission :
      SelfTailCallBasicBlockEmission directContext declaration next
        surfaceStatements)
    (readiness : TailCallReadinessCertificate emission.tailCall)
    (sourceExecution :
      SelfTailCallSourceExecution (Runtime.model primitives) directContext
        declaration next surfaceStatements emission sourceJoins sourceState)
    (placement :
      EmittedFunctionStartPlacement directContext rootCode clightContext
        lowered continuation)
    (initialLoweringState : ToClight.State)
    (targetLocals : ClightSemantics.LocalEnvironment model)
    (initialTemps : ClightSemantics.TempEnvironment model)
    (initialMemory : model.Memory) : Type where
  declarations : List Surface.Statement
  copies : List Surface.Statement
  declarationFinalLoweringState : ToClight.State
  declarationFinalTemps : ClightSemantics.TempEnvironment model
  declarationFinalMemory : model.Memory
  finalMemory : model.Memory
  declarationResources :
    BufferedTailDeclarationStatementResources
      refinement.jumpRuntime.toJumpRuntimeRefinement
      emission.tailCall.triples readiness.triplesReady 0
      sourceExecution.values initialLoweringState
      declarationFinalLoweringState targetLocals initialTemps
      declarationFinalTemps initialMemory declarationFinalMemory
      declarations
  loweringIdentifiers :
    declarationFinalLoweringState.SourceIdentifiersAgree clightContext
  localBlocksInjective : targetLocals.BlocksInjective
  copyResources :
    BufferedTailCopyStatementResources
      refinement.jumpRuntime.toJumpRuntimeRefinement
      boundary declarationFinalLoweringState targetLocals
      declarationFinalTemps loweringIdentifiers localBlocksInjective
      emission.tailCall.triples.zipIdx sourceExecution.values
      declarationFinalMemory finalMemory copies declarationResources.reads
  overwrite :
    Direct.overwritesLaterParameter
        emission.tailCall.parameters emission.tailCall.arguments =
      true
  prefixNonempty : declarations ++ copies ≠ []
  bodyRefinement :
    SelfTailCallBodyRefinement
      (PinnedResultRelation
        (refinement.ResultRelation continuation.callContinuation)
        (.returned sourceExecution.result
          ((Runtime.model primitives).write sourceExecution.callState
            declaration.fvarId sourceExecution.result)))
      sourceExecution functionEntry lowered.function
      (ClightSemantics.Continuation.afterSourceSeq
        (placement.toStartLabelPlacement).outerAfter
        continuation.callContinuation)
      targetLocals declarationFinalTemps finalMemory placement.bodyStatements

/-- The exact operational package selected by overwrite analysis. -/
inductive SelfTailTargetResources
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {directContext : Direct.Context}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {rootCode : Code .impure}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    {refinement :
      RuntimeRefinement primitives model clightContext}
    (boundary : JumpLocalMemoryBoundary model clightContext)
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {surfaceStatements : List Surface.Statement}
    (emission :
      SelfTailCallBasicBlockEmission directContext declaration next
        surfaceStatements)
    (readiness : TailCallReadinessCertificate emission.tailCall)
    (sourceExecution :
      SelfTailCallSourceExecution (Runtime.model primitives) directContext
        declaration next surfaceStatements emission sourceJoins sourceState)
    (placement :
      EmittedFunctionStartPlacement directContext rootCode clightContext
        lowered continuation)
    (initialLoweringState : ToClight.State)
    (targetLocals : ClightSemantics.LocalEnvironment model)
    (initialTemps : ClightSemantics.TempEnvironment model)
    (initialMemory : model.Memory) : Type where
  | direct
      (resources :
        SelfTailDirectResources
          (functionEntry := functionEntry) (refinement := refinement)
          boundary emission sourceExecution placement initialLoweringState
          targetLocals initialTemps initialMemory)
  | buffered
      (resources :
        SelfTailBufferedResources
          (functionEntry := functionEntry) (refinement := refinement)
          boundary emission readiness sourceExecution placement
          initialLoweringState targetLocals initialTemps initialMemory)

/--
Narrow runtime environment for all self-tail calls inside one emitted
function.

Compiler decomposition, static readiness, source inversion, `_start`
placement, and current-parameter destinations are retained by the recursive
entry relation. The environment supplies only target operations and
resumed-body adequacy after those facts have already been derived.
-/
structure SelfTailEnvironment
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (rootCode : Code .impure)
    (lowered : ToClight.LoweredFunction)
    (rootContinuation : ClightSemantics.Continuation model)
    (placement :
      EmittedFunctionStartPlacement directContext rootCode clightContext
        lowered rootContinuation)
    (refinement :
      RuntimeRefinement primitives model clightContext) : Prop where
  boundary : JumpLocalMemoryBoundary model clightContext
  directLaws :
    SelfTailDirectResourceLaws clightContext
      refinement.jumpRuntime directContext lowered.function
  storePreservation :
    JumpStoreAvailabilityLaws model
  resources :
    ∀ {sourceJoins : JoinEnv}
        {sourceState : Runtime.State}
        {declaration : LetDecl .impure}
        {next : Code .impure}
        {surfaceStatements : List Surface.Statement}
        (emission :
          SelfTailCallBasicBlockEmission directContext declaration next
            surfaceStatements)
        (readiness : TailCallReadinessCertificate emission.tailCall)
        (sourceExecution :
          SelfTailCallSourceExecution (Runtime.model primitives)
            directContext declaration next surfaceStatements emission
            sourceJoins sourceState)
        {initialLoweringState : ToClight.State}
        {continuation : ClightSemantics.Continuation model}
        {targetLocals : ClightSemantics.LocalEnvironment model}
        {targetTemps : ClightSemantics.TempEnvironment model}
        {targetMemory : model.Memory}
        {sourceResult : ExecResult (Runtime.model primitives)}
        {clightTail : List Clight.Statement},
      refinement.EntryRelation directContext lowered.function
          initialLoweringState continuation targetLocals targetTemps
          targetMemory sourceJoins sourceState (.let declaration next)
          sourceResult clightTail →
        Nonempty
          (SelfTailTargetResources
            (functionEntry := functionEntry) (refinement := refinement)
            boundary emission readiness sourceExecution
            (placement.rebaseContinuation continuation) initialLoweringState
            targetLocals targetTemps targetMemory)

namespace SelfTailEnvironment

end SelfTailEnvironment

end LeanCodegen.EmitC.Simulation
