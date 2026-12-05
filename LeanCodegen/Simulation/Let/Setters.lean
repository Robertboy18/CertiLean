/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Block.Bindings
import LeanCodegen.Simulation.Block.Call
import LeanCodegen.Simulation.SelfTail.Buffered

/-!
# Runtime refinement of constructor setters and jumps

Certificates that pair the generated-C execution with the runtime refinement established
by the same external calls. `ConstructorSetterSteps` is the indexed sequence of concrete
setter calls starting from a proved pending constructor.
`RefinedConstructorSetterExecution` is the shared recursive certificate in which each
step is at once the emitted `lean_ctor_set` statement, its checked lowering and Clight
execution, and the runtime transition that advances the pending constructor. Projections
recover the target execution and the runtime steps, and completing the sequence restores
the state relation.

`RefinedReferenceConstructorCallExecution` adds the `lean_alloc_ctor` allocation and the
assignment to the constructor local. `RuntimeRefinedSimulation` pairs a target
simulation with a proposition about that execution. It is used by `RefinedJumpExecution`
and `jumpRefinedAssignments` for the jump boundary (argument evaluation, parameter
assignments, label transfer, join body, and the relation after `bindParams`) and by
`referenceConstructorRefinedExternalCalls` for reference constructors.
`ConstructorRuntimeExecution` packages one allocation and all of its setters as an
end-to-end certificate.
-/

namespace LeanCodegen.EmitC.RuntimeRefinement

open LeanCodegen.CompCert.V318

open LeanCodegen.EmitC

/--
A complete sequence of concrete setter calls beginning from a proved pending
constructor. The pending proof is an index of the relation, so every recursive
tail must begin with the exact invariant produced by the preceding setter.
-/
inductive ConstructorSetterSteps
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (refinement :
      ConstructorRuntimeRefinement rt model clightContext)
    (evaluatedState : rt.State)
    (sourceResult : rt.Value)
    (info : Lean.Compiler.LCNF.CtorInfo)
    (sourceArguments : List rt.Value)
    (targetResult : model.Value) :
    (index : Nat) →
      (targetMemory : model.Memory) →
      refinement.Pending evaluatedState sourceResult info sourceArguments
        targetResult index targetMemory →
      (finalMemory : model.Memory) → Type where
  | done
      {targetMemory : model.Memory}
      (pending :
        refinement.Pending evaluatedState sourceResult info sourceArguments
          targetResult sourceArguments.length targetMemory) :
      ConstructorSetterSteps refinement evaluatedState sourceResult info
        sourceArguments targetResult sourceArguments.length targetMemory
        pending targetMemory
  | step
      {index : Nat}
      {sourceArgument : rt.Value}
      {indexValue targetArgument resultValue : model.Value}
      {external : Clight.ExternalFunction}
      {targetMemory targetMemory' finalMemory : model.Memory}
      {trace : model.Trace}
      (pending :
        refinement.Pending evaluatedState sourceResult info sourceArguments
          targetResult index targetMemory)
      (field :
        sourceArguments[index]? = some sourceArgument)
      (argumentRelated :
        refinement.ValueRelation sourceArgument targetArgument)
      (indexRelated :
        refinement.NaturalRelation index indexValue)
      (externalNamed :
        NamedExternal clightContext "lean_ctor_set" external)
      (externalCall :
        model.externalCall external
          [targetResult, indexValue, targetArgument]
          targetMemory trace resultValue targetMemory')
      (tail :
        ConstructorSetterSteps refinement evaluatedState sourceResult info
          sourceArguments targetResult (index + 1) targetMemory'
          (refinement.setter pending field argumentRelated indexRelated
            externalNamed externalCall)
          finalMemory) :
      ConstructorSetterSteps refinement evaluatedState sourceResult info
        sourceArguments targetResult index targetMemory pending finalMemory

/--
One recursive certificate shared by the emission proof and the
runtime-refinement proof. Each step is simultaneously:

* the exact `lean_ctor_set` statement emitted for `(surfaceArgument, index)`;
* its checked lowering and Clight external-call execution; and
* the runtime transition that advances the pending constructor invariant.

The terminal constructor is available only after every source argument has
been installed. Consequently, a certificate indexed by
`surfaceArguments.zipIdx` also proves that the emitted setter count and
indices match the source constructor arguments.
-/
inductive RefinedConstructorSetterExecution
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (refinement :
      ConstructorRuntimeRefinement rt model clightContext)
    (directContext : Direct.Context)
    (evaluatedState : rt.State)
    (sourceResult : rt.Value)
    (info : Lean.Compiler.LCNF.CtorInfo)
    (sourceArguments : List rt.Value)
    (targetResult : model.Value)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (function : Clight.Function)
    (continuation : ClightSemantics.Continuation model)
    (targetLocals : ClightSemantics.LocalEnvironment model)
    (targetTemps : ClightSemantics.TempEnvironment model)
    (surfaceTarget : Surface.Expr)
    (clightSuffix : List Clight.Statement) :
    (index : Nat) →
      (entries : List (Surface.Expr × Nat)) →
      (initialLoweringState finalLoweringState : ToClight.State) →
      (initialMemory : model.Memory) →
      (finalLocals : ClightSemantics.LocalEnvironment model) →
      (finalTemps : ClightSemantics.TempEnvironment model) →
      (finalMemory : model.Memory) →
      refinement.Pending evaluatedState sourceResult info sourceArguments
        targetResult index initialMemory →
      Type where
  | done
      {loweringState : ToClight.State}
      {targetMemory : model.Memory}
      (pending :
        refinement.Pending evaluatedState sourceResult info sourceArguments
          targetResult sourceArguments.length targetMemory) :
      RefinedConstructorSetterExecution refinement directContext
        evaluatedState sourceResult info sourceArguments targetResult
        functionEntry function continuation targetLocals targetTemps
        surfaceTarget clightSuffix sourceArguments.length []
        loweringState loweringState targetMemory targetLocals targetTemps
        targetMemory pending
  | step
      {index : Nat}
      {sourceArgument : rt.Value}
      {surfaceArgument surfaceIndex : Surface.Expr}
      {entries : List (Surface.Expr × Nat)}
      {initialLoweringState functionLoweringState
        middleLoweringState finalLoweringState : ToClight.State}
      {targetMemory targetMemory' finalMemory : model.Memory}
      {finalLocals : ClightSemantics.LocalEnvironment model}
      {finalTemps : ClightSemantics.TempEnvironment model}
      {clightFunction : Clight.Expr}
      {clightArguments : List Clight.Expr}
      {argumentTypes : List Clight.CType}
      {resultType : Clight.CType}
      {convention : Clight.CallingConvention}
      {external : Clight.ExternalFunction}
      {functionValue indexValue targetArgument resultValue : model.Value}
      {trace : model.Trace}
      (pending :
        refinement.Pending evaluatedState sourceResult info sourceArguments
          targetResult index targetMemory)
      (field :
        sourceArguments[index]? = some sourceArgument)
      (argumentRelated :
        refinement.ValueRelation sourceArgument targetArgument)
      (indexRelated :
        refinement.NaturalRelation index indexValue)
      (literal :
        Direct.natLiteral directContext index = .ok surfaceIndex)
      (lowerFunction :
        (ToClight.lowerExpr clightContext
          (Direct.runtimeFunctionWithPrototype "lean_ctor_set" .void
            Direct.objectSetParameterTypes)).run
            initialLoweringState =
          .ok
            ({ setup := [], value := clightFunction },
              functionLoweringState))
      (lowerArguments :
        (ToClight.lowerExprList clightContext
          [surfaceTarget, surfaceIndex, surfaceArgument]).run
            functionLoweringState =
          .ok (([], clightArguments), middleLoweringState))
      (classify :
        model.classifyFunction clightFunction.typeOf =
          some (argumentTypes, resultType, convention))
      (evalFunction :
        ClightSemantics.EvalExpr model targetLocals targetTemps
          targetMemory clightFunction functionValue)
      (evalArguments :
        ClightSemantics.EvalExprList model targetLocals targetTemps
          targetMemory clightArguments argumentTypes
          [targetResult, indexValue, targetArgument])
      (findFunction :
        model.findFunction functionValue =
          some
            (.external external argumentTypes resultType convention))
      (externalNamed :
        NamedExternal clightContext "lean_ctor_set" external)
      (externalCall :
        model.externalCall external
          [targetResult, indexValue, targetArgument]
          targetMemory trace resultValue targetMemory')
      (tail :
        RefinedConstructorSetterExecution refinement directContext
          evaluatedState sourceResult info sourceArguments targetResult
          functionEntry function continuation targetLocals targetTemps
          surfaceTarget clightSuffix (index + 1) entries
          middleLoweringState finalLoweringState targetMemory'
          finalLocals finalTemps finalMemory
          (refinement.setter pending field argumentRelated indexRelated
            externalNamed externalCall))
      (suffixNonempty :
        ∀ clightStatements,
          Clight.Statement.sourceSeq
            (clightStatements ++ clightSuffix) ≠ .skip) :
      RefinedConstructorSetterExecution refinement directContext
        evaluatedState sourceResult info sourceArguments targetResult
        functionEntry function continuation targetLocals targetTemps
        surfaceTarget clightSuffix index
        ((surfaceArgument, index) :: entries)
        initialLoweringState finalLoweringState targetMemory
        finalLocals finalTemps finalMemory
        pending

/--
Forget the runtime relation while retaining the setter
emission, lowering, and Clight execution.
-/
noncomputable def RefinedConstructorSetterExecution.targetExecution
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      ConstructorRuntimeRefinement rt model clightContext}
    {directContext : Direct.Context}
    {evaluatedState : rt.State}
    {sourceResult : rt.Value}
    {info : Lean.Compiler.LCNF.CtorInfo}
    {sourceArguments : List rt.Value}
    {targetResult : model.Value}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {surfaceTarget : Surface.Expr}
    {clightSuffix : List Clight.Statement}
    {index : Nat}
    {entries : List (Surface.Expr × Nat)}
    {initialLoweringState finalLoweringState : ToClight.State}
    {initialMemory finalMemory : model.Memory}
    {finalLocals : ClightSemantics.LocalEnvironment model}
    {finalTemps : ClightSemantics.TempEnvironment model}
    {pending :
      refinement.Pending evaluatedState sourceResult info sourceArguments
        targetResult index initialMemory}
    (execution :
      RefinedConstructorSetterExecution refinement directContext
        evaluatedState sourceResult info sourceArguments targetResult
        functionEntry function continuation targetLocals targetTemps
        surfaceTarget clightSuffix index entries initialLoweringState
        finalLoweringState initialMemory finalLocals finalTemps
        finalMemory pending) :
    LeanCodegen.EmitC.SemanticBridge.ConstructorSetterExecution
      model directContext
      clightContext initialLoweringState finalLoweringState
      functionEntry function continuation
      targetLocals targetTemps initialMemory
      finalLocals finalTemps finalMemory
      surfaceTarget entries clightSuffix := by
  induction execution with
  | done =>
      exact
        LeanCodegen.EmitC.SemanticBridge.ConstructorSetterExecution.nil
        directContext clightContext _ functionEntry function continuation
        targetLocals targetTemps _ surfaceTarget clightSuffix
  | step _ _ _ _ literal lowerFunction lowerArguments classify
      evalFunction evalArguments findFunction _ externalCall _
      suffixNonempty inductionHypothesis =>
      exact
        LeanCodegen.EmitC.SemanticBridge.ConstructorSetterExecution.cons
        inductionHypothesis literal lowerFunction lowerArguments classify
        evalFunction evalArguments findFunction externalCall
        (suffixNonempty
          inductionHypothesis.statementPrefix.clightStatements)

/--
Forget the emitted syntax while retaining the exact indexed runtime
transitions made by the same external calls.
-/
noncomputable def RefinedConstructorSetterExecution.runtimeSteps
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      ConstructorRuntimeRefinement rt model clightContext}
    {directContext : Direct.Context}
    {evaluatedState : rt.State}
    {sourceResult : rt.Value}
    {info : Lean.Compiler.LCNF.CtorInfo}
    {sourceArguments : List rt.Value}
    {targetResult : model.Value}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {surfaceTarget : Surface.Expr}
    {clightSuffix : List Clight.Statement}
    {index : Nat}
    {entries : List (Surface.Expr × Nat)}
    {initialLoweringState finalLoweringState : ToClight.State}
    {initialMemory finalMemory : model.Memory}
    {finalLocals : ClightSemantics.LocalEnvironment model}
    {finalTemps : ClightSemantics.TempEnvironment model}
    {pending :
      refinement.Pending evaluatedState sourceResult info sourceArguments
        targetResult index initialMemory}
    (execution :
      RefinedConstructorSetterExecution refinement directContext
        evaluatedState sourceResult info sourceArguments targetResult
        functionEntry function continuation targetLocals targetTemps
        surfaceTarget clightSuffix index entries initialLoweringState
        finalLoweringState initialMemory finalLocals finalTemps
        finalMemory pending) :
    ConstructorSetterSteps refinement evaluatedState sourceResult info
      sourceArguments targetResult index initialMemory pending
      finalMemory := by
  induction execution with
  | done pending =>
      exact ConstructorSetterSteps.done pending
  | step pending field argumentRelated indexRelated _ _ _ _ _ _ _
      externalNamed externalCall _ _ inductionHypothesis =>
      exact ConstructorSetterSteps.step pending field argumentRelated
        indexRelated externalNamed externalCall inductionHypothesis

/--
Finishing the indexed setter sequence restores the ordinary state relation and
relates the atomic source constructor result to the C allocation result.
-/
theorem ConstructorSetterSteps.stateRelation_and_valueRelation
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      ConstructorRuntimeRefinement rt model clightContext}
    {evaluatedState : rt.State}
    {sourceResult : rt.Value}
    {info : Lean.Compiler.LCNF.CtorInfo}
    {sourceArguments : List rt.Value}
    {targetResult : model.Value}
    {index : Nat}
    {targetMemory finalMemory : model.Memory}
    {pending :
      refinement.Pending evaluatedState sourceResult info sourceArguments
        targetResult index targetMemory}
    (steps :
      ConstructorSetterSteps refinement evaluatedState sourceResult info
        sourceArguments targetResult index targetMemory pending
        finalMemory) :
    refinement.StateRelation evaluatedState finalMemory ∧
      refinement.ValueRelation sourceResult targetResult := by
  induction steps with
  | done pending =>
      exact refinement.stateRelation_and_valueRelation pending
  | step _ _ _ _ _ _ tail inductionHypothesis =>
      exact inductionHypothesis

/--
The reference-constructor execution and its runtime refinement in
one certificate. The allocation external call is the call executed by the
checked Clight prefix, the binding transition is the generated assignment to
the constructor local, and `setterExecution` identifies the target prefix with
the recursively refined setter sequence.
-/
structure RefinedReferenceConstructorCallExecution
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (refinement :
      ConstructorLetRuntimeRefinement rt model clightContext)
    (directContext : Direct.Context)
    (info : Lean.Compiler.LCNF.CtorInfo)
    (sourceArguments : List rt.Value)
    (sourceState evaluatedState : rt.State)
    (sourceResult : rt.Value)
    (sourceBinder : Lean.FVarId)
    (initialLoweringState finalLoweringState : ToClight.State)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (function : Clight.Function)
    (continuation : ClightSemantics.Continuation model)
    (initialLocals : ClightSemantics.LocalEnvironment model)
    (initialTemps : ClightSemantics.TempEnvironment model)
    (initialMemory : model.Memory)
    (finalLocals : ClightSemantics.LocalEnvironment model)
    (finalTemps : ClightSemantics.TempEnvironment model)
    (finalMemory : model.Memory)
    (surfaceTarget surfaceTag surfaceSize surfaceScalarSize :
      Surface.Expr)
    (surfaceArguments : List Surface.Expr)
    (clightSuffix : List Clight.Statement) : Type where
  targetExecution :
    LeanCodegen.EmitC.SemanticBridge.ReferenceConstructorCallExecution
      model directContext clightContext
      initialLoweringState finalLoweringState
      functionEntry function continuation
      initialLocals initialTemps initialMemory
      finalLocals finalTemps finalMemory
      surfaceTarget surfaceTag surfaceSize surfaceScalarSize
      surfaceArguments clightSuffix
  tagValue : model.Value
  sizeValue : model.Value
  scalarSizeValue : model.Value
  initialRelation :
    refinement.toConstructorRuntimeRefinement.StateRelation
      sourceState initialMemory
  sourceAllocation :
    rt.allocCtor info sourceArguments sourceState evaluatedState sourceResult
  sourceReadiness :
    ConstructorSourceReadiness rt
      refinement.toConstructorRuntimeRefinement.ObjectValue info
      sourceArguments
  allocationNamed :
    NamedExternal clightContext "lean_alloc_ctor"
      targetExecution.external
  tagRelated :
    refinement.toConstructorRuntimeRefinement.NaturalRelation
      info.cidx tagValue
  sizeRelated :
    refinement.toConstructorRuntimeRefinement.NaturalRelation
      info.size sizeValue
  scalarSizeRelated :
    refinement.toConstructorRuntimeRefinement.ScalarSizeRelation
      info.usize info.ssize scalarSizeValue
  allocationArguments :
    targetExecution.argumentValues =
      [tagValue, sizeValue, scalarSizeValue]
  bindingTarget :
    refinement.BindingTarget sourceBinder targetExecution.clightLeft
  targetLocalsMatch :
    initialLocals = refinement.TargetLocals
  setters :
    RefinedConstructorSetterExecution
      refinement.toConstructorRuntimeRefinement directContext
      (rt.write evaluatedState sourceBinder sourceResult)
      sourceResult info sourceArguments targetExecution.resultValue
      functionEntry function continuation initialLocals
      (initialTemps.set targetExecution.result targetExecution.resultValue)
      surfaceTarget clightSuffix 0 surfaceArguments.zipIdx
      targetExecution.setterLoweringState finalLoweringState
      targetExecution.allocationMemory finalLocals finalTemps finalMemory
      (refinement.bind
        (refinement.toConstructorRuntimeRefinement.allocation
          initialRelation sourceAllocation sourceReadiness allocationNamed
          tagRelated sizeRelated scalarSizeRelated
          (allocationArguments ▸ targetExecution.externalCall))
        bindingTarget targetLocalsMatch targetExecution.evalLeft
        targetExecution.cast
        targetExecution.assign)
  setterExecution :
    targetExecution.setterExecution = setters.targetExecution

/--
Completing the exact generated setter list relates the source state after its
let binding to the final Clight memory and relates the source constructor value
to the pointer returned by `lean_alloc_ctor`.
-/
theorem RefinedReferenceConstructorCallExecution.stateRelation_and_valueRelation
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      ConstructorLetRuntimeRefinement rt model clightContext}
    {directContext : Direct.Context}
    {info : Lean.Compiler.LCNF.CtorInfo}
    {sourceArguments : List rt.Value}
    {sourceState evaluatedState : rt.State}
    {sourceResult : rt.Value}
    {sourceBinder : Lean.FVarId}
    {initialLoweringState finalLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {initialLocals : ClightSemantics.LocalEnvironment model}
    {initialTemps : ClightSemantics.TempEnvironment model}
    {initialMemory : model.Memory}
    {finalLocals : ClightSemantics.LocalEnvironment model}
    {finalTemps : ClightSemantics.TempEnvironment model}
    {finalMemory : model.Memory}
    {surfaceTarget surfaceTag surfaceSize surfaceScalarSize :
      Surface.Expr}
    {surfaceArguments : List Surface.Expr}
    {clightSuffix : List Clight.Statement}
    (execution :
      RefinedReferenceConstructorCallExecution refinement directContext
        info sourceArguments sourceState evaluatedState sourceResult
        sourceBinder initialLoweringState finalLoweringState
        functionEntry function continuation
        initialLocals initialTemps initialMemory
        finalLocals finalTemps finalMemory
        surfaceTarget surfaceTag surfaceSize surfaceScalarSize
        surfaceArguments clightSuffix) :
    refinement.toConstructorRuntimeRefinement.StateRelation
        (rt.write evaluatedState sourceBinder sourceResult) finalMemory ∧
      refinement.toConstructorRuntimeRefinement.ValueRelation
        sourceResult execution.targetExecution.resultValue :=
  execution.setters.runtimeSteps.stateRelation_and_valueRelation

universe u

/--
A target execution certificate paired with a proposition established about
that exact execution.
-/
structure RuntimeRefinedSimulation
    (targetSimulation : Type u)
    (runtimeRelation : Prop) : Type u where
  target : targetSimulation
  runtime : runtimeRelation

/--
The jump boundary in one certificate: actual impure-LCNF
argument evaluation, exact generated parameter assignments, checked Clight
execution, resolved label transfer, recursive join-body simulation, and the
state relation restored after `bindParams`.
-/
structure RefinedJumpExecution
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {clightContext : ToClight.Context}
    (refinement :
      ErasedJumpRuntimeRefinement rt model clightContext)
    (directContext : Direct.Context)
    (sourceJoins : JoinEnv)
    (sourceState boundState : rt.State)
    (fvarId : Lean.FVarId)
    (arguments : Array (Lean.Compiler.LCNF.Arg .impure))
    (join : Lean.Compiler.LCNF.FunDecl .impure)
    (sourceArguments : List rt.Value)
    (surfaceArguments : List Surface.Expr)
    (initialLoweringState finalLoweringState
      bodyLoweringState : ToClight.State)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (lowered : ToClight.LoweredFunction)
    (continuation bodyContinuation :
      ClightSemantics.Continuation model)
    (targetLocals bodyLocals :
      ClightSemantics.LocalEnvironment model)
    (targetTemps bodyTemps :
      ClightSemantics.TempEnvironment model)
    (targetMemory bodyMemory : model.Memory)
    (sourceResult : ExecResult rt) : Type where
  label : Clight.Ident
  clightTail : List Clight.Statement
  bodyTail : List Clight.Statement
  directJoin :
    directContext.joinInfo fvarId = some join
  sourceJoin :
    sourceJoins fvarId = some join
  arity :
    arguments.size = join.params.size
  cNamesStable :
    NameReadiness.JumpCNamesStable directContext
      join.params.toList arguments.toList
  initialRelation :
    refinement.toJumpRuntimeRefinement.StateRelation
      sourceState targetMemory
  argumentsEvaluated :
    EvalArgs rt sourceState arguments.toList sourceArguments
  readBoundary :
    JumpCapturedReadBoundary refinement.toJumpRuntimeRefinement
      directContext initialLoweringState targetLocals targetTemps
      targetMemory sourceState
  argumentsExecution :
    ProgressiveJumpArgumentsExecution refinement directContext
      functionEntry lowered.function continuation
      (Clight.Statement.goto label :: clightTail)
      join.params.toList arguments.toList
      sourceArguments surfaceArguments sourceState sourceState boundState
      initialLoweringState finalLoweringState
      targetLocals bodyLocals targetTemps bodyTemps
      targetMemory bodyMemory initialRelation
      (evalArgsRemainingFVarReads readBoundary argumentsEvaluated)
  bodySimulation :
    LeanCodegen.EmitC.SemanticBridge.BasicBlockSimulation
      resultRelation directContext clightContext
      bodyLoweringState functionEntry lowered.function bodyContinuation
      bodyLocals bodyTemps bodyMemory
      sourceJoins boundState join.value sourceResult bodyTail
  generatedBody :
    LeanCodegen.EmitC.SemanticBridge.GeneratedCodeBodySimulation
      bodySimulation
  generatedPlacement :
    LeanCodegen.EmitC.SemanticBridge.GeneratedFunctionJoinPlacement
      generatedBody label
  bodyContinuation_eq :
    bodyContinuation =
      ClightSemantics.Continuation.afterSourceSeq
        generatedPlacement.clightCodeAfter
        continuation.callContinuation

/--
The target simulation obtained from the same assignment calls and label lookup
stored by `RefinedJumpExecution`.
-/
noncomputable def RefinedJumpExecution.targetExecution
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {clightContext : ToClight.Context}
    {refinement :
      ErasedJumpRuntimeRefinement rt model clightContext}
    {directContext : Direct.Context}
    {sourceJoins : JoinEnv}
    {sourceState boundState : rt.State}
    {fvarId : Lean.FVarId}
    {arguments : Array (Lean.Compiler.LCNF.Arg .impure)}
    {join : Lean.Compiler.LCNF.FunDecl .impure}
    {sourceArguments : List rt.Value}
    {surfaceArguments : List Surface.Expr}
    {initialLoweringState finalLoweringState
      bodyLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {lowered : ToClight.LoweredFunction}
    {continuation bodyContinuation :
      ClightSemantics.Continuation model}
    {targetLocals bodyLocals :
      ClightSemantics.LocalEnvironment model}
    {targetTemps bodyTemps :
      ClightSemantics.TempEnvironment model}
    {targetMemory bodyMemory : model.Memory}
    {sourceResult : ExecResult rt}
    (execution :
      RefinedJumpExecution (resultRelation := resultRelation)
        refinement directContext sourceJoins
        sourceState boundState fvarId arguments join sourceArguments
        surfaceArguments initialLoweringState finalLoweringState
        bodyLoweringState functionEntry lowered continuation
        bodyContinuation targetLocals bodyLocals targetTemps bodyTemps
        targetMemory bodyMemory sourceResult) :
    LeanCodegen.EmitC.SemanticBridge.BasicBlockSimulation
      resultRelation directContext clightContext
      initialLoweringState functionEntry lowered.function continuation
      targetLocals targetTemps targetMemory
      sourceJoins sourceState (.jmp fvarId arguments) sourceResult
      execution.clightTail := by
  apply
    LeanCodegen.EmitC.SemanticBridge.BasicBlockSimulation.jumpResolved
      execution.directJoin execution.sourceJoin execution.arity
      (by
        simpa only [Direct.emitArgs] using
          execution.argumentsExecution.execution.argumentsEmitted)
      execution.argumentsExecution.execution.assignments.emission
      execution.argumentsEvaluated
      execution.argumentsExecution.execution.assignments.sourceBinding
      execution.bodySimulation
  exact {
    label := execution.label
    assignments :=
      execution.argumentsExecution.execution.assignments.targetExecution
    labelResolution := execution.generatedPlacement.targetIdentifier
    placement :=
      (LeanCodegen.EmitC.SemanticBridge.GeneratedFunctionJoinPlacement.toJumpLabelPlacement
        (jumpContinuation := continuation)
        execution.generatedPlacement).toResolved (by
          simpa only [
            LeanCodegen.EmitC.SemanticBridge.GeneratedFunctionJoinPlacement.toJumpLabelPlacement,
            LeanCodegen.EmitC.SemanticBridge.JumpLabelPlacement.ofLoweredGeneratedFunction,
            LeanCodegen.EmitC.SemanticBridge.JumpLabelPlacement.ofGeneratedFunctionBody,
            ClightSemantics.Continuation.afterSourceSeq,
            Clight.Statement.sourceSeq] using
            execution.bodyContinuation_eq)
    bodyShape := execution.generatedBody.bodyShape
  }

/--
End-to-end jump theorem. Its target field follows the actual generated
assignments and `goto`; its runtime field states that those exact assignments
establish the source state after `bindParams`.
-/
noncomputable def jumpRefinedAssignments
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {clightContext : ToClight.Context}
    {refinement :
      ErasedJumpRuntimeRefinement rt model clightContext}
    {directContext : Direct.Context}
    {sourceJoins : JoinEnv}
    {sourceState boundState : rt.State}
    {fvarId : Lean.FVarId}
    {arguments : Array (Lean.Compiler.LCNF.Arg .impure)}
    {join : Lean.Compiler.LCNF.FunDecl .impure}
    {sourceArguments : List rt.Value}
    {surfaceArguments : List Surface.Expr}
    {initialLoweringState finalLoweringState
      bodyLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {lowered : ToClight.LoweredFunction}
    {continuation bodyContinuation :
      ClightSemantics.Continuation model}
    {targetLocals bodyLocals :
      ClightSemantics.LocalEnvironment model}
    {targetTemps bodyTemps :
      ClightSemantics.TempEnvironment model}
    {targetMemory bodyMemory : model.Memory}
    {sourceResult : ExecResult rt}
    (execution :
      RefinedJumpExecution (resultRelation := resultRelation)
        refinement directContext sourceJoins
        sourceState boundState fvarId arguments join sourceArguments
        surfaceArguments initialLoweringState finalLoweringState
        bodyLoweringState functionEntry lowered continuation
        bodyContinuation targetLocals bodyLocals targetTemps bodyTemps
        targetMemory bodyMemory sourceResult) :
    RuntimeRefinedSimulation
      (LeanCodegen.EmitC.SemanticBridge.BasicBlockSimulation
        resultRelation directContext clightContext
        initialLoweringState functionEntry lowered.function continuation
        targetLocals targetTemps targetMemory
        sourceJoins sourceState (.jmp fvarId arguments) sourceResult
        execution.clightTail)
      (refinement.toJumpRuntimeRefinement.StateRelation
        boundState bodyMemory) where
  target := execution.targetExecution
  runtime :=
    execution.argumentsExecution.execution.assignments.stateRelation

/--
End-to-end reference-constructor theorem at the continuation boundary. The
`target` field is the impure-LCNF to generated-Clight simulation.
The `runtime` field records that the very same target execution restores the
runtime state relation after the source binding and relates the constructor
value to the returned C pointer.
-/
noncomputable def referenceConstructorRefinedExternalCalls
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {refinement :
      ConstructorLetRuntimeRefinement rt model clightContext}
    {initialLoweringState middleLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {targetLocals targetLocals' :
      ClightSemantics.LocalEnvironment model}
    {targetTemps targetTemps' :
      ClightSemantics.TempEnvironment model}
    {targetMemory targetMemory' : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState evaluatedState : rt.State}
    {declaration : Lean.Compiler.LCNF.LetDecl .impure}
    {next : Lean.Compiler.LCNF.Code .impure}
    {sourceResult : ExecResult rt}
    {constructorValue : rt.Value}
    {sourceArguments : List rt.Value}
    {supported : Correspondence.SupportedType}
    {info : Lean.Compiler.LCNF.CtorInfo}
    {arguments : Array (Lean.Compiler.LCNF.Arg .impure)}
    {surfaceArguments : List Surface.Expr}
    {surfaceTag surfaceSize surfaceScalarSize : Surface.Expr}
    (declarationType :
      declaration.type = supported.expr)
    (declarationValue :
      declaration.value = .ctor info arguments)
    (surfaceArgumentsEmitted :
      Direct.emitArgs directContext arguments =
        .ok surfaceArguments)
    (referenceConstructor :
      ¬ (info.size = 0 && info.usize = 0 && info.ssize = 0))
    (surfaceTagEmitted :
      Direct.natLiteral directContext info.cidx =
        .ok surfaceTag)
    (surfaceSizeEmitted :
      Direct.natLiteral directContext info.size =
        .ok surfaceSize)
    (surfaceScalarSizeEmitted :
      Direct.scalarSizeExpression directContext info.usize info.ssize =
        .ok surfaceScalarSize)
    (sourceArgumentsEvaluated :
      EvalArgs rt sourceState arguments.toList sourceArguments)
    (simulation :
      LeanCodegen.EmitC.SemanticBridge.BasicBlockSimulation
        resultRelation directContext clightContext
        middleLoweringState functionEntry function continuation
        targetLocals' targetTemps' targetMemory'
        sourceJoins
        (rt.write evaluatedState declaration.fvarId constructorValue)
        next sourceResult)
    (execution :
      RefinedReferenceConstructorCallExecution refinement directContext
        info sourceArguments sourceState evaluatedState constructorValue
        declaration.fvarId initialLoweringState middleLoweringState
        functionEntry function continuation
        targetLocals targetTemps targetMemory
        targetLocals' targetTemps' targetMemory'
        (.local (Direct.binderName declaration.binderName)
          supported.surface)
        surfaceTag surfaceSize surfaceScalarSize surfaceArguments
        simulation.clightStatements) :
    RuntimeRefinedSimulation
      (LeanCodegen.EmitC.SemanticBridge.BasicBlockSimulation
          resultRelation directContext clightContext
          initialLoweringState functionEntry function continuation
          targetLocals targetTemps targetMemory
          sourceJoins sourceState (.let declaration next) sourceResult)
      (refinement.toConstructorRuntimeRefinement.StateRelation
          (rt.write evaluatedState declaration.fvarId constructorValue)
          targetMemory' ∧
        refinement.toConstructorRuntimeRefinement.ValueRelation
          constructorValue execution.targetExecution.resultValue) := by
  constructor
  · exact
      LeanCodegen.EmitC.SemanticBridge.BasicBlockSimulation.referenceConstructorExternalCalls
        declarationType declarationValue surfaceArgumentsEmitted
        referenceConstructor surfaceTagEmitted surfaceSizeEmitted
        surfaceScalarSizeEmitted sourceArgumentsEvaluated
        execution.sourceAllocation simulation execution.targetExecution
  · exact execution.stateRelation_and_valueRelation

/--
One source allocation, the matching named `lean_alloc_ctor` call, and all
indexed setter calls form an end-to-end runtime execution certificate.
-/
structure ConstructorRuntimeExecution
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (refinement :
      ConstructorRuntimeRefinement rt model clightContext)
    (info : Lean.Compiler.LCNF.CtorInfo)
    (sourceArguments : List rt.Value)
    (sourceState evaluatedState : rt.State)
    (sourceResult : rt.Value)
    (targetMemory finalMemory : model.Memory) : Type where
  allocationExternal : Clight.ExternalFunction
  tagValue : model.Value
  sizeValue : model.Value
  scalarSizeValue : model.Value
  targetResult : model.Value
  allocationMemory : model.Memory
  allocationTrace : model.Trace
  initialRelation :
    refinement.StateRelation sourceState targetMemory
  sourceAllocation :
    rt.allocCtor info sourceArguments sourceState evaluatedState sourceResult
  sourceReadiness :
    ConstructorSourceReadiness rt refinement.ObjectValue info sourceArguments
  allocationNamed :
    NamedExternal clightContext "lean_alloc_ctor" allocationExternal
  tagRelated :
    refinement.NaturalRelation info.cidx tagValue
  sizeRelated :
    refinement.NaturalRelation info.size sizeValue
  scalarSizeRelated :
    refinement.ScalarSizeRelation info.usize info.ssize scalarSizeValue
  allocationCall :
    model.externalCall allocationExternal
      [tagValue, sizeValue, scalarSizeValue]
      targetMemory allocationTrace targetResult allocationMemory
  setters :
    ConstructorSetterSteps refinement evaluatedState sourceResult info
      sourceArguments targetResult 0 allocationMemory
      (refinement.allocation initialRelation sourceAllocation sourceReadiness
        allocationNamed tagRelated sizeRelated scalarSizeRelated
        allocationCall)
      finalMemory

end LeanCodegen.EmitC.RuntimeRefinement
