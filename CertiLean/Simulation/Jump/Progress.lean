/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Jump.Erased

/-!
# Progressive execution of jump arguments

The certificates that execute the parameter assignments of a jump one argument at a
time. `RefinedJumpAssignmentExecution` is one recursive certificate shared by
join-parameter emission, checked assignment lowering, Clight execution and state
refinement, with `stepErased` for erased arguments. `RefinedJumpArgumentsExecution`
aligns the actual LCNF arguments with source evaluation, `emitArg` results and the
generated assignments, with constructors for the empty list, captured variables (built
from a prepared read) and erased arguments.

`ProgressiveJumpArgumentsExecution` indexes the execution by the prepared reads
available before the first assignment, so each step passes on the read certificate that
the generated store preserves. Its erased step moves every later read through the
`lean_box(0)` call and the parameter store, using that the lowering of `lean_box(0)`
leaves the source-local bindings unchanged (`erasedArgumentLowering_preserves_locals`).
-/

namespace CertiLean.EmitC.RuntimeRefinement

open CertiLean.CompCert.V318

open CertiLean.EmitC

/--
One recursive certificate shared by join-parameter emission, checked
assignment lowering, Clight execution, and source/target state refinement.
The three value lists are structurally aligned, so the terminal case is
available only after every parameter and captured argument has been consumed.
-/
inductive RefinedJumpAssignmentExecution
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (refinement : JumpRuntimeRefinement rt model clightContext)
    (directContext : Direct.Context)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (function : Clight.Function)
    (continuation : ClightSemantics.Continuation model)
    (clightSuffix : List Clight.Statement) :
    (parameters : List (Lean.Compiler.LCNF.Param .impure)) →
      (sourceValues : List rt.Value) →
      (surfaceValues : List Surface.Expr) →
      (sourceState finalSourceState : rt.State) →
      (initialLoweringState finalLoweringState : ToClight.State) →
      (initialLocals finalLocals :
        ClightSemantics.LocalEnvironment model) →
      (initialTemps finalTemps :
        ClightSemantics.TempEnvironment model) →
      (initialMemory finalMemory : model.Memory) →
      refinement.StateRelation sourceState initialMemory →
      Type where
  | done
      {sourceState : rt.State}
      {loweringState : ToClight.State}
      {targetLocals : ClightSemantics.LocalEnvironment model}
      {targetTemps : ClightSemantics.TempEnvironment model}
      {targetMemory : model.Memory}
      (relation :
        refinement.StateRelation sourceState targetMemory) :
      RefinedJumpAssignmentExecution refinement directContext
        functionEntry function continuation clightSuffix
        [] [] [] sourceState sourceState loweringState loweringState
        targetLocals targetLocals targetTemps targetTemps
        targetMemory targetMemory relation
  | step
      {parameter : Lean.Compiler.LCNF.Param .impure}
      {parameters : List (Lean.Compiler.LCNF.Param .impure)}
      {sourceValue : rt.Value}
      {sourceValues : List rt.Value}
      {surfaceValue : Surface.Expr}
      {surfaceValues : List Surface.Expr}
      {sourceState finalSourceState : rt.State}
      {initialLoweringState leftLoweringState
        middleLoweringState finalLoweringState : ToClight.State}
      {initialLocals finalLocals :
        ClightSemantics.LocalEnvironment model}
      {initialTemps finalTemps :
        ClightSemantics.TempEnvironment model}
      {targetMemory targetMemory' finalMemory : model.Memory}
      {surfaceLeft : Surface.Expr}
      {clightLeft clightRight : Clight.Expr}
      {targetValue converted : model.Value}
      {block : model.Block}
      {offset : model.Offset}
      {bitfield : model.Bitfield}
      (relation :
        refinement.StateRelation sourceState targetMemory)
      (parameterEmission :
        Direct.parameterExpression parameter = .ok surfaceLeft)
      (parameterTarget :
        refinement.ParameterTarget parameter.fvarId clightLeft)
      (targetLocalsMatch :
        initialLocals = refinement.TargetLocals)
      (valueRelated :
        refinement.ValueRelation sourceValue targetValue)
      (lowerLeft :
        (ToClight.lowerLValue clightContext surfaceLeft).run
            initialLoweringState =
          .ok (([], .variable clightLeft), leftLoweringState))
      (lowerRight :
        (ToClight.lowerExpr clightContext surfaceValue).run
            leftLoweringState =
          .ok
            ({ setup := [], value := clightRight },
              middleLoweringState))
      (evalLeft :
        ClightSemantics.EvalLValue model initialLocals initialTemps
          targetMemory clightLeft block offset bitfield)
      (evalRight :
        ClightSemantics.EvalExpr model initialLocals initialTemps
          targetMemory clightRight targetValue)
      (cast :
        model.cast targetValue clightRight.typeOf
            clightLeft.typeOf targetMemory =
          some converted)
      (assign :
        model.assign clightLeft.typeOf targetMemory
          block offset bitfield converted targetMemory')
      (tail :
        RefinedJumpAssignmentExecution refinement directContext
          functionEntry function continuation clightSuffix
          parameters sourceValues surfaceValues
          (rt.write sourceState parameter.fvarId sourceValue)
          finalSourceState middleLoweringState finalLoweringState
          initialLocals finalLocals initialTemps finalTemps
          targetMemory' finalMemory
          (refinement.bind relation parameterTarget targetLocalsMatch
            valueRelated
            evalLeft evalRight cast assign))
      (suffixNonempty :
        ∀ clightStatements,
          Clight.Statement.sourceSeq
            (clightStatements ++ clightSuffix) ≠ .skip) :
      RefinedJumpAssignmentExecution refinement directContext
        functionEntry function continuation clightSuffix
        (parameter :: parameters)
        (sourceValue :: sourceValues) (surfaceValue :: surfaceValues)
        sourceState finalSourceState initialLoweringState
        finalLoweringState initialLocals finalLocals
        initialTemps finalTemps targetMemory finalMemory relation
  | stepCall
      {parameter : Lean.Compiler.LCNF.Param .impure}
      {parameters : List (Lean.Compiler.LCNF.Param .impure)}
      {sourceValue : rt.Value}
      {sourceValues : List rt.Value}
      {surfaceFunction : Surface.Expr}
      {surfaceArguments : List Surface.Expr}
      {surfaceResult : Surface.CType}
      {surfaceValues : List Surface.Expr}
      {sourceState finalSourceState : rt.State}
      {initialLoweringState leftLoweringState
        functionLoweringState argumentLoweringState
        middleLoweringState finalLoweringState : ToClight.State}
      {initialLocals finalLocals :
        ClightSemantics.LocalEnvironment model}
      {initialTemps finalTemps :
        ClightSemantics.TempEnvironment model}
      {targetMemory callMemory targetMemory' finalMemory :
        model.Memory}
      {surfaceLeft : Surface.Expr}
      {clightLeft clightFunction : Clight.Expr}
      {clightArguments : List Clight.Expr}
      {clightResult : Clight.CType}
      {result : Clight.Ident}
      {argumentTypes : List Clight.CType}
      {convention : Clight.CallingConvention}
      {external : Clight.ExternalFunction}
      {functionValue resultValue converted : model.Value}
      {argumentValues : List model.Value}
      {trace : model.Trace}
      {block : model.Block}
      {offset : model.Offset}
      {bitfield : model.Bitfield}
      (relation :
        refinement.StateRelation sourceState targetMemory)
      (parameterEmission :
        Direct.parameterExpression parameter = .ok surfaceLeft)
      (parameterTarget :
        refinement.ParameterTarget parameter.fvarId clightLeft)
      (targetLocalsMatch :
        initialLocals = refinement.TargetLocals)
      (valueRelated :
        refinement.ValueRelation sourceValue resultValue)
      (lowerLeft :
        (ToClight.lowerLValue clightContext surfaceLeft).run
            initialLoweringState =
          .ok
            (([], .variable clightLeft), leftLoweringState))
      (resultNonvoid :
        surfaceResult ≠ .void)
      (lowerFunction :
        (ToClight.lowerExpr clightContext surfaceFunction).run
            leftLoweringState =
          .ok
            ({ setup := [], value := clightFunction },
              functionLoweringState))
      (lowerArguments :
        (ToClight.lowerExprList clightContext surfaceArguments).run
            functionLoweringState =
          .ok (([], clightArguments), argumentLoweringState))
      (lowerResult :
        ToClight.ofType clightContext surfaceResult =
          .ok clightResult)
      (fresh :
        (ToClight.freshTemporary clightContext clightResult).run
            argumentLoweringState =
          .ok (result, middleLoweringState))
      (classify :
        model.classifyFunction clightFunction.typeOf =
          some (argumentTypes, clightResult, convention))
      (evalFunction :
        ClightSemantics.EvalExpr model initialLocals initialTemps
          targetMemory clightFunction functionValue)
      (evalArguments :
        ClightSemantics.EvalExprList model initialLocals initialTemps
          targetMemory clightArguments argumentTypes argumentValues)
      (findFunction :
        model.findFunction functionValue =
          some
            (.external external argumentTypes clightResult
              convention))
      (externalCall :
        model.externalCall external argumentValues targetMemory
          trace resultValue callMemory)
      (callRelation :
        refinement.StateRelation sourceState callMemory)
      (evalLeft :
        ClightSemantics.EvalLValue model initialLocals
          (initialTemps.set result resultValue)
          callMemory clightLeft block offset bitfield)
      (cast :
        model.cast resultValue clightResult
            clightLeft.typeOf callMemory =
          some converted)
      (assign :
        model.assign clightLeft.typeOf callMemory
          block offset bitfield converted targetMemory')
      (tail :
        RefinedJumpAssignmentExecution refinement directContext
          functionEntry function continuation clightSuffix
          parameters sourceValues surfaceValues
          (rt.write sourceState parameter.fvarId sourceValue)
          finalSourceState middleLoweringState finalLoweringState
          initialLocals finalLocals
          (initialTemps.set result resultValue) finalTemps
          targetMemory' finalMemory
          (refinement.bind callRelation parameterTarget targetLocalsMatch
            valueRelated
            evalLeft
            (ClightSemantics.EvalExpr.temp
              (identifier := result)
              (type := clightResult)
              (value := resultValue)
              (by simp [ClightSemantics.TempEnvironment.set]))
            cast assign))
      (suffixNonempty :
        ∀ clightStatements,
          Clight.Statement.sourceSeq
            (clightStatements ++ clightSuffix) ≠ .skip) :
      RefinedJumpAssignmentExecution refinement directContext
        functionEntry function continuation clightSuffix
        (parameter :: parameters)
        (sourceValue :: sourceValues)
        (.call surfaceFunction surfaceArguments surfaceResult ::
          surfaceValues)
        sourceState finalSourceState initialLoweringState
        finalLoweringState initialLocals finalLocals
        initialTemps finalTemps targetMemory finalMemory relation

/--
Instantiate the call-valued assignment certificate with the
emission and source semantics of an erased jump argument.
-/
def RefinedJumpAssignmentExecution.stepErased
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      ErasedJumpRuntimeRefinement rt model clightContext}
    {directContext : Direct.Context}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {clightSuffix : List Clight.Statement}
    {parameter : Lean.Compiler.LCNF.Param .impure}
    {parameters : List (Lean.Compiler.LCNF.Param .impure)}
    {sourceValues : List rt.Value}
    {surfaceValues : List Surface.Expr}
    {sourceState finalSourceState : rt.State}
    {initialLoweringState leftLoweringState
      functionLoweringState argumentLoweringState
      middleLoweringState finalLoweringState : ToClight.State}
    {initialLocals finalLocals :
      ClightSemantics.LocalEnvironment model}
    {initialTemps finalTemps :
      ClightSemantics.TempEnvironment model}
    {targetMemory callMemory targetMemory' finalMemory :
      model.Memory}
    {surfaceLeft surfaceZero : Surface.Expr}
    {clightLeft clightFunction : Clight.Expr}
    {clightArguments : List Clight.Expr}
    {clightResult : Clight.CType}
    {result : Clight.Ident}
    {argumentTypes : List Clight.CType}
    {convention : Clight.CallingConvention}
    {external : Clight.ExternalFunction}
    {functionValue zeroValue resultValue converted : model.Value}
    {trace : model.Trace}
    {block : model.Block}
    {offset : model.Offset}
    {bitfield : model.Bitfield}
    (relation :
      refinement.toJumpRuntimeRefinement.StateRelation
        sourceState targetMemory)
    (parameterEmission :
      Direct.parameterExpression parameter = .ok surfaceLeft)
    (parameterTarget :
      refinement.toJumpRuntimeRefinement.ParameterTarget
        parameter.fvarId clightLeft)
    (targetLocalsMatch :
      initialLocals =
        refinement.toJumpRuntimeRefinement.TargetLocals)
    (_zeroEmission :
      Direct.natLiteral directContext 0 = .ok surfaceZero)
    (lowerLeft :
      (ToClight.lowerLValue clightContext surfaceLeft).run
          initialLoweringState =
        .ok (([], .variable clightLeft), leftLoweringState))
    (lowerFunction :
      (ToClight.lowerExpr clightContext
        (Direct.runtimeFunctionWithPrototype
          "lean_box" .leanObjectPointer
          Direct.boxParameterTypes)).run leftLoweringState =
        .ok
          ({ setup := [], value := clightFunction },
            functionLoweringState))
    (lowerArguments :
      (ToClight.lowerExprList clightContext [surfaceZero]).run
          functionLoweringState =
        .ok (([], clightArguments), argumentLoweringState))
    (lowerResult :
      ToClight.ofType clightContext .leanObjectPointer =
        .ok clightResult)
    (fresh :
      (ToClight.freshTemporary clightContext clightResult).run
          argumentLoweringState =
        .ok (result, middleLoweringState))
    (classify :
      model.classifyFunction clightFunction.typeOf =
        some (argumentTypes, clightResult, convention))
    (evalFunction :
      ClightSemantics.EvalExpr model initialLocals initialTemps
        targetMemory clightFunction functionValue)
    (evalArguments :
      ClightSemantics.EvalExprList model initialLocals initialTemps
        targetMemory clightArguments argumentTypes [zeroValue])
    (findFunction :
      model.findFunction functionValue =
        some
          (.external external argumentTypes clightResult convention))
    (externalName :
      NamedExternal clightContext "lean_box" external)
    (zeroRelated :
      refinement.NaturalRelation 0 zeroValue)
    (externalCall :
      model.externalCall external [zeroValue] targetMemory
        trace resultValue callMemory)
    (evalLeft :
      ClightSemantics.EvalLValue model initialLocals
        (initialTemps.set result resultValue)
        callMemory clightLeft block offset bitfield)
    (cast :
      model.cast resultValue clightResult
          clightLeft.typeOf callMemory =
        some converted)
    (assign :
      model.assign clightLeft.typeOf callMemory
        block offset bitfield converted targetMemory')
    (tail :
      RefinedJumpAssignmentExecution
        refinement.toJumpRuntimeRefinement directContext
        functionEntry function continuation clightSuffix
        parameters sourceValues surfaceValues
        (rt.write sourceState parameter.fvarId rt.erased)
        finalSourceState middleLoweringState finalLoweringState
        initialLocals finalLocals
        (initialTemps.set result resultValue) finalTemps
        targetMemory' finalMemory
        (refinement.toJumpRuntimeRefinement.bind
          (refinement.boxErased relation externalName zeroRelated
            externalCall).1
          parameterTarget
          targetLocalsMatch
          (refinement.boxErased relation externalName zeroRelated
            externalCall).2
          evalLeft
          (ClightSemantics.EvalExpr.temp
            (identifier := result)
            (type := clightResult)
            (value := resultValue)
            (by simp [ClightSemantics.TempEnvironment.set]))
          cast assign))
    (suffixNonempty :
      ∀ clightStatements,
        Clight.Statement.sourceSeq
          (clightStatements ++ clightSuffix) ≠ .skip) :
    RefinedJumpAssignmentExecution
      refinement.toJumpRuntimeRefinement directContext
      functionEntry function continuation clightSuffix
      (parameter :: parameters)
      (rt.erased :: sourceValues)
      (Direct.boxCall surfaceZero ::
        surfaceValues)
      sourceState finalSourceState initialLoweringState
      finalLoweringState initialLocals finalLocals
      initialTemps finalTemps targetMemory finalMemory relation := by
  have recovered :=
    refinement.boxErased relation externalName zeroRelated externalCall
  simpa only [Direct.boxCall,
    Direct.runtimeCallWithPrototype] using
    RefinedJumpAssignmentExecution.stepCall
      (refinement := refinement.toJumpRuntimeRefinement)
      relation parameterEmission parameterTarget targetLocalsMatch
      recovered.2
      lowerLeft
      (by simp [Surface.CType.leanObjectPointer])
      lowerFunction lowerArguments lowerResult fresh classify
      evalFunction evalArguments findFunction externalCall recovered.1
      evalLeft cast assign tail suffixNonempty

/--
One certificate aligns the actual LCNF argument list with source evaluation,
`emitArg` results, and the generated parameter assignments. The
caller state is fixed for `EvalArgs`, while the assignment state advances
through `RuntimeModel.write` exactly as `bindParams` does.
-/
structure RefinedJumpArgumentsExecution
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (refinement :
      ErasedJumpRuntimeRefinement rt model clightContext)
    (directContext : Direct.Context)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (function : Clight.Function)
    (continuation : ClightSemantics.Continuation model)
    (clightSuffix : List Clight.Statement)
    (parameters : List (Lean.Compiler.LCNF.Param .impure))
    (arguments : List (Lean.Compiler.LCNF.Arg .impure))
    (sourceValues : List rt.Value)
    (surfaceValues : List Surface.Expr)
    (callerState sourceState finalSourceState : rt.State)
    (initialLoweringState finalLoweringState : ToClight.State)
    (initialLocals finalLocals :
      ClightSemantics.LocalEnvironment model)
    (initialTemps finalTemps :
      ClightSemantics.TempEnvironment model)
    (initialMemory finalMemory : model.Memory)
    (relation :
      refinement.toJumpRuntimeRefinement.StateRelation
        sourceState initialMemory) : Type where
  argumentsEvaluated :
    EvalArgs rt callerState arguments sourceValues
  argumentsEmitted :
    arguments.mapM (Direct.emitArg directContext) =
      .ok surfaceValues
  assignments :
    RefinedJumpAssignmentExecution
      refinement.toJumpRuntimeRefinement directContext
      functionEntry function continuation clightSuffix
      parameters sourceValues surfaceValues
      sourceState finalSourceState initialLoweringState
      finalLoweringState initialLocals finalLocals
      initialTemps finalTemps initialMemory finalMemory relation

/-- The jump-argument execution of the empty argument list: no parameter is assigned and the source state, lowering
state, locals, temporaries and memory are unchanged. -/
def RefinedJumpArgumentsExecution.done
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      ErasedJumpRuntimeRefinement rt model clightContext}
    {directContext : Direct.Context}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {clightSuffix : List Clight.Statement}
    {callerState sourceState : rt.State}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {targetMemory : model.Memory}
    (relation :
      refinement.toJumpRuntimeRefinement.StateRelation
        sourceState targetMemory) :
    RefinedJumpArgumentsExecution refinement directContext
      functionEntry function continuation clightSuffix
      [] [] [] [] callerState sourceState sourceState
      loweringState loweringState targetLocals targetLocals
      targetTemps targetTemps targetMemory targetMemory relation where
  argumentsEvaluated := .nil
  argumentsEmitted := rfl
  assignments := .done relation

/-- Extend a jump-argument execution of the remaining arguments by a free-variable argument `.fvar argumentId`: its read
value is assigned to the parameter by the lowered Clight assignment of its emitted expression, before the tail. -/
def RefinedJumpArgumentsExecution.stepFVar
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      ErasedJumpRuntimeRefinement rt model clightContext}
    {directContext : Direct.Context}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {clightSuffix : List Clight.Statement}
    {parameter : Lean.Compiler.LCNF.Param .impure}
    {parameters : List (Lean.Compiler.LCNF.Param .impure)}
    {argumentId : Lean.FVarId}
    {arguments : List (Lean.Compiler.LCNF.Arg .impure)}
    {sourceValue : rt.Value}
    {sourceValues : List rt.Value}
    {surfaceValue : Surface.Expr}
    {surfaceValues : List Surface.Expr}
    {callerState sourceState finalSourceState : rt.State}
    {initialLoweringState leftLoweringState
      middleLoweringState finalLoweringState : ToClight.State}
    {initialLocals finalLocals :
      ClightSemantics.LocalEnvironment model}
    {initialTemps finalTemps :
      ClightSemantics.TempEnvironment model}
    {targetMemory targetMemory' finalMemory : model.Memory}
    {surfaceLeft : Surface.Expr}
    {clightLeft clightRight : Clight.Expr}
    {targetValue converted : model.Value}
    {block : model.Block}
    {offset : model.Offset}
    {bitfield : model.Bitfield}
    (relation :
      refinement.toJumpRuntimeRefinement.StateRelation
        sourceState targetMemory)
    (sourceRead :
      rt.read callerState argumentId = some sourceValue)
    (argumentEmission :
      directContext.local argumentId = .ok surfaceValue)
    (parameterEmission :
      Direct.parameterExpression parameter = .ok surfaceLeft)
    (parameterTarget :
      refinement.toJumpRuntimeRefinement.ParameterTarget
        parameter.fvarId clightLeft)
    (targetLocalsMatch :
      initialLocals =
        refinement.toJumpRuntimeRefinement.TargetLocals)
    (valueRelated :
      refinement.toJumpRuntimeRefinement.ValueRelation
        sourceValue targetValue)
    (lowerLeft :
      (ToClight.lowerLValue clightContext surfaceLeft).run
          initialLoweringState =
        .ok (([], .variable clightLeft), leftLoweringState))
    (lowerRight :
      (ToClight.lowerExpr clightContext surfaceValue).run
          leftLoweringState =
        .ok
          ({ setup := [], value := clightRight },
            middleLoweringState))
    (evalLeft :
      ClightSemantics.EvalLValue model initialLocals initialTemps
        targetMemory clightLeft block offset bitfield)
    (evalRight :
      ClightSemantics.EvalExpr model initialLocals initialTemps
        targetMemory clightRight targetValue)
    (cast :
      model.cast targetValue clightRight.typeOf
          clightLeft.typeOf targetMemory =
        some converted)
    (assign :
      model.assign clightLeft.typeOf targetMemory
        block offset bitfield converted targetMemory')
    (tail :
      RefinedJumpArgumentsExecution refinement directContext
        functionEntry function continuation clightSuffix
        parameters arguments sourceValues surfaceValues
        callerState
        (rt.write sourceState parameter.fvarId sourceValue)
        finalSourceState middleLoweringState finalLoweringState
        initialLocals finalLocals initialTemps finalTemps
        targetMemory' finalMemory
        (refinement.toJumpRuntimeRefinement.bind relation
          parameterTarget targetLocalsMatch valueRelated
          evalLeft evalRight cast assign))
    (suffixNonempty :
      ∀ clightStatements,
        Clight.Statement.sourceSeq
          (clightStatements ++ clightSuffix) ≠ .skip) :
    RefinedJumpArgumentsExecution refinement directContext
      functionEntry function continuation clightSuffix
      (parameter :: parameters) (.fvar argumentId :: arguments)
      (sourceValue :: sourceValues) (surfaceValue :: surfaceValues)
      callerState sourceState finalSourceState
      initialLoweringState finalLoweringState
      initialLocals finalLocals initialTemps finalTemps
      targetMemory finalMemory relation where
  argumentsEvaluated :=
    .cons (.fvar sourceRead) tail.argumentsEvaluated
  argumentsEmitted := by
    simp only [List.mapM_cons, Direct.emitArg, argumentEmission]
    rw [tail.argumentsEmitted]
    rfl
  assignments :=
    .step relation parameterEmission parameterTarget targetLocalsMatch
      valueRelated
      lowerLeft lowerRight evalLeft evalRight cast assign
      tail.assignments suffixNonempty

/--
Build the captured-variable case from the exact emitted locals and a prepared
progressive read, rather than separately assuming right-side lowering and
evaluation.
-/
def RefinedJumpArgumentsExecution.stepFVarCaptured
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      ErasedJumpRuntimeRefinement rt model clightContext}
    {directContext : Direct.Context}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {clightSuffix : List Clight.Statement}
    {parameter : Lean.Compiler.LCNF.Param .impure}
    {parameters : List (Lean.Compiler.LCNF.Param .impure)}
    {argumentId : Lean.FVarId}
    {arguments : List (Lean.Compiler.LCNF.Arg .impure)}
    {sourceValue : rt.Value}
    {sourceValues : List rt.Value}
    {surfaceValues : List Surface.Expr}
    {callerState sourceState finalSourceState : rt.State}
    {loweringState finalLoweringState : ToClight.State}
    {initialLocals finalLocals :
      ClightSemantics.LocalEnvironment model}
    {initialTemps finalTemps :
      ClightSemantics.TempEnvironment model}
    {targetMemory targetMemory' finalMemory : model.Memory}
    {destinationName : String}
    {destinationSurfaceType : Surface.CType}
    {destinationBinding : ToClight.LocalBinding}
    {converted : model.Value}
    {block : model.Block}
    {offset : model.Offset}
    {bitfield : model.Bitfield}
    (relation :
      refinement.toJumpRuntimeRefinement.StateRelation
        sourceState targetMemory)
    (sourceRead :
      rt.read callerState argumentId = some sourceValue)
    (parameterEmission :
      Direct.parameterExpression parameter =
        .ok (.local destinationName destinationSurfaceType))
    (destinationBindingLookup :
      ToClight.findLocal? destinationName loweringState.locals =
        some destinationBinding)
    (destinationKind :
      destinationBinding.kind = .variable)
    (parameterTarget :
      refinement.toJumpRuntimeRefinement.ParameterTarget
        parameter.fvarId (ToClight.localExpr destinationBinding))
    (targetLocalsMatch :
      initialLocals =
        refinement.toJumpRuntimeRefinement.TargetLocals)
    (captured :
      CapturedLocalRead refinement.toJumpRuntimeRefinement
        directContext loweringState initialLocals initialTemps
        targetMemory argumentId sourceValue)
    (evalLeft :
      ClightSemantics.EvalLValue model initialLocals initialTemps
        targetMemory (ToClight.localExpr destinationBinding)
        block offset bitfield)
    (cast :
      model.cast captured.targetValue
          (ToClight.decayArray
            (ToClight.localExpr captured.sourceBinding)).typeOf
          (ToClight.localExpr destinationBinding).typeOf
          targetMemory =
        some converted)
    (assign :
      model.assign
          (ToClight.localExpr destinationBinding).typeOf
          targetMemory block offset bitfield converted targetMemory')
    (tail :
      RefinedJumpArgumentsExecution refinement directContext
        functionEntry function continuation clightSuffix
        parameters arguments sourceValues surfaceValues
        callerState
        (rt.write sourceState parameter.fvarId sourceValue)
        finalSourceState loweringState finalLoweringState
        initialLocals finalLocals initialTemps finalTemps
        targetMemory' finalMemory
        (refinement.toJumpRuntimeRefinement.bind relation
          parameterTarget targetLocalsMatch captured.valueRelated evalLeft
          captured.evaluation cast assign))
    (suffixNonempty :
      ∀ clightStatements,
        Clight.Statement.sourceSeq
          (clightStatements ++ clightSuffix) ≠ .skip) :
    RefinedJumpArgumentsExecution refinement directContext
      functionEntry function continuation clightSuffix
      (parameter :: parameters) (.fvar argumentId :: arguments)
      (sourceValue :: sourceValues)
      (.local captured.sourceName captured.sourceSurfaceType ::
        surfaceValues)
      callerState sourceState finalSourceState
      loweringState finalLoweringState
      initialLocals finalLocals initialTemps finalTemps
      targetMemory finalMemory relation :=
  RefinedJumpArgumentsExecution.stepFVar relation sourceRead
    captured.argumentEmission parameterEmission parameterTarget
    targetLocalsMatch captured.valueRelated
    (CertiLean.EmitC.SemanticBridge.lower_local_lvalue
      clightContext loweringState destinationBinding
      destinationName destinationSurfaceType
      destinationBindingLookup destinationKind)
    captured.lowerExpression evalLeft captured.evaluation cast assign
    tail suffixNonempty

/-- Extend a jump-argument execution of the remaining arguments by an erased argument: the parameter is assigned the
result of the `lean_box` call on the emitted zero literal (`Direct.boxCall`), before the tail. -/
def RefinedJumpArgumentsExecution.stepErased
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      ErasedJumpRuntimeRefinement rt model clightContext}
    {directContext : Direct.Context}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {clightSuffix : List Clight.Statement}
    {parameter : Lean.Compiler.LCNF.Param .impure}
    {parameters : List (Lean.Compiler.LCNF.Param .impure)}
    {arguments : List (Lean.Compiler.LCNF.Arg .impure)}
    {sourceValues : List rt.Value}
    {surfaceValues : List Surface.Expr}
    {callerState sourceState finalSourceState : rt.State}
    {initialLoweringState leftLoweringState
      functionLoweringState argumentLoweringState
      middleLoweringState finalLoweringState : ToClight.State}
    {initialLocals finalLocals :
      ClightSemantics.LocalEnvironment model}
    {initialTemps finalTemps :
      ClightSemantics.TempEnvironment model}
    {targetMemory callMemory targetMemory' finalMemory :
      model.Memory}
    {surfaceLeft surfaceZero : Surface.Expr}
    {clightLeft clightFunction : Clight.Expr}
    {clightArguments : List Clight.Expr}
    {clightResult : Clight.CType}
    {result : Clight.Ident}
    {argumentTypes : List Clight.CType}
    {convention : Clight.CallingConvention}
    {external : Clight.ExternalFunction}
    {functionValue zeroValue resultValue converted : model.Value}
    {trace : model.Trace}
    {block : model.Block}
    {offset : model.Offset}
    {bitfield : model.Bitfield}
    (relation :
      refinement.toJumpRuntimeRefinement.StateRelation
        sourceState targetMemory)
    (parameterEmission :
      Direct.parameterExpression parameter = .ok surfaceLeft)
    (parameterTarget :
      refinement.toJumpRuntimeRefinement.ParameterTarget
        parameter.fvarId clightLeft)
    (targetLocalsMatch :
      initialLocals =
        refinement.toJumpRuntimeRefinement.TargetLocals)
    (zeroEmission :
      Direct.natLiteral directContext 0 = .ok surfaceZero)
    (lowerLeft :
      (ToClight.lowerLValue clightContext surfaceLeft).run
          initialLoweringState =
        .ok (([], .variable clightLeft), leftLoweringState))
    (lowerFunction :
      (ToClight.lowerExpr clightContext
        (Direct.runtimeFunctionWithPrototype
          "lean_box" .leanObjectPointer
          Direct.boxParameterTypes)).run leftLoweringState =
        .ok
          ({ setup := [], value := clightFunction },
            functionLoweringState))
    (lowerArguments :
      (ToClight.lowerExprList clightContext [surfaceZero]).run
          functionLoweringState =
        .ok (([], clightArguments), argumentLoweringState))
    (lowerResult :
      ToClight.ofType clightContext .leanObjectPointer =
        .ok clightResult)
    (fresh :
      (ToClight.freshTemporary clightContext clightResult).run
          argumentLoweringState =
        .ok (result, middleLoweringState))
    (classify :
      model.classifyFunction clightFunction.typeOf =
        some (argumentTypes, clightResult, convention))
    (evalFunction :
      ClightSemantics.EvalExpr model initialLocals initialTemps
        targetMemory clightFunction functionValue)
    (evalArguments :
      ClightSemantics.EvalExprList model initialLocals initialTemps
        targetMemory clightArguments argumentTypes [zeroValue])
    (findFunction :
      model.findFunction functionValue =
        some
          (.external external argumentTypes clightResult convention))
    (externalName :
      NamedExternal clightContext "lean_box" external)
    (zeroRelated :
      refinement.NaturalRelation 0 zeroValue)
    (externalCall :
      model.externalCall external [zeroValue] targetMemory
        trace resultValue callMemory)
    (evalLeft :
      ClightSemantics.EvalLValue model initialLocals
        (initialTemps.set result resultValue)
        callMemory clightLeft block offset bitfield)
    (cast :
      model.cast resultValue clightResult
          clightLeft.typeOf callMemory =
        some converted)
    (assign :
      model.assign clightLeft.typeOf callMemory
        block offset bitfield converted targetMemory')
    (tail :
      RefinedJumpArgumentsExecution refinement directContext
        functionEntry function continuation clightSuffix
        parameters arguments sourceValues surfaceValues
        callerState
        (rt.write sourceState parameter.fvarId rt.erased)
        finalSourceState middleLoweringState finalLoweringState
        initialLocals finalLocals
        (initialTemps.set result resultValue) finalTemps
        targetMemory' finalMemory
        (refinement.toJumpRuntimeRefinement.bind
          (refinement.boxErased relation externalName zeroRelated
            externalCall).1
          parameterTarget
          targetLocalsMatch
          (refinement.boxErased relation externalName zeroRelated
            externalCall).2
          evalLeft
          (ClightSemantics.EvalExpr.temp
            (identifier := result)
            (type := clightResult)
            (value := resultValue)
            (by simp [ClightSemantics.TempEnvironment.set]))
          cast assign))
    (suffixNonempty :
      ∀ clightStatements,
        Clight.Statement.sourceSeq
          (clightStatements ++ clightSuffix) ≠ .skip) :
    RefinedJumpArgumentsExecution refinement directContext
      functionEntry function continuation clightSuffix
      (parameter :: parameters) (.erased :: arguments)
      (rt.erased :: sourceValues)
      (Direct.boxCall surfaceZero ::
        surfaceValues)
      callerState sourceState finalSourceState
      initialLoweringState finalLoweringState
      initialLocals finalLocals initialTemps finalTemps
      targetMemory finalMemory relation where
  argumentsEvaluated :=
    .cons .erased tail.argumentsEvaluated
  argumentsEmitted := by
    simp only [List.mapM_cons]
    rw [
      CertiLean.EmitC.SemanticBridge.emitArg_erased
        zeroEmission,
      tail.argumentsEmitted]
    rfl
  assignments :=
    RefinedJumpAssignmentExecution.stepErased relation
      parameterEmission parameterTarget targetLocalsMatch
      zeroEmission lowerLeft
      lowerFunction lowerArguments lowerResult fresh classify
      evalFunction evalArguments findFunction externalName zeroRelated
      externalCall evalLeft cast assign tail.assignments suffixNonempty

/--
A jump-argument execution indexed by the exact prepared reads available before
its first generated assignment. Recursive constructors must pass the
semantically preserved read certificate to their tail.
-/
structure ProgressiveJumpArgumentsExecution
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (refinement :
      ErasedJumpRuntimeRefinement rt model clightContext)
    (directContext : Direct.Context)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (function : Clight.Function)
    (continuation : ClightSemantics.Continuation model)
    (clightSuffix : List Clight.Statement)
    (parameters : List (Lean.Compiler.LCNF.Param .impure))
    (arguments : List (Lean.Compiler.LCNF.Arg .impure))
    (sourceValues : List rt.Value)
    (surfaceValues : List Surface.Expr)
    (callerState sourceState finalSourceState : rt.State)
    (initialLoweringState finalLoweringState : ToClight.State)
    (initialLocals finalLocals :
      ClightSemantics.LocalEnvironment model)
    (initialTemps finalTemps :
      ClightSemantics.TempEnvironment model)
    (initialMemory finalMemory : model.Memory)
    (relation :
      refinement.toJumpRuntimeRefinement.StateRelation
        sourceState initialMemory)
    (reads :
      RemainingFVarReads refinement.toJumpRuntimeRefinement
        directContext initialLoweringState initialLocals initialTemps
        initialMemory arguments sourceValues) : Type where
  execution :
    RefinedJumpArgumentsExecution refinement directContext
      functionEntry function continuation clightSuffix
      parameters arguments sourceValues surfaceValues
      callerState sourceState finalSourceState
      initialLoweringState finalLoweringState
      initialLocals finalLocals initialTemps finalTemps
      initialMemory finalMemory relation

/-- The progressive jump-argument execution of the empty argument list, with the empty read certificate `reads`; it
wraps `RefinedJumpArgumentsExecution.done`. -/
def ProgressiveJumpArgumentsExecution.done
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      ErasedJumpRuntimeRefinement rt model clightContext}
    {directContext : Direct.Context}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {clightSuffix : List Clight.Statement}
    {callerState sourceState : rt.State}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {targetMemory : model.Memory}
    (relation :
      refinement.toJumpRuntimeRefinement.StateRelation
        sourceState targetMemory)
    (reads :
      RemainingFVarReads refinement.toJumpRuntimeRefinement
        directContext loweringState targetLocals targetTemps
        targetMemory [] []) :
    ProgressiveJumpArgumentsExecution refinement directContext
      functionEntry function continuation clightSuffix
      [] [] [] [] callerState sourceState sourceState
      loweringState loweringState targetLocals targetLocals
      targetTemps targetTemps targetMemory targetMemory relation reads where
  execution := .done relation

/--
The captured-variable progressive step consumes the current prepared read and
indexes its recursive tail by the exact read certificate preserved by the
generated parameter store.
-/
noncomputable def ProgressiveJumpArgumentsExecution.stepFVar
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      ErasedJumpRuntimeRefinement rt model clightContext}
    (boundary :
      JumpLocalMemoryBoundary model clightContext)
    {directContext : Direct.Context}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {clightSuffix : List Clight.Statement}
    {parameter : Lean.Compiler.LCNF.Param .impure}
    {parameters : List (Lean.Compiler.LCNF.Param .impure)}
    {argumentId : Lean.FVarId}
    {arguments : List (Lean.Compiler.LCNF.Arg .impure)}
    {sourceValue : rt.Value}
    {sourceValues : List rt.Value}
    {surfaceValues : List Surface.Expr}
    {callerState sourceState finalSourceState : rt.State}
    {loweringState finalLoweringState : ToClight.State}
    {initialLocals finalLocals :
      ClightSemantics.LocalEnvironment model}
    {initialTemps finalTemps :
      ClightSemantics.TempEnvironment model}
    {targetMemory targetMemory' finalMemory : model.Memory}
    {destinationName : String}
    {destinationSurfaceType : Surface.CType}
    {destinationBinding : ToClight.LocalBinding}
    {converted : model.Value}
    {block : model.Block}
    {offset : model.Offset}
    {bitfield : model.Bitfield}
    (stable :
      NameReadiness.JumpCNamesStable directContext
        (parameter :: parameters) (.fvar argumentId :: arguments))
    (relation :
      refinement.toJumpRuntimeRefinement.StateRelation
        sourceState targetMemory)
    (sourceRead :
      rt.read callerState argumentId = some sourceValue)
    (parameterEmission :
      Direct.parameterExpression parameter =
        .ok (.local destinationName destinationSurfaceType))
    (loweringIdentifiers :
      loweringState.SourceIdentifiersAgree clightContext)
    (destinationBindingLookup :
      ToClight.findLocal? destinationName loweringState.locals =
        some destinationBinding)
    (destinationKind :
      destinationBinding.kind = .variable)
    (localBlocksInjective :
      initialLocals.BlocksInjective)
    (destinationLocalLookup :
      initialLocals destinationBinding.identifier =
        some (block, destinationBinding.type))
    (parameterTarget :
      refinement.toJumpRuntimeRefinement.ParameterTarget
        parameter.fvarId (ToClight.localExpr destinationBinding))
    (targetLocalsMatch :
      initialLocals =
        refinement.toJumpRuntimeRefinement.TargetLocals)
    (reads :
      RemainingFVarReads refinement.toJumpRuntimeRefinement
        directContext loweringState initialLocals initialTemps
        targetMemory (.fvar argumentId :: arguments)
        (sourceValue :: sourceValues))
    (evalLeft :
      ClightSemantics.EvalLValue model initialLocals initialTemps
        targetMemory (ToClight.localExpr destinationBinding)
        block offset bitfield)
    (cast :
      model.cast reads.fvarHead.targetValue
          (ToClight.decayArray
            (ToClight.localExpr
              reads.fvarHead.sourceBinding)).typeOf
          (ToClight.localExpr destinationBinding).typeOf
          targetMemory =
        some converted)
    (assign :
      model.assign
          (ToClight.localExpr destinationBinding).typeOf
          targetMemory block offset bitfield converted targetMemory')
    (tail :
      ProgressiveJumpArgumentsExecution refinement directContext
        functionEntry function continuation clightSuffix
        parameters arguments sourceValues surfaceValues
        callerState
        (rt.write sourceState parameter.fvarId sourceValue)
        finalSourceState loweringState finalLoweringState
        initialLocals finalLocals initialTemps finalTemps
        targetMemory' finalMemory
        (refinement.toJumpRuntimeRefinement.bind relation
          parameterTarget targetLocalsMatch
          reads.fvarHead.valueRelated evalLeft
          reads.fvarHead.evaluation cast assign)
        (RemainingFVarReads.preservedByAssignment (reads := reads.tail) boundary
          stable.arguments_tail parameterEmission
          loweringIdentifiers destinationBindingLookup
          localBlocksInjective destinationLocalLookup assign))
    (suffixNonempty :
      ∀ clightStatements,
        Clight.Statement.sourceSeq
          (clightStatements ++ clightSuffix) ≠ .skip) :
    ProgressiveJumpArgumentsExecution refinement directContext
      functionEntry function continuation clightSuffix
      (parameter :: parameters) (.fvar argumentId :: arguments)
      (sourceValue :: sourceValues)
      (.local reads.fvarHead.sourceName
          reads.fvarHead.sourceSurfaceType ::
        surfaceValues)
      callerState sourceState finalSourceState
      loweringState finalLoweringState
      initialLocals finalLocals initialTemps finalTemps
      targetMemory finalMemory relation reads where
  execution :=
    RefinedJumpArgumentsExecution.stepFVarCaptured relation sourceRead
      parameterEmission destinationBindingLookup destinationKind
      parameterTarget targetLocalsMatch reads.fvarHead evalLeft cast assign
      tail.execution suffixNonempty

/--
The lowering chain for `lean_box(0)` may allocate a result
temporary, but it cannot change the source-local binding list.
-/
theorem erasedArgumentLowering_preserves_locals
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (initialLoweringState functionLoweringState
      argumentLoweringState middleLoweringState : ToClight.State)
    (surfaceZero : Surface.Expr)
    (clightFunction : Clight.Expr)
    (clightArguments : List Clight.Expr)
    (clightResult : Clight.CType)
    (result : Clight.Ident)
    (zeroEmission :
      Direct.natLiteral directContext 0 = .ok surfaceZero)
    (lowerFunction :
      (ToClight.lowerExpr clightContext
        (Direct.runtimeFunctionWithPrototype
          "lean_box" .leanObjectPointer
          Direct.boxParameterTypes)).run initialLoweringState =
        .ok
          ({ setup := [], value := clightFunction },
            functionLoweringState))
    (lowerArguments :
      (ToClight.lowerExprList clightContext [surfaceZero]).run
          functionLoweringState =
        .ok (([], clightArguments), argumentLoweringState))
    (fresh :
      (ToClight.freshTemporary clightContext clightResult).run
          argumentLoweringState =
        .ok (result, middleLoweringState)) :
    middleLoweringState.locals =
      initialLoweringState.locals := by
  obtain ⟨zeroType, rfl⟩ :=
    Direct.natLiteral_shape directContext 0 surfaceZero zeroEmission
  have functionState_eq :
      functionLoweringState = initialLoweringState :=
    ToClight.lower_global_expression_preserves_state
      clightContext _ _ initialLoweringState functionLoweringState
        { setup := [], value := clightFunction }
      lowerFunction
  have argumentState_eq :
      argumentLoweringState = functionLoweringState :=
    ToClight.lower_single_integer_expression_list_preserves_state
      clightContext 0 .none zeroType functionLoweringState
        argumentLoweringState [] clightArguments
      lowerArguments
  calc
    middleLoweringState.locals =
        argumentLoweringState.locals :=
      ToClight.freshTemporary_preserves_locals
        clightContext clightResult argumentLoweringState
          middleLoweringState result fresh
    _ = functionLoweringState.locals :=
      congrArg ToClight.State.locals argumentState_eq
    _ = initialLoweringState.locals :=
      congrArg ToClight.State.locals functionState_eq

/--
The erased progressive step advances every later captured-variable read
through the exact generated `lean_box(0)` call and parameter store, then
rebases those reads to the post-call lowering state whose local bindings are
unchanged.
-/
noncomputable def ProgressiveJumpArgumentsExecution.stepErased
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      ErasedJumpRuntimeRefinement rt model clightContext}
    (boundary :
      JumpLocalMemoryBoundary model clightContext)
    {directContext : Direct.Context}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {clightSuffix : List Clight.Statement}
    {parameter : Lean.Compiler.LCNF.Param .impure}
    {parameters : List (Lean.Compiler.LCNF.Param .impure)}
    {arguments : List (Lean.Compiler.LCNF.Arg .impure)}
    {sourceValues : List rt.Value}
    {surfaceValues : List Surface.Expr}
    {callerState sourceState finalSourceState : rt.State}
    {initialLoweringState functionLoweringState
      argumentLoweringState middleLoweringState
      finalLoweringState : ToClight.State}
    {initialLocals finalLocals :
      ClightSemantics.LocalEnvironment model}
    {initialTemps finalTemps :
      ClightSemantics.TempEnvironment model}
    {targetMemory callMemory targetMemory' finalMemory :
      model.Memory}
    {destinationName : String}
    {destinationSurfaceType : Surface.CType}
    {destinationBinding : ToClight.LocalBinding}
    {surfaceZero : Surface.Expr}
    {clightFunction : Clight.Expr}
    {clightArguments : List Clight.Expr}
    {clightResult : Clight.CType}
    {result : Clight.Ident}
    {argumentTypes : List Clight.CType}
    {convention : Clight.CallingConvention}
    {external : Clight.ExternalFunction}
    {functionValue zeroValue resultValue converted : model.Value}
    {trace : model.Trace}
    {block : model.Block}
    {offset : model.Offset}
    {bitfield : model.Bitfield}
    (stable :
      NameReadiness.JumpCNamesStable directContext
        (parameter :: parameters) (.erased :: arguments))
    (relation :
      refinement.toJumpRuntimeRefinement.StateRelation
        sourceState targetMemory)
    (parameterEmission :
      Direct.parameterExpression parameter =
        .ok (.local destinationName destinationSurfaceType))
    (loweringIdentifiers :
      initialLoweringState.SourceIdentifiersAgree clightContext)
    (destinationBindingLookup :
      ToClight.findLocal? destinationName
          initialLoweringState.locals =
        some destinationBinding)
    (destinationKind :
      destinationBinding.kind = .variable)
    (localBlocksInjective :
      initialLocals.BlocksInjective)
    (destinationLocalLookup :
      initialLocals destinationBinding.identifier =
        some (block, destinationBinding.type))
    (parameterTarget :
      refinement.toJumpRuntimeRefinement.ParameterTarget
        parameter.fvarId (ToClight.localExpr destinationBinding))
    (targetLocalsMatch :
      initialLocals =
        refinement.toJumpRuntimeRefinement.TargetLocals)
    (zeroEmission :
      Direct.natLiteral directContext 0 = .ok surfaceZero)
    (lowerFunction :
      (ToClight.lowerExpr clightContext
        (Direct.runtimeFunctionWithPrototype
          "lean_box" .leanObjectPointer
          Direct.boxParameterTypes)).run initialLoweringState =
        .ok
          ({ setup := [], value := clightFunction },
            functionLoweringState))
    (lowerArguments :
      (ToClight.lowerExprList clightContext [surfaceZero]).run
          functionLoweringState =
        .ok (([], clightArguments), argumentLoweringState))
    (lowerResult :
      ToClight.ofType clightContext .leanObjectPointer =
        .ok clightResult)
    (fresh :
      (ToClight.freshTemporary clightContext clightResult).run
          argumentLoweringState =
        .ok (result, middleLoweringState))
    (classify :
      model.classifyFunction clightFunction.typeOf =
        some (argumentTypes, clightResult, convention))
    (evalFunction :
      ClightSemantics.EvalExpr model initialLocals initialTemps
        targetMemory clightFunction functionValue)
    (evalArguments :
      ClightSemantics.EvalExprList model initialLocals initialTemps
        targetMemory clightArguments argumentTypes [zeroValue])
    (findFunction :
      model.findFunction functionValue =
        some
          (.external external argumentTypes clightResult convention))
    (externalName :
      NamedExternal clightContext "lean_box" external)
    (zeroRelated :
      refinement.NaturalRelation 0 zeroValue)
    (externalCall :
      model.externalCall external [zeroValue] targetMemory
        trace resultValue callMemory)
    (reads :
      RemainingFVarReads refinement.toJumpRuntimeRefinement
        directContext initialLoweringState initialLocals initialTemps
        targetMemory (.erased :: arguments)
        (rt.erased :: sourceValues))
    (evalLeft :
      ClightSemantics.EvalLValue model initialLocals
        (initialTemps.set result resultValue)
        callMemory (ToClight.localExpr destinationBinding)
        block offset bitfield)
    (cast :
      model.cast resultValue clightResult
          (ToClight.localExpr destinationBinding).typeOf
          callMemory =
        some converted)
    (assign :
      model.assign
          (ToClight.localExpr destinationBinding).typeOf
          callMemory block offset bitfield converted targetMemory')
    (tail :
      ProgressiveJumpArgumentsExecution refinement directContext
        functionEntry function continuation clightSuffix
        parameters arguments sourceValues surfaceValues
        callerState
        (rt.write sourceState parameter.fvarId rt.erased)
        finalSourceState middleLoweringState finalLoweringState
        initialLocals finalLocals
        (initialTemps.set result resultValue) finalTemps
        targetMemory' finalMemory
        (refinement.toJumpRuntimeRefinement.bind
          (refinement.boxErased relation externalName zeroRelated
            externalCall).1
          parameterTarget
          targetLocalsMatch
          (refinement.boxErased relation externalName zeroRelated
            externalCall).2
          evalLeft
          (ClightSemantics.EvalExpr.temp
            (identifier := result)
            (type := clightResult)
            (value := resultValue)
            (by simp [ClightSemantics.TempEnvironment.set]))
          cast assign)
        (Simulation.ArgReads.rebaseLoweringState
          (erasedArgumentLowering_preserves_locals
            directContext clightContext initialLoweringState
            functionLoweringState argumentLoweringState
            middleLoweringState surfaceZero clightFunction
            clightArguments clightResult result zeroEmission
            lowerFunction lowerArguments fresh)
          (RemainingFVarReads.preservedByErasedAssignment (reads := reads.tail) boundary stable
            parameterEmission loweringIdentifiers
            destinationBindingLookup localBlocksInjective
            destinationLocalLookup externalName externalCall assign)))
    (suffixNonempty :
      ∀ clightStatements,
        Clight.Statement.sourceSeq
          (clightStatements ++ clightSuffix) ≠ .skip) :
    ProgressiveJumpArgumentsExecution refinement directContext
      functionEntry function continuation clightSuffix
      (parameter :: parameters) (.erased :: arguments)
      (rt.erased :: sourceValues)
      (Direct.boxCall surfaceZero ::
        surfaceValues)
      callerState sourceState finalSourceState
      initialLoweringState finalLoweringState
      initialLocals finalLocals initialTemps finalTemps
      targetMemory finalMemory relation reads where
  execution :=
    RefinedJumpArgumentsExecution.stepErased relation
      parameterEmission parameterTarget targetLocalsMatch zeroEmission
      (CertiLean.EmitC.SemanticBridge.lower_local_lvalue
        clightContext initialLoweringState destinationBinding
        destinationName destinationSurfaceType
        destinationBindingLookup destinationKind)
      lowerFunction lowerArguments lowerResult fresh classify
      evalFunction evalArguments findFunction externalName zeroRelated
      externalCall evalLeft cast assign tail.execution suffixNonempty

universe u

end CertiLean.EmitC.RuntimeRefinement
