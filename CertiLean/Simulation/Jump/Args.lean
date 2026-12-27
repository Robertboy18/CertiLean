/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Lexical.Scope
public import CertiLean.Simulation.SelfTail.Buffered

/-!
# Jump arguments

The Clight resources for one jump argument at a time and their execution as the
exact sequence of generated parameter assignments.
-/

@[expose] public section

/-!
## Jump-argument execution

The generic jump execution follows the exact generated assignments and keeps
the finite reads needed by later arguments. Recursive source execution needs a
stronger invariant: after every assignment, every local readable from the
updated source state must still have an exact generated-Clight read.

`EmittedProgressiveJumpArgumentsExecution` pairs the existing checked
target execution with that complete read boundary. Its constructors derive the
boundary recursively from exact generated scalar stores and the
`lean_box(0)` preservation law.
-/

namespace CertiLean.EmitC.Simulation

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC.RuntimeRefinement

/--
The existing exact progressive jump execution together with the complete
source-local read boundary at its final generated-Clight state.
-/
structure EmittedProgressiveJumpArgumentsExecution
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (refinement :
      ErasedJumpRuntimeRefinement
        (Runtime.model primitives) model clightContext)
    (directContext : Direct.Context)
    {scope : Scope}
    (functionEntry : ClightSemantics.FunctionEntry model)
    (function : Clight.Function)
    (continuation : ClightSemantics.Continuation model)
    (clightSuffix : List Clight.Statement)
    (parameters : List (Param .impure))
    (arguments : List (Arg .impure))
    (sourceValues : List Runtime.Value)
    (surfaceValues : List Surface.Expr)
    (callerState sourceState finalSourceState : Runtime.State)
    (initialLoweringState finalLoweringState : ToClight.State)
    (initialLocals finalLocals :
      ClightSemantics.LocalEnvironment model)
    (initialTemps finalTemps :
      ClightSemantics.TempEnvironment model)
    (initialMemory finalMemory : model.Memory)
    (relation :
      refinement.toJumpRuntimeRefinement.StateRelation
        sourceState initialMemory)
    (argumentReads :
      RemainingFVarReads refinement.toJumpRuntimeRefinement
        directContext initialLoweringState initialLocals initialTemps
        initialMemory arguments sourceValues)
    (entryReads :
      ScopedJumpCapturedReadBoundary refinement.toJumpRuntimeRefinement
        directContext scope initialLoweringState initialLocals initialTemps
        initialMemory sourceState) : Type where
  execution :
    ProgressiveJumpArgumentsExecution refinement directContext
      functionEntry function continuation clightSuffix
      parameters arguments sourceValues surfaceValues
      callerState sourceState finalSourceState
      initialLoweringState finalLoweringState
      initialLocals finalLocals initialTemps finalTemps
      initialMemory finalMemory relation argumentReads
  finalReadBoundary :
    ScopedJumpCapturedReadBoundary refinement.toJumpRuntimeRefinement
      directContext (scope.addParams parameters) finalLoweringState
      finalLocals finalTemps finalMemory finalSourceState
  finalLocals_eq :
    finalLoweringState.locals = initialLoweringState.locals

namespace EmittedProgressiveJumpArgumentsExecution

/-- Empty argument lists preserve the complete entry boundary definitionally. -/
def done
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      ErasedJumpRuntimeRefinement
        (Runtime.model primitives) model clightContext}
    {directContext : Direct.Context}
    {scope : Scope}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {clightSuffix : List Clight.Statement}
    {callerState sourceState : Runtime.State}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {targetMemory : model.Memory}
    (relation :
      refinement.toJumpRuntimeRefinement.StateRelation
        sourceState targetMemory)
    (argumentReads :
      RemainingFVarReads refinement.toJumpRuntimeRefinement
        directContext loweringState targetLocals targetTemps
        targetMemory [] [])
    (entryReads :
      ScopedJumpCapturedReadBoundary refinement.toJumpRuntimeRefinement
        directContext scope loweringState targetLocals targetTemps
        targetMemory sourceState) :
    EmittedProgressiveJumpArgumentsExecution refinement directContext
      functionEntry function continuation clightSuffix
      [] [] [] [] callerState sourceState sourceState
      loweringState loweringState targetLocals targetLocals
      targetTemps targetTemps targetMemory targetMemory
      relation argumentReads entryReads where
  execution := .done relation argumentReads
  finalReadBoundary := entryReads
  finalLocals_eq := rfl

/--
One captured-variable assignment advances both the finite later-argument reads
and the complete recursive-entry read boundary through the same exact scalar
store.
-/
noncomputable def stepFVar
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      ErasedJumpRuntimeRefinement
        (Runtime.model primitives) model clightContext}
    (boundary :
      JumpLocalMemoryBoundary model clightContext)
    {directContext : Direct.Context}
    {scope : Scope}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {clightSuffix : List Clight.Statement}
    {parameter : Param .impure}
    {parameters : List (Param .impure)}
    {argumentId : FVarId}
    {arguments : List (Arg .impure)}
    {sourceValue : Runtime.Value}
    {sourceValues : List Runtime.Value}
    {surfaceValues : List Surface.Expr}
    {callerState sourceState finalSourceState : Runtime.State}
    {loweringState finalLoweringState : ToClight.State}
    {initialLocals finalLocals :
      ClightSemantics.LocalEnvironment model}
    {initialTemps finalTemps :
      ClightSemantics.TempEnvironment model}
    {targetMemory targetMemory' finalMemory : model.Memory}
    (stable :
      NameReadiness.JumpCNamesStable directContext
        (parameter :: parameters) (.fvar argumentId :: arguments))
    (relation :
      refinement.toJumpRuntimeRefinement.StateRelation
        sourceState targetMemory)
    (sourceRead :
      (Runtime.model primitives).read callerState argumentId =
        some sourceValue)
    (assignment :
      JumpParameterAssignment
        refinement.toJumpRuntimeRefinement directContext loweringState
        initialLocals initialTemps sourceState targetMemory targetMemory'
        parameter sourceValue)
    (parameterTarget :
      refinement.toJumpRuntimeRefinement.ParameterTarget
        parameter.fvarId
        (ToClight.localExpr assignment.generatedLocal.binding))
    (targetLocalsMatch :
      initialLocals =
        refinement.toJumpRuntimeRefinement.TargetLocals)
    (argumentReads :
      RemainingFVarReads refinement.toJumpRuntimeRefinement
        directContext loweringState initialLocals initialTemps targetMemory
        (.fvar argumentId :: arguments) (sourceValue :: sourceValues))
    (entryReads :
      ScopedJumpCapturedReadBoundary refinement.toJumpRuntimeRefinement
        directContext scope loweringState initialLocals initialTemps
        targetMemory sourceState)
    (cast :
      model.cast argumentReads.fvarHead.targetValue
          (ToClight.decayArray
            (ToClight.localExpr
              argumentReads.fvarHead.sourceBinding)).typeOf
          (ToClight.localExpr assignment.generatedLocal.binding).typeOf
          targetMemory =
        some assignment.converted)
    (tail :
      EmittedProgressiveJumpArgumentsExecution refinement directContext
        functionEntry function continuation clightSuffix
        parameters arguments sourceValues surfaceValues callerState
        (sourceState.write parameter.fvarId sourceValue)
        finalSourceState loweringState finalLoweringState
        initialLocals finalLocals initialTemps finalTemps
        targetMemory' finalMemory
        (refinement.toJumpRuntimeRefinement.bind relation parameterTarget
          targetLocalsMatch argumentReads.fvarHead.valueRelated
          assignment.evalLeft
          argumentReads.fvarHead.evaluation cast assignment.assignLocal)
        (RemainingFVarReads.preservedByAssignment (reads := argumentReads.tail) boundary
          stable.arguments_tail assignment.parameterEmission
          assignment.loweringIdentifiers assignment.generatedLocal.resolves
          assignment.localBlocksInjective assignment.localLookup
          assignment.assignment)
        (ScopedJumpCapturedReadBoundary.afterParameterAssignment
          boundary entryReads assignment))
    (suffixNonempty :
      ∀ clightStatements,
        Clight.Statement.sourceSeq
          (clightStatements ++ clightSuffix) ≠ .skip) :
    EmittedProgressiveJumpArgumentsExecution refinement directContext
      functionEntry function continuation clightSuffix
      (parameter :: parameters) (.fvar argumentId :: arguments)
      (sourceValue :: sourceValues)
      (.local argumentReads.fvarHead.sourceName
          argumentReads.fvarHead.sourceSurfaceType ::
        surfaceValues)
      callerState sourceState finalSourceState
      loweringState finalLoweringState initialLocals finalLocals
      initialTemps finalTemps targetMemory finalMemory relation
      argumentReads entryReads where
  execution :=
    ProgressiveJumpArgumentsExecution.stepFVar boundary stable relation
      sourceRead assignment.parameterEmission
      assignment.loweringIdentifiers assignment.generatedLocal.resolves
      assignment.generatedLocal.kind assignment.localBlocksInjective
      assignment.localLookup parameterTarget targetLocalsMatch argumentReads
      assignment.evalLeft cast assignment.assignLocal
      tail.execution suffixNonempty
  finalReadBoundary := tail.finalReadBoundary
  finalLocals_eq := tail.finalLocals_eq

/--
One erased argument advances the complete entry boundary through the exact
`lean_box(0)` external call, the generated scalar parameter store, and the
post-call lowering state whose source-local bindings are unchanged.
-/
noncomputable def stepErased
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      ErasedJumpRuntimeRefinement
        (Runtime.model primitives) model clightContext}
    (boundary :
      JumpLocalMemoryBoundary model clightContext)
    {directContext : Direct.Context}
    {scope : Scope}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {clightSuffix : List Clight.Statement}
    {parameter : Param .impure}
    {parameters : List (Param .impure)}
    {arguments : List (Arg .impure)}
    {sourceValues : List Runtime.Value}
    {surfaceValues : List Surface.Expr}
    {callerState sourceState finalSourceState : Runtime.State}
    {initialLoweringState functionLoweringState
      argumentLoweringState middleLoweringState
      finalLoweringState : ToClight.State}
    {initialLocals finalLocals :
      ClightSemantics.LocalEnvironment model}
    {initialTemps finalTemps :
      ClightSemantics.TempEnvironment model}
    {targetMemory callMemory targetMemory' finalMemory : model.Memory}
    {surfaceZero : Surface.Expr}
    {clightFunction : Clight.Expr}
    {clightArguments : List Clight.Expr}
    {clightResult : Clight.CType}
    {result : Clight.Ident}
    {argumentTypes : List Clight.CType}
    {convention : Clight.CallingConvention}
    {external : Clight.ExternalFunction}
    {functionValue zeroValue resultValue : model.Value}
    {trace : model.Trace}
    (stable :
      NameReadiness.JumpCNamesStable directContext
        (parameter :: parameters) (.erased :: arguments))
    (relation :
      refinement.toJumpRuntimeRefinement.StateRelation
        sourceState targetMemory)
    (assignment :
      JumpParameterAssignment
        refinement.toJumpRuntimeRefinement directContext
        initialLoweringState initialLocals
        (initialTemps.set result resultValue)
        sourceState callMemory targetMemory' parameter
        (Runtime.model primitives).erased)
    (parameterTarget :
      refinement.toJumpRuntimeRefinement.ParameterTarget
        parameter.fvarId
        (ToClight.localExpr assignment.generatedLocal.binding))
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
    (argumentReads :
      RemainingFVarReads refinement.toJumpRuntimeRefinement
        directContext initialLoweringState initialLocals initialTemps
        targetMemory (.erased :: arguments)
        ((Runtime.model primitives).erased :: sourceValues))
    (entryReads :
      ScopedJumpCapturedReadBoundary refinement.toJumpRuntimeRefinement
        directContext scope initialLoweringState initialLocals initialTemps
        targetMemory sourceState)
    (cast :
      model.cast resultValue clightResult
          (ToClight.localExpr assignment.generatedLocal.binding).typeOf
          callMemory =
        some assignment.converted)
    (tail :
      EmittedProgressiveJumpArgumentsExecution refinement directContext
        functionEntry function continuation clightSuffix
        parameters arguments sourceValues surfaceValues callerState
        (sourceState.write parameter.fvarId
          (Runtime.model primitives).erased)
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
          assignment.evalLeft
          (ClightSemantics.EvalExpr.temp
            (identifier := result)
            (type := clightResult)
            (value := resultValue)
            (by simp [ClightSemantics.TempEnvironment.set]))
          cast assignment.assignLocal)
        (Simulation.ArgReads.rebaseLoweringState
          (erasedArgumentLowering_preserves_locals
            directContext clightContext initialLoweringState
            functionLoweringState argumentLoweringState
            middleLoweringState surfaceZero clightFunction
            clightArguments clightResult result zeroEmission
            lowerFunction lowerArguments fresh)
          (RemainingFVarReads.preservedByErasedAssignment (reads := argumentReads.tail)
            boundary stable
            assignment.parameterEmission assignment.loweringIdentifiers
            assignment.generatedLocal.resolves
            assignment.localBlocksInjective assignment.localLookup
            externalName externalCall assignment.assignLocal))
        (ScopedReads.rebaseLoweringState
          (erasedArgumentLowering_preserves_locals
            directContext clightContext initialLoweringState
            functionLoweringState argumentLoweringState
            middleLoweringState surfaceZero clightFunction
            clightArguments clightResult result zeroEmission
            lowerFunction lowerArguments fresh)
          (ScopedJumpCapturedReadBoundary.afterParameterAssignment
            boundary
            (ScopedJumpCapturedReadBoundary.preservedByBoxErased
              boundary externalName externalCall entryReads)
            assignment)))
    (suffixNonempty :
      ∀ clightStatements,
        Clight.Statement.sourceSeq
          (clightStatements ++ clightSuffix) ≠ .skip) :
    EmittedProgressiveJumpArgumentsExecution refinement directContext
      functionEntry function continuation clightSuffix
      (parameter :: parameters) (.erased :: arguments)
      ((Runtime.model primitives).erased :: sourceValues)
      (Direct.boxCall surfaceZero ::
        surfaceValues)
      callerState sourceState finalSourceState
      initialLoweringState finalLoweringState initialLocals finalLocals
      initialTemps finalTemps targetMemory finalMemory relation
      argumentReads entryReads where
  execution :=
    ProgressiveJumpArgumentsExecution.stepErased boundary stable relation
      assignment.parameterEmission assignment.loweringIdentifiers
      assignment.generatedLocal.resolves assignment.generatedLocal.kind
      assignment.localBlocksInjective assignment.localLookup parameterTarget
      targetLocalsMatch zeroEmission lowerFunction lowerArguments lowerResult
      fresh classify
      evalFunction evalArguments findFunction externalName zeroRelated
      externalCall argumentReads assignment.evalLeft cast
      assignment.assignLocal tail.execution suffixNonempty
  finalReadBoundary := tail.finalReadBoundary
  finalLocals_eq := by
    calc
      finalLoweringState.locals =
          middleLoweringState.locals :=
        tail.finalLocals_eq
      _ = initialLoweringState.locals :=
        erasedArgumentLowering_preserves_locals
          directContext clightContext initialLoweringState
          functionLoweringState argumentLoweringState
          middleLoweringState surfaceZero clightFunction
          clightArguments clightResult result zeroEmission
          lowerFunction lowerArguments fresh

section ArgumentResults

variable
  {primitives : Runtime.Primitives}
  {model : ClightSemantics.Model}
  {clightContext : ToClight.Context}
  {refinement :
    ErasedJumpRuntimeRefinement
      (Runtime.model primitives) model clightContext}
  {directContext : Direct.Context}
  {scope : Scope}
  {functionEntry : ClightSemantics.FunctionEntry model}
  {function : Clight.Function}
  {continuation : ClightSemantics.Continuation model}
  {clightSuffix : List Clight.Statement}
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
  {entryReads :
    ScopedJumpCapturedReadBoundary refinement.toJumpRuntimeRefinement
      directContext scope initialLoweringState initialLocals initialTemps
      initialMemory sourceState}

/--
The source state index of the certificate is exactly the state
computed by `bindParams` over the complete aligned parameter/value lists.
-/
theorem sourceBinding
    (execution :
      EmittedProgressiveJumpArgumentsExecution refinement directContext
        functionEntry function continuation clightSuffix
        parameters arguments sourceValues surfaceValues
        callerState sourceState finalSourceState
        initialLoweringState finalLoweringState
        initialLocals finalLocals initialTemps finalTemps
        initialMemory finalMemory relation argumentReads entryReads) :
    bindParams (Runtime.model primitives) parameters sourceValues
        sourceState =
      some finalSourceState :=
  execution.execution.execution.assignments.sourceBinding

/--
The same exact generated assignment execution establishes the runtime state
relation at its final Clight memory.
-/
theorem finalStateRelation
    (execution :
      EmittedProgressiveJumpArgumentsExecution refinement directContext
        functionEntry function continuation clightSuffix
        parameters arguments sourceValues surfaceValues
        callerState sourceState finalSourceState
        initialLoweringState finalLoweringState
        initialLocals finalLocals initialTemps finalTemps
        initialMemory finalMemory relation argumentReads entryReads) :
    refinement.toJumpRuntimeRefinement.StateRelation
      finalSourceState finalMemory :=
  execution.execution.execution.assignments.stateRelation

end ArgumentResults

end EmittedProgressiveJumpArgumentsExecution

end CertiLean.EmitC.Simulation

/-!
## Jump-argument resources

The recursive jump proof needs concrete Clight operations for one argument at
a time. This module isolates those operational resources from the structural
proof over `EvalArgs` and `bindParams`.

Captured arguments require one exact scalar cast and store. Erased arguments
add the exact generated `lean_box(0)` lowering and external-call execution
before the scalar store. The list-level result existentially packages the
target state reached after all assignments.
-/

namespace CertiLean.EmitC.Simulation

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC.RuntimeRefinement

/-- Concrete Clight resources for one captured-variable jump argument. -/
structure JumpCapturedStepResources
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
      JumpDestination refinement.toJumpRuntimeRefinement
        directContext function loweringState parameter)
    (targetLocals : ClightSemantics.LocalEnvironment model)
    (targetTemps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (argumentId : FVarId)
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
Concrete Clight resources for one erased jump argument, including the exact
generated `lean_box(0)` call and the following scalar parameter store.
-/
structure JumpErasedStepResources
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
      JumpDestination refinement.toJumpRuntimeRefinement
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
  zeroRelated :
    refinement.NaturalRelation 0 zeroValue
  externalCall :
    model.externalCall external [zeroValue] targetMemory trace resultValue
      callMemory

/--
The concrete operational interface required to execute each generated
jump-argument assignment. It is local to one head argument and makes no
assumption about the completed jump edge.
-/
structure JumpArgumentResourceLaws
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
      {argumentId : FVarId}
      {sourceValue : Runtime.Value}
      (_types :
        Readiness.JumpCapturedTypeReadiness
          directContext parameter argumentId)
      (read :
        CapturedLocalRead refinement.toJumpRuntimeRefinement directContext
          loweringState targetLocals targetTemps memory argumentId
          sourceValue)
      (destination :
        JumpDestination refinement.toJumpRuntimeRefinement
          directContext function loweringState parameter),
      Nonempty
        (JumpCapturedStepResources refinement directContext function
          parameter loweringState destination targetLocals targetTemps memory
          argumentId sourceValue read)
  erased :
    ∀ {parameter : Param .impure}
      {initialLoweringState : ToClight.State}
      {targetLocals : ClightSemantics.LocalEnvironment model}
      {targetTemps : ClightSemantics.TempEnvironment model}
      {targetMemory : model.Memory}
      (_parameterTypeEmission :
        Direct.ofImpureType parameter.type =
          .ok .leanObjectPointer)
      (destination :
        JumpDestination refinement.toJumpRuntimeRefinement
          directContext function initialLoweringState parameter),
      Nonempty
        (JumpErasedStepResources refinement directContext function
          parameter initialLoweringState destination targetLocals targetTemps
          targetMemory)

/-- The exact target state and assignment execution produced for a list. -/
structure JumpArgumentsResult
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (refinement :
      ErasedJumpRuntimeRefinement
        (Runtime.model primitives) model clightContext)
    (directContext : Direct.Context)
    {scope : Scope}
    (functionEntry : ClightSemantics.FunctionEntry model)
    (function : Clight.Function)
    (continuation : ClightSemantics.Continuation model)
    (clightSuffix : List Clight.Statement)
    (parameters : List (Param .impure))
    (arguments : List (Arg .impure))
    (sourceValues : List Runtime.Value)
    (callerState sourceState finalSourceState : Runtime.State)
    (initialLoweringState : ToClight.State)
    (initialLocals : ClightSemantics.LocalEnvironment model)
    (initialTemps : ClightSemantics.TempEnvironment model)
    (initialMemory : model.Memory)
    (relation :
      refinement.toJumpRuntimeRefinement.StateRelation
        sourceState initialMemory)
    (argumentReads :
      RemainingFVarReads refinement.toJumpRuntimeRefinement directContext
        initialLoweringState initialLocals initialTemps initialMemory
        arguments sourceValues)
    (entryReads :
      ScopedJumpCapturedReadBoundary refinement.toJumpRuntimeRefinement
        directContext scope initialLoweringState initialLocals initialTemps
        initialMemory sourceState) : Type where
  finalLoweringState : ToClight.State
  finalLocals : ClightSemantics.LocalEnvironment model
  finalTemps : ClightSemantics.TempEnvironment model
  finalMemory : model.Memory
  surfaceValues : List Surface.Expr
  finalStoresAvailable :
    ClightSemantics.ByValueLocalStoreAvailable
      model finalLocals finalMemory
  finalTargetLocalsMatch :
    finalLocals =
      refinement.toJumpRuntimeRefinement.TargetLocals
  finalLocalEntry :
    JumpLocalEntry model clightContext directContext
      function finalLoweringState finalLocals
  execution :
    EmittedProgressiveJumpArgumentsExecution refinement directContext
      functionEntry function continuation clightSuffix parameters arguments
      sourceValues surfaceValues callerState sourceState finalSourceState
      initialLoweringState finalLoweringState initialLocals finalLocals
      initialTemps finalTemps initialMemory finalMemory relation
      argumentReads entryReads

namespace JumpArgumentResourceLaws

/--
Compose the per-argument operational resources into the complete exact
generated assignment prefix.
-/
theorem execute
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      ErasedJumpRuntimeRefinement
        (Runtime.model primitives) model clightContext}
    {directContext : Direct.Context}
    {scope : Scope}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {clightSuffix : List Clight.Statement}
    (laws :
      JumpArgumentResourceLaws clightContext refinement
        directContext function)
    (boundary :
      JumpLocalMemoryBoundary model clightContext)
    (memoryLaws :
      ClightSemantics.ByValueAssignmentLaws model)
    (storePreservation :
      ClightSemantics.ByValueLocalStorePreservation model)
    (castCompatibility :
      JumpValueCastCompatibility
        refinement.toJumpRuntimeRefinement)
    {parameters : List (Param .impure)}
    {arguments : List (Arg .impure)}
    {sourceValues : List Runtime.Value}
    {callerState sourceState finalSourceState : Runtime.State}
    {initialLoweringState : ToClight.State}
    {initialLocals : ClightSemantics.LocalEnvironment model}
    {initialTemps : ClightSemantics.TempEnvironment model}
    {initialMemory : model.Memory}
    (argumentsEvaluated :
      EvalArgs (Runtime.model primitives) callerState arguments sourceValues)
    (stable :
      NameReadiness.JumpCNamesStable directContext parameters arguments)
    (typesReady :
      Readiness.JumpArgumentTypesReady
        directContext parameters arguments)
    (binding :
      bindParams (Runtime.model primitives) parameters sourceValues
          sourceState =
        some finalSourceState)
    (relation :
      refinement.toJumpRuntimeRefinement.StateRelation
        sourceState initialMemory)
    (targetLocalsMatch :
      initialLocals =
        refinement.toJumpRuntimeRefinement.TargetLocals)
    (argumentReads :
      RemainingFVarReads refinement.toJumpRuntimeRefinement directContext
        initialLoweringState initialLocals initialTemps initialMemory
        arguments sourceValues)
    (entryReads :
      ScopedJumpCapturedReadBoundary refinement.toJumpRuntimeRefinement
        directContext scope initialLoweringState initialLocals initialTemps
        initialMemory sourceState)
    (destinations :
      JumpDestinationBoundary refinement.toJumpRuntimeRefinement
        directContext function initialLoweringState parameters)
    (localEntry :
      JumpLocalEntry model clightContext directContext
        function initialLoweringState initialLocals)
    (storesAvailable :
      ClightSemantics.ByValueLocalStoreAvailable
        model initialLocals initialMemory)
    (suffixNonempty :
      ∀ clightStatements,
        Clight.Statement.sourceSeq
          (clightStatements ++ clightSuffix) ≠ .skip) :
    Nonempty
      (JumpArgumentsResult refinement directContext functionEntry
        function continuation clightSuffix parameters arguments sourceValues
        callerState sourceState finalSourceState initialLoweringState
        initialLocals initialTemps initialMemory relation argumentReads
        entryReads) := by
  let motive :=
    fun (arguments : List (Arg .impure))
      (sourceValues : List Runtime.Value)
      (_ :
        EvalArgs (Runtime.model primitives) callerState arguments
          sourceValues) =>
      ∀ {scope : Scope}
        {parameters : List (Param .impure)}
        {sourceState finalSourceState : Runtime.State}
        {initialLoweringState : ToClight.State}
        {initialLocals : ClightSemantics.LocalEnvironment model}
        {initialTemps : ClightSemantics.TempEnvironment model}
        {initialMemory : model.Memory},
        NameReadiness.JumpCNamesStable directContext parameters arguments →
        Readiness.JumpArgumentTypesReady
            directContext parameters arguments →
        bindParams (Runtime.model primitives) parameters sourceValues
            sourceState =
          some finalSourceState →
        (relation :
          refinement.toJumpRuntimeRefinement.StateRelation
            sourceState initialMemory) →
        initialLocals =
            refinement.toJumpRuntimeRefinement.TargetLocals →
        (argumentReads :
          RemainingFVarReads refinement.toJumpRuntimeRefinement
            directContext initialLoweringState initialLocals initialTemps
            initialMemory arguments sourceValues) →
        (entryReads :
          ScopedJumpCapturedReadBoundary
            refinement.toJumpRuntimeRefinement directContext scope
            initialLoweringState initialLocals initialTemps initialMemory
            sourceState) →
        JumpDestinationBoundary
            refinement.toJumpRuntimeRefinement directContext
            function initialLoweringState parameters →
        JumpLocalEntry model clightContext directContext
            function initialLoweringState initialLocals →
        ClightSemantics.ByValueLocalStoreAvailable
            model initialLocals initialMemory →
        (∀ clightStatements,
            Clight.Statement.sourceSeq
              (clightStatements ++ clightSuffix) ≠ .skip) →
        Nonempty
          (JumpArgumentsResult refinement directContext
            functionEntry function continuation clightSuffix parameters
            arguments sourceValues callerState sourceState finalSourceState
            initialLoweringState initialLocals initialTemps initialMemory
            relation argumentReads entryReads)
  let nilCase :
      motive [] []
        (EvalArgs.nil
          (rt := Runtime.model primitives)
          (state := callerState)) := by
    intro scope parameters sourceState finalSourceState initialLoweringState
      initialLocals initialTemps initialMemory stable typesReady binding
      relation targetLocalsMatch argumentReads entryReads destinations localEntry
      storesAvailable suffixNonempty
    cases parameters with
    | nil =>
        simp only [bindParams] at binding
        have finalSourceState_eq :
            finalSourceState = sourceState :=
          (Option.some.inj binding).symm
        subst finalSourceState
        exact ⟨{
          finalLoweringState := initialLoweringState
          finalLocals := initialLocals
          finalTemps := initialTemps
          finalMemory := initialMemory
          surfaceValues := []
          finalStoresAvailable := storesAvailable
          finalTargetLocalsMatch := targetLocalsMatch
          finalLocalEntry := localEntry
          execution :=
            EmittedProgressiveJumpArgumentsExecution.done relation
              argumentReads entryReads
        }⟩
    | cons parameter parameters =>
        simp [bindParams] at binding
  let consCase :
      ∀ {argument : Arg .impure}
        {sourceValue : Runtime.Value}
        {arguments : List (Arg .impure)}
        {sourceValues : List Runtime.Value}
        (head :
          EvalArg (Runtime.model primitives) callerState argument
            sourceValue)
        (tail :
          EvalArgs (Runtime.model primitives) callerState arguments
            sourceValues),
        motive arguments sourceValues tail →
          motive (argument :: arguments) (sourceValue :: sourceValues)
            (.cons head tail) := by
    intro argument sourceValue arguments sourceValues head tail induction
    refine
      @EvalArg.rec (Runtime.model primitives) callerState
        (fun argument sourceValue head =>
          motive (argument :: arguments) (sourceValue :: sourceValues)
            (.cons head tail))
        ?_ ?_ argument sourceValue head
    ·
        intro scope parameters sourceState finalSourceState
          initialLoweringState
          initialLocals initialTemps initialMemory stable typesReady binding
          relation targetLocalsMatch argumentReads entryReads destinations
          localEntry
          storesAvailable suffixNonempty
        cases parameters with
        | nil =>
            simp [bindParams] at binding
        | cons parameter parameters =>
            simp only [bindParams] at binding
            rcases destinations.head with ⟨destination⟩
            rcases laws.erased
                (parameter := parameter)
                (initialLoweringState := initialLoweringState)
                (targetLocals := initialLocals)
                (targetTemps := initialTemps)
                (targetMemory := initialMemory)
                typesReady.erasedHeadEmission destination with
              ⟨resources⟩
            have boxedState :
                refinement.toJumpRuntimeRefinement.StateRelation
                  sourceState resources.callMemory :=
              (refinement.boxErased relation resources.externalName
                resources.zeroRelated resources.externalCall).1
            have boxedValue :
                refinement.toJumpRuntimeRefinement.ValueRelation
                  (Runtime.model primitives).erased
                  resources.resultValue :=
              (refinement.boxErased relation resources.externalName
                resources.zeroRelated resources.externalCall).2
            have callStoresAvailable :
                ClightSemantics.ByValueLocalStoreAvailable
                  model initialLocals resources.callMemory :=
              boundary.boxErasedPreservesByValueLocalStores
                (locals := initialLocals)
                resources.externalName resources.externalCall
                storesAvailable
            rcases JumpScalarStoreSetup.ofDestination
                (sourceValue := (Runtime.model primitives).erased)
                (targetValue := resources.resultValue)
                (sourceType := resources.clightResult)
                destination localEntry resources.cast with
              ⟨storeSetup⟩
            rcases storeSetup.exists_assign callStoresAvailable with
              ⟨nextMemory, storeAssignment⟩
            let store := storeSetup.toStore storeAssignment
            have parameterTarget :
                refinement.toJumpRuntimeRefinement.ParameterTarget
                  parameter.fvarId
                  (ToClight.localExpr store.generatedLocal.binding) := by
              exact store.parameterTarget
            let assignment :=
              store.toParameterAssignment memoryLaws
                castCompatibility boxedValue
                (targetTemps :=
                  initialTemps.set resources.result
                    resources.resultValue)
                (sourceState := sourceState)
            have nextStoresAvailable :
                ClightSemantics.ByValueLocalStoreAvailable
                  model initialLocals nextMemory :=
              storePreservation
                (locals := initialLocals)
                (memory := resources.callMemory)
                (memory' := nextMemory)
                (assignedType := store.generatedLocal.binding.type)
                (assignedBlock := store.block)
                (assignedOffset := model.zeroOffset)
                (assignedValue := store.converted)
                (generatedLocal_byValue_of_impureType
                  store.generatedLocal
                  (parameterExpression_type store.parameterEmission))
                callStoresAvailable store.assignment
            let nextRelation :=
              refinement.toJumpRuntimeRefinement.bind
                boxedState parameterTarget targetLocalsMatch boxedValue
                assignment.evalLeft
                (ClightSemantics.EvalExpr.temp
                  (identifier := resources.result)
                  (type := resources.clightResult)
                  (value := resources.resultValue)
                  (by
                    simp [ClightSemantics.TempEnvironment.set]))
                store.castLocal assignment.assignLocal
            have loweringLocalsEqual :
                resources.middleLoweringState.locals =
                  initialLoweringState.locals :=
              erasedArgumentLowering_preserves_locals directContext
                clightContext initialLoweringState
                resources.functionLoweringState
                resources.argumentLoweringState
                resources.middleLoweringState resources.surfaceZero
                resources.clightFunction resources.clightArguments
                resources.clightResult resources.result
                resources.zeroEmission resources.lowerFunction
                resources.lowerArguments resources.fresh
            let nextReads :
                RemainingFVarReads refinement.toJumpRuntimeRefinement
                  directContext resources.middleLoweringState initialLocals
                  (initialTemps.set resources.result resources.resultValue)
                  nextMemory arguments sourceValues :=
              Simulation.ArgReads.rebaseLoweringState
                loweringLocalsEqual
                (RemainingFVarReads.preservedByErasedAssignment (reads := argumentReads.tail)
                  boundary
                  stable store.parameterEmission
                  store.loweringIdentifiers
                  store.generatedLocal.resolves
                  store.localBlocksInjective
                  store.localLookup resources.externalName
                  resources.externalCall assignment.assignLocal)
            let nextEntryReads :
                ScopedJumpCapturedReadBoundary
                  refinement.toJumpRuntimeRefinement directContext
                  (scope.addParam parameter) resources.middleLoweringState
                  initialLocals
                  (initialTemps.set resources.result resources.resultValue)
                  nextMemory
                  ((Runtime.model primitives).write sourceState
                    parameter.fvarId
                    (Runtime.model primitives).erased) :=
              ScopedReads.rebaseLoweringState
                loweringLocalsEqual
                (ScopedJumpCapturedReadBoundary.afterParameterAssignment
                  boundary
                  (ScopedJumpCapturedReadBoundary.preservedByBoxErased boundary
                    resources.externalName resources.externalCall entryReads)
                  assignment)
            let nextDestinations :
                JumpDestinationBoundary
                  refinement.toJumpRuntimeRefinement directContext
                  function resources.middleLoweringState parameters :=
              destinations.tail.rebaseLoweringState loweringLocalsEqual
            let nextLocalEntry :
                JumpLocalEntry model clightContext directContext
                  function resources.middleLoweringState initialLocals :=
              localEntry.rebaseLoweringState loweringLocalsEqual
            rcases induction stable.tail typesReady.erasedTail binding
                nextRelation targetLocalsMatch nextReads nextEntryReads
                nextDestinations nextLocalEntry nextStoresAvailable
                suffixNonempty with
              ⟨tailResult⟩
            exact ⟨{
              finalLoweringState := tailResult.finalLoweringState
              finalLocals := tailResult.finalLocals
              finalTemps := tailResult.finalTemps
              finalMemory := tailResult.finalMemory
              surfaceValues :=
                Direct.boxCall resources.surfaceZero ::
                  tailResult.surfaceValues
              finalStoresAvailable := tailResult.finalStoresAvailable
              finalTargetLocalsMatch :=
                tailResult.finalTargetLocalsMatch
              finalLocalEntry := tailResult.finalLocalEntry
              execution :=
                EmittedProgressiveJumpArgumentsExecution.stepErased
                  boundary stable relation assignment
                  parameterTarget targetLocalsMatch
                  resources.zeroEmission resources.lowerFunction
                  resources.lowerArguments resources.lowerResult
                  resources.fresh resources.classify
                  resources.evalFunction resources.evalArguments
                  resources.findFunction resources.externalName
                  resources.zeroRelated resources.externalCall argumentReads
                  entryReads store.castLocal tailResult.execution
                  suffixNonempty
            }⟩
    · intro argumentId value read
      intro scope parameters sourceState finalSourceState initialLoweringState
        initialLocals initialTemps initialMemory stable typesReady binding
        relation targetLocalsMatch argumentReads entryReads destinations
        localEntry
        storesAvailable suffixNonempty
      cases parameters with
      | nil =>
          simp [bindParams] at binding
      | cons parameter parameters =>
          simp only [bindParams] at binding
          rcases destinations.head with ⟨destination⟩
          rcases laws.captured
              (parameter := parameter)
              typesReady.fvarHead argumentReads.fvarHead destination with
            ⟨resources⟩
          rcases JumpScalarStoreSetup.ofDestination
              (sourceValue := value)
              (targetValue := argumentReads.fvarHead.targetValue)
              (sourceType :=
                (ToClight.decayArray
                  (ToClight.localExpr
                    argumentReads.fvarHead.sourceBinding)).typeOf)
              destination localEntry resources.cast with
            ⟨storeSetup⟩
          rcases storeSetup.exists_assign storesAvailable with
            ⟨nextMemory, storeAssignment⟩
          let store := storeSetup.toStore storeAssignment
          have parameterTarget :
              refinement.toJumpRuntimeRefinement.ParameterTarget
                parameter.fvarId
                (ToClight.localExpr store.generatedLocal.binding) := by
            exact store.parameterTarget
          let assignment :=
            store.toParameterAssignment memoryLaws
              castCompatibility argumentReads.fvarHead.valueRelated
              (targetTemps := initialTemps)
              (sourceState := sourceState)
          have nextStoresAvailable :
              ClightSemantics.ByValueLocalStoreAvailable
                model initialLocals nextMemory :=
            storePreservation
              (locals := initialLocals)
              (memory := initialMemory)
              (memory' := nextMemory)
              (assignedType := store.generatedLocal.binding.type)
              (assignedBlock := store.block)
              (assignedOffset := model.zeroOffset)
              (assignedValue := store.converted)
              (generatedLocal_byValue_of_impureType store.generatedLocal
                (parameterExpression_type store.parameterEmission))
              storesAvailable store.assignment
          let nextRelation :=
            refinement.toJumpRuntimeRefinement.bind relation
              parameterTarget targetLocalsMatch
              argumentReads.fvarHead.valueRelated assignment.evalLeft
              argumentReads.fvarHead.evaluation
              store.castLocal assignment.assignLocal
          let nextReads :=
            RemainingFVarReads.preservedByAssignment (reads := argumentReads.tail) boundary
              stable.arguments_tail store.parameterEmission
              store.loweringIdentifiers
              store.generatedLocal.resolves
              store.localBlocksInjective
              store.localLookup assignment.assignment
          let nextEntryReads :
              ScopedJumpCapturedReadBoundary
                refinement.toJumpRuntimeRefinement directContext
                (scope.addParam parameter) initialLoweringState initialLocals
                initialTemps nextMemory
                ((Runtime.model primitives).write sourceState
                  parameter.fvarId value) :=
            ScopedJumpCapturedReadBoundary.afterParameterAssignment
              boundary entryReads assignment
          rcases induction stable.tail typesReady.fvarTail binding
              nextRelation targetLocalsMatch nextReads nextEntryReads
              destinations.tail localEntry nextStoresAvailable suffixNonempty with
            ⟨tailResult⟩
          exact ⟨{
            finalLoweringState := tailResult.finalLoweringState
            finalLocals := tailResult.finalLocals
            finalTemps := tailResult.finalTemps
            finalMemory := tailResult.finalMemory
            surfaceValues :=
              .local argumentReads.fvarHead.sourceName
                  argumentReads.fvarHead.sourceSurfaceType ::
                tailResult.surfaceValues
            finalStoresAvailable := tailResult.finalStoresAvailable
            finalTargetLocalsMatch :=
              tailResult.finalTargetLocalsMatch
            finalLocalEntry := tailResult.finalLocalEntry
            execution :=
              EmittedProgressiveJumpArgumentsExecution.stepFVar boundary
                stable relation read assignment parameterTarget targetLocalsMatch
                argumentReads entryReads store.castLocal
                tailResult.execution suffixNonempty
          }⟩
  exact
    (@EvalArgs.rec (Runtime.model primitives) callerState motive nilCase
      consCase arguments sourceValues argumentsEvaluated)
      stable typesReady binding relation targetLocalsMatch argumentReads entryReads
      destinations localEntry storesAvailable suffixNonempty

end JumpArgumentResourceLaws

end CertiLean.EmitC.Simulation
