/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Call.Frame
import LeanCodegen.Simulation.Concrete.Ctor.PendingScalar
import LeanCodegen.Simulation.Concrete.Inline

/-!
# Concrete constructor setters

The Clight1 executions of `lean_ctor_set` for captured and erased fields, the
resolution of their targets, and the evolving cursor that runs one setter at a
time.
-/

/-!
## Resolving source-stage object-set call targets

The Clight1 object-set forms share the same runtime-header atoms. This module
records complete-program resolution of the internal boxing helper and the
external constructor setter independently of either generated argument form.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC

/-- Complete-program resolution of the source-stage internal boxing helper. -/
structure ResolvedClight1BoxTarget
    (model : ClightSemantics.Model)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (clightContext : ToClight.Context)
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      Clight1.ObjectSet.HeaderBoundaryCertificate
        clightContext runtimeHeader) : Type where
  target :
    GeneratedMainSimulation.ResolvedGlobalCallTarget model locals temps
      memory header.boxIdentifier
      (Clight1.ObjectSet.boxClightParameters clightContext)
      (RuntimeHeaderClight.objectPointerType clightContext)
      Clight.defaultCallingConvention
  calledFunction_eq :
    target.calledFunction =
      .internal
        (Clight1.InitializationHeader.boxFunction
          clightContext header.ids)

/-- Complete-program resolution of the source-stage external setter. -/
structure ResolvedClight1SetterTarget
    (model : ClightSemantics.Model)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (clightContext : ToClight.Context)
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      Clight1.ObjectSet.HeaderBoundaryCertificate
        clightContext runtimeHeader) : Type where
  target :
    GeneratedMainSimulation.ResolvedGlobalCallTarget model locals temps
      memory header.setterIdentifier
      (Clight1.ObjectSet.setterClightParameters clightContext) .void
      Clight.defaultCallingConvention
  calledFunction_eq :
    target.calledFunction =
      .external
        (Clight1.ObjectSet.setterExternal clightContext)
        (Clight1.ObjectSet.setterClightParameters clightContext) .void
        Clight.defaultCallingConvention

/-- Resolve the source-stage internal boxing helper in a complete program. -/
def resolvedClight1BoxTarget
    {moduleName : Lean.Name}
    {declarationNames : Array Lean.Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {clightContext : ToClight.Context}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {model : ClightSemantics.Model}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    (certified :
      Program.Certificate moduleName declarationNames output
        resolved runtime clightContext runtimeHeader main)
    (header :
      Clight1.ObjectSet.HeaderBoundaryCertificate
        clightContext runtimeHeader)
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        model certified.program memory)
    (classification :
      GeneratedMainSimulation.CompCertV318FunctionClassificationLaws model)
    (localAbsent : locals header.boxIdentifier = none) :
    ResolvedClight1BoxTarget model locals temps memory clightContext
      header := by
  let target :=
    Clight1.BoxCallExecution.resolvedTarget (temps := temps) certified
      header.toBoxHeader globalLaws classification localAbsent
  exact {
    target := target.target
    calledFunction_eq := target.calledFunction_eq
  }

/-- Resolve the source-stage external object setter in a complete program. -/
def resolvedClight1SetterTarget
    {moduleName : Lean.Name}
    {declarationNames : Array Lean.Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {clightContext : ToClight.Context}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {model : ClightSemantics.Model}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    (certified :
      Program.Certificate moduleName declarationNames output
        resolved runtime clightContext runtimeHeader main)
    (header :
      Clight1.ObjectSet.HeaderBoundaryCertificate
        clightContext runtimeHeader)
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        model certified.program memory)
    (classification :
      GeneratedMainSimulation.CompCertV318FunctionClassificationLaws model)
    (localAbsent : locals header.setterIdentifier = none) :
    ResolvedClight1SetterTarget model locals temps memory clightContext
      header := by
  let resolution :=
    certified.headerFunctionResolution globalLaws header.setterMember
  let target :=
    GeneratedMainSimulation.ResolvedGlobalCallTarget.ofProgramResolution
      (temps := temps) resolution localAbsent
      (InitializationHeaderClight.ctorSetFundef_type clightContext)
      (classification.classifyFunctionType _ _ _)
  exact {
    target
    calledFunction_eq := rfl
  }

/--
Function-entry allocation supplies non-shadowing for the source-stage
internal boxing helper.
-/
def resolvedClight1BoxTarget_of_function_entry
    {moduleName : Lean.Name}
    {declarationNames : Array Lean.Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {clightContext : ToClight.Context}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {model : ClightSemantics.Model}
    {function : Clight.Function}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    (certified :
      Program.Certificate moduleName declarationNames output
        resolved runtime clightContext runtimeHeader main)
    (header :
      Clight1.ObjectSet.HeaderBoundaryCertificate
        clightContext runtimeHeader)
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        model certified.program memory)
    (classification :
      GeneratedMainSimulation.CompCertV318FunctionClassificationLaws model)
    (allocation :
      ClightSemantics.FunctionEntry1LocalAllocation model function locals)
    (identifierAbsent :
      header.boxIdentifier ∉
        (function.parameters ++ function.variables).map Prod.fst) :
    ResolvedClight1BoxTarget model locals temps memory clightContext
      header :=
  resolvedClight1BoxTarget certified header globalLaws classification
    (allocation.localAbsent identifierAbsent)

/--
Function-entry allocation supplies non-shadowing for the source-stage
external object setter.
-/
def resolvedClight1SetterTarget_of_function_entry
    {moduleName : Lean.Name}
    {declarationNames : Array Lean.Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {clightContext : ToClight.Context}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {model : ClightSemantics.Model}
    {function : Clight.Function}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    (certified :
      Program.Certificate moduleName declarationNames output
        resolved runtime clightContext runtimeHeader main)
    (header :
      Clight1.ObjectSet.HeaderBoundaryCertificate
        clightContext runtimeHeader)
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        model certified.program memory)
    (classification :
      GeneratedMainSimulation.CompCertV318FunctionClassificationLaws model)
    (allocation :
      ClightSemantics.FunctionEntry1LocalAllocation model function locals)
    (identifierAbsent :
      header.setterIdentifier ∉
        (function.parameters ++ function.variables).map Prod.fst) :
    ResolvedClight1SetterTarget model locals temps memory clightContext
      header :=
  resolvedClight1SetterTarget certified header globalLaws classification
    (allocation.localAbsent identifierAbsent)

end LeanCodegen.CompCert.V318.Concrete.Runtime

/-!
## Clight1 execution of erased object-field updates

At Clight1, the internal `lean_box(0)` helper allocates its memory-bound
parameter and frees it before returning. The setter therefore begins in the
post-box memory rather than the caller memory. This module records the exact
three-memory execution of the literal generated two-call statement.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC
open LeanCodegen.EmitC.ObjectSetExecution
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.EmitC.SemanticBridge

/--
The erased-value setter arguments execute from the source-stage lowering
certificate after the boxing result has been installed.
-/
theorem clight1ErasedSetterArgumentsExecute
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {directContext : Direct.Context}
    {runtimeHeader : Program.HeaderBoundary}
    {compatibility :
      NatLiteralTargetCompatibility directContext clightContext}
    {header :
      Clight1.ObjectSet.HeaderBoundaryCertificate
        clightContext runtimeHeader}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    (objectRead :
      GeneratedLocalRead (clightContext := clightContext) model
        loweringState targetLocals targetTemps memory)
    {loweringMemory : model.Memory}
    (loweringObjectRead :
      GeneratedLocalRead (clightContext := clightContext) model
        loweringState targetLocals targetTemps loweringMemory)
    (index : Nat)
    (fresh :
      ToClight.FreshTemporaryCertificate clightContext loweringState
        (RuntimeHeaderClight.objectPointerType clightContext))
    (lowering :
      Clight1.ObjectSet.ErasedLoweringCertificate compatibility header
        loweringObjectRead index fresh)
    (binding_eq :
      loweringObjectRead.binding = objectRead.binding)
    (boxResultValue : model.Value)
    (objectCast :
      model.cast objectRead.targetValue
          (ToClight.decayArray
            (ToClight.localExpr objectRead.binding)).typeOf
          (RuntimeHeaderClight.objectPointerType clightContext)
          memory =
        some objectRead.targetValue)
    (indexCasts :
      NatLiteralUnsignedCastAvailable model clightContext)
    (boxResultCast :
      model.cast boxResultValue
          (RuntimeHeaderClight.objectPointerType clightContext)
          (RuntimeHeaderClight.objectPointerType clightContext)
          memory =
        some boxResultValue) :
    Nonempty
      (ErasedSetterArgumentExecution objectRead index fresh.identifier
        boxResultValue lowering.setterArguments) := by
  obtain ⟨convertedIndex, indexCast⟩ := indexCasts index memory
  let rebasedObject :=
    objectRead.rebaseTargetTemps
      (finalTemps := targetTemps.set fresh.identifier boxResultValue)
  refine ⟨{
    values := [objectRead.targetValue, convertedIndex, boxResultValue]
    evaluates := ?_
    callArguments :=
      .converted convertedIndex
        (ToClight.decayArray
          (ToClight.localExpr objectRead.binding)).typeOf
        objectCast indexCast boxResultCast
  }⟩
  rw [lowering.setterArguments_eq, binding_eq]
  exact
    .cons rebasedObject.evaluation objectCast <|
      .cons
        (evalEmittedNatLiteral model clightContext targetLocals
          (targetTemps.set fresh.identifier boxResultValue) memory index)
        indexCast <|
      .cons
        (.temp (by
          simp [ClightSemantics.TempEnvironment.set]))
        boxResultCast <|
      .nil

/--
All target-side resources for an erased object-field update at Clight1.
-/
structure Clight1ErasedObjectSetExecution
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {directContext : Direct.Context}
    {runtimeHeader : Program.HeaderBoundary}
    {compatibility :
      NatLiteralTargetCompatibility directContext clightContext}
    {header :
      Clight1.ObjectSet.HeaderBoundaryCertificate
        clightContext runtimeHeader}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {initialMemory boxMemory finalMemory : model.Memory}
    (objectRead :
      GeneratedLocalRead (clightContext := clightContext) model
        loweringState targetLocals targetTemps initialMemory)
    (objectReadAfterBox :
      GeneratedLocalRead (clightContext := clightContext) model
        loweringState targetLocals targetTemps boxMemory)
    (index : Nat)
    (fresh :
      ToClight.FreshTemporaryCertificate clightContext loweringState
        (RuntimeHeaderClight.objectPointerType clightContext))
    (lowering :
      Clight1.ObjectSet.ErasedLoweringCertificate compatibility header
        objectRead index fresh)
    (functionEntry : ClightSemantics.FunctionEntry model) : Type where
  boxTarget :
    ResolvedClight1BoxTarget model targetLocals targetTemps initialMemory
      clightContext header
  boxArguments :
    BoxArgumentExecution model clightContext targetLocals targetTemps
      initialMemory
  boxResultValue : model.Value
  boxBody :
    Clight1.BoxExecution.BodyExecution clightContext model functionEntry
      header.ids boxArguments.value boxResultValue initialMemory boxMemory
  setterTarget :
    ResolvedClight1SetterTarget model targetLocals
      (targetTemps.set fresh.identifier boxResultValue)
      boxMemory clightContext header
  setterArguments :
    ErasedSetterArgumentExecution objectReadAfterBox index fresh.identifier
      boxResultValue lowering.setterArguments
  setterTrace : model.Trace
  setterResultValue : model.Value
  setterExternalCall :
    model.externalCall (Clight1.ObjectSet.setterExternal clightContext)
      setterArguments.values boxMemory setterTrace setterResultValue
      finalMemory

namespace Clight1ErasedObjectSetExecution

/--
Execute the literal internal-box-then-external-setter statement while
threading the post-box memory into setter resolution and argument evaluation.
-/
theorem steps
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {directContext : Direct.Context}
    {runtimeHeader : Program.HeaderBoundary}
    {compatibility :
      NatLiteralTargetCompatibility directContext clightContext}
    {header :
      Clight1.ObjectSet.HeaderBoundaryCertificate
        clightContext runtimeHeader}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {initialMemory boxMemory finalMemory : model.Memory}
    {objectRead :
      GeneratedLocalRead (clightContext := clightContext) model
        loweringState targetLocals targetTemps initialMemory}
    {objectReadAfterBox :
      GeneratedLocalRead (clightContext := clightContext) model
        loweringState targetLocals targetTemps boxMemory}
    {index : Nat}
    {fresh :
      ToClight.FreshTemporaryCertificate clightContext loweringState
        (RuntimeHeaderClight.objectPointerType clightContext)}
    {lowering :
      Clight1.ObjectSet.ErasedLoweringCertificate compatibility header
        objectRead index fresh}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    (execution :
      Clight1ErasedObjectSetExecution
        (boxMemory := boxMemory) (finalMemory := finalMemory)
        objectRead objectReadAfterBox index fresh lowering functionEntry) :
    ClightSemantics.Steps model functionEntry
      (.executing caller
        (Clight.Statement.makeSeq
          [.call (some fresh.identifier)
              (Clight1.ObjectSet.boxFunctionExpression header)
              [emittedNatLiteralClightExpr clightContext 0],
            .call none (Clight1.ObjectSet.setterFunctionExpression header)
              lowering.setterArguments])
        continuation targetLocals targetTemps initialMemory)
      (erasedStatementTraces execution.setterTrace)
      (.executing caller .skip continuation targetLocals
        (targetTemps.set fresh.identifier execution.boxResultValue)
        finalMemory) := by
  have boxFindFunction :
      model.findFunction execution.boxTarget.target.functionValue =
        some
          (.internal
            (Clight1.InitializationHeader.boxFunction
              clightContext header.ids)) := by
    rw [execution.boxTarget.target.findFunction,
      execution.boxTarget.calledFunction_eq]
  have setterFindFunction :
      model.findFunction execution.setterTarget.target.functionValue =
        some
          (.external (Clight1.ObjectSet.setterExternal clightContext)
            (Clight1.ObjectSet.setterClightParameters clightContext) .void
            Clight.defaultCallingConvention) := by
    rw [execution.setterTarget.target.findFunction,
      execution.setterTarget.calledFunction_eq]
  clight_steps [execution.boxTarget.target.classify,
    execution.boxTarget.target.evaluateFunction,
    execution.boxArguments.evaluates, boxFindFunction,
    Clight1.InitializationHeader.boxFunction_type clightContext header.ids,
    execution.boxBody.steps, execution.setterTarget.target.classify,
    execution.setterTarget.target.evaluateFunction,
    execution.setterArguments.evaluates, setterFindFunction,
    execution.setterExternalCall]

end Clight1ErasedObjectSetExecution

end LeanCodegen.CompCert.V318.Concrete.Runtime

/-!
## Clight1 execution of captured object-field updates

A captured constructor field lowers to one external `lean_ctor_set` call.
This module connects the source-stage lowering certificate to exact argument
evaluation, complete-program target resolution, and Clight1 small steps.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC
open LeanCodegen.EmitC.ObjectSetExecution
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.EmitC.SemanticBridge

/-- Evaluation of the source-stage captured setter arguments. -/
structure Clight1FVarArgumentExecution
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {valueId : FVarId}
    (objectRead :
      GeneratedLocalRead (clightContext := clightContext) model
        loweringState targetLocals targetTemps memory)
    (valueRead :
      CapturedLocalTargetRead model clightContext directContext loweringState
        targetLocals targetTemps memory valueId)
    (index : Nat)
    (clightArguments : List Clight.Expr) : Type where
  values : List model.Value
  evaluates :
    ClightSemantics.EvalExprList model targetLocals targetTemps memory
      clightArguments
      (Clight1.ObjectSet.setterClightParameters clightContext) values
  callArguments :
    FVarCallArguments model clightContext objectRead.targetValue
      valueRead.targetValue index memory values

/-- The source-stage captured setter arguments execute with their exact values. -/
theorem clight1FVarArgumentsExecute
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {directContext : Direct.Context}
    {runtimeHeader : Program.HeaderBoundary}
    {compatibility :
      NatLiteralTargetCompatibility directContext clightContext}
    {header :
      Clight1.ObjectSet.HeaderBoundaryCertificate
        clightContext runtimeHeader}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {valueId : FVarId}
    (objectRead :
      GeneratedLocalRead (clightContext := clightContext) model
        loweringState targetLocals targetTemps memory)
    (valueRead :
      CapturedLocalTargetRead model clightContext directContext loweringState
        targetLocals targetTemps memory valueId)
    (index : Nat)
    (lowering :
      Clight1.ObjectSet.FVarLoweringCertificate compatibility header
        objectRead valueRead index)
    (objectCast :
      model.cast objectRead.targetValue
          (ToClight.decayArray
            (ToClight.localExpr objectRead.binding)).typeOf
          (RuntimeHeaderClight.objectPointerType clightContext)
          memory =
        some objectRead.targetValue)
    (valueType :
      valueRead.sourceSurfaceType = .leanObjectPointer)
    (indexCasts :
      NatLiteralUnsignedCastAvailable model clightContext) :
    Nonempty
      (Clight1FVarArgumentExecution objectRead valueRead index
        lowering.clightArguments) := by
  obtain ⟨convertedIndex, indexCast⟩ := indexCasts index memory
  refine ⟨{
    values := [objectRead.targetValue, convertedIndex, valueRead.targetValue]
    evaluates := ?_
    callArguments :=
      .converted convertedIndex
        (ToClight.decayArray
          (ToClight.localExpr objectRead.binding)).typeOf
        objectCast indexCast
        (ToClight.decayArray
          (ToClight.localExpr valueRead.sourceBinding)).typeOf
        (valueRead.objectPointerCast valueType)
  }⟩
  rw [lowering.clightArguments_eq]
  exact
    .cons objectRead.evaluation objectCast <|
      .cons
        (evalEmittedNatLiteral model clightContext
          targetLocals targetTemps memory index)
        indexCast <|
      .cons valueRead.evaluation
        (valueRead.objectPointerCast valueType) <|
      .nil

/-- All target-side resources for one captured object-field update. -/
structure Clight1FVarObjectSetExecution
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {directContext : Direct.Context}
    {runtimeHeader : Program.HeaderBoundary}
    {compatibility :
      NatLiteralTargetCompatibility directContext clightContext}
    {header :
      Clight1.ObjectSet.HeaderBoundaryCertificate
        clightContext runtimeHeader}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {initialMemory finalMemory : model.Memory}
    {valueId : FVarId}
    (objectRead :
      GeneratedLocalRead (clightContext := clightContext) model
        loweringState targetLocals targetTemps initialMemory)
    (valueRead :
      CapturedLocalTargetRead model clightContext directContext loweringState
        targetLocals targetTemps initialMemory valueId)
    (index : Nat)
    (lowering :
      Clight1.ObjectSet.FVarLoweringCertificate compatibility header
        objectRead valueRead index) : Type where
  target :
    ResolvedClight1SetterTarget model targetLocals targetTemps initialMemory
      clightContext header
  arguments :
    Clight1FVarArgumentExecution objectRead valueRead index
      lowering.clightArguments
  trace : model.Trace
  resultValue : model.Value
  externalCall :
    model.externalCall (Clight1.ObjectSet.setterExternal clightContext)
      arguments.values initialMemory trace resultValue finalMemory

namespace Clight1FVarObjectSetExecution

/-- Execute the literal source-stage captured-value setter statement. -/
theorem steps
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {directContext : Direct.Context}
    {runtimeHeader : Program.HeaderBoundary}
    {compatibility :
      NatLiteralTargetCompatibility directContext clightContext}
    {header :
      Clight1.ObjectSet.HeaderBoundaryCertificate
        clightContext runtimeHeader}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {initialMemory finalMemory : model.Memory}
    {valueId : FVarId}
    {objectRead :
      GeneratedLocalRead (clightContext := clightContext) model
        loweringState targetLocals targetTemps initialMemory}
    {valueRead :
      CapturedLocalTargetRead model clightContext directContext loweringState
        targetLocals targetTemps initialMemory valueId}
    {index : Nat}
    {lowering :
      Clight1.ObjectSet.FVarLoweringCertificate compatibility header
        objectRead valueRead index}
    (execution :
      Clight1FVarObjectSetExecution (finalMemory := finalMemory)
        objectRead valueRead index lowering)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (caller : Clight.Function)
    (continuation : ClightSemantics.Continuation model) :
    ClightSemantics.Steps model functionEntry
      (.executing caller
        (.sequence .skip
          (.call none (Clight1.ObjectSet.setterFunctionExpression header)
            lowering.clightArguments))
        continuation targetLocals targetTemps initialMemory)
      [model.emptyTrace, model.emptyTrace, model.emptyTrace,
        execution.trace, model.emptyTrace]
      (.executing caller .skip continuation targetLocals targetTemps
        finalMemory) := by
  have findFunction :
      model.findFunction execution.target.target.functionValue =
        some
          (.external
            (Clight1.ObjectSet.setterExternal clightContext)
            (Clight1.ObjectSet.setterClightParameters clightContext) .void
            Clight.defaultCallingConvention) := by
    rw [execution.target.target.findFunction,
      execution.target.calledFunction_eq]
  clight_steps [execution.target.target.classify,
    execution.target.target.evaluateFunction,
    execution.arguments.evaluates, findFunction, execution.externalCall]

end Clight1FVarObjectSetExecution

end LeanCodegen.CompCert.V318.Concrete.Runtime

/-!
## Evolving cursors for exact constructor setters

The generated setter suffix may change translator temporaries, target memory,
and the target allocation frontier. This module packages those moving indices
without selecting either the captured or erased field implementation.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen
open LeanCodegen.EmitC

/-- One recursive position in the exact Clight1 constructor setter suffix. -/
structure ConstructorClight1SetterCursor
    (base : Runtime.Interface)
    (program : CheckedProgram)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds)))
    (baseAllocation : BlockAllocation)
    (baseState sourceState : Runtime.State)
    (sourceResult : SourceValue)
    (info : Lean.Compiler.LCNF.CtorInfo)
    (sourceArguments : List SourceValue)
    (targetResult : Value) : Type where
  allocation : BlockAllocation
  initialized : Nat
  loweringState : ToClight.State
  targetTemps :
    ClightSemantics.TempEnvironment
      (clightModel program
        (ConstructorRuntimeLayer.extend base program projectionIds))
  memory : Memory.State
  pending :
    PendingConstructorRelationCore projectionIds program.composites
      targetLocals baseAllocation allocation baseState sourceState sourceResult info
      sourceArguments targetResult initialized memory

/--
One exact generated setter statement and every semantic index after it.
-/
structure ConstructorClight1SetterStep
    (base : Runtime.Interface)
    (program : CheckedProgram)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds)))
    (baseAllocation : BlockAllocation)
    (baseState sourceState : Runtime.State)
    (sourceResult : SourceValue)
    (info : Lean.Compiler.LCNF.CtorInfo)
    (sourceArguments : List SourceValue)
    (targetResult : Value)
    (directContext : Direct.Context)
    (cursor :
      ConstructorClight1SetterCursor base program projectionIds
        targetLocals baseAllocation baseState sourceState sourceResult info
        sourceArguments targetResult) : Type where
  finalAllocation : BlockAllocation
  finalLoweringState : ToClight.State
  finalTemps :
    ClightSemantics.TempEnvironment
      (clightModel program
        (ConstructorRuntimeLayer.extend base program projectionIds))
  finalMemory : Memory.State
  surfaceStatement : Surface.Statement
  clightStatement : Clight.Statement
  traces :
    List
      (clightModel program
        (ConstructorRuntimeLayer.extend base program projectionIds)).Trace
  allocationExtension :
    cursor.allocation.Extends finalAllocation
  sourceFrontier_eq :
    finalAllocation.sourceNext = cursor.allocation.sourceNext
  lowering :
    (ToClight.lowerStatement LP64ClightContext.context
      surfaceStatement).run cursor.loweringState =
        .ok (clightStatement, finalLoweringState)
  clightStatement_ne_skip :
    clightStatement ≠ .skip
  execution :
    ∀ (caller : Clight.Function)
        (continuation :
          ClightSemantics.Continuation
            (clightModel program
              (ConstructorRuntimeLayer.extend base program projectionIds))),
      ClightSemantics.Steps
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))
        (Clight1FunctionEntry program
          (ConstructorRuntimeLayer.extend base program projectionIds))
        (.executing caller clightStatement continuation targetLocals
          cursor.targetTemps cursor.memory)
        traces
        (.executing caller .skip continuation targetLocals finalTemps
          finalMemory)
  pending :
    PendingConstructorRelationCore projectionIds program.composites
      targetLocals baseAllocation finalAllocation baseState sourceState sourceResult info
      sourceArguments targetResult (cursor.initialized + 1) finalMemory
  /-- The step keeps the scalar heap relation of the fixed source heap. -/
  scalarHeap :
    EmbeddedConstructorScalarHeapRelation cursor.allocation.embedding
        sourceState.heap cursor.memory →
      EmbeddedConstructorScalarHeapRelation finalAllocation.embedding
        sourceState.heap finalMemory
  /-- The step stores only into the object block `baseAllocation.targetNext`: every other block valid
  before the step keeps its contents and permissions. -/
  preservation :
    cursor.memory.PreservesReservedBlocks
      (fun block => cursor.memory.validBlock block ∧ block ≠ baseAllocation.targetNext) finalMemory

namespace ConstructorClight1SetterStep

/-- Advance a recursive cursor across one exact setter statement. -/
def nextCursor
    {base : Runtime.Interface}
    {program : CheckedProgram}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))}
    {baseAllocation : BlockAllocation}
    {baseState sourceState : Runtime.State}
    {sourceResult : SourceValue}
    {info : Lean.Compiler.LCNF.CtorInfo}
    {sourceArguments : List SourceValue}
    {targetResult : Value}
    {directContext : Direct.Context}
    {cursor :
      ConstructorClight1SetterCursor base program projectionIds
        targetLocals baseAllocation baseState sourceState sourceResult info
        sourceArguments targetResult}
    (step :
      ConstructorClight1SetterStep base program projectionIds
        targetLocals baseAllocation baseState sourceState sourceResult info
        sourceArguments targetResult directContext cursor) :
    ConstructorClight1SetterCursor base program projectionIds
      targetLocals baseAllocation baseState sourceState sourceResult info
      sourceArguments targetResult where
  allocation := step.finalAllocation
  initialized := cursor.initialized + 1
  loweringState := step.finalLoweringState
  targetTemps := step.finalTemps
  memory := step.finalMemory
  pending := step.pending

end ConstructorClight1SetterStep

end LeanCodegen.CompCert.V318.Concrete.Runtime

/-!
## Executing constructor setters in an evolving world

Each generated `lean_ctor_set` call writes the next object field of the fresh
constructor block. This module identifies either generated setter argument
form with the concrete ABI list, executes that exact runtime call, and
advances the world-indexed initialized prefix by one field.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.RuntimeRefinement

/-- One exact generated setter call and the advanced pending constructor. -/
structure ConstructorSetterExecution
    (base : Runtime.Interface)
    (program : CheckedProgram)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds)))
    (baseAllocation : BlockAllocation)
    (allocation : BlockAllocation)
    (baseState sourceState : Runtime.State)
    (sourceResult : SourceValue)
    (info : Lean.Compiler.LCNF.CtorInfo)
    (sourceArguments : List SourceValue)
    (targetResult : Value)
    (initialized : Nat)
    (initialMemory : Memory.State)
    (sourceArgument : SourceValue)
    (targetArgument : Value)
    (argumentValues : List Value) : Type where
  finalMemory : Memory.State
  assignment :
    Memory.assign program.composites
      (ProjectionHeaderClight.objectPointerType projectionIds)
      initialMemory baseAllocation.targetNext
      (Layout.constructorObjectFieldOffset initialized)
      .full targetArgument finalMemory
  externalCall :
    (ConstructorRuntimeLayer.extend base program projectionIds).externalCall
      (ObjectSet.setterExternal LP64ClightContext.context)
      argumentValues initialMemory base.emptyTrace .undefined finalMemory
  pending :
    PendingConstructorRelationCore projectionIds program.composites
      targetLocals baseAllocation allocation baseState sourceState sourceResult info
      sourceArguments targetResult (initialized + 1) finalMemory

namespace ConstructorSetterExecution

/--
Execute the next generated setter call and advance the initialized prefix.
-/
theorem execute
    {base : Runtime.Interface}
    {program : CheckedProgram}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))}
    {baseAllocation allocation : BlockAllocation}
    {baseState sourceState : Runtime.State}
    {sourceResult sourceArgument : SourceValue}
    {info : Lean.Compiler.LCNF.CtorInfo}
    {sourceArguments : List SourceValue}
    {targetResult targetArgument : Value}
    {initialized : Nat}
    {initialMemory : Memory.State}
    {argumentValues : List Value}
    (pending :
      PendingConstructorRelationCore projectionIds program.composites
        targetLocals baseAllocation allocation baseState sourceState sourceResult info
        sourceArguments targetResult initialized initialMemory)
    (field :
      sourceArguments[initialized]? = some sourceArgument)
    (represented :
      allocation.ValueRelation sourceArgument targetArgument)
    (arguments :
      ObjectSetRuntime.SetterArguments
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))
        LP64ClightContext.context targetResult targetArgument initialized
        initialMemory argumentValues) :
    Nonempty
      (ConstructorSetterExecution base program projectionIds
        targetLocals baseAllocation allocation baseState sourceState sourceResult info
        sourceArguments targetResult initialized initialMemory sourceArgument
        targetArgument argumentValues) := by
  let runtime :=
    ConstructorRuntimeLayer.extend base program projectionIds
  have representedResult :
      allocation.ValueRelation (.heap baseState.next) targetResult := by
    rw [← pending.sourceResult_eq]
    exact pending.resultRelation
  have freshAddressExtended :
      baseAllocation.sourceNext < baseAllocation.extend.sourceNext := by
    simp [BlockAllocation.extend]
  have freshImage :
      allocation.embedding baseAllocation.sourceNext =
        baseAllocation.targetNext := by
    rw [pending.allocationExtension.toBlock_eq freshAddressExtended]
    exact baseAllocation.extend_new
  have targetResult_eq :
      targetResult =
        .pointer baseAllocation.targetNext Offset.zero := by
    have pointer_eq :=
      (EmbeddedValueRelation.heap_iff.mp representedResult).2
    rw [pending.baseNext_eq, freshImage] at pointer_eq
    exact pointer_eq
  have fieldInBounds :=
    (List.getElem?_eq_some_iff.mp field).1
  have indexInBounds : initialized < info.size := by
    exact pending.arity ▸ fieldInBounds
  have indexSmall : initialized < 256 :=
    Nat.lt_trans indexInBounds (pending.readiness.2.1 : info.size < 256)
  have indexFit : initialized < 2 ^ 63 :=
    Nat.lt_trans indexSmall
      (Nat.lt_of_lt_of_le (by decide : 256 < 2 ^ 9)
        (Nat.pow_le_pow_right (by decide) (by decide)))
  have indexFit32 : initialized < UInt32.size :=
    Nat.lt_trans indexSmall (by decide)
  rcases
      ObjectSetRuntime.SetterArguments.constructorRepresentation
        program runtime arguments with
    ⟨indexValue, argumentValues_eq, indexRelated⟩
  unfold ConstructorNaturalRelation at indexRelated
  rw [emittedConstructorNaturalValue_of_lt indexFit] at indexRelated
  obtain ⟨finalMemory, assignment⟩ :=
    pending.nextFieldAssignment
      (targetArgument := targetArgument) field
  have externalCall :=
    ConstructorRuntimeLayer.setter_of_assignment
      (base := base) (program := program) (ids := projectionIds)
      indexFit32 assignment
  refine ⟨{
    finalMemory
    assignment
    externalCall := ?_
    pending := pending.advance field represented assignment
  }⟩
  simpa [argumentValues_eq, targetResult_eq, indexRelated] using externalCall

end ConstructorSetterExecution

end LeanCodegen.CompCert.V318.Concrete.Runtime

/-!
## Executing erased constructor fields at Clight1

An erased constructor field executes the literal generated
`lean_box(0); lean_ctor_set(...)` pair. The internal helper preserves every
caller block but advances the concrete allocation frontier, so the pending
constructor moves to a target-only successor world before the external setter
initializes the field.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.ObjectSetExecution
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.EmitC.SemanticBridge

/--
The exact two-call target execution and the corresponding pending-constructor
transition for one erased field.
-/
structure ConstructorErasedSetterExecution
    (base : Runtime.Interface)
    (program : CheckedProgram)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      Clight1.ObjectSet.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds)))
    (targetTemps :
      ClightSemantics.TempEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds)))
    (baseAllocation allocation : BlockAllocation)
    (baseState sourceState : Runtime.State)
    (sourceResult : SourceValue)
    (info : Lean.Compiler.LCNF.CtorInfo)
    (sourceArguments : List SourceValue)
    (targetResult : Value)
    (initialized : Nat)
    (initialMemory : Memory.State)
    {directContext : Direct.Context}
    {compatibility :
      NatLiteralTargetCompatibility directContext
        LP64ClightContext.context}
    {loweringState : ToClight.State}
    (objectRead :
      GeneratedLocalRead
        (clightContext := LP64ClightContext.context)
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))
        loweringState targetLocals targetTemps initialMemory)
    (fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState
        (RuntimeHeaderClight.objectPointerType
          LP64ClightContext.context))
    (lowering :
      Clight1.ObjectSet.ErasedLoweringCertificate compatibility header
        objectRead initialized fresh) :
    Type where
  boxMemory : Memory.State
  boxPreservation :
    initialMemory.PreservesExistingBlocks boxMemory
  pendingAfterBox :
    PendingConstructorRelationCore projectionIds program.composites
      targetLocals baseAllocation allocation.growTarget baseState sourceState
      sourceResult info sourceArguments targetResult initialized boxMemory
  objectReadAfterBox :
    GeneratedLocalRead
      (clightContext := LP64ClightContext.context)
      (clightModel program
        (ConstructorRuntimeLayer.extend base program projectionIds))
      loweringState targetLocals targetTemps boxMemory
  objectReadAfterBox_surfaceType_eq :
    objectReadAfterBox.surfaceType = objectRead.surfaceType
  objectReadAfterBox_name_eq :
    objectReadAfterBox.name = objectRead.name
  objectReadAfterBox_binding_eq :
    objectReadAfterBox.binding = objectRead.binding
  objectReadAfterBox_targetValue_eq :
    objectReadAfterBox.targetValue = objectRead.targetValue
  setterArguments :
    ErasedSetterArgumentExecution objectReadAfterBox initialized
      fresh.identifier (.long Word64.one) lowering.setterArguments
  setterExecution :
    ConstructorSetterExecution base program projectionIds targetLocals
      baseAllocation allocation.growTarget baseState sourceState sourceResult info
      sourceArguments targetResult initialized boxMemory Runtime.Value.erased
      (.long Word64.one) setterArguments.values
  targetExecution :
    Clight1ErasedObjectSetExecution
      (boxMemory := boxMemory)
      (finalMemory := setterExecution.finalMemory)
      objectRead objectReadAfterBox initialized fresh lowering
      (Clight1FunctionEntry program
        (ConstructorRuntimeLayer.extend base program projectionIds))
  targetSetterArguments_eq :
    HEq targetExecution.setterArguments setterArguments

namespace ConstructorErasedSetterExecution

/-- The final pending constructor after the exact erased-field statement. -/
theorem pending
    {base : Runtime.Interface}
    {program : CheckedProgram}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {runtimeHeader : Program.HeaderBoundary}
    {header :
      Clight1.ObjectSet.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))}
    {targetTemps :
      ClightSemantics.TempEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))}
    {baseAllocation allocation : BlockAllocation}
    {baseState sourceState : Runtime.State}
    {sourceResult : SourceValue}
    {info : Lean.Compiler.LCNF.CtorInfo}
    {sourceArguments : List SourceValue}
    {targetResult : Value}
    {initialized : Nat}
    {initialMemory : Memory.State}
    {directContext : Direct.Context}
    {compatibility :
      NatLiteralTargetCompatibility directContext
        LP64ClightContext.context}
    {loweringState : ToClight.State}
    {objectRead :
      GeneratedLocalRead
        (clightContext := LP64ClightContext.context)
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))
        loweringState targetLocals targetTemps initialMemory}
    {fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState
        (RuntimeHeaderClight.objectPointerType
          LP64ClightContext.context)}
    {lowering :
      Clight1.ObjectSet.ErasedLoweringCertificate compatibility header
        objectRead initialized fresh}
    (execution :
      ConstructorErasedSetterExecution base program projectionIds
        header targetLocals targetTemps baseAllocation allocation baseState sourceState
        sourceResult info sourceArguments targetResult initialized
        initialMemory objectRead fresh lowering) :
    PendingConstructorRelationCore projectionIds program.composites
      targetLocals baseAllocation allocation.growTarget baseState sourceState
      sourceResult info sourceArguments targetResult (initialized + 1)
      execution.setterExecution.finalMemory :=
  execution.setterExecution.pending

/--
Execute one erased constructor field, including internal helper cleanup,
target-world growth, exact setter arguments, and concrete field assignment.
-/
theorem execute
    {base : Runtime.Interface}
    {program : CheckedProgram}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {runtimeHeader : Program.HeaderBoundary}
    {header :
      Clight1.ObjectSet.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))}
    {targetTemps :
      ClightSemantics.TempEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))}
    {baseAllocation allocation : BlockAllocation}
    {baseState sourceState : Runtime.State}
    {sourceResult : SourceValue}
    {info : Lean.Compiler.LCNF.CtorInfo}
    {sourceArguments : List SourceValue}
    {targetResult : Value}
    {initialized : Nat}
    {initialMemory : Memory.State}
    {directContext : Direct.Context}
    {compatibility :
      NatLiteralTargetCompatibility directContext
        LP64ClightContext.context}
    {loweringState : ToClight.State}
    (pending :
      PendingConstructorRelationCore projectionIds program.composites
        targetLocals baseAllocation allocation baseState sourceState sourceResult info
        sourceArguments targetResult initialized initialMemory)
    (field :
      sourceArguments[initialized]? = some Runtime.Value.erased)
    (objectRead :
      GeneratedLocalRead
        (clightContext := LP64ClightContext.context)
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))
        loweringState targetLocals targetTemps initialMemory)
    (objectValue_eq :
      objectRead.targetValue = targetResult)
    (objectType_eq :
      objectRead.binding.type =
        RuntimeHeaderClight.objectPointerType
          LP64ClightContext.context)
    (fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState
        (RuntimeHeaderClight.objectPointerType
          LP64ClightContext.context))
    (lowering :
      Clight1.ObjectSet.ErasedLoweringCertificate compatibility header
        objectRead initialized fresh)
    (boxTarget :
      ResolvedClight1BoxTarget
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))
        targetLocals targetTemps initialMemory LP64ClightContext.context
        header)
    (setterTargetAvailable :
      ∀ memory,
        ResolvedClight1SetterTarget
          (clightModel program
            (ConstructorRuntimeLayer.extend base program projectionIds))
          targetLocals
          (targetTemps.set fresh.identifier (.long Word64.one))
          memory LP64ClightContext.context header) :
    Nonempty
      (ConstructorErasedSetterExecution base program projectionIds
        header targetLocals targetTemps baseAllocation allocation baseState sourceState
        sourceResult info sourceArguments targetResult initialized
        initialMemory objectRead fresh lowering) := by
  let runtime :=
    ConstructorRuntimeLayer.extend base program projectionIds
  let boxArguments :
      BoxArgumentExecution
        (clightModel program runtime) LP64ClightContext.context
        targetLocals targetTemps initialMemory := {
    value := .long Word64.zero
    cast := by rfl
    evaluates :=
      .cons
        (evalEmittedNatLiteral
          (clightModel program runtime) LP64ClightContext.context
          targetLocals targetTemps initialMemory 0)
        (by rfl) .nil
  }
  obtain ⟨boxMemory, ⟨boxBody⟩, boxPreservation⟩ :=
    clight1BoxZeroExecution_nonempty program runtime header.ids initialMemory
  have boxNextBlock :
      boxMemory.nextBlock =
        FrontendHelpers.positiveSucc initialMemory.nextBlock :=
    clight1BoxExecution_nextBlock program runtime header.ids
      (.long Word64.zero) (.long Word64.one)
      initialMemory boxMemory boxBody
  let pendingAfterBox :=
    pending.growTarget boxPreservation boxNextBlock
  let objectReadAfterBox :
      GeneratedLocalRead
        (clightContext := LP64ClightContext.context)
        (clightModel program runtime) loweringState targetLocals targetTemps
        boxMemory :=
    GeneratedLocalRead.ofPreservesExistingBlocks objectRead
      pending.callerLocals boxPreservation
  have objectReadAfterBoxValue_eq :
      objectReadAfterBox.targetValue = targetResult := by
    exact objectValue_eq
  have objectReadAfterBoxType_eq :
      objectReadAfterBox.binding.type =
        RuntimeHeaderClight.objectPointerType
          LP64ClightContext.context := by
    exact objectType_eq
  have representedResult :
      allocation.ValueRelation (.heap baseState.next) targetResult := by
    rw [← pending.sourceResult_eq]
    exact pending.resultRelation
  have freshAddressExtended :
      baseAllocation.sourceNext < baseAllocation.extend.sourceNext := by
    simp [BlockAllocation.extend]
  have freshImage :
      allocation.embedding baseAllocation.sourceNext =
        baseAllocation.targetNext := by
    rw [pending.allocationExtension.toBlock_eq freshAddressExtended]
    exact baseAllocation.extend_new
  have targetResult_eq :
      targetResult =
        .pointer baseAllocation.targetNext Offset.zero := by
    have pointer_eq :=
      (EmbeddedValueRelation.heap_iff.mp representedResult).2
    rw [pending.baseNext_eq, freshImage] at pointer_eq
    exact pointer_eq
  have objectExpressionType :
      (ToClight.decayArray
        (ToClight.localExpr objectReadAfterBox.binding)).typeOf =
          RuntimeHeaderClight.objectPointerType
            LP64ClightContext.context := by
    simp [ToClight.localExpr,
      objectReadAfterBox.generatedLocal.kind,
      objectReadAfterBoxType_eq, ToClight.decayArray,
      Clight.Expr.typeOf,
      RuntimeHeaderClight.objectPointerType,
      InitializationHeaderClight.objectPointerType,
      GeneratedMain.objectPointerType, ToClight.pointerType]
  have objectCast :
      (clightModel program runtime).cast
          objectReadAfterBox.targetValue
          (ToClight.decayArray
            (ToClight.localExpr objectReadAfterBox.binding)).typeOf
          (RuntimeHeaderClight.objectPointerType
            LP64ClightContext.context)
          boxMemory =
        some objectReadAfterBox.targetValue := by
    rw [objectExpressionType, objectReadAfterBoxValue_eq, targetResult_eq]
    rfl
  have indexCasts :
      NatLiteralUnsignedCastAvailable
        (clightModel program runtime) LP64ClightContext.context := by
    intro index memory
    exact
      ⟨emittedConstructorNaturalValue index,
        emittedConstructorNaturalCast program runtime index memory⟩
  have boxResultCast :
      (clightModel program runtime).cast
          (.long Word64.one)
          (RuntimeHeaderClight.objectPointerType
            LP64ClightContext.context)
          (RuntimeHeaderClight.objectPointerType
            LP64ClightContext.context)
          boxMemory =
        some (.long Word64.one) := by
    rfl
  obtain ⟨setterArguments⟩ :=
    clight1ErasedSetterArgumentsExecute objectReadAfterBox objectRead
      initialized fresh lowering (by rfl) (.long Word64.one) objectCast
      indexCasts boxResultCast
  have erasedRepresented :
      allocation.growTarget.ValueRelation Runtime.Value.erased
        (.long Word64.one) := by
    change
      EmbeddedValueRelation allocation.growTarget.embedding
        (.tagged 0) (.long Word64.one)
    exact
      ⟨.tagged 0
        (Nat.two_pow_pos _), trivial⟩
  let runtimeArguments :
      ObjectSetRuntime.SetterArguments
        (clightModel program runtime) LP64ClightContext.context targetResult
        (.long Word64.one) initialized boxMemory setterArguments.values :=
    by
      simpa [objectReadAfterBoxValue_eq] using
        (ObjectSetRuntime.SetterArguments.erased
          setterArguments.callArguments)
  obtain ⟨setterExecution⟩ :=
    ConstructorSetterExecution.execute pendingAfterBox field
      erasedRepresented runtimeArguments
  let targetExecution :
      Clight1ErasedObjectSetExecution
        (boxMemory := boxMemory)
        (finalMemory := setterExecution.finalMemory)
        objectRead objectReadAfterBox initialized fresh lowering
        (Clight1FunctionEntry program runtime) := {
    boxTarget
    boxArguments
    boxResultValue := .long Word64.one
    boxBody := by
      simpa [boxArguments] using boxBody
    setterTarget := setterTargetAvailable boxMemory
    setterArguments
    setterTrace := base.emptyTrace
    setterResultValue := .undefined
    setterExternalCall := by
      change
        runtime.externalCall
          (ObjectSet.setterExternal LP64ClightContext.context)
          setterArguments.values boxMemory base.emptyTrace .undefined
          setterExecution.finalMemory
      simpa [runtime] using setterExecution.externalCall
  }
  exact ⟨{
    boxMemory
    boxPreservation
    pendingAfterBox
    objectReadAfterBox
    objectReadAfterBox_surfaceType_eq := rfl
    objectReadAfterBox_name_eq := rfl
    objectReadAfterBox_binding_eq := rfl
    objectReadAfterBox_targetValue_eq := rfl
    setterArguments
    setterExecution
    targetExecution
    targetSetterArguments_eq := by
      simp [targetExecution]
  }⟩

end ConstructorErasedSetterExecution

end LeanCodegen.CompCert.V318.Concrete.Runtime

/-!
## Executing captured constructor fields at Clight1

A captured constructor field performs one exact external setter call. Unlike
the erased form, it allocates no target-only helper frame, so the pending
constructor remains in the same ambient allocation world.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.ObjectSetExecution
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.EmitC.SemanticBridge

/--
The exact target statement and pending-constructor transition for one
captured field.
-/
structure ConstructorFVarSetterExecution
    (primitives : Runtime.Primitives)
    (base : Runtime.Interface)
    (program : CheckedProgram)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      Clight1.ObjectSet.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds)))
    (targetTemps :
      ClightSemantics.TempEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds)))
    (baseAllocation allocation : BlockAllocation)
    (baseState sourceState : Runtime.State)
    (sourceResult : SourceValue)
    (info : Lean.Compiler.LCNF.CtorInfo)
    (sourceArguments : List SourceValue)
    (targetResult : Value)
    (initialized : Nat)
    (initialMemory : Memory.State)
    {directContext : Direct.Context}
    {compatibility :
      NatLiteralTargetCompatibility directContext
        LP64ClightContext.context}
    {loweringState : ToClight.State}
    {valueId : FVarId}
    {sourceArgument : SourceValue}
    (objectRead :
      GeneratedLocalRead
        (clightContext := LP64ClightContext.context)
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))
        loweringState targetLocals targetTemps initialMemory)
    (valueRead :
      AllocationCapturedLocalRead program
        (ConstructorRuntimeLayer.extend base program projectionIds)
        directContext loweringState targetLocals targetTemps allocation
        initialMemory valueId sourceArgument)
    (lowering :
      Clight1.ObjectSet.FVarLoweringCertificate compatibility header
        objectRead valueRead.toTargetRead initialized) : Type where
  setterArguments :
    Clight1FVarArgumentExecution objectRead valueRead.toTargetRead initialized
      lowering.clightArguments
  setterExecution :
    ConstructorSetterExecution base program projectionIds targetLocals
      baseAllocation allocation baseState sourceState sourceResult info sourceArguments
      targetResult initialized initialMemory sourceArgument
      valueRead.targetValue setterArguments.values
  targetExecution :
    Clight1FVarObjectSetExecution
      (finalMemory := setterExecution.finalMemory)
      objectRead valueRead.toTargetRead initialized lowering
  targetSetterArguments_eq :
    targetExecution.arguments = setterArguments

namespace ConstructorFVarSetterExecution

/-- The final pending constructor after the exact captured-field statement. -/
theorem pending
    {primitives : Runtime.Primitives}
    {base : Runtime.Interface}
    {program : CheckedProgram}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {runtimeHeader : Program.HeaderBoundary}
    {header :
      Clight1.ObjectSet.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))}
    {targetTemps :
      ClightSemantics.TempEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))}
    {baseAllocation allocation : BlockAllocation}
    {baseState sourceState : Runtime.State}
    {sourceResult : SourceValue}
    {info : Lean.Compiler.LCNF.CtorInfo}
    {sourceArguments : List SourceValue}
    {targetResult : Value}
    {initialized : Nat}
    {initialMemory : Memory.State}
    {directContext : Direct.Context}
    {compatibility :
      NatLiteralTargetCompatibility directContext
        LP64ClightContext.context}
    {loweringState : ToClight.State}
    {valueId : FVarId}
    {sourceArgument : SourceValue}
    {objectRead :
      GeneratedLocalRead
        (clightContext := LP64ClightContext.context)
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))
        loweringState targetLocals targetTemps initialMemory}
    {valueRead :
      AllocationCapturedLocalRead program
        (ConstructorRuntimeLayer.extend base program projectionIds)
        directContext loweringState targetLocals targetTemps allocation
        initialMemory valueId sourceArgument}
    {lowering :
      Clight1.ObjectSet.FVarLoweringCertificate compatibility header
        objectRead valueRead.toTargetRead initialized}
    (execution :
      ConstructorFVarSetterExecution primitives base program
        projectionIds header targetLocals targetTemps baseAllocation allocation
        baseState sourceState sourceResult info sourceArguments
        targetResult initialized initialMemory objectRead valueRead lowering) :
    PendingConstructorRelationCore projectionIds program.composites
      targetLocals baseAllocation allocation baseState sourceState sourceResult info
      sourceArguments targetResult (initialized + 1)
      execution.setterExecution.finalMemory :=
  execution.setterExecution.pending

/--
Execute one captured constructor field from its exact source-stage lowering
and concrete generated-local reads.
-/
theorem execute
    {primitives : Runtime.Primitives}
    {base : Runtime.Interface}
    {program : CheckedProgram}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {runtimeHeader : Program.HeaderBoundary}
    {header :
      Clight1.ObjectSet.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))}
    {targetTemps :
      ClightSemantics.TempEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))}
    {baseAllocation allocation : BlockAllocation}
    {baseState sourceState : Runtime.State}
    {sourceResult sourceArgument : SourceValue}
    {info : Lean.Compiler.LCNF.CtorInfo}
    {sourceArguments : List SourceValue}
    {targetResult : Value}
    {initialized : Nat}
    {initialMemory : Memory.State}
    {directContext : Direct.Context}
    {compatibility :
      NatLiteralTargetCompatibility directContext
        LP64ClightContext.context}
    {loweringState : ToClight.State}
    {valueId : FVarId}
    (pending :
      PendingConstructorRelationCore projectionIds program.composites
        targetLocals baseAllocation allocation baseState sourceState sourceResult info
        sourceArguments targetResult initialized initialMemory)
    (field :
      sourceArguments[initialized]? = some sourceArgument)
    (objectRead :
      GeneratedLocalRead
        (clightContext := LP64ClightContext.context)
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))
        loweringState targetLocals targetTemps initialMemory)
    (objectValue_eq :
      objectRead.targetValue = targetResult)
    (objectType_eq :
      objectRead.binding.type =
        RuntimeHeaderClight.objectPointerType
          LP64ClightContext.context)
    (valueRead :
      AllocationCapturedLocalRead program
        (ConstructorRuntimeLayer.extend base program projectionIds)
        directContext loweringState targetLocals targetTemps allocation
        initialMemory valueId sourceArgument)
    (valueType :
      valueRead.sourceSurfaceType = .leanObjectPointer)
    (lowering :
      Clight1.ObjectSet.FVarLoweringCertificate compatibility header
        objectRead valueRead.toTargetRead initialized)
    (setterTarget :
      ResolvedClight1SetterTarget
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))
        targetLocals targetTemps initialMemory LP64ClightContext.context
        header) :
    Nonempty
      (ConstructorFVarSetterExecution primitives base program
        projectionIds header targetLocals targetTemps baseAllocation allocation
        baseState sourceState sourceResult info sourceArguments
        targetResult initialized initialMemory objectRead valueRead
        lowering) := by
  let runtime :=
    ConstructorRuntimeLayer.extend base program projectionIds
  have representedResult :
      allocation.ValueRelation (.heap baseState.next) targetResult := by
    rw [← pending.sourceResult_eq]
    exact pending.resultRelation
  have freshAddressExtended :
      baseAllocation.sourceNext < baseAllocation.extend.sourceNext := by
    simp [BlockAllocation.extend]
  have freshImage :
      allocation.embedding baseAllocation.sourceNext =
        baseAllocation.targetNext := by
    rw [pending.allocationExtension.toBlock_eq freshAddressExtended]
    exact baseAllocation.extend_new
  have targetResult_eq :
      targetResult =
        .pointer baseAllocation.targetNext Offset.zero := by
    have pointer_eq :=
      (EmbeddedValueRelation.heap_iff.mp representedResult).2
    rw [pending.baseNext_eq, freshImage] at pointer_eq
    exact pointer_eq
  have objectExpressionType :
      (ToClight.decayArray
        (ToClight.localExpr objectRead.binding)).typeOf =
          RuntimeHeaderClight.objectPointerType
            LP64ClightContext.context := by
    simp [ToClight.localExpr, objectRead.generatedLocal.kind,
      objectType_eq, ToClight.decayArray, Clight.Expr.typeOf,
      RuntimeHeaderClight.objectPointerType,
      InitializationHeaderClight.objectPointerType,
      GeneratedMain.objectPointerType, ToClight.pointerType]
  have objectCast :
      (clightModel program runtime).cast
          objectRead.targetValue
          (ToClight.decayArray
            (ToClight.localExpr objectRead.binding)).typeOf
          (RuntimeHeaderClight.objectPointerType
            LP64ClightContext.context)
          initialMemory =
        some objectRead.targetValue := by
    rw [objectExpressionType, objectValue_eq, targetResult_eq]
    rfl
  have indexCasts :
      NatLiteralUnsignedCastAvailable
        (clightModel program runtime) LP64ClightContext.context := by
    intro index memory
    exact
      ⟨emittedConstructorNaturalValue index,
        emittedConstructorNaturalCast program runtime index memory⟩
  obtain ⟨setterArguments⟩ :=
    clight1FVarArgumentsExecute objectRead valueRead.toTargetRead initialized
      lowering objectCast valueType indexCasts
  let runtimeArguments :
      ObjectSetRuntime.SetterArguments
        (clightModel program runtime) LP64ClightContext.context targetResult
        valueRead.targetValue initialized initialMemory
        setterArguments.values := by
    simpa [runtime, AllocationCapturedLocalRead.toTargetRead, objectValue_eq] using
      (ObjectSetRuntime.SetterArguments.fvar
        setterArguments.callArguments)
  obtain ⟨setterExecution⟩ :=
    ConstructorSetterExecution.execute pending field
      valueRead.valueRelated
      runtimeArguments
  let targetExecution :
      Clight1FVarObjectSetExecution
        (finalMemory := setterExecution.finalMemory)
        objectRead valueRead.toTargetRead initialized lowering := {
    target := setterTarget
    arguments := setterArguments
    trace := base.emptyTrace
    resultValue := .undefined
    externalCall := by
      change
        runtime.externalCall
          (ObjectSet.setterExternal LP64ClightContext.context)
          setterArguments.values initialMemory base.emptyTrace .undefined
          setterExecution.finalMemory
      simpa [runtime] using setterExecution.externalCall
  }
  exact ⟨{
    setterArguments
    setterExecution
    targetExecution
    targetSetterArguments_eq := by
      simp [targetExecution]
  }⟩

end ConstructorFVarSetterExecution

end LeanCodegen.CompCert.V318.Concrete.Runtime

/-!
## Clight1 constructor-setter branches

This module adapts the captured and erased one-field executions to the common
evolving-cursor interface used by the recursive constructor suffix proof.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.ObjectSetExecution
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.EmitC.SemanticBridge

namespace ConstructorClight1SetterStep

/--
A captured constructor field is one exact cursor step. It changes target
memory but leaves the allocation world, lowering state, and temporary
environment unchanged.
-/
def ofFVar
    {primitives : Runtime.Primitives}
    {base : Runtime.Interface}
    {program : CheckedProgram}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {runtimeHeader : Program.HeaderBoundary}
    {header :
      Clight1.ObjectSet.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))}
    {baseAllocation : BlockAllocation}
    {baseState sourceState : Runtime.State}
    {sourceResult : SourceValue}
    {info : Lean.Compiler.LCNF.CtorInfo}
    {sourceArguments : List SourceValue}
    {targetResult : Value}
    {directContext : Direct.Context}
    {compatibility :
      NatLiteralTargetCompatibility directContext
        LP64ClightContext.context}
    {cursor :
      ConstructorClight1SetterCursor base program projectionIds
        targetLocals baseAllocation baseState sourceState sourceResult info
        sourceArguments targetResult}
    {valueId : FVarId}
    {sourceArgument : SourceValue}
    {objectRead :
      GeneratedLocalRead
        (clightContext := LP64ClightContext.context)
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))
        cursor.loweringState targetLocals cursor.targetTemps cursor.memory}
    {valueRead :
      AllocationCapturedLocalRead program
        (ConstructorRuntimeLayer.extend base program projectionIds)
        directContext cursor.loweringState targetLocals cursor.targetTemps
        cursor.allocation cursor.memory valueId sourceArgument}
    {lowering :
      Clight1.ObjectSet.FVarLoweringCertificate compatibility header
        objectRead valueRead.toTargetRead cursor.initialized}
    (execution :
      ConstructorFVarSetterExecution primitives base program
        projectionIds header targetLocals cursor.targetTemps baseAllocation
        cursor.allocation baseState sourceState sourceResult info
        sourceArguments targetResult cursor.initialized cursor.memory
        objectRead valueRead lowering) :
    ConstructorClight1SetterStep base program projectionIds
      targetLocals baseAllocation baseState sourceState sourceResult info
      sourceArguments targetResult directContext cursor where
  finalAllocation := cursor.allocation
  finalLoweringState := cursor.loweringState
  finalTemps := cursor.targetTemps
  finalMemory := execution.setterExecution.finalMemory
  surfaceStatement :=
    .expression
      (Direct.runtimeCallWithPrototype
        ObjectSetHeaderClight.setterName .void
        Clight1.ObjectSet.setterSurfaceParameters
        [.local objectRead.name objectRead.surfaceType,
          lowering.indexExpression,
          .local valueRead.sourceName valueRead.sourceSurfaceType])
  clightStatement :=
    .sequence .skip
      (.call none (Clight1.ObjectSet.setterFunctionExpression header)
        lowering.clightArguments)
  traces :=
    [(clightModel program
        (ConstructorRuntimeLayer.extend base program projectionIds)).emptyTrace,
      (clightModel program
        (ConstructorRuntimeLayer.extend base program projectionIds)).emptyTrace,
      (clightModel program
        (ConstructorRuntimeLayer.extend base program projectionIds)).emptyTrace,
      execution.targetExecution.trace,
      (clightModel program
        (ConstructorRuntimeLayer.extend base program projectionIds)).emptyTrace]
  allocationExtension := BlockAllocation.Extends.refl cursor.allocation
  sourceFrontier_eq := rfl
  lowering := lowering.lowerStatement
  clightStatement_ne_skip := by
    intro contradiction
    cases contradiction
  execution := by
    intro caller continuation
    exact
      execution.targetExecution.steps
        (Clight1FunctionEntry program
          (ConstructorRuntimeLayer.extend base program projectionIds))
        caller continuation
  pending := execution.pending
  scalarHeap := fun scalarHeap =>
    cursor.pending.scalarHeap_fieldAssignment scalarHeap
      (Nat.lt_of_succ_le
        execution.setterExecution.pending.constructorPrefix.initialized_le)
      execution.setterExecution.assignment
  preservation :=
    (Memory.State.PreservesReservedBlocks.refl _ cursor.memory).assignLocation
      (fun member => member.2 rfl) execution.setterExecution.assignment

/--
An erased constructor field is one exact cursor step. The internal `lean_box`
call advances only the target frontier and installs its result in the fresh
temporary used by the following setter call.
-/
def ofErased
    {base : Runtime.Interface}
    {program : CheckedProgram}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {runtimeHeader : Program.HeaderBoundary}
    {header :
      Clight1.ObjectSet.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))}
    {baseAllocation : BlockAllocation}
    {baseState sourceState : Runtime.State}
    {sourceResult : SourceValue}
    {info : Lean.Compiler.LCNF.CtorInfo}
    {sourceArguments : List SourceValue}
    {targetResult : Value}
    {directContext : Direct.Context}
    {compatibility :
      NatLiteralTargetCompatibility directContext
        LP64ClightContext.context}
    {cursor :
      ConstructorClight1SetterCursor base program projectionIds
        targetLocals baseAllocation baseState sourceState sourceResult info
        sourceArguments targetResult}
    {objectRead :
      GeneratedLocalRead
        (clightContext := LP64ClightContext.context)
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))
        cursor.loweringState targetLocals cursor.targetTemps cursor.memory}
    {fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        cursor.loweringState
        (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)}
    {lowering :
      Clight1.ObjectSet.ErasedLoweringCertificate compatibility header
        objectRead cursor.initialized fresh}
    (execution :
      ConstructorErasedSetterExecution base program projectionIds
        header targetLocals cursor.targetTemps baseAllocation cursor.allocation
        baseState sourceState sourceResult info sourceArguments targetResult
        cursor.initialized cursor.memory objectRead fresh lowering) :
    ConstructorClight1SetterStep base program projectionIds
      targetLocals baseAllocation baseState sourceState sourceResult info
      sourceArguments targetResult directContext cursor where
  finalAllocation := cursor.allocation.growTarget
  finalLoweringState := fresh.finalState
  finalTemps :=
    cursor.targetTemps.set fresh.identifier
      execution.targetExecution.boxResultValue
  finalMemory := execution.setterExecution.finalMemory
  surfaceStatement :=
    .expression
      (Direct.runtimeCallWithPrototype
        ObjectSetHeaderClight.setterName .void
        Clight1.ObjectSet.setterSurfaceParameters
        [.local objectRead.name objectRead.surfaceType,
          lowering.indexExpression,
          Direct.boxCall lowering.zeroExpression])
  clightStatement :=
    Clight.Statement.makeSeq
      [.call (some fresh.identifier)
          (Clight1.ObjectSet.boxFunctionExpression header)
          [emittedNatLiteralClightExpr LP64ClightContext.context 0],
        .call none (Clight1.ObjectSet.setterFunctionExpression header)
          lowering.setterArguments]
  traces := erasedStatementTraces execution.targetExecution.setterTrace
  allocationExtension := cursor.allocation.growTarget_extends
  sourceFrontier_eq := rfl
  lowering := lowering.lowerStatement
  clightStatement_ne_skip := by
    simp [Clight.Statement.makeSeq, Clight.Statement.makeSeqFrom]
  execution := by
    intro caller continuation
    exact
      execution.targetExecution.steps
        (caller := caller) (continuation := continuation)
  pending := execution.pending
  scalarHeap := fun scalarHeap =>
    execution.pendingAfterBox.scalarHeap_fieldAssignment
      (cursor.pending.scalarHeap_transport scalarHeap
        cursor.allocation.growTarget_extends execution.boxPreservation)
      (Nat.lt_of_succ_le
        execution.setterExecution.pending.constructorPrefix.initialized_le)
      execution.setterExecution.assignment
  preservation :=
    (execution.boxPreservation.preservesReservedBlocks fun _ member => member.1).assignLocation
      (fun member => member.2 rfl) execution.setterExecution.assignment

end ConstructorClight1SetterStep

end LeanCodegen.CompCert.V318.Concrete.Runtime
