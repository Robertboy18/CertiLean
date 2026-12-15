/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.ToClight.Call.Box

/-!
# Executions of boxing calls

Argument evaluation and complete-program resolution for generated calls to the
boxing helpers in the assembled program, and the Clight1 execution of the internal
`lean_box` call with its three memories. The scalar boxing and unboxing helpers
selected from the finite table are resolved as well.
-/

/-!
## Execution of generated internal boxing calls

The reconstructed runtime header defines `lean_box` internally. This module
provides the two caller-side facts of a generated call to that exact body:

* the zero argument is evaluated with the checked `size_t` conversion;
* the complete program resolves the runtime-header identifier to the internal
  fundef.
-/

namespace CertiLean.EmitC.BoxExecution

open CertiLean.CompCert.V318
open CertiLean.EmitC.RuntimeRefinement

/-- Converted argument of a generated internal `lean_box(value)` call. -/
structure NatArgumentExecution
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context)
    (targetLocals : ClightSemantics.LocalEnvironment model)
    (targetTemps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (value : Nat) : Type where
  converted : model.Value
  cast :
    model.cast
        (emittedNatLiteralValue model clightContext value)
        (emittedNatLiteralClightExpr clightContext value).typeOf
        (InitializationHeaderClight.sizeType clightContext)
        memory =
      some converted
  evaluates :
    ClightSemantics.EvalExprList model targetLocals targetTemps memory
      [emittedNatLiteralClightExpr clightContext value]
      (Box.clightParameters clightContext) [converted]

/--
The generated zero literal used by `lean_box(0)` admits conversion to the
pinned `size_t` parameter.
-/
def ZeroLiteralSizeCastAvailable
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context) : Prop :=
  ∀ memory,
    ∃ converted,
      model.cast
          (emittedNatLiteralValue model clightContext 0)
          (emittedNatLiteralClightExpr clightContext 0).typeOf
          (InitializationHeaderClight.sizeType clightContext)
          memory =
        some converted

/-- Converted argument of the generated internal boxing call. -/
structure ArgumentExecution
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context)
    (targetLocals : ClightSemantics.LocalEnvironment model)
    (targetTemps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory) : Type where
  value : model.Value
  cast :
    model.cast
        (emittedNatLiteralValue model clightContext 0)
        (emittedNatLiteralClightExpr clightContext 0).typeOf
        (InitializationHeaderClight.sizeType clightContext)
        memory =
      some value
  evaluates :
    ClightSemantics.EvalExprList model targetLocals targetTemps memory
      [emittedNatLiteralClightExpr clightContext 0]
      (Box.clightParameters clightContext) [value]

/-- The exact generated `lean_box(0)` argument evaluates successfully. -/
theorem argumentExecutes
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    (zeroCasts :
      ZeroLiteralSizeCastAvailable model clightContext) :
    Nonempty
      (ArgumentExecution model clightContext targetLocals targetTemps
        memory) := by
  obtain ⟨value, cast⟩ := zeroCasts memory
  exact ⟨{
    value
    cast
    evaluates :=
      .cons
        (evalEmittedNatLiteral model clightContext
          targetLocals targetTemps memory 0)
        cast .nil
  }⟩

/-- Complete-program resolution of the exact internal boxing helper. -/
structure ResolvedTarget
    (model : ClightSemantics.Model)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (clightContext : ToClight.Context)
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      BoxHeaderClight.HeaderBoundaryCertificate
        clightContext runtimeHeader) : Type where
  target :
    GeneratedMainSimulation.ResolvedGlobalCallTarget model locals temps
      memory header.boxIdentifier (Box.clightParameters clightContext)
      (RuntimeHeaderClight.objectPointerType clightContext)
      Clight.defaultCallingConvention
  calledFunction_eq :
    target.calledFunction =
      .internal
        (BoxHeaderClight.boxFunction clightContext header.ids)

/-- Resolve the internal boxing helper in the assembled complete program. -/
def resolvedTarget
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
      BoxHeaderClight.HeaderBoundaryCertificate
        clightContext runtimeHeader)
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        model certified.program memory)
    (classification :
      GeneratedMainSimulation.CompCertV318FunctionClassificationLaws model)
    (localAbsent : locals header.boxIdentifier = none) :
    ResolvedTarget model locals temps memory clightContext header := by
  let resolution :=
    certified.headerFunctionResolution globalLaws header.boxMember
  let target :=
    GeneratedMainSimulation.ResolvedGlobalCallTarget.ofProgramResolution
      (temps := temps) resolution localAbsent
      (BoxHeaderClight.boxFunction_type clightContext header.ids)
      (classification.classifyFunctionType _ _ _)
  exact {
    target
    calledFunction_eq := rfl
  }

end CertiLean.EmitC.BoxExecution

/-!
## Source-stage execution of `lean_box`

At Clight1, the `lean_box` parameter is allocated in memory. Its execution
therefore has separate caller, body, and post-cleanup memories. This module
records the exact restored expression and exposes the ordinary internal-call
step theorem without assuming that cleanup returns the identical memory.
-/

namespace CertiLean.EmitC.Clight1.BoxExecution

open CertiLean.CompCert.V318
open CertiLean.EmitC

/-- Execution of the restored source-stage `lean_box` body. -/
structure BodyExecution
    (context : ToClight.Context)
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (ids : InitializationHeaderClight.Identifiers)
    (argumentValue resultValue : model.Value)
    (initialMemory finalMemory : model.Memory) : Type where
  bodyMemory : model.Memory
  locals : ClightSemantics.LocalEnvironment model
  temps : ClightSemantics.TempEnvironment model
  shiftedValue : model.Value
  taggedValue : model.Value
  pointerValue : model.Value
  entry :
    functionEntry
      (InitializationHeader.boxFunction context ids)
      [argumentValue] initialMemory locals temps bodyMemory
  parameter :
    InternalExecution.LocalRead model locals bodyMemory
      ids.boxParameter (InitializationHeaderClight.sizeType context)
      argumentValue
  parameterCast :
    model.cast argumentValue
        (InitializationHeaderClight.sizeType context)
        (InitializationHeaderClight.sizeType context)
        bodyMemory =
      some argumentValue
  shift :
    model.binary .shiftLeft argumentValue
        (InitializationHeaderClight.sizeType context)
        (model.intValue (UInt32.ofNat 1))
        InitializationHeaderClight.signedIntType bodyMemory =
      some shiftedValue
  combine :
    model.binary .or shiftedValue
        (InitializationHeaderClight.sizeType context)
        (model.intValue (UInt32.ofNat 1))
        InitializationHeaderClight.signedIntType bodyMemory =
      some taggedValue
  pointerCast :
    model.cast taggedValue
        (InitializationHeaderClight.sizeType context)
        (InitializationHeaderClight.objectPointerType context)
        bodyMemory =
      some pointerValue
  returnCast :
    model.cast pointerValue
        (InitializationHeaderClight.objectPointerType context)
        (InitializationHeaderClight.objectPointerType context)
        bodyMemory =
      some resultValue
  freeLocals :
    model.freeLocals (model.blocksOfLocals locals)
      bodyMemory finalMemory

/-- The return expression `InitializationHeader.boxExpression context ids` of the restored `lean_box` body evaluates to
`execution.pointerValue` in the body's locals, temporaries and memory. -/
theorem BodyExecution.evaluation
    {context : ToClight.Context}
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : InitializationHeaderClight.Identifiers}
    {argumentValue resultValue : model.Value}
    {initialMemory finalMemory : model.Memory}
    (execution :
      BodyExecution context model functionEntry ids argumentValue
        resultValue initialMemory finalMemory) :
    ClightSemantics.EvalExpr model execution.locals execution.temps
      execution.bodyMemory
      (InitializationHeader.boxExpression context ids)
      execution.pointerValue := by
  simp only [InitializationHeader.boxExpression,
    InitializationHeaderClight.boxFunction,
    InitializationHeaderClight.boxExpression,
    InitializationHeaderClight.sizeType,
    RestoreLiftedBindings.expression,
    RestoreLiftedBindings.bindingType?]
  apply ClightSemantics.EvalExpr.cast
  · apply ClightSemantics.EvalExpr.binary
    · apply ClightSemantics.EvalExpr.binary
      · exact
          .cast execution.parameter.evaluation
            execution.parameterCast
      · exact .constInt
      · exact execution.shift
    · exact .constInt
    · exact execution.combine
  · exact execution.pointerCast

/-- The unary-return execution of the restored `lean_box` function on `argumentValue`, built from a body execution. -/
def BodyExecution.toUnaryReturn
    {context : ToClight.Context}
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : InitializationHeaderClight.Identifiers}
    {argumentValue resultValue : model.Value}
    {initialMemory finalMemory : model.Memory}
    (execution :
      BodyExecution context model functionEntry ids argumentValue
        resultValue initialMemory finalMemory) :
    InternalExecution.UnaryReturnExecution model functionEntry
      (InitializationHeader.boxFunction context ids)
      (InitializationHeader.boxExpression context ids)
      argumentValue execution.pointerValue resultValue
      initialMemory execution.bodyMemory finalMemory where
  locals := execution.locals
  temps := execution.temps
  entry := execution.entry
  evaluation := execution.evaluation
  returnCast := execution.returnCast
  freeLocals := execution.freeLocals

/-- A call of the restored `lean_box` function on `argumentValue` whose result goes to `result` steps, with three empty
traces, back to the caller at `skip` with `result` set to `resultValue` and memory `finalMemory`. -/
theorem BodyExecution.steps
    {context : ToClight.Context}
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : InitializationHeaderClight.Identifiers}
    {argumentValue resultValue : model.Value}
    {initialMemory finalMemory : model.Memory}
    (execution :
      BodyExecution context model functionEntry ids argumentValue
        resultValue initialMemory finalMemory)
    (caller : Clight.Function)
    (result : Clight.Ident)
    (callerLocals : ClightSemantics.LocalEnvironment model)
    (callerTemps : ClightSemantics.TempEnvironment model)
    (continuation : ClightSemantics.Continuation model) :
    ClightSemantics.Steps model functionEntry
      (.calling
        (.internal (InitializationHeader.boxFunction context ids))
        [argumentValue]
        (.call (some result) caller callerLocals callerTemps
          continuation)
        initialMemory)
      [model.emptyTrace, model.emptyTrace, model.emptyTrace]
      (.executing caller .skip continuation callerLocals
        (callerTemps.set result resultValue) finalMemory) := by
  exact
    execution.toUnaryReturn.steps
      (InitializationHeader.boxFunction_body context ids)
      caller result callerLocals callerTemps continuation

end CertiLean.EmitC.Clight1.BoxExecution

/-!
## Memory-threaded source-stage boxing calls

At Clight1, entering and leaving `lean_box` allocates and frees its
memory-bound parameter.  Call records therefore expose three distinct
memories:

* `initialMemory`, where the caller resolves and invokes the helper;
* `callMemory`, after the helper returns and caller locals are preserved;
* `finalMemory`, after an optional generated assignment.
-/

namespace CertiLean.EmitC.Clight1.BoxCallExecution

open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement

/-- `BoxExecution.NatArgumentExecution` under the namespace of the generated `lean_box` call execution. -/
abbrev NatArgumentExecution :=
  CertiLean.EmitC.BoxExecution.NatArgumentExecution

/-- `BoxExecution.ZeroLiteralSizeCastAvailable` under the namespace of the generated `lean_box` call execution. -/
abbrev ZeroLiteralSizeCastAvailable :=
  CertiLean.EmitC.BoxExecution.ZeroLiteralSizeCastAvailable

/-- `BoxExecution.ArgumentExecution` under the namespace of the generated `lean_box` call execution. -/
abbrev ArgumentExecution :=
  CertiLean.EmitC.BoxExecution.ArgumentExecution

private def ArgumentExecution.toNat
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    (execution :
      ArgumentExecution model clightContext targetLocals targetTemps
        memory) :
    NatArgumentExecution model clightContext targetLocals targetTemps
      memory 0 where
  converted := execution.value
  cast := execution.cast
  evaluates := execution.evaluates

/-- Complete-program resolution of the source-stage internal helper. -/
structure ResolvedTarget
    (model : ClightSemantics.Model)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (clightContext : ToClight.Context)
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      BoxHeader.HeaderBoundaryCertificate
        clightContext runtimeHeader) : Type where
  target :
    GeneratedMainSimulation.ResolvedGlobalCallTarget model locals temps
      memory header.boxIdentifier (Box.clightParameters clightContext)
      (RuntimeHeaderClight.objectPointerType clightContext)
      Clight.defaultCallingConvention
  calledFunction_eq :
    target.calledFunction =
      .internal
        (BoxHeader.boxFunction clightContext header.ids)

/-- Resolve `lean_box` in an assembled source-stage complete program. -/
def resolvedTarget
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
      BoxHeader.HeaderBoundaryCertificate
        clightContext runtimeHeader)
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        model certified.program memory)
    (classification :
      GeneratedMainSimulation.CompCertV318FunctionClassificationLaws model)
    (localAbsent : locals header.boxIdentifier = none) :
    ResolvedTarget model locals temps memory clightContext header := by
  let resolution :=
    certified.headerFunctionResolution globalLaws header.boxMember
  let target :=
    GeneratedMainSimulation.ResolvedGlobalCallTarget.ofProgramResolution
      (temps := temps) resolution localAbsent
      (BoxHeader.boxFunction_type clightContext header.ids)
      (classification.classifyFunctionType _ _ _)
  exact {
    target
    calledFunction_eq := rfl
  }

/-- Function-entry allocation supplies non-shadowing for `lean_box`. -/
def resolvedTarget_of_function_entry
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
      BoxHeader.HeaderBoundaryCertificate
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
    ResolvedTarget model locals temps memory clightContext header :=
  resolvedTarget certified header globalLaws classification
    (allocation.elim (·.localAbsent identifierAbsent))

/-- Call followed by a generated l-value assignment. -/
structure CallAssignmentExecution
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      BoxHeader.HeaderBoundaryCertificate
        clightContext runtimeHeader)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (caller : Clight.Function)
    (continuation : ClightSemantics.Continuation model)
    (targetLocals : ClightSemantics.LocalEnvironment model)
    (targetTemps : ClightSemantics.TempEnvironment model)
    (initialMemory callMemory finalMemory : model.Memory)
    (result : Clight.Ident)
    (left : Clight.Expr) : Type where
  target :
    ResolvedTarget model targetLocals targetTemps initialMemory
      clightContext header
  arguments :
    ArgumentExecution model clightContext targetLocals targetTemps
      initialMemory
  resultValue : model.Value
  convertedValue : model.Value
  body :
    BoxExecution.BodyExecution clightContext model functionEntry
      header.ids arguments.value resultValue initialMemory callMemory
  block : model.Block
  offset : model.Offset
  bitfield : model.Bitfield
  evaluateLeft :
    ClightSemantics.EvalLValue model targetLocals
      (targetTemps.set result resultValue) callMemory
      left block offset bitfield
  castResult :
    model.cast resultValue
        (RuntimeHeaderClight.objectPointerType clightContext)
        left.typeOf callMemory =
      some convertedValue
  assignResult :
    model.assign left.typeOf callMemory block offset bitfield
      convertedValue finalMemory

/-- Re-index a call-and-assignment witness at an arbitrary continuation. -/
def CallAssignmentExecution.rebaseContinuation
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {runtimeHeader : Program.HeaderBoundary}
    {header :
      BoxHeader.HeaderBoundaryCertificate
        clightContext runtimeHeader}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {caller : Clight.Function}
    {initialContinuation finalContinuation :
      ClightSemantics.Continuation model}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {initialMemory callMemory finalMemory : model.Memory}
    {result : Clight.Ident}
    {left : Clight.Expr}
    (execution :
      CallAssignmentExecution header functionEntry caller
        initialContinuation targetLocals targetTemps initialMemory
        callMemory finalMemory result left) :
    CallAssignmentExecution header functionEntry caller finalContinuation
      targetLocals targetTemps initialMemory callMemory finalMemory result
      left where
  target := execution.target
  arguments := execution.arguments
  resultValue := execution.resultValue
  convertedValue := execution.convertedValue
  body := execution.body
  block := execution.block
  offset := execution.offset
  bitfield := execution.bitfield
  evaluateLeft := execution.evaluateLeft
  castResult := execution.castResult
  assignResult := execution.assignResult

private theorem assignmentSteps
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {runtimeHeader : Program.HeaderBoundary}
    {header :
      BoxHeader.HeaderBoundaryCertificate
        clightContext runtimeHeader}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {initialMemory callMemory finalMemory : model.Memory}
    {result : Clight.Ident}
    {left : Clight.Expr}
    {value : Nat}
    (target :
      ResolvedTarget model targetLocals targetTemps initialMemory
        clightContext header)
    (arguments :
      NatArgumentExecution model clightContext targetLocals targetTemps
        initialMemory value)
    (resultValue convertedValue : model.Value)
    (body :
      BoxExecution.BodyExecution clightContext model functionEntry
        header.ids arguments.converted resultValue initialMemory callMemory)
    (block : model.Block)
    (offset : model.Offset)
    (bitfield : model.Bitfield)
    (evaluateLeft :
      ClightSemantics.EvalLValue model targetLocals
        (targetTemps.set result resultValue) callMemory
        left block offset bitfield)
    (castResult :
      model.cast resultValue
          (RuntimeHeaderClight.objectPointerType clightContext)
          left.typeOf callMemory =
        some convertedValue)
    (assignResult :
      model.assign left.typeOf callMemory block offset bitfield
        convertedValue finalMemory) :
    ClightSemantics.Steps model functionEntry
      (.executing caller
        (.sequence
          (.sequence .skip
            (.call (some result) (Box.functionExpression header)
              [emittedNatLiteralClightExpr clightContext value]))
          (.assign left
            (.tempVariable result
              (RuntimeHeaderClight.objectPointerType clightContext))))
        continuation targetLocals targetTemps initialMemory)
      (model.emptyTrace ::
        ([model.emptyTrace, model.emptyTrace, model.emptyTrace] ++
          [model.emptyTrace, model.emptyTrace, model.emptyTrace]) ++
        [model.emptyTrace, model.emptyTrace])
      (.executing caller .skip continuation targetLocals
        (targetTemps.set result resultValue) finalMemory) := by
  have findFunction :
      model.findFunction target.target.functionValue =
        some
          (.internal
            (BoxHeader.boxFunction clightContext header.ids)) := by
    rw [target.target.findFunction, target.calledFunction_eq]
  clight_steps [target.target.classify, target.target.evaluateFunction,
    arguments.evaluates, findFunction,
    BoxHeader.boxFunction_type clightContext header.ids,
    body.steps caller result targetLocals targetTemps
      (.sequence
        (.assign left
          (.tempVariable result
            (RuntimeHeaderClight.objectPointerType clightContext)))
        continuation),
    evaluateLeft, castResult, assignResult]

/-- The generated call `result = lean_box(0)` followed by the assignment of `result` to `left` steps, with empty traces,
to `skip` with `result` set to `execution.resultValue` and memory `finalMemory`. -/
theorem CallAssignmentExecution.steps
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {runtimeHeader : Program.HeaderBoundary}
    {header :
      BoxHeader.HeaderBoundaryCertificate
        clightContext runtimeHeader}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {initialMemory callMemory finalMemory : model.Memory}
    {result : Clight.Ident}
    {left : Clight.Expr}
    (execution :
      CallAssignmentExecution header functionEntry caller continuation
        targetLocals targetTemps initialMemory callMemory finalMemory
        result left) :
    ClightSemantics.Steps model functionEntry
      (.executing caller
        (.sequence
          (.sequence .skip
            (.call (some result) (Box.functionExpression header)
              [emittedNatLiteralClightExpr clightContext 0]))
          (.assign left
            (.tempVariable result
              (RuntimeHeaderClight.objectPointerType clightContext))))
        continuation targetLocals targetTemps initialMemory)
      (model.emptyTrace ::
        ([model.emptyTrace, model.emptyTrace, model.emptyTrace] ++
          [model.emptyTrace, model.emptyTrace, model.emptyTrace]) ++
        [model.emptyTrace, model.emptyTrace])
      (.executing caller .skip continuation targetLocals
        (targetTemps.set result execution.resultValue) finalMemory) :=
  assignmentSteps execution.target execution.arguments.toNat
    execution.resultValue execution.convertedValue execution.body
    execution.block execution.offset execution.bitfield
    execution.evaluateLeft execution.castResult execution.assignResult

end CertiLean.EmitC.Clight1.BoxCallExecution

/-!
## Complete-program resolution of Clight1 scalar-boxing helpers

This module resolves each finite scalar-boxing row against the exact
source-stage runtime header. It deliberately keeps target resolution separate
from helper execution and from deterministic statement lowering.
-/

namespace CertiLean.EmitC.Clight1.ScalarBoxingExecution

open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EmitC.Clight1.ScalarBoxing

/-- Complete-program resolution of one source-stage boxing helper. -/
structure ResolvedBoxTarget
    (model : ClightSemantics.Model)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (clightContext : ToClight.Context)
    {runtimeHeader : Program.HeaderBoundary}
    (type : ScalarBoxingType)
    (header :
      ScalarBoxingHeader.BoxHeaderBoundaryCertificate
        clightContext runtimeHeader type) : Type where
  target :
    GeneratedMainSimulation.ResolvedGlobalCallTarget model locals temps
      memory (boxIdentifier type header)
      (boxClightParameters clightContext type)
      (boxClightResult clightContext type)
      Clight.defaultCallingConvention
  calledFunction_eq :
    target.calledFunction = boxFundef type header

/-- Resolve the source-stage boxing helper of `type` in the certified complete program, when its identifier is absent
from the caller's `locals`. -/
def resolvedBoxTarget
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
    (type : ScalarBoxingType)
    (header :
      ScalarBoxingHeader.BoxHeaderBoundaryCertificate
        clightContext runtimeHeader type)
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        model certified.program memory)
    (classification :
      GeneratedMainSimulation.CompCertV318FunctionClassificationLaws model)
    (localAbsent : locals (boxIdentifier type header) = none) :
    ResolvedBoxTarget model locals temps memory clightContext type header := by
  let resolution :=
    certified.headerFunctionResolution globalLaws (boxMember type header)
  let target :=
    GeneratedMainSimulation.ResolvedGlobalCallTarget.ofProgramResolution
      (temps := temps) resolution localAbsent
      (boxFundef_type type header)
      (classification.classifyFunctionType _ _ _)
  exact {
    target
    calledFunction_eq := rfl
  }

/-- Resolve the source-stage boxing helper of `type` in the certified complete program for the locals of a function
entry whose parameters and variables do not include the helper's identifier. -/
def resolvedBoxTarget_of_function_entry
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
    (type : ScalarBoxingType)
    (header :
      ScalarBoxingHeader.BoxHeaderBoundaryCertificate
        clightContext runtimeHeader type)
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        model certified.program memory)
    (classification :
      GeneratedMainSimulation.CompCertV318FunctionClassificationLaws model)
    (allocation :
      ClightSemantics.FunctionEntry1LocalAllocation model function locals)
    (identifierAbsent :
      boxIdentifier type header ∉
        (function.parameters ++ function.variables).map Prod.fst) :
    ResolvedBoxTarget model locals temps memory clightContext type header :=
  resolvedBoxTarget certified type header globalLaws classification
    (allocation.elim (·.localAbsent identifierAbsent))

end CertiLean.EmitC.Clight1.ScalarBoxingExecution

/-!
## Resolution of generated scalar boxing and unboxing helpers

Complete-program assembly resolves the exact reconstructed-header fundef of the
selected boxing or unboxing helper, and function-entry allocation supplies the
required non-shadowing fact.
-/

namespace CertiLean.EmitC.ScalarBoxingExecution

open Lean
open CertiLean.CompCert.V318
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.ScalarBoxing

/-- Complete-program resolution of one selected boxing helper. -/
structure ResolvedBoxTarget
    (model : ClightSemantics.Model)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (clightContext : ToClight.Context)
    {runtimeHeader : Program.HeaderBoundary}
    (type : ScalarBoxingType)
    (header :
      ScalarBoxingHeaderClight.BoxHeaderBoundaryCertificate
        clightContext runtimeHeader type) : Type where
  target :
    GeneratedMainSimulation.ResolvedGlobalCallTarget model locals temps
      memory (boxIdentifier type header)
      (boxClightParameters clightContext type)
      (boxClightResult clightContext type)
      Clight.defaultCallingConvention
  calledFunction_eq :
    target.calledFunction = boxFundef type header

/-- Complete-program resolution of one selected unboxing helper. -/
structure ResolvedUnboxTarget
    (model : ClightSemantics.Model)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (clightContext : ToClight.Context)
    {runtimeHeader : Program.HeaderBoundary}
    (type : ScalarBoxingType)
    (header :
      ScalarBoxingHeaderClight.UnboxHeaderBoundaryCertificate
        clightContext runtimeHeader type) : Type where
  target :
    GeneratedMainSimulation.ResolvedGlobalCallTarget model locals temps
      memory (unboxIdentifier header)
      (ScalarBoxingHeaderClight.unboxParameters clightContext type)
      (ScalarBoxingHeaderClight.unboxResult clightContext type)
      Clight.defaultCallingConvention
  calledFunction_eq :
    target.calledFunction =
      RuntimeHeaderClight.externalFundef clightContext
        (ScalarBoxingHeaderClight.unboxSpec clightContext type)

end CertiLean.EmitC.ScalarBoxingExecution
