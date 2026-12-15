/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Call.Nat
import CertiLean.ToClight.Call.Literal

/-!
# Executions of literal calls

Clight executions of the runtime calls that build natural and string literals:
the external payloads of `lean_cstr_to_nat` and `lean_mk_string_unchecked`, the
addresses of generated string globals, and the source-stage `lean_unsigned_to_nat`
call with its resolution.
-/

/-!
## Complete-program resolution of source-stage literal helpers

This module resolves `lean_box`, `lean_usize_to_nat` and `lean_unsigned_to_nat`
from the exact assembled Clight1 runtime header. The resulting targets can be fed
directly to the source-stage execution records without assuming a separate
function environment.
-/

namespace CertiLean.EmitC.Clight1.LiteralResolution

open CertiLean.CompCert.V318
open CertiLean.EmitC
open LiteralInlineClight

/-- Resolve the exact source-stage `lean_box` header member. -/
def resolvedBoxTarget
    {moduleName : Lean.Name}
    {declarationNames : Array Lean.Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {model : ClightSemantics.Model}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    (certified :
      Program.Certificate moduleName declarationNames output
        resolved runtime context runtimeHeader main)
    (header :
      LiteralRuntimeHeader.BoundaryCertificate context runtimeHeader)
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        model certified.program memory)
    (classification :
      GeneratedMainSimulation.CompCertV318FunctionClassificationLaws model)
    (localAbsent : locals header.initializationIds.box = none) :
    GeneratedMainSimulation.ResolvedGlobalCallTarget model locals temps
      memory header.initializationIds.box [sizeType context]
      (objectPointerType context)
      Clight.defaultCallingConvention :=
  GeneratedMainSimulation.ResolvedGlobalCallTarget.ofProgramResolution
    (certified.headerFunctionResolution globalLaws header.boxMember)
    localAbsent
    (by
      simpa [ClightSemantics.fundefType,
        InitializationHeaderClight.boxFunctionType,
        sizeType, objectPointerType] using
        InitializationHeader.boxFunction_type
          context header.initializationIds)
    (classification.classifyFunctionType _ _ _)

/-- Resolve the exact source-stage `lean_usize_to_nat` header member. -/
def resolvedUSizeTarget
    {moduleName : Lean.Name}
    {declarationNames : Array Lean.Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {model : ClightSemantics.Model}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    (certified :
      Program.Certificate moduleName declarationNames output
        resolved runtime context runtimeHeader main)
    (header :
      LiteralRuntimeHeader.BoundaryCertificate context runtimeHeader)
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        model certified.program memory)
    (classification :
      GeneratedMainSimulation.CompCertV318FunctionClassificationLaws model)
    (localAbsent : locals header.literalIds.usizeToNat = none) :
    GeneratedMainSimulation.ResolvedGlobalCallTarget model locals temps
      memory header.literalIds.usizeToNat [sizeType context]
      (objectPointerType context)
      Clight.defaultCallingConvention :=
  GeneratedMainSimulation.ResolvedGlobalCallTarget.ofProgramResolution
    (certified.headerFunctionResolution globalLaws header.usizeToNatMember)
    localAbsent
    (LiteralHeader.usizeToNatFunction_type
      context header.initializationIds header.literalIds)
    (classification.classifyFunctionType _ _ _)

/-- Resolve the exact source-stage `lean_unsigned_to_nat` header member. -/
def resolvedUnsignedTarget
    {moduleName : Lean.Name}
    {declarationNames : Array Lean.Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {model : ClightSemantics.Model}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    (certified :
      Program.Certificate moduleName declarationNames output
        resolved runtime context runtimeHeader main)
    (header :
      LiteralRuntimeHeader.BoundaryCertificate context runtimeHeader)
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        model certified.program memory)
    (classification :
      GeneratedMainSimulation.CompCertV318FunctionClassificationLaws model)
    (localAbsent : locals header.literalIds.unsignedToNat = none) :
    GeneratedMainSimulation.ResolvedGlobalCallTarget model locals temps
      memory header.literalIds.unsignedToNat [uint32Type]
      (objectPointerType context)
      Clight.defaultCallingConvention :=
  GeneratedMainSimulation.ResolvedGlobalCallTarget.ofProgramResolution
    (certified.headerFunctionResolution globalLaws
      header.unsignedToNatMember)
    localAbsent
    (LiteralHeader.unsignedToNatFunction_type
      context header.literalIds)
    (classification.classifyFunctionType _ _ _)

/--
Function-entry allocation supplies non-shadowing for
`lean_unsigned_to_nat`.
-/
def resolvedUnsignedTarget_of_function_entry
    {moduleName : Lean.Name}
    {declarationNames : Array Lean.Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {model : ClightSemantics.Model}
    {function : Clight.Function}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    (certified :
      Program.Certificate moduleName declarationNames output
        resolved runtime context runtimeHeader main)
    (header :
      LiteralRuntimeHeader.BoundaryCertificate context runtimeHeader)
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        model certified.program memory)
    (classification :
      GeneratedMainSimulation.CompCertV318FunctionClassificationLaws model)
    (allocation :
      ClightSemantics.FunctionEntry1LocalAllocation model function locals)
    (identifierAbsent :
      header.literalIds.unsignedToNat ∉
        (function.parameters ++ function.variables).map Prod.fst) :
    GeneratedMainSimulation.ResolvedGlobalCallTarget model locals temps
      memory header.literalIds.unsignedToNat [uint32Type]
      (objectPointerType context)
      Clight.defaultCallingConvention :=
  resolvedUnsignedTarget certified header globalLaws classification
    (allocation.elim (·.localAbsent identifierAbsent))

end CertiLean.EmitC.Clight1.LiteralResolution

/-!
## Static execution of generated literal runtime calls

This module supplies the target-side facts shared by natural and string
literal lets:

* the exact external payloads retained for `lean_cstr_to_nat` and
  `lean_mk_string_unchecked`;
* complete-program resolution of those declarations;
* left-to-right evaluation and conversion of the exact emitted arguments.

The dynamic behavior of the runtime operations is deliberately absent. It is
stated separately as a source-to-target refinement contract.
-/

namespace CertiLean.EmitC.LiteralCallExecution

open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement

/-- The external function retained for `lean_cstr_to_nat`: one `char *` parameter, an object-pointer result, and the
default calling convention. -/
def cstrExternal
    (context : ToClight.Context) : Clight.ExternalFunction :=
  ToClight.externalFunction context LiteralHeaderClight.cstrToNatName
    (ToClight.externalSignature
      [RuntimeHeaderClight.charPointerType context]
      (RuntimeHeaderClight.objectPointerType context)
      Clight.defaultCallingConvention)

/-- The external function retained for `lean_mk_string_unchecked`: a `char *` and two `size_t` parameters, an
object-pointer result, and the default calling convention. -/
def stringExternal
    (context : ToClight.Context) : Clight.ExternalFunction :=
  ToClight.externalFunction context
    LiteralHeaderClight.mkStringUncheckedName
    (ToClight.externalSignature
      [RuntimeHeaderClight.charPointerType context,
        InitializationHeaderClight.sizeType context,
        InitializationHeaderClight.sizeType context]
      (RuntimeHeaderClight.objectPointerType context)
      Clight.defaultCallingConvention)

/-- The external definition of `LiteralHeaderClight.cstrToNatSpec` is the external declaration of `cstrExternal` with its `char *` parameter,
object-pointer result and default calling convention. -/
theorem cstrFundef_eq_external
    (context : ToClight.Context) :
    RuntimeHeaderClight.externalFundef context (LiteralHeaderClight.cstrToNatSpec context) =
      .external (cstrExternal context)
        [RuntimeHeaderClight.charPointerType context]
        (RuntimeHeaderClight.objectPointerType context)
        Clight.defaultCallingConvention := by
  rfl

/-- The external definition of `LiteralHeaderClight.mkStringUncheckedSpec` is the external declaration of `stringExternal` with its `char *`,
`size_t`, `size_t` parameters, object-pointer result and default calling convention. -/
theorem stringFundef_eq_external
    (context : ToClight.Context) :
    RuntimeHeaderClight.externalFundef context (LiteralHeaderClight.mkStringUncheckedSpec context) =
      .external (stringExternal context)
        [RuntimeHeaderClight.charPointerType context,
          InitializationHeaderClight.sizeType context,
          InitializationHeaderClight.sizeType context]
        (RuntimeHeaderClight.objectPointerType context)
        Clight.defaultCallingConvention := by
  rfl

/-- Complete-program resolution of `lean_cstr_to_nat`: a resolved global call target for its identifier whose called
function is the external definition of `LiteralHeaderClight.cstrToNatSpec`. -/
structure ResolvedCstrTarget
    (model : ClightSemantics.Model)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (context : ToClight.Context)
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      LiteralHeaderClight.BoundaryCertificate context runtimeHeader) : Type where
  target :
    GeneratedMainSimulation.ResolvedGlobalCallTarget model locals temps
      memory header.external.cstrToNat.identifier
      [RuntimeHeaderClight.charPointerType context]
      (RuntimeHeaderClight.objectPointerType context)
      Clight.defaultCallingConvention
  calledFunction_eq :
    target.calledFunction =
      RuntimeHeaderClight.externalFundef context (LiteralHeaderClight.cstrToNatSpec context)

/-- Complete-program resolution of `lean_mk_string_unchecked`: a resolved global call target for its identifier whose
called function is the external definition of `LiteralHeaderClight.mkStringUncheckedSpec`. -/
structure ResolvedStringTarget
    (model : ClightSemantics.Model)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (context : ToClight.Context)
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      LiteralHeaderClight.BoundaryCertificate context runtimeHeader) : Type where
  target :
    GeneratedMainSimulation.ResolvedGlobalCallTarget model locals temps
      memory header.external.mkStringUnchecked.identifier
      [RuntimeHeaderClight.charPointerType context,
        InitializationHeaderClight.sizeType context,
        InitializationHeaderClight.sizeType context]
      (RuntimeHeaderClight.objectPointerType context)
      Clight.defaultCallingConvention
  calledFunction_eq :
    target.calledFunction =
      RuntimeHeaderClight.externalFundef context (LiteralHeaderClight.mkStringUncheckedSpec context)

/-- Every emitted unsigned integer literal below `UInt32.size` converts to `uint32_t` in every memory. -/
def UnsignedArgumentCastAvailable
    (model : ClightSemantics.Model)
    (context : ToClight.Context) : Prop :=
  ∀ value memory,
    value < UInt32.size →
      ∃ converted,
        model.cast
            (LiteralLowering.emittedIntegerLiteralValue model context
              value .unsigned)
            (LiteralLowering.emittedIntegerLiteralClightExpr context
              value .unsigned).typeOf
            RuntimeHeaderClight.uint32Type memory =
          some converted

/-- Evaluation of the argument list of a generated `lean_unsigned_to_nat(value)` call: the emitted unsigned literal
converts to `uint32_t` and the list evaluates to the converted value. -/
structure UnsignedArgumentExecution
    (model : ClightSemantics.Model)
    (context : ToClight.Context)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (value : Nat) : Type where
  converted : model.Value
  cast :
    model.cast
        (LiteralLowering.emittedIntegerLiteralValue model context
          value .unsigned)
        (LiteralLowering.emittedIntegerLiteralClightExpr context
          value .unsigned).typeOf
        RuntimeHeaderClight.uint32Type memory =
      some converted
  evaluates :
    ClightSemantics.EvalExprList model locals temps memory
      [LiteralLowering.emittedIntegerLiteralClightExpr
        context value .unsigned]
      [RuntimeHeaderClight.uint32Type]
      [converted]

/-- For `value < UInt32.size`, the argument of the generated `lean_unsigned_to_nat(value)` call evaluates, given
`UnsignedArgumentCastAvailable`. -/
theorem unsignedArgumentExecutes
    {model : ClightSemantics.Model}
    {context : ToClight.Context}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {value : Nat}
    (range : value < UInt32.size)
    (casts : UnsignedArgumentCastAvailable model context) :
    Nonempty
      (UnsignedArgumentExecution model context locals temps memory value) := by
  obtain ⟨converted, cast⟩ := casts value memory range
  exact ⟨{
    converted
    cast
    evaluates :=
      .cons
        (LiteralLowering.evalEmittedIntegerLiteral model context
          locals temps memory value .unsigned)
        cast .nil
  }⟩

/-- Evaluation of the argument list of a generated `lean_cstr_to_nat` call: the string address expression evaluates to a
pointer that converts to itself as `char *`, with `identifier` absent from `locals`. -/
structure CstrArgumentExecution
    (model : ClightSemantics.Model)
    (context : ToClight.Context)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (value : String)
    (identifier : Clight.Ident) : Type where
  pointerValue : model.Value
  localAbsent :
    locals identifier = none
  pointer :
    ClightSemantics.EvalExpr model locals temps memory
      (LiteralStringLowering.clightExpr context value identifier)
      pointerValue
  cast :
    model.cast pointerValue
        (LiteralStringLowering.clightExpr
          context value identifier).typeOf
        (RuntimeHeaderClight.charPointerType context) memory =
      some pointerValue
  evaluates :
    ClightSemantics.EvalExprList model locals temps memory
      [LiteralStringLowering.clightExpr context value identifier]
      [RuntimeHeaderClight.charPointerType context]
      [pointerValue]

/-- The argument of a generated `lean_cstr_to_nat` call evaluates when the string address expression evaluates to a
pointer, `identifier` is absent from `locals`, and the pointer converts to itself as `char *`. -/
theorem cstrArgumentsExecuteOfCast
    {model : ClightSemantics.Model}
    {context : ToClight.Context}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {value : String}
    {identifier : Clight.Ident}
    {pointerValue : model.Value}
    (pointer :
      ClightSemantics.EvalExpr model locals temps memory
        (LiteralStringLowering.clightExpr context value identifier)
        pointerValue)
    (localAbsent :
      locals identifier = none)
    (cast :
      model.cast pointerValue
          (RuntimeHeaderClight.charPointerType context)
          (RuntimeHeaderClight.charPointerType context)
          memory =
        some pointerValue) :
    Nonempty
      (CstrArgumentExecution model context locals temps memory
        value identifier) :=
  ⟨{
    pointerValue
    localAbsent
    pointer
    cast
    evaluates := .cons pointer cast .nil
  }⟩

/-- Evaluation of the argument list of a generated `lean_mk_string_unchecked` call: the string address converts to
itself as `char *`, and the emitted byte size and length literals convert to `size_t`. -/
structure StringArgumentExecution
    (model : ClightSemantics.Model)
    (context : ToClight.Context)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (value : String)
    (identifier : Clight.Ident) : Type where
  pointerValue : model.Value
  byteValue : model.Value
  lengthValue : model.Value
  localAbsent :
    locals identifier = none
  pointer :
    ClightSemantics.EvalExpr model locals temps memory
      (LiteralStringLowering.clightExpr context value identifier)
      pointerValue
  pointerCast :
    model.cast pointerValue
        (LiteralStringLowering.clightExpr
          context value identifier).typeOf
        (RuntimeHeaderClight.charPointerType context) memory =
      some pointerValue
  byteCast :
    model.cast
        (emittedNatLiteralValue model context value.utf8ByteSize)
        (emittedNatLiteralClightExpr
          context value.utf8ByteSize).typeOf
        (InitializationHeaderClight.sizeType context) memory =
      some byteValue
  lengthCast :
    model.cast
        (emittedNatLiteralValue model context value.length)
        (emittedNatLiteralClightExpr context value.length).typeOf
        (InitializationHeaderClight.sizeType context) memory =
      some lengthValue
  evaluates :
    ClightSemantics.EvalExprList model locals temps memory
      [LiteralStringLowering.clightExpr context value identifier,
        emittedNatLiteralClightExpr context value.utf8ByteSize,
        emittedNatLiteralClightExpr context value.length]
      [RuntimeHeaderClight.charPointerType context,
        InitializationHeaderClight.sizeType context,
        InitializationHeaderClight.sizeType context]
      [pointerValue, byteValue, lengthValue]

/-- The arguments of a generated `lean_mk_string_unchecked` call evaluate when the string address expression evaluates
to a pointer that converts to itself as `char *`, `identifier` is absent from `locals`, and the emitted byte size and
length literals convert to `size_t`. -/
theorem stringArgumentsExecuteOfCasts
    {model : ClightSemantics.Model}
    {context : ToClight.Context}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {value : String}
    {identifier : Clight.Ident}
    {pointerValue byteValue lengthValue : model.Value}
    (pointer :
      ClightSemantics.EvalExpr model locals temps memory
        (LiteralStringLowering.clightExpr context value identifier)
        pointerValue)
    (localAbsent :
      locals identifier = none)
    (pointerCast :
      model.cast pointerValue
          (RuntimeHeaderClight.charPointerType context)
          (RuntimeHeaderClight.charPointerType context)
          memory =
        some pointerValue)
    (byteCast :
      model.cast
          (emittedNatLiteralValue model context value.utf8ByteSize)
          (emittedNatLiteralClightExpr
            context value.utf8ByteSize).typeOf
          (InitializationHeaderClight.sizeType context) memory =
        some byteValue)
    (lengthCast :
      model.cast
          (emittedNatLiteralValue model context value.length)
          (emittedNatLiteralClightExpr context value.length).typeOf
          (InitializationHeaderClight.sizeType context) memory =
        some lengthValue) :
    Nonempty
      (StringArgumentExecution model context locals temps memory
        value identifier) :=
  ⟨{
    pointerValue
    byteValue
    lengthValue
    localAbsent
    pointer
    pointerCast
    byteCast
    lengthCast
    evaluates :=
      .cons pointer pointerCast
        (.cons
          (evalEmittedNatLiteral model context locals temps memory
            value.utf8ByteSize)
          byteCast
          (.cons
            (evalEmittedNatLiteral model context locals temps memory
              value.length)
            lengthCast .nil))
  }⟩

end CertiLean.EmitC.LiteralCallExecution

/-!
## Memory-threaded source-stage unsigned-natural calls

This module composes the generated call site with the exact restored
`lean_unsigned_to_nat` execution and the following generated l-value
assignment. The helper's nested frame memories remain explicit.
-/

namespace CertiLean.EmitC.Clight1.LiteralCallExecution

open CertiLean.CompCert.V318
open CertiLean.EmitC

/-- `LiteralCallExecution.UnsignedArgumentExecution` under the Clight1 literal call namespace. -/
abbrev UnsignedArgumentExecution :=
  _root_.CertiLean.EmitC.LiteralCallExecution.UnsignedArgumentExecution

/--
Generated unsigned-natural call followed by its destination
assignment.
-/
structure UnsignedCallAssignmentExecution
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      LiteralRuntimeHeader.BoundaryCertificate
        clightContext runtimeHeader)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (caller : Clight.Function)
    (continuation : ClightSemantics.Continuation model)
    (targetLocals : ClightSemantics.LocalEnvironment model)
    (targetTemps : ClightSemantics.TempEnvironment model)
    (initialMemory calleeMemory callMemory finalMemory : model.Memory)
    (result : Clight.Ident)
    (left : Clight.Expr)
    (value : Nat) : Type where
  target :
    GeneratedMainSimulation.ResolvedGlobalCallTarget model targetLocals
      targetTemps initialMemory header.literalIds.unsignedToNat
      [RuntimeHeaderClight.uint32Type]
      (RuntimeHeaderClight.objectPointerType clightContext)
      Clight.defaultCallingConvention
  targetFunction_eq :
    target.calledFunction =
      .internal
        (LiteralHeader.unsignedToNatFunction
          clightContext header.literalIds)
  arguments :
    UnsignedArgumentExecution model clightContext targetLocals targetTemps
      initialMemory value
  usizeArgumentValue : model.Value
  calleeResultValue : model.Value
  resultValue : model.Value
  convertedValue : model.Value
  body :
    LiteralExecution.UnsignedExecution clightContext model functionEntry
      header.initializationIds header.literalIds arguments.converted
      usizeArgumentValue calleeResultValue resultValue initialMemory
      calleeMemory callMemory
  parameter_ne_first :
    header.literalIds.parameter ≠
      header.literalIds.firstCallTemporary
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

/-- Re-index an unsigned call-and-assignment witness at another continuation. -/
def UnsignedCallAssignmentExecution.rebaseContinuation
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {runtimeHeader : Program.HeaderBoundary}
    {header :
      LiteralRuntimeHeader.BoundaryCertificate
        clightContext runtimeHeader}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {caller : Clight.Function}
    {initialContinuation finalContinuation :
      ClightSemantics.Continuation model}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {initialMemory calleeMemory callMemory finalMemory : model.Memory}
    {result : Clight.Ident}
    {left : Clight.Expr}
    {value : Nat}
    (execution :
      UnsignedCallAssignmentExecution header functionEntry caller
        initialContinuation targetLocals targetTemps initialMemory
        calleeMemory callMemory finalMemory result left value) :
    UnsignedCallAssignmentExecution header functionEntry caller
      finalContinuation targetLocals targetTemps initialMemory calleeMemory
      callMemory finalMemory result left value where
  target := execution.target
  targetFunction_eq := execution.targetFunction_eq
  arguments := execution.arguments
  usizeArgumentValue := execution.usizeArgumentValue
  calleeResultValue := execution.calleeResultValue
  resultValue := execution.resultValue
  convertedValue := execution.convertedValue
  body := execution.body
  parameter_ne_first := execution.parameter_ne_first
  block := execution.block
  offset := execution.offset
  bitfield := execution.bitfield
  evaluateLeft := execution.evaluateLeft
  castResult := execution.castResult
  assignResult := execution.assignResult

/--
Execute the exact generated call and assignment through the restored helper
stack.
-/
theorem UnsignedCallAssignmentExecution.steps
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {runtimeHeader : Program.HeaderBoundary}
    {header :
      LiteralRuntimeHeader.BoundaryCertificate
        clightContext runtimeHeader}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {initialMemory calleeMemory callMemory finalMemory : model.Memory}
    {result : Clight.Ident}
    {left : Clight.Expr}
    {value : Nat}
    (execution :
      UnsignedCallAssignmentExecution header functionEntry caller
        continuation targetLocals targetTemps initialMemory calleeMemory
        callMemory finalMemory result left value) :
    ClightSemantics.Steps model functionEntry
      (.executing caller
        (.sequence
          (.sequence .skip
            (.call (some result)
              (LiteralCallLowering.unsignedFunctionExpression header)
              [_root_.CertiLean.EmitC.LiteralLowering.emittedIntegerLiteralClightExpr
                  clightContext value .unsigned]))
          (.assign left
            (.tempVariable result
              (RuntimeHeaderClight.objectPointerType clightContext))))
        continuation targetLocals targetTemps initialMemory)
      (model.emptyTrace ::
        ([model.emptyTrace, model.emptyTrace, model.emptyTrace] ++
          execution.body.toCallReturn.traces) ++
        [model.emptyTrace, model.emptyTrace])
      (.executing caller .skip continuation targetLocals
        (targetTemps.set result execution.resultValue) finalMemory) := by
  have findFunction :
      model.findFunction execution.target.functionValue =
        some
          (.internal
            (LiteralHeader.unsignedToNatFunction
              clightContext header.literalIds)) := by
    rw [execution.target.findFunction, execution.targetFunction_eq]
  clight_steps [execution.target.classify,
    execution.target.evaluateFunction, execution.arguments.evaluates,
    findFunction,
    LiteralHeader.unsignedToNatFunction_type clightContext
      header.literalIds,
    execution.body.steps execution.parameter_ne_first,
    execution.evaluateLeft, execution.castResult, execution.assignResult]

end CertiLean.EmitC.Clight1.LiteralCallExecution
