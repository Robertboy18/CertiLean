/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Let.ObjectLiteral

/-!
# Call-valued literal lets on the concrete model

A call-valued literal let lowers to `literalCallClightStatement`: one external
call into a fresh `lean_object *` temporary, then the assignment of that
temporary to the generated let local. `ObjectCallAssignment.execute` runs this
statement for every external function, argument list, runtime layer and
program, from the resolved call, the external step, the source/target relation
after the call and a frame baseline at the call memory. It returns the
assignment, the steps under every statement continuation, the relation after
the source write and the frame baseline after the assignment. The decimal
natural (`lean_cstr_to_nat`) and string (`lean_mk_string_unchecked`) lets use it.

`LiteralCallAssignment` is the whole result of such a let at a resolved call:
the call memory, the assignment, the steps, the successor allocation, the
relation and the frame. The string and decimal natural assignment executions
extend it.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/--
Result of one generated call-valued literal let after its external call: the
assignment of the call result `resultValue` from `callMemory` into the
destination local's block, the Clight steps of the whole statement from
`initialMemory` under every statement continuation, the relation after the
source write of `sourceValue`, and the frame baseline after the assignment.
-/
structure ObjectCallAssignment
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (caller : Clight.Function)
    (locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (temps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (allocation : BlockAllocation)
    (evaluatedState : Runtime.State)
    (initialMemory callMemory : Memory.State)
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext clightContext loweringState declaration)
    (functionExpression : Clight.Expr)
    (arguments : List Clight.Expr)
    {temporaryState : ToClight.State}
    (fresh :
      ToClight.FreshTemporaryCertificate clightContext temporaryState
        (RuntimeHeaderClight.objectPointerType clightContext))
    (trace : runtime.Trace)
    (block : Block)
    (resultValue : Value)
    (sourceValue : Runtime.Value) : Type where
  finalMemory : Memory.State
  assignment :
    Memory.assign program.composites
      destination.generatedLocal.binding.type callMemory block
      (clightModel program runtime).zeroOffset
      (clightModel program runtime).fullBitfield
      resultValue finalMemory
  targetSteps :
    ∀ statementContinuation :
        ClightSemantics.Continuation (clightModel program runtime),
      ClightSemantics.Steps (clightModel program runtime)
        (Clight1FunctionEntry program runtime)
        (.executing caller
          (literalCallClightStatement destination functionExpression
            arguments fresh)
          statementContinuation locals temps initialMemory)
        [(clightModel program runtime).emptyTrace,
          (clightModel program runtime).emptyTrace,
          (clightModel program runtime).emptyTrace,
          (clightModel program runtime).emptyTrace,
          trace,
          (clightModel program runtime).emptyTrace,
          (clightModel program runtime).emptyTrace,
          (clightModel program runtime).emptyTrace]
        (.executing caller .skip statementContinuation locals
          (temps.set fresh.identifier resultValue) finalMemory)
  finalRelation :
    GeneratedFunctionStateRelation projectionIds program.composites
      locals allocation
      (evaluatedState.write declaration.fvarId sourceValue) finalMemory
  finalFrame :
    Global.ProgramLocalFrameBaseline program runtime locals finalMemory

namespace ObjectCallAssignment

/--
A resolved external call returning an object pointer related to an object
source value, followed by the assignment of that pointer to a variable-kind
`lean_object *` let local, executes `literalCallClightStatement` and preserves
the source/target relation and the frame baseline, for every external function,
argument list, runtime layer and program.
-/
theorem execute
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {caller : Clight.Function}
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {evaluatedState : Runtime.State}
    {initialMemory callMemory : Memory.State}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {destination :
      LetLocal directContext clightContext loweringState declaration}
    {functionExpression : Clight.Expr}
    {arguments : List Clight.Expr}
    {argumentTypes : List Clight.CType}
    {argumentValues : List Value}
    {external : Clight.ExternalFunction}
    {temporaryState : ToClight.State}
    {fresh :
      ToClight.FreshTemporaryCertificate clightContext temporaryState
        (RuntimeHeaderClight.objectPointerType clightContext)}
    {trace : runtime.Trace}
    {block : Block}
    {resultValue : Value}
    {sourceValue : Runtime.Value}
    (call :
      ClightSemantics.CallResolution (clightModel program runtime)
        locals temps initialMemory functionExpression arguments
        argumentTypes (RuntimeHeaderClight.objectPointerType clightContext)
        Clight.defaultCallingConvention argumentValues
        (.external external argumentTypes
          (RuntimeHeaderClight.objectPointerType clightContext)
          Clight.defaultCallingConvention))
    (externalCall :
      runtime.externalCall external argumentValues initialMemory trace
        resultValue callMemory)
    (relation :
      GeneratedFunctionStateRelation projectionIds program.composites
        locals allocation evaluatedState callMemory)
    (valueRelated : allocation.ValueRelation sourceValue resultValue)
    (sourceValueObject : Runtime.Value.IsObject sourceValue)
    (frame :
      Global.ProgramLocalFrameBaseline program runtime locals callMemory)
    (destinationKind :
      destination.generatedLocal.binding.kind = .variable)
    (destinationType :
      destination.generatedLocal.binding.type =
        RuntimeHeaderClight.objectPointerType clightContext)
    (destinationLookup :
      locals destination.generatedLocal.binding.identifier =
        some (block, destination.generatedLocal.binding.type)) :
    Nonempty
      (ObjectCallAssignment program runtime projectionIds caller locals
        temps allocation evaluatedState initialMemory callMemory
        destination functionExpression arguments fresh trace block
        resultValue sourceValue) := by
  have destinationByValue :
      ClightSemantics.ByValueType
        destination.generatedLocal.binding.type := by
    rw [destinationType]
    exact .pointer _ _
  obtain ⟨finalMemory, assignResult⟩ :=
    relation.callerLocals.toStoresAvailable.scalar
      (value := resultValue) destinationByValue destinationLookup
  have assignment :
      Memory.assign program.composites
        destination.generatedLocal.binding.type callMemory block
        (clightModel program runtime).zeroOffset
        (clightModel program runtime).fullBitfield
        resultValue finalMemory := by
    simpa [clightModel] using assignResult
  have canonical :
      Scalar.CanonicalFor
        (RuntimeHeaderClight.objectPointerType clightContext)
        resultValue :=
    valueRelated.canonicalFor_objectPointer sourceValueObject _ _
  have castResult :
      (clightModel program runtime).cast resultValue
          (RuntimeHeaderClight.objectPointerType clightContext)
          destination.generatedLocal.binding.type callMemory =
        some resultValue := by
    rw [destinationType]
    simpa [clightModel] using
      (Scalar.cast_canonical
        (Memory.scalarContext program.composites) canonical)
  have destinationExprType :
      (ToClight.localExpr
        destination.generatedLocal.binding).typeOf =
        destination.generatedLocal.binding.type := by
    rw [ToClight.localExpr, destinationKind]
    rfl
  refine ⟨{
    finalMemory := finalMemory
    assignment := assignment
    targetSteps := ?_
    finalRelation :=
      relation.writeAssignLocal destinationLookup declaration.fvarId
        sourceValue assignment
    finalFrame := frame.assignLocal destinationLookup assignment
  }⟩
  intro statementContinuation
  simpa [literalCallClightStatement] using
    ClightSemantics.Steps.sequence_skip_external_call_result_assign
      (function := caller) (result := fresh.identifier)
      (left := ToClight.localExpr destination.generatedLocal.binding)
      (continuation := statementContinuation)
      (memory' := callMemory) (memory'' := finalMemory)
      (resultValue := resultValue) (converted := resultValue)
      (trace := trace) (block := block)
      (offset := (clightModel program runtime).zeroOffset)
      (bitfield := (clightModel program runtime).fullBitfield)
      call externalCall
      (by
        simpa [ToClight.localExpr, destinationKind] using
          (ClightSemantics.EvalLValue.local
            (temps := temps.set fresh.identifier resultValue)
            (memory := callMemory) destinationLookup))
      (by
        rw [destinationExprType]
        exact castResult)
      (by
        simpa [ToClight.localExpr, destinationKind,
          Clight.Expr.typeOf, clightModel] using assignResult)

end ObjectCallAssignment

/--
Concrete execution of one generated call-valued literal let after its call has
been resolved: the destination local's block, the memory `callMemory` after the
call of `callFunction` on `callArguments`, the assignment of the call result
`resultValue` into that block, the Clight steps of the whole statement from
`initialMemory` under every statement continuation (the external call emits
`trace`), the successor allocation `laterAllocation` relating `sourceValue` to
`resultValue`, the relation after the source write and the frame baseline after
the assignment. It holds for every runtime layer, external function, argument
list and program; the string (`lean_mk_string_unchecked`) and decimal natural
(`lean_cstr_to_nat`) lets extend it with their own call target, arguments and
runtime outcome.
-/
structure LiteralCallAssignment
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (caller : Clight.Function)
    (locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (temps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (allocation : BlockAllocation)
    (evaluatedState : Runtime.State)
    (initialMemory : Memory.State)
    {directContext : Direct.Context}
    {loweringState temporaryState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration)
    (fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        temporaryState
        (RuntimeHeaderClight.objectPointerType
          LP64ClightContext.context))
    (callFunction : Clight.Expr)
    (callArguments : List Clight.Expr)
    (trace : runtime.Trace)
    (sourceValue : Runtime.Value) : Type where
  block : Block
  callMemory : Memory.State
  finalMemory : Memory.State
  laterAllocation : BlockAllocation
  resultValue : Value
  destinationLookup :
    locals destination.generatedLocal.binding.identifier =
      some (block, destination.generatedLocal.binding.type)
  assignment :
    Memory.assign program.composites
      destination.generatedLocal.binding.type callMemory block
      (clightModel program runtime).zeroOffset
      (clightModel program runtime).fullBitfield
      resultValue finalMemory
  targetSteps :
    ∀ statementContinuation :
        ClightSemantics.Continuation (clightModel program runtime),
      ClightSemantics.Steps (clightModel program runtime)
        (Clight1FunctionEntry program runtime)
        (.executing caller
          (literalCallClightStatement destination callFunction
            callArguments fresh)
          statementContinuation locals temps initialMemory)
        [(clightModel program runtime).emptyTrace,
          (clightModel program runtime).emptyTrace,
          (clightModel program runtime).emptyTrace,
          (clightModel program runtime).emptyTrace,
          trace,
          (clightModel program runtime).emptyTrace,
          (clightModel program runtime).emptyTrace,
          (clightModel program runtime).emptyTrace]
        (.executing caller .skip statementContinuation locals
          (temps.set fresh.identifier resultValue) finalMemory)
  allocationExtension :
    allocation.Extends laterAllocation
  finalRelation :
    GeneratedFunctionStateRelation projectionIds program.composites
      locals laterAllocation
      (evaluatedState.write declaration.fvarId sourceValue) finalMemory
  valueRelated :
    laterAllocation.ValueRelation sourceValue resultValue
  finalFrame :
    Global.ProgramLocalFrameBaseline program runtime locals finalMemory

end CertiLean.CompCert.V318.Concrete.Runtime
