/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Data.LetCall

/-!
# A `let` that calls a runtime function and assigns its result

The emitter lowers a `let y := …` whose value is computed by a function of `lean.h` to

    { ; t = f(arguments); } y = t;

with a fresh temporary `t`. The boxes, the unboxes, the projections, the reads of the scalar fields
and the exclusiveness test have this form.

* `GeneratedFunctionStateRelation.callAssignment`: when the call of `f` returns to the caller in a
  memory that is related to the evaluated source state, and the result converts at the type of `y` to
  a value related to the source result, the statement runs to `skip`, and there is the
  `LetCallOutcome` of the `let`.
* `GeneratedFunctionStateRelation.readAssignment`: the case of a function that keeps every existing
  block, where the source state stays the same.

Both hold for every program, every runtime, and every function `f`, internal or external.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete

/-- A value that is canonical for the C type `type` converts to itself at this type, in every
memory. -/
theorem Scalar.CanonicalFor.cast_eq {program : CheckedProgram} {runtime : Runtime.Interface}
    {type : Clight.CType} {value : Value} (canonical : Scalar.CanonicalFor type value)
    (memory : Memory.State) :
    (clightModel program runtime).cast value type type memory = some value :=
  Scalar.cast_canonical (Memory.scalarContext program.composites) canonical

namespace Runtime.GeneratedFunctionStateRelation

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

variable
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers}
  {caller : Clight.Function}
  {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
  {temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
  {allocation laterAllocation : BlockAllocation}
  {source evaluated : CertiLean.Runtime.State}
  {memory calleeMemory : Memory.State}
  {functionExpression : Clight.Expr} {arguments : List Clight.Expr}
  {argumentTypes : List Clight.CType} {resultType : Clight.CType}
  {argumentValues : List Value} {calledFunction : Clight.Fundef}
  {temporaryId : Clight.Ident} {temporary converted : Value}
  {directContext : Direct.Context} {loweringState : ToClight.State}
  {declaration : LetDecl .impure}
  {destinationBlock : Block}
  {value : SourceValue}

/-- **A call of a runtime function, and the assignment of its result to the destination local.** The
call `call` of the caller returns in `calleeMemory` with the result `temporary` (`returns`), where
the evaluated source state `evaluated` is related (`laterRelation`), the blocks of the caller's
locals are kept (`frame`) and the source locals read the same (`reads`). The result converts at the
type of the destination to `converted` (`converts`), which is related to the source result `value`.
Then the generated statement `{ ; t = f(arguments); } y = t;` runs to `skip`, with `t` holding
`temporary`, and there is a `LetCallOutcome` with the call memory `calleeMemory` and the assigned
value `converted`. -/
theorem callAssignment
    (relation :
      GeneratedFunctionStateRelation projectionIds program.composites locals allocation source
        memory)
    (call :
      ClightSemantics.CallResolution (clightModel program runtime) locals temps memory
        functionExpression arguments argumentTypes resultType Clight.defaultCallingConvention
        argumentValues calledFunction)
    (returns :
      ∀ continuation : ClightSemantics.Continuation (clightModel program runtime), ∃ traces,
        ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.calling calledFunction argumentValues
            (.call (some temporaryId) caller locals temps continuation) memory)
          traces
          (.executing caller .skip continuation locals (temps.set temporaryId temporary)
            calleeMemory))
    (extension : allocation.Extends laterAllocation)
    (laterRelation :
      GeneratedFunctionStateRelation projectionIds program.composites locals laterAllocation
        evaluated calleeMemory)
    (frame : memory.PreservesReservedBlocks (LocalBlock locals) calleeMemory)
    (reads : ∀ fvarId, evaluated.read fvarId = source.read fvarId)
    (destination :
      LetLocal directContext LP64ClightContext.context loweringState declaration)
    (destinationLookup :
      locals destination.generatedLocal.binding.identifier =
        some (destinationBlock, destination.generatedLocal.binding.type))
    (byValue : ClightSemantics.ByValueType destination.generatedLocal.binding.type)
    (converts :
      ∀ castMemory,
        (clightModel program runtime).cast temporary resultType
            destination.generatedLocal.binding.type castMemory =
          some converted)
    (related : laterAllocation.ValueRelation value converted) :
    ∃ outcome :
        LetCallOutcome program runtime projectionIds locals allocation source evaluated memory
          destination value,
      outcome.callMemory = calleeMemory ∧ outcome.resultValue = converted ∧
      ∀ continuation : ClightSemantics.Continuation (clightModel program runtime), ∃ traces,
        ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.executing caller
            (.sequence
              (.sequence .skip (.call (some temporaryId) functionExpression arguments))
              (.assign (ToClight.localExpr destination.generatedLocal.binding)
                (.tempVariable temporaryId resultType)))
            continuation locals temps memory)
          traces
          (.executing caller .skip continuation locals (temps.set temporaryId temporary)
            outcome.finalMemory) := by
  obtain ⟨finalMemory, assignResult⟩ :=
    laterRelation.callerLocals.toStoresAvailable.scalar (value := converted) byValue
      destinationLookup
  have assignment :
      Memory.assign program.composites destination.generatedLocal.binding.type calleeMemory
        destinationBlock (clightModel program runtime).zeroOffset
        (clightModel program runtime).fullBitfield converted finalMemory := by
    simpa [clightModel] using assignResult
  have destinationExprType :
      (ToClight.localExpr destination.generatedLocal.binding).typeOf =
        destination.generatedLocal.binding.type := by
    rw [ToClight.localExpr, destination.generatedLocal.kind]
    rfl
  refine ⟨{
      resultValue := converted
      laterAllocation
      callMemory := calleeMemory
      finalMemory
      block := destinationBlock
      initialRelation := relation
      allocationExtension := extension
      frame
      destinationLookup
      assignment
      valueRelated := related
      byValue
      casted := fun castMemory =>
        Scalar.cast_idempotent (Memory.scalarContext program.composites) (converts castMemory)
      evaluatedRead_eq := reads
      finalRelation :=
        laterRelation.writeAssignLocal destinationLookup declaration.fvarId value assignment },
    rfl, rfl, fun continuation => ?_⟩
  obtain ⟨_, calleeSteps⟩ := returns
    (.sequence
      (.assign (ToClight.localExpr destination.generatedLocal.binding)
        (.tempVariable temporaryId resultType))
      continuation)
  exact ⟨_, ClightSemantics.Steps.sequence_skip_resolved_call_result_assign call calleeSteps
    (by
      simpa [ToClight.localExpr, destination.generatedLocal.kind] using
        (ClightSemantics.EvalLValue.local (temps := temps.set temporaryId temporary)
          (memory := calleeMemory) destinationLookup))
    (by rw [destinationExprType]; exact converts calleeMemory)
    (by rw [destinationExprType]; exact assignment)⟩

/-- **A call of a runtime function that keeps every existing block, and the assignment of its
result.** The case of `callAssignment` where the source state stays the same: a read of the heap. -/
theorem readAssignment
    (relation :
      GeneratedFunctionStateRelation projectionIds program.composites locals allocation source
        memory)
    (call :
      ClightSemantics.CallResolution (clightModel program runtime) locals temps memory
        functionExpression arguments argumentTypes resultType Clight.defaultCallingConvention
        argumentValues calledFunction)
    (returns :
      ∀ continuation : ClightSemantics.Continuation (clightModel program runtime), ∃ traces,
        ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.calling calledFunction argumentValues
            (.call (some temporaryId) caller locals temps continuation) memory)
          traces
          (.executing caller .skip continuation locals (temps.set temporaryId temporary)
            calleeMemory))
    (preservation : memory.PreservesExistingBlocks calleeMemory)
    (destination :
      LetLocal directContext LP64ClightContext.context loweringState declaration)
    (destinationLookup :
      locals destination.generatedLocal.binding.identifier =
        some (destinationBlock, destination.generatedLocal.binding.type))
    (byValue : ClightSemantics.ByValueType destination.generatedLocal.binding.type)
    (converts :
      ∀ castMemory,
        (clightModel program runtime).cast temporary resultType
            destination.generatedLocal.binding.type castMemory =
          some converted)
    (related : allocation.ValueRelation value converted) :
    ∃ outcome :
        LetCallOutcome program runtime projectionIds locals allocation source source memory
          destination value,
      memory.PreservesExistingBlocks outcome.callMemory ∧ outcome.resultValue = converted ∧
      ∀ continuation : ClightSemantics.Continuation (clightModel program runtime), ∃ traces,
        ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.executing caller
            (.sequence
              (.sequence .skip (.call (some temporaryId) functionExpression arguments))
              (.assign (ToClight.localExpr destination.generatedLocal.binding)
                (.tempVariable temporaryId resultType)))
            continuation locals temps memory)
          traces
          (.executing caller .skip continuation locals (temps.set temporaryId temporary)
            outcome.finalMemory) := by
  obtain ⟨_, extension, _, laterRelation⟩ := relation.preserveTarget preservation
  obtain ⟨outcome, call_eq, result_eq, steps⟩ :=
    relation.callAssignment call returns extension laterRelation
      (preservation.preservesReservedBlocks
        fun _ ⟨_, _, lookup⟩ => relation.callerLocals.blockValid lookup)
      (fun _ => rfl) destination destinationLookup byValue converts
      (BlockAllocation.ValueRelation.transport extension related)
  exact ⟨outcome, call_eq ▸ preservation, result_eq, steps⟩

end Runtime.GeneratedFunctionStateRelation

end CertiLean.CompCert.V318.Concrete
