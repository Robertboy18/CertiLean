/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Let.Edge
import CertiLean.Simulation.Let.BoxedScalar

/-!
# Concrete boxed-scalar lets

A `let` of a value that lowers to `lean_box(index)` (`Clight1.BoxedScalarValue index`: `◾` at the
index `0`, or a constructor with no runtime field at its constructor index), for every index below
`2 ^ 31`, on the concrete model: the converted literal argument (`boxLiteralArgumentExecution`),
the `lean_box` call and the assignment of its result (`clight1BoxedScalarLetAssignmentOutcome`),
the source, lowering and target witness of the edge (`Clight1BoxedScalarLetExecution`), the
advance of the recursive entry relations through it (`afterBoxedScalarLet`) and the
complete-program edge (`ErasedLetProgramEnvironment.boxedScalarLetEdge`). The target value is the
tagged word `taggedWord index` and the source value is the boxed scalar `.tagged index`.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement

/-- On LP64, the emitted literal `index` below `2 ^ 31` converts to the `size_t` parameter of
`lean_box` as the unsigned 64-bit word `index`. -/
theorem boxLiteralArgumentCast
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (memory : Memory.State)
    {index : Nat}
    (fit : index < 2 ^ 31) :
    (clightModel program runtime).cast
        (emittedNatLiteralValue (clightModel program runtime) LP64ClightContext.context index)
        (emittedNatLiteralClightExpr LP64ClightContext.context index).typeOf
        (InitializationHeaderClight.sizeType LP64ClightContext.context)
        memory =
      some (.long (UInt64.ofNat index)) := by
  rw [emittedNatLiteralValue_lp64 _ _ index rfl (by omega),
    emittedNatLiteralClightExpr_lp64 _ index rfl (by omega)]
  simp [fit, Clight.Expr.typeOf, clightModel, Scalar.cast, classifyCast,
    InitializationHeaderClight.sizeType, LP64ClightContext.context,
    Surface.TargetModel.lp64, ToClight.intType]
  exact Word32.toLong_signed_ofNat fit

/-- The generated argument of `lean_box(index)` for an index below `2 ^ 31`: the converted word
`index`. -/
def boxLiteralArgumentExecution
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (memory : Memory.State)
    {index : Nat}
    (fit : index < 2 ^ 31) :
    BoxExecution.NatArgumentExecution (clightModel program runtime)
      LP64ClightContext.context targetLocals targetTemps memory index where
  converted := .long (UInt64.ofNat index)
  cast := boxLiteralArgumentCast program runtime memory fit
  evaluates :=
    .cons
      (evalEmittedNatLiteral (clightModel program runtime) LP64ClightContext.context
        targetLocals targetTemps memory index)
      (boxLiteralArgumentCast program runtime memory fit) .nil

/-- `lean_box` of the unsigned 64-bit word `index` below `2 ^ 31` is the tagged word of
`index`. -/
theorem boxTaggedWord_ofNat {index : Nat} (fit : index < 2 ^ 31) :
    boxTaggedWord (UInt64.ofNat index) = taggedWord index := by
  have widened := Clight1Literal.widenedUInt32_eq_ofNat (UInt32.ofNat index)
  have toNat : (UInt32.ofNat index).toNat = index :=
    UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)
  rw [toNat] at widened
  rw [← widened, Clight1Literal.boxTaggedWord_widenedUInt32]
  simp [toNat]

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EmitC.Clight1.BoxCallExecution

open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement

/-- The call `lean_box(value)` of the literal `value` followed by the assignment of its result to
the l-value `left`: the resolved target, the converted argument, the helper body, and the
evaluation, conversion and store of the assignment. -/
structure LiteralCallAssignmentExecution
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
    (left : Clight.Expr)
    (value : Nat) : Type where
  /-- The resolved `lean_box` target. -/
  target :
    ResolvedTarget model targetLocals targetTemps initialMemory
      clightContext header
  /-- The converted literal argument. -/
  arguments :
    NatArgumentExecution model clightContext targetLocals targetTemps
      initialMemory value
  /-- The value returned by the helper. -/
  resultValue : model.Value
  /-- The value stored in `left`. -/
  convertedValue : model.Value
  /-- The execution of the helper body. -/
  body :
    BoxExecution.BodyExecution clightContext model functionEntry
      header.ids arguments.converted resultValue initialMemory callMemory
  /-- The block of `left`. -/
  block : model.Block
  /-- The offset of `left`. -/
  offset : model.Offset
  /-- The bitfield of `left`. -/
  bitfield : model.Bitfield
  /-- The evaluation of `left`. -/
  evaluateLeft :
    ClightSemantics.EvalLValue model targetLocals
      (targetTemps.set result resultValue) callMemory
      left block offset bitfield
  /-- The conversion of the result to the type of `left`. -/
  castResult :
    model.cast resultValue
        (RuntimeHeaderClight.objectPointerType clightContext)
        left.typeOf callMemory =
      some convertedValue
  /-- The store of the converted result. -/
  assignResult :
    model.assign left.typeOf callMemory block offset bitfield
      convertedValue finalMemory

/-- Re-index a call-and-assignment witness at an arbitrary continuation. -/
def LiteralCallAssignmentExecution.rebaseContinuation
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
    {value : Nat}
    (execution :
      LiteralCallAssignmentExecution header functionEntry caller
        initialContinuation targetLocals targetTemps initialMemory
        callMemory finalMemory result left value) :
    LiteralCallAssignmentExecution header functionEntry caller finalContinuation
      targetLocals targetTemps initialMemory callMemory finalMemory result
      left value where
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

/-- The statement `left = lean_box(value)` runs from the initial to the final memory and binds the
result temporary. -/
theorem LiteralCallAssignmentExecution.steps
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
    (execution :
      LiteralCallAssignmentExecution header functionEntry caller continuation
        targetLocals targetTemps initialMemory callMemory finalMemory
        result left value) :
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
        (targetTemps.set result execution.resultValue) finalMemory) := by
  have findFunction :
      model.findFunction execution.target.target.functionValue =
        some
          (.internal
            (BoxHeader.boxFunction clightContext header.ids)) := by
    rw [execution.target.target.findFunction, execution.target.calledFunction_eq]
  clight_steps [execution.target.target.classify, execution.target.target.evaluateFunction,
    execution.arguments.evaluates, findFunction,
    BoxHeader.boxFunction_type clightContext header.ids,
    execution.body.steps caller result targetLocals targetTemps
      (.sequence
        (.assign left
          (.tempVariable result
            (RuntimeHeaderClight.objectPointerType clightContext)))
        continuation),
    execution.evaluateLeft, execution.castResult, execution.assignResult]

end CertiLean.EmitC.Clight1.BoxCallExecution

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/--
The call `lean_box(index)` and the assignment of its result to the generated local
`destination` on the concrete model: the memories after the call and after the store, the later
allocation, the call and assignment, and the facts that the call preserves every existing block,
returns `taggedWord index`, advances only the target frontier by one block, and that the final
memory is related to the source state with `fvarId` bound to the boxed scalar `index`.
-/
structure Clight1BoxedScalarAssignmentExecution
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (caller : Clight.Function)
    (continuation :
      ClightSemantics.Continuation (clightModel program runtime))
    (locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (temps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (allocation : BlockAllocation)
    (source : Runtime.State)
    (initialMemory : Memory.State)
    (result : Clight.Ident)
    (destination : ToClight.LocalBinding)
    (fvarId : Lean.FVarId)
    (index : Nat) : Type where
  /-- The memory after the call. -/
  callMemory : Memory.State
  /-- The memory after the store. -/
  finalMemory : Memory.State
  /-- The allocation after the call. -/
  laterAllocation : BlockAllocation
  /-- The call and assignment. -/
  assignment :
    Clight1.BoxCallExecution.LiteralCallAssignmentExecution
      header (Clight1FunctionEntry program runtime)
      caller continuation locals temps initialMemory callMemory
      finalMemory result (ToClight.localExpr destination) index
  /-- The block of the destination. -/
  destinationLookup :
    locals destination.identifier =
      some (assignment.block, destination.type)
  /-- The call preserves every existing block. -/
  callPreservation :
    initialMemory.PreservesExistingBlocks callMemory
  /-- The call returns the tagged word of `index`. -/
  resultValue_eq :
    assignment.resultValue = .long (taggedWord index)
  /-- The later allocation extends the initial one. -/
  allocationExtension :
    allocation.Extends laterAllocation
  /-- The source frontier is unchanged. -/
  sourceFrontier :
    laterAllocation.sourceNext = allocation.sourceNext
  /-- The target frontier advances by one block. -/
  targetFrontier :
    laterAllocation.targetNext =
      FrontendHelpers.positiveSucc allocation.targetNext
  /-- The final memory is related to the source state with `fvarId` bound. -/
  finalRelation :
    GeneratedFunctionStateRelation projectionIds program.composites
      locals laterAllocation
      (source.write fvarId (.tagged index)) finalMemory
  /-- The boxed scalar `index` is related to its tagged word. -/
  valueRelated :
    laterAllocation.ValueRelation (.tagged index) (.long (taggedWord index))

/--
The call `lean_box(index)` for an index below `2 ^ 31` and the assignment of its result to the
generated object local of a `let`: the concrete model runs it from any memory related to the
source state.
-/
theorem clight1BoxedScalarLetAssignmentOutcome
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (caller : Clight.Function)
    (continuation :
      ClightSemantics.Continuation (clightModel program runtime))
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {source : Runtime.State}
    {initialMemory : Memory.State}
    (relation :
      GeneratedFunctionStateRelation projectionIds program.composites
        locals allocation source initialMemory)
    (target :
      Clight1.BoxCallExecution.ResolvedTarget
        (clightModel program runtime) locals temps initialMemory
        LP64ClightContext.context header)
    (result : Clight.Ident)
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration)
    (objectType : Direct.isObjectType declaration.type = true)
    (destinationBlock : Block)
    (destinationLookup :
      locals destination.generatedLocal.binding.identifier =
        some
          (destinationBlock,
            destination.generatedLocal.binding.type))
    {index : Nat}
    (fit : index < 2 ^ 31) :
    Nonempty
      (Clight1BoxedScalarAssignmentExecution program runtime header projectionIds
        caller continuation locals temps allocation source initialMemory result
        destination.generatedLocal.binding declaration.fvarId index) := by
  have destinationType :=
    letObjectDestinationType destination objectType
  have destinationByValue :
      ClightSemantics.ByValueType destination.generatedLocal.binding.type := by
    rw [destinationType]
    exact
      .pointer LP64ClightContext.context.leanObjectType
        Clight.noAttr
  let arguments :=
    boxLiteralArgumentExecution program runtime locals temps initialMemory fit
  obtain ⟨callMemory, ⟨body⟩, callPreservation⟩ :=
    clight1BoxExecution_nonempty program runtime header.ids (UInt64.ofNat index)
      initialMemory
  rw [boxTaggedWord_ofNat fit] at body
  obtain
      ⟨laterAllocation, allocationExtension, sourceFrontier, callRelation⟩ :=
    relation.preserveTarget callPreservation
  have targetFrontier :
      laterAllocation.targetNext =
        FrontendHelpers.positiveSucc allocation.targetNext :=
    calc
      laterAllocation.targetNext = callMemory.nextBlock :=
        callRelation.runtime.targetNext_eq.symm
      _ = FrontendHelpers.positiveSucc initialMemory.nextBlock :=
        clight1BoxExecution_nextBlock
          program runtime header.ids _ _ initialMemory callMemory body
      _ = FrontendHelpers.positiveSucc allocation.targetNext := by
        rw [relation.runtime.targetNext_eq]
  have valueRelated :
      laterAllocation.ValueRelation (.tagged index) (.long (taggedWord index)) := by
    change
      EmbeddedValueRelation laterAllocation.embedding
        (.tagged index) (.long (taggedWord index))
    exact
      ⟨.tagged index (by
        rw [CertiLean.Runtime.smallNatBound_lean64]
        exact Nat.lt_trans fit (Nat.pow_lt_pow_right (by decide) (by decide))), trivial⟩
  have castResult :
      (clightModel program runtime).cast
          (.long (taggedWord index))
          (RuntimeHeaderClight.objectPointerType
            LP64ClightContext.context)
          destination.generatedLocal.binding.type callMemory =
        some (.long (taggedWord index)) := by
    rw [destinationType]
    rfl
  obtain ⟨finalMemory, assignResult⟩ :=
    callRelation.callerLocals.toStoresAvailable.scalar
      (value := .long (taggedWord index)) destinationByValue destinationLookup
  have finalRelation :
      GeneratedFunctionStateRelation projectionIds program.composites
        locals laterAllocation
        (source.write declaration.fvarId (.tagged index)) finalMemory :=
    callRelation.writeAssignLocal destinationLookup declaration.fvarId
      (.tagged index) assignResult
  let assignment :
      Clight1.BoxCallExecution.LiteralCallAssignmentExecution
        header (Clight1FunctionEntry program runtime)
        caller continuation locals temps initialMemory callMemory
        finalMemory result (ToClight.localExpr destination.generatedLocal.binding) index := {
    target := target
    arguments := arguments
    resultValue := .long (taggedWord index)
    convertedValue := .long (taggedWord index)
    body := body
    block := destinationBlock
    offset := (clightModel program runtime).zeroOffset
    bitfield := (clightModel program runtime).fullBitfield
    evaluateLeft := by
      simpa [ToClight.localExpr, destination.generatedLocal.kind] using
        (ClightSemantics.EvalLValue.local
          (temps := temps.set result (.long (taggedWord index)))
          (memory := callMemory)
          destinationLookup)
    castResult := by
      simpa [ToClight.localExpr, destination.generatedLocal.kind, Clight.Expr.typeOf] using
        castResult
    assignResult := by
      simpa [ToClight.localExpr, destination.generatedLocal.kind, Clight.Expr.typeOf,
        clightModel] using assignResult
  }
  exact ⟨{
    callMemory := callMemory
    finalMemory := finalMemory
    laterAllocation := laterAllocation
    assignment := assignment
    destinationLookup := by
      change
        locals destination.generatedLocal.binding.identifier =
          some (destinationBlock, destination.generatedLocal.binding.type)
      exact destinationLookup
    callPreservation := callPreservation
    resultValue_eq := rfl
    allocationExtension := allocationExtension
    sourceFrontier := sourceFrontier
    targetFrontier := targetFrontier
    finalRelation := finalRelation
    valueRelated := valueRelated
  }⟩

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- The source, lowering and target witness of one boxed-scalar `let` edge `x = lean_box(index)`:
the checked lowering, the source step to the boxed scalar `index` in the unchanged state, the
object type of the destination, the initial relation and the call and assignment. -/
structure Clight1BoxedScalarLetExecution
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (primitives : Runtime.Primitives)
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (caller : Clight.Function)
    (continuation :
      ClightSemantics.Continuation (clightModel program runtime))
    (locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (temps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (allocation : BlockAllocation)
    (source : Runtime.State)
    (initialMemory : Memory.State)
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration)
    (fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState
        (RuntimeHeaderClight.objectPointerType
          LP64ClightContext.context))
    (index : Nat) : Type where
  /-- The checked lowering of the `let`. -/
  lowering :
    Clight1.BoxedScalarLetLowering header destination fresh index
  /-- The source step to the boxed scalar `index` in the unchanged state. -/
  sourceEvaluation :
    EvalLet (Runtime.model primitives) source declaration.type
      declaration.value source (.tagged index)
  /-- The destination has an object type. -/
  objectType :
    Direct.isObjectType declaration.type = true
  /-- The initial relation. -/
  initialRelation :
    GeneratedFunctionStateRelation projectionIds program.composites
      locals allocation source initialMemory
  /-- The call and assignment. -/
  targetExecution :
    Clight1BoxedScalarAssignmentExecution program runtime header
      projectionIds caller continuation locals temps allocation source
      initialMemory fresh.identifier destination.generatedLocal.binding
      declaration.fvarId index

/--
The assignment conversion for a boxed-scalar object local leaves the tagged word of the index
unchanged.
-/
theorem Clight1BoxedScalarLetExecution.convertedValue_eq
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {runtimeHeader : Program.HeaderBoundary}
    {header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {caller : Clight.Function}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {source : Runtime.State}
    {initialMemory : Memory.State}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration}
    {fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState
        (RuntimeHeaderClight.objectPointerType
          LP64ClightContext.context)}
    {index : Nat}
    (execution :
      Clight1BoxedScalarLetExecution program runtime primitives
        header projectionIds caller continuation locals temps allocation source
        initialMemory destination fresh index) :
    execution.targetExecution.assignment.convertedValue =
      .long (taggedWord index) := by
  have cast := execution.targetExecution.assignment.castResult
  have destinationType :=
    letObjectDestinationType destination execution.objectType
  rw [execution.targetExecution.resultValue_eq] at cast
  simpa [ToClight.localExpr, destination.generatedLocal.kind,
    Clight.Expr.typeOf, destinationType, clightModel, Scalar.cast,
    classifyCast, RuntimeHeaderClight.objectPointerType,
    InitializationHeaderClight.objectPointerType,
    GeneratedMain.objectPointerType, ToClight.pointerType] using cast.symm

/--
After the exact generated assignment, the newly bound boxed scalar is
readable through its exact generated Clight local.
-/
noncomputable def Clight1BoxedScalarLetExecution.capturedRead
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {runtimeHeader : Program.HeaderBoundary}
    {header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {caller : Clight.Function}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {source : Runtime.State}
    {initialMemory : Memory.State}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration}
    {fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState
        (RuntimeHeaderClight.objectPointerType
          LP64ClightContext.context)}
    {index : Nat}
    (execution :
      Clight1BoxedScalarLetExecution program runtime primitives
        header projectionIds caller continuation locals temps allocation source
        initialMemory destination fresh index) :
    AllocationCapturedLocalRead program runtime directContext fresh.finalState
      locals
      (temps.set fresh.identifier (.long (taggedWord index)))
      execution.targetExecution.laterAllocation
      execution.targetExecution.finalMemory declaration.fvarId
      (.tagged index) := by
  let rebased :=
    LetLocal.rebaseAfterFreshTemporary fresh destination
  have destinationType :=
    letObjectDestinationType destination execution.objectType
  have convertedValue_eq := execution.convertedValue_eq
  have byValue :
      ClightSemantics.ByValueType
        destination.generatedLocal.binding.type := by
    rw [destinationType]
    exact
      .pointer LP64ClightContext.context.leanObjectType
        Clight.noAttr
  have convertedCasted :
      ClightSemantics.CastedValue (clightModel program runtime)
        destination.generatedLocal.binding.type
        execution.targetExecution.assignment.convertedValue :=
    (byValueAssignment program runtime).castedAfterCast
      (by
        simpa [ToClight.localExpr, destination.generatedLocal.kind,
          Clight.Expr.typeOf] using
            execution.targetExecution.assignment.castResult)
  have assignResult :
      (clightModel program runtime).assign
          destination.generatedLocal.binding.type
          execution.targetExecution.callMemory
          execution.targetExecution.assignment.block
          (clightModel program runtime).zeroOffset
          (clightModel program runtime).fullBitfield
          execution.targetExecution.assignment.convertedValue
          execution.targetExecution.finalMemory := by
    have evaluateLeft :
        ClightSemantics.EvalLValue (clightModel program runtime)
          locals
          (temps.set fresh.identifier
            execution.targetExecution.assignment.resultValue)
          execution.targetExecution.callMemory
          (.variable destination.generatedLocal.binding.identifier
            destination.generatedLocal.binding.type)
          execution.targetExecution.assignment.block
          execution.targetExecution.assignment.offset
          execution.targetExecution.assignment.bitfield := by
      simpa [ToClight.localExpr, destination.generatedLocal.kind] using
        execution.targetExecution.assignment.evaluateLeft
    have location :=
      ClightSemantics.EvalLValue.variable_location_of_local
        evaluateLeft execution.targetExecution.destinationLookup
    rcases location with ⟨_, offset_eq, bitfield_eq⟩
    simpa [ToClight.localExpr, destination.generatedLocal.kind,
      Clight.Expr.typeOf, offset_eq, bitfield_eq] using
      execution.targetExecution.assignment.assignResult
  have assignedDereference :=
    (byValueAssignment program runtime).byValueReadback
      byValue convertedCasted assignResult
  rw [convertedValue_eq] at assignedDereference
  exact {
    sourceName := Direct.binderName declaration.binderName
    sourceSurfaceType := rebased.destinationSurfaceType
    sourceBinding := rebased.generatedLocal.binding
    readBlock := execution.targetExecution.assignment.block
    targetValue := .long (taggedWord index)
    argumentEmission := rebased.localEmission
    sourceBindingLookup := rebased.generatedLocal.resolves
    sourceTypeTranslation := rebased.generatedLocal.typeTranslation
    sourceKind := rebased.generatedLocal.kind
    sourceLocalLookup := by
      change
        locals destination.generatedLocal.binding.identifier =
          some
            (execution.targetExecution.assignment.block,
              destination.generatedLocal.binding.type)
      exact execution.targetExecution.destinationLookup
    valueRelated := execution.targetExecution.valueRelated
    targetObjectCasted := by
      intro surfaceType_eq
      rw [convertedValue_eq] at convertedCasted
      simpa [rebased] using convertedCasted
    evaluation := by
      have variableRead :
          ClightSemantics.EvalExpr (clightModel program runtime)
            locals
            (temps.set fresh.identifier (.long (taggedWord index)))
            execution.targetExecution.finalMemory
            (.variable destination.generatedLocal.binding.identifier
              destination.generatedLocal.binding.type)
            (.long (taggedWord index)) :=
        .lvalue
          (.local execution.targetExecution.destinationLookup)
          (by
            simpa only [Clight.Expr.typeOf] using assignedDereference)
      rw [
        LetLocal.rebaseAfterFreshTemporary_binding
          fresh destination]
      simpa [ToClight.localExpr,
        destination.generatedLocal.kind, ToClight.decayArray,
        Clight.Expr.typeOf, destinationType,
        RuntimeHeaderClight.objectPointerType,
        InitializationHeaderClight.objectPointerType,
        GeneratedMain.objectPointerType, ToClight.pointerType] using
          variableRead
  }

/--
The exact boxed-scalar edge preserves every older lexical read and adds the
newly bound local to the child scope.
-/
noncomputable def Clight1BoxedScalarLetExecution.afterCapturedReads
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {runtimeHeader : Program.HeaderBoundary}
    {header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {caller : Clight.Function}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {source : Runtime.State}
    {initialMemory : Memory.State}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration}
    {fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState
        (RuntimeHeaderClight.objectPointerType
          LP64ClightContext.context)}
    {index : Nat}
    (execution :
      Clight1BoxedScalarLetExecution program runtime primitives
        header projectionIds caller continuation locals temps allocation source
        initialMemory destination fresh index)
    (scope : Scope)
    (binderFresh : scope.Fresh declaration.fvarId)
    (variableNamesAccounted :
      VariableNamesAccounted scope)
    (loweringIdentifiers :
      loweringState.SourceIdentifiersAgree LP64ClightContext.context)
    (localNamesInjective :
      LocalNamesInjective directContext)
    (localBlocksInjective : locals.BlocksInjective)
    (reads :
      ScopedCapturedReadBoundary program runtime directContext scope
        loweringState locals temps allocation initialMemory source) :
    ScopedCapturedReadBoundary program runtime directContext
      (scope.addVariable declaration.fvarId) fresh.finalState locals
      (temps.set fresh.identifier (.long (taggedWord index)))
      execution.targetExecution.laterAllocation
      execution.targetExecution.finalMemory
      (source.write declaration.fvarId (.tagged index)) := by
  let readsAfterCall :
      ScopedCapturedReadBoundary program runtime directContext scope
        loweringState locals
        (temps.set fresh.identifier (.long (taggedWord index)))
        execution.targetExecution.laterAllocation
        execution.targetExecution.callMemory source :=
    reads.transport execution.initialRelation.callerLocals
      execution.targetExecution.allocationExtension
      execution.targetExecution.callPreservation
  let readsAfterAssignment :
      ScopedCapturedReadBoundary program runtime directContext scope
        loweringState locals
        (temps.set fresh.identifier (.long (taggedWord index)))
        execution.targetExecution.laterAllocation
        execution.targetExecution.finalMemory source :=
    readsAfterCall.ofDistinctBlockAssignment
      (assignment :=
        execution.targetExecution.assignment.assignResult)
      (by
        intro argumentId argumentValue inScope sourceRead
        let read := readsAfterCall.capture inScope sourceRead
        have argumentUsed :
            scope.used argumentId :=
          variableNamesAccounted argumentId inScope
        have argument_ne :
            argumentId ≠ declaration.fvarId := by
          intro identifier_eq
          subst argumentId
          exact (binderFresh.name_ne argumentUsed) rfl
        have emittedNamesDistinct :
            Direct.binderName declaration.binderName ≠ read.sourceName :=
          localNamesInjective destination.localEmission
            read.argumentEmission (Ne.symm argument_ne)
        have targetIdentifiersDistinct :
            destination.generatedLocal.binding.identifier ≠
              read.sourceBinding.identifier :=
          ToClight.Context.SourceIdentifiersInjective.identifiers_ne
            LP64ClightContext.sourceIdentifiersInjective
            emittedNamesDistinct
            (loweringIdentifiers destination.generatedLocal.resolves)
            (loweringIdentifiers read.sourceBindingLookup)
        intro blocks_eq
        exact targetIdentifiersDistinct
          (localBlocksInjective
            execution.targetExecution.destinationLookup
            read.sourceLocalLookup blocks_eq))
  let rebasedReads :
      ScopedCapturedReadBoundary program runtime directContext scope
        fresh.finalState locals
        (temps.set fresh.identifier (.long (taggedWord index)))
        execution.targetExecution.laterAllocation
        execution.targetExecution.finalMemory source :=
    readsAfterAssignment.rebaseLoweringStatePreserving
      (by
        intro name binding resolution
        simpa [ToClight.FreshTemporaryCertificate.finalState] using
          resolution)
  exact {
    capture := by
      intro argumentId argumentValue inScope sourceRead
      change
        argumentId = declaration.fvarId ∨
          scope.variables argumentId
        at inScope
      by_cases identifier_eq : argumentId = declaration.fvarId
      · subst argumentId
        have argumentValue_eq :
            argumentValue = (.tagged index) := by
          exact Option.some.inj (by
            simpa [Runtime.State.write, Runtime.State.read] using
              sourceRead.symm)
        subst argumentValue
        exact execution.capturedRead
      · have previouslyInScope :
            scope.variables argumentId :=
          inScope.resolve_left identifier_eq
        have argumentUsed :
            scope.used argumentId :=
          variableNamesAccounted argumentId previouslyInScope
        have name_ne :
            argumentId.name ≠ declaration.fvarId.name :=
          binderFresh.name_ne argumentUsed
        have priorRead :
            source.read argumentId = some argumentValue := by
          rw [Runtime.State.read_write_of_name_ne
            source declaration.fvarId argumentId (.tagged index)
            name_ne] at sourceRead
          exact sourceRead
        exact rebasedReads.capture previouslyInScope priorRead
  }


/--
The exact boxed-scalar edge produces a complete world-indexed lexical entry for
its continuation.
-/
theorem
    Clight1BoxedScalarLetExecution.afterLexicalEntry
    {root : Option LexicalRoot}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {runtimeHeader : Program.HeaderBoundary}
    {header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {caller : Clight.Function}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {source : Runtime.State}
    {initialMemory : Memory.State}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {sourceJoins : JoinEnv}
    {destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration}
    {fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState
        (RuntimeHeaderClight.objectPointerType
          LP64ClightContext.context)}
    {index : Nat}
    (execution :
      Clight1BoxedScalarLetExecution program runtime primitives
        header projectionIds caller continuation locals temps allocation source
        initialMemory destination fresh index)
    (entry :
      AllocationLexicalEntry program runtime directContext
        caller.returnType loweringState locals temps allocation initialMemory
        sourceJoins source (.let declaration next) root)
    (loweringIdentifiers :
      loweringState.SourceIdentifiersAgree LP64ClightContext.context)
    (localNamesInjective :
      LocalNamesInjective directContext)
    (localBlocksInjective :
      locals.BlocksInjective) :
    Nonempty
      (AllocationLexicalEntry program runtime directContext
        caller.returnType fresh.finalState locals
        (temps.set fresh.identifier (.long (taggedWord index)))
        execution.targetExecution.laterAllocation
        execution.targetExecution.finalMemory sourceJoins
        (source.write declaration.fvarId (.tagged index)) next root) := by
  have binderFresh :
      entry.scope.Fresh declaration.fvarId := by
    cases entry.ready with
    | letDecl valueReady fresh nextReady =>
        exact fresh
  let rebasedDestination :=
    LetLocal.rebaseAfterFreshTemporary fresh destination
  let childReads :=
    execution.afterCapturedReads entry.scope binderFresh
      entry.variableNamesAccounted loweringIdentifiers localNamesInjective
      localBlocksInjective entry.capturedReads
  exact
    entry.letNext
      (by
        exact
          ToClight.freshTemporary_preserves_locals
            LP64ClightContext.context
            (RuntimeHeaderClight.objectPointerType
              LP64ClightContext.context)
            loweringState fresh.finalState fresh.identifier fresh.lower)
      rebasedDestination childReads

/--
The real emission of a `let` of a value that lowers to `lean_box(index)`
(`Clight1.BoxedScalarValue index`) for an index below `2 ^ 31`, its source step to the boxed scalar
`index` in the unchanged state (`sourceEvaluation`), and the concrete source-stage runtime
assemble into one exact world-indexed edge.
-/
theorem clight1BoxedScalarLetExecution
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (primitives : Runtime.Primitives)
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (caller : Clight.Function)
    (continuation :
      ClightSemantics.Continuation (clightModel program runtime))
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {source : Runtime.State}
    {initialMemory : Memory.State}
    (relation :
      GeneratedFunctionStateRelation projectionIds program.composites
        locals allocation source initialMemory)
    (target :
      Clight1.BoxCallExecution.ResolvedTarget
        (clightModel program runtime) locals temps initialMemory
        LP64ClightContext.context header)
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration)
    (fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState
        (RuntimeHeaderClight.objectPointerType
          LP64ClightContext.context))
    {index : Nat}
    (valueShape : Clight1.BoxedScalarValue index declaration.value)
    (fit : index < 2 ^ 31)
    (sourceEvaluation :
      EvalLet (Runtime.model primitives) source declaration.type
        declaration.value source (.tagged index))
    {surfacePrefix : List Surface.Statement}
    (emission :
      Direct.emitLet directContext declaration = .ok surfacePrefix)
    (compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility directContext
        LP64ClightContext.context)
    (objectType : Direct.isObjectType declaration.type = true)
    (destinationBlock : Block)
    (destinationLookup :
      locals destination.generatedLocal.binding.identifier =
        some
          (destinationBlock,
            destination.generatedLocal.binding.type)) :
    Nonempty
      (Clight1BoxedScalarLetExecution program runtime primitives
        header projectionIds caller continuation locals temps allocation source
        initialMemory destination fresh index) := by
  obtain ⟨lowering⟩ :=
    Clight1.BoxedScalarLetLowering.ofEmission compatibility header
      destination valueShape emission fresh
  obtain ⟨targetExecution⟩ :=
    clight1BoxedScalarLetAssignmentOutcome program runtime header
      projectionIds caller continuation relation target
      fresh.identifier destination objectType destinationBlock
      destinationLookup fit
  exact ⟨{
    lowering := lowering
    sourceEvaluation := sourceEvaluation
    objectType := objectType
    initialRelation := relation
    targetExecution := targetExecution
  }⟩

/-- The exact boxed-scalar statement executes under every continuation. -/
theorem Clight1BoxedScalarLetExecution.targetStepsAt
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {runtimeHeader : Program.HeaderBoundary}
    {header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {caller : Clight.Function}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {source : Runtime.State}
    {initialMemory : Memory.State}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration}
    {fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState
        (RuntimeHeaderClight.objectPointerType
          LP64ClightContext.context)}
    {index : Nat}
    (execution :
      Clight1BoxedScalarLetExecution program runtime primitives
        header projectionIds caller continuation locals temps allocation source
        initialMemory destination fresh index)
    (statementContinuation :
      ClightSemantics.Continuation (clightModel program runtime)) :
    ∃ traces,
      ClightSemantics.Steps
        (clightModel program runtime)
        (Clight1FunctionEntry program runtime)
        (.executing caller
          (Clight1.boxedScalarLetClightStatement
            header destination fresh index)
          statementContinuation locals temps initialMemory)
        traces
        (.executing caller .skip statementContinuation locals
          (temps.set fresh.identifier (.long (taggedWord index)))
          execution.targetExecution.finalMemory) := by
  let assignment :=
    execution.targetExecution.assignment.rebaseContinuation
      (finalContinuation := statementContinuation)
  have steps := assignment.steps
  have resultValue_eq : assignment.resultValue = .long (taggedWord index) :=
    execution.targetExecution.resultValue_eq
  rw [resultValue_eq] at steps
  exact ⟨_, by simpa [Clight1.boxedScalarLetClightStatement] using steps⟩

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

namespace AllocationEntryInvariant

/--
The boxed-scalar execution advances the complete recursive
entry invariant to the let continuation.
-/
theorem afterBoxedScalarLet
    {root : Option LexicalRoot}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {runtimeHeader : Program.HeaderBoundary}
    {header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {caller : Clight.Function}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {sourceState : Runtime.State}
    {initialMemory : Memory.State}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {sourceJoins : JoinEnv}
    {destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration}
    {fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState
        (RuntimeHeaderClight.objectPointerType
          LP64ClightContext.context)}
    {index : Nat}
    (entry :
      AllocationEntryInvariant program runtime projectionIds
        directContext caller loweringState targetLocals targetTemps allocation
        initialMemory sourceJoins sourceState (.let declaration next) root)
    (execution :
      Clight1BoxedScalarLetExecution program runtime primitives
        header projectionIds caller continuation targetLocals targetTemps
        allocation sourceState initialMemory destination fresh index) :
    AllocationEntryInvariant program runtime projectionIds directContext
      caller fresh.finalState targetLocals
      (targetTemps.set fresh.identifier (.long (taggedWord index)))
      execution.targetExecution.laterAllocation
      execution.targetExecution.finalMemory sourceJoins
      (sourceState.write declaration.fvarId (.tagged index)) next root := by
  rcases entry.lexicalEntry with ⟨lexicalEntry⟩
  have childLexicalEntry :=
    execution.afterLexicalEntry lexicalEntry
      entry.localEntry.loweringIdentifiers
      entry.localEntry.localNamesInjective
      entry.localEntry.localBlocksInjective
  exact
    entry.afterTargetStep
      (ToClight.freshTemporary_preserves_locals
        LP64ClightContext.context
        (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)
        loweringState fresh.finalState fresh.identifier fresh.lower)
      execution.targetExecution.finalRelation
      childLexicalEntry
      entry.returnsReady.letDecl_next
      (entry.partialApplicationLocalsReady.mapCurrent
        (fun ⟨ready⟩ => ⟨ready.letDecl_next⟩))

end AllocationEntryInvariant

namespace AllocationEntryRelation

/--
Advance the complete recursive relation through the exact boxed-scalar prefix.

The child lowering and declaration providers are derived from the parent
certificates and the checked singleton lowering retained by the execution.
-/
theorem afterBoxedScalarLet
    {root : Option LexicalRoot}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {runtimeHeader : Program.HeaderBoundary}
    {header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {caller : Clight.Function}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {sourceState : Runtime.State}
    {initialMemory : Memory.State}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {sourceJoins : JoinEnv}
    {destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration}
    {fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState
        (RuntimeHeaderClight.objectPointerType
          LP64ClightContext.context)}
    {index : Nat}
    (entry :
      AllocationEntryRelation program runtime projectionIds directContext
        caller loweringState targetLocals targetTemps allocation initialMemory
        sourceJoins sourceState (.let declaration next) root)
    (notTail :
      Direct.isTailCall directContext (.let declaration next) = false)
    (execution :
      Clight1BoxedScalarLetExecution program runtime primitives
        header projectionIds caller continuation targetLocals targetTemps
        allocation sourceState initialMemory destination fresh index) :
    AllocationEntryRelation program runtime projectionIds directContext
      caller fresh.finalState targetLocals
      (targetTemps.set fresh.identifier (.long (taggedWord index)))
      execution.targetExecution.laterAllocation
      execution.targetExecution.finalMemory sourceJoins
      (sourceState.write declaration.fvarId (.tagged index)) next root := by
  obtain
      ⟨surfacePrefix, childSurface, prefixEmission, childEmission,
        parentEmission⟩ :=
    entry.emissionReady.ordinaryLet notTail
  have prefixShape :
      surfacePrefix =
        [Clight1.boxedScalarLetSurfaceStatement destination
          execution.lowering.indexExpression] :=
    Except.ok.inj
      (prefixEmission.symm.trans execution.lowering.prefixEmission)
  subst surfacePrefix
  have notTailProp :
      ¬Direct.isTailCall directContext (.let declaration next) := by
    simp only [notTail, Bool.false_eq_true, not_false_eq_true]
  let preservesLocal :
      ∀ {name binding},
        ToClight.findLocal? name loweringState.locals = some binding →
          ToClight.findLocal? name fresh.finalState.locals = some binding :=
    fun {name binding} lookup => by
      simpa [ToClight.FreshTemporaryCertificate.finalState] using lookup
  let preservesVariable :
      ∀ {item},
        item ∈ loweringState.variables →
          item ∈ fresh.finalState.variables :=
    fun {item} member => by
      simpa [ToClight.FreshTemporaryCertificate.finalState] using member
  exact {
    invariant := entry.invariant.afterBoxedScalarLet execution
    checkedLowering :=
      entry.checkedLowering.afterPrefix parentEmission childEmission
        execution.lowering.prefixLowering
    declaredLocals :=
      DeclaredLocals.rebaseLoweringState preservesLocal
        preservesVariable
        (DeclaredLocals.letNext entry.declaredLocals notTailProp)
  }

end AllocationEntryRelation

namespace LocatedEntryRelation

/--
Advance a located entry through the exact generated boxed-scalar statement.

The runtime relation evolves to the later allocation world, while the
generated-code occurrence remains in the same enclosing function and
continuation.
-/
theorem afterBoxedScalarLet
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {runtimeHeader : Program.HeaderBoundary}
    {header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {functionStringTable : ToClight.StringTable}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {initialMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    {destination :
      LetLocal directContext LP64ClightContext.context loweringState
        declaration}
    {fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState
        (RuntimeHeaderClight.objectPointerType
          LP64ClightContext.context)}
    {index : Nat}
    (located :
      LocatedEntryRelation program runtime projectionIds
        directContext function functionStringTable functionContinuation
        loweringState targetLocals targetTemps allocation initialMemory sourceJoins
        sourceState (.let declaration next) clightTail root)
    (notTail :
      Direct.isTailCall directContext (.let declaration next) = false)
    (execution :
      Clight1BoxedScalarLetExecution program runtime primitives
        header projectionIds function executionContinuation targetLocals
        targetTemps allocation sourceState initialMemory destination fresh index) :
    LocatedEntryRelation program runtime projectionIds
      directContext function functionStringTable functionContinuation
      fresh.finalState targetLocals
      (targetTemps.set fresh.identifier (.long (taggedWord index)))
      execution.targetExecution.laterAllocation
      execution.targetExecution.finalMemory sourceJoins
      (sourceState.write declaration.fvarId (.tagged index)) next
      clightTail root := by
  obtain
      ⟨surfacePrefix, childSurface, prefixEmission, childEmission,
        parentEmission⟩ :=
    located.entry.emissionReady.ordinaryLet notTail
  have prefixShape :
      surfacePrefix =
        [Clight1.boxedScalarLetSurfaceStatement destination
          execution.lowering.indexExpression] :=
    Except.ok.inj
      (prefixEmission.symm.trans execution.lowering.prefixEmission)
  subst surfacePrefix
  rcases located.codeRegion with ⟨⟨regionContinuation, region⟩⟩
  have childJoinEmission :
      Direct.emitJoinPoints directContext next =
        .ok region.joinLowering.surfaceStatements := by
    simpa only [Direct.emitJoinPoints] using region.joinLowering.emission
  have prefixLabelsEmpty :
      Clight.StatementList.declaredLabels
        [Clight1.boxedScalarLetClightStatement header destination fresh index] =
          [] := by
    simp [Clight.StatementList.declaredLabels,
      Clight.Statement.declaredLabels,
      Clight1.boxedScalarLetClightStatement]
  rcases
      region.afterPrefix parentEmission childEmission childJoinEmission
        execution.lowering.prefixLowering prefixLabelsEmpty with
    ⟨childRegion⟩
  exact {
    entry := located.entry.afterBoxedScalarLet notTail execution
    codeRegion := ⟨⟨regionContinuation, childRegion⟩⟩
  }

end LocatedEntryRelation

end CertiLean.CompCert.V318.Concrete.Runtime

/-!
## Boxed-scalar edges

The located edge of a non-tail boxed-scalar `let`, and its complete-program form, whose target
compatibility and `lean_box` resolution come from the generated program
(`ErasedLetProgramEnvironment`).
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

namespace LocatedEntryRelation

/-- A constructor `let` evaluates by the constructor allocation of the runtime model. -/
theorem evalLet_constructor_allocation
    {rt : RuntimeModel}
    {state state' : rt.State}
    {type : Expr}
    {info : CtorInfo}
    {arguments : Array (Arg .impure)}
    {result : rt.Value}
    (step : EvalLet rt state type (.ctor info arguments) state' result) :
    ∃ fields, rt.allocCtor info fields state state' result := by
  cases step with
  | constructor _ allocation => exact ⟨_, allocation⟩

/--
A `let` of a value that lowers to `lean_box(index)` (`Clight1.BoxedScalarValue index`) leaves the
state unchanged and yields the boxed scalar `index`: for a constructor with no runtime field, the
allocation is the boxed scalar of its index (`Runtime.ConstructorAllocation.scalar_iff`).
-/
theorem _root_.CertiLean.EmitC.Clight1.BoxedScalarValue.evalLet_result
    {primitives : Runtime.Primitives}
    {state state' : Runtime.State}
    {type : Expr}
    {index : Nat}
    {value : LetValue .impure}
    {result : Runtime.Value}
    (valueShape : Clight1.BoxedScalarValue index value)
    (step : EvalLet (Runtime.model primitives) state type value state' result) :
    state' = state ∧ result = .tagged index := by
  cases valueShape with
  | erased => exact evalLet_erased_result step
  | @constructor info arguments scalar =>
      obtain ⟨_, allocation⟩ := evalLet_constructor_allocation step
      obtain ⟨size, usize, ssize⟩ := scalar
      have isScalar : info.isScalar = true := by
        simp [CtorInfo.isScalar, CtorInfo.isRef, size, usize, ssize]
      exact (Runtime.ConstructorAllocation.scalar_iff isScalar).mp allocation

/-- The destination of a `let` of a value that lowers to `lean_box(index)` at an object type has
the representation `LetResultTypeReady`. -/
theorem _root_.CertiLean.EmitC.Clight1.BoxedScalarValue.letResultTypeReady
    {type : Expr}
    {index : Nat}
    {value : LetValue .impure}
    (valueShape : Clight1.BoxedScalarValue index value)
    (objectType : Direct.isObjectType type = true) :
    LetResultTypeReady type value := by
  cases valueShape <;> exact objectType

end LocatedEntryRelation

/--
All source, lowering, target-execution, and recursive-entry witnesses for one
non-tail boxed-scalar `let` edge `x = lean_box(index)`.
-/
structure BoxedScalarLetEdge
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (primitives : Runtime.Primitives)
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (directContext : Direct.Context)
    (function : Clight.Function)
    (functionStringTable : ToClight.StringTable)
    (functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime))
    (loweringState : ToClight.State)
    (targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (allocation : BlockAllocation)
    (initialMemory : Memory.State)
    (sourceJoins : JoinEnv)
    (sourceState : Runtime.State)
    (declaration : LetDecl .impure)
    (next : Code .impure)
    (clightTail : List Clight.Statement)
    (index : Nat)
    (root : Option LexicalRoot := none) : Type where
  /-- The generated destination local. -/
  destination :
    LetLocal directContext LP64ClightContext.context loweringState
      declaration
  /-- The fresh result temporary. -/
  fresh :
    ToClight.FreshTemporaryCertificate LP64ClightContext.context
      loweringState
      (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)
  /-- The source, lowering and target execution. -/
  execution :
    Clight1BoxedScalarLetExecution program runtime primitives header
      projectionIds function executionContinuation targetLocals targetTemps
      allocation sourceState initialMemory destination fresh index
  /-- The located entry of the continuation. -/
  child :
    LocatedEntryRelation program runtime projectionIds
      directContext function functionStringTable functionContinuation
      fresh.finalState targetLocals
      (targetTemps.set fresh.identifier (.long (taggedWord index)))
      execution.targetExecution.laterAllocation
      execution.targetExecution.finalMemory sourceJoins
      (sourceState.write declaration.fvarId (.tagged index)) next
      clightTail root

namespace BoxedScalarLetEdge

/--
Construct the complete world-indexed edge of a `let` of a value that lowers to `lean_box(index)`
(`Clight1.BoxedScalarValue index`) for an index below `2 ^ 31`, whose source step yields the
boxed scalar `index` in the unchanged state (`sourceEvaluation`), from the exact located entry
and the two translation-unit facts used by literal lowering and global call resolution.
-/
theorem ofLocatedEntry
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (primitives : Runtime.Primitives)
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    {directContext : Direct.Context}
    {function : Clight.Function}
    {functionStringTable : ToClight.StringTable}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {initialMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (located :
      LocatedEntryRelation program runtime projectionIds
        directContext function functionStringTable functionContinuation
        loweringState targetLocals targetTemps allocation initialMemory sourceJoins
        sourceState (.let declaration next) clightTail root)
    {index : Nat}
    (valueShape : Clight1.BoxedScalarValue index declaration.value)
    (fit : index < 2 ^ 31)
    (sourceEvaluation :
      EvalLet (Runtime.model primitives) sourceState declaration.type
        declaration.value sourceState (.tagged index))
    (objectType : Direct.isObjectType declaration.type = true)
    (notTail :
      Direct.isTailCall directContext (.let declaration next) = false)
    (compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility directContext
        LP64ClightContext.context)
    (target :
      Clight1.BoxCallExecution.ResolvedTarget
        (clightModel program runtime) targetLocals targetTemps initialMemory
        LP64ClightContext.context header) :
    Nonempty
      (BoxedScalarLetEdge program runtime primitives header
        projectionIds directContext function functionStringTable
        functionContinuation executionContinuation loweringState targetLocals
        targetTemps allocation initialMemory sourceJoins sourceState declaration
        next clightTail index root) := by
  rcases located.entry.leadingLetLocal notTail with ⟨destination⟩
  obtain ⟨destinationBlock, destinationLookup⟩ :=
    located.letTargetLookup destination
  let fresh :=
    LP64ClightContext.freshIdentifierSupply.certificate loweringState
      (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)
  obtain
      ⟨surfacePrefix, _, prefixEmission, _, _⟩ :=
    located.entry.emissionReady.ordinaryLet notTail
  rcases
      clight1BoxedScalarLetExecution program runtime primitives
        header projectionIds function executionContinuation
        located.entry.invariant.state target destination fresh
        valueShape fit sourceEvaluation prefixEmission compatibility objectType destinationBlock
        destinationLookup with
    ⟨execution⟩
  exact ⟨{
    destination
    fresh
    execution
    child := located.afterBoxedScalarLet notTail execution
  }⟩

end BoxedScalarLetEdge

namespace ErasedLetProgramEnvironment

/--
Construct a complete edge of a `let` of a value that lowers to `lean_box(index)`
(`Clight1.BoxedScalarValue index`) for an index below `2 ^ 31`, whose source step yields the
boxed scalar `index` in the unchanged state (`sourceEvaluation`), with target compatibility and
global call resolution derived from the exact complete generated program.
-/
theorem boxedScalarLetEdge
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {function : Clight.Function}
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    {functionStringTable : ToClight.StringTable}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {initialMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (located :
      LocatedEntryRelation program runtime projectionIds
        directContext function functionStringTable functionContinuation
        loweringState targetLocals targetTemps allocation initialMemory sourceJoins
        sourceState (.let declaration next) clightTail root)
    {index : Nat}
    (valueShape : Clight1.BoxedScalarValue index declaration.value)
    (fit : index < 2 ^ 31)
    (sourceEvaluation :
      EvalLet (Runtime.model primitives) sourceState declaration.type
        declaration.value sourceState (.tagged index))
    (objectType : Direct.isObjectType declaration.type = true)
    (notTail :
      Direct.isTailCall directContext (.let declaration next) = false) :
    Nonempty
      (BoxedScalarLetEdge program runtime primitives header
        projectionIds directContext function functionStringTable
        functionContinuation executionContinuation loweringState targetLocals
        targetTemps allocation initialMemory sourceJoins sourceState declaration
        next clightTail index root) := by
  have compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility directContext
        LP64ClightContext.context :=
    programNatLiteralTargetCompatibilityAtDeclaration certified
      environment.directContext_eq rfl
  let target :=
    environment.resolvedTarget header located
  exact
    BoxedScalarLetEdge.ofLocatedEntry program runtime primitives
      header projectionIds located valueShape fit sourceEvaluation objectType notTail
      compatibility target

end ErasedLetProgramEnvironment

end CertiLean.CompCert.V318.Concrete.Runtime
