/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Inline
import CertiLean.Simulation.Concrete.Lexical
import CertiLean.Simulation.Let.Nat

/-!
# Concrete small naturals

The source-stage `lean_unsigned_to_nat` assignment, the exact execution of a small
natural literal, and the recursive entry after it.
-/

/-!
## World-indexed source-stage natural assignments

This module composes the exact Clight1 execution of
`lean_unsigned_to_nat(value)` with the generated assignment of its result to a
local. The nested helper frames may advance the concrete allocation
frontier, while the immediate natural leaves the source heap frontier fixed.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- The helper's concrete tagged result is the world relation's tagged word. -/
private theorem taggedWord_toNat_ofNat
    {value : Nat}
    (range : value < UInt32.size) :
    taggedWord (UInt32.ofNat value).toNat =
      taggedWord value := by
  have fit : value < 4294967296 := by
    simpa [UInt32.size] using range
  simp [taggedWord,
    Nat.mod_eq_of_lt fit]

/--
Witness for one generated small-natural helper call followed by
assignment to a generated local.
-/
structure Clight1NaturalAssignmentExecution
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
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
    (value : Nat) : Type where
  calleeMemory : Memory.State
  callMemory : Memory.State
  finalMemory : Memory.State
  laterAllocation : BlockAllocation
  assignment :
    Clight1.LiteralCallExecution.UnsignedCallAssignmentExecution
      header (Clight1FunctionEntry program runtime)
      caller locals temps initialMemory calleeMemory callMemory
      finalMemory result (ToClight.localExpr destination) value
  destinationLookup :
    locals destination.identifier =
      some (assignment.block, destination.type)
  callPreservation :
    initialMemory.PreservesExistingBlocks callMemory
  resultValue_eq :
    assignment.resultValue = .long (taggedWord value)
  convertedValue_eq :
    assignment.convertedValue = .long (taggedWord value)
  allocationExtension :
    allocation.Extends laterAllocation
  sourceFrontier :
    laterAllocation.sourceNext = allocation.sourceNext
  targetFrontier :
    laterAllocation.targetNext = callMemory.nextBlock
  finalRelation :
    GeneratedFunctionStateRelation projectionIds program.composites
      locals laterAllocation
      (source.write fvarId (.tagged value)) finalMemory
  valueRelated :
    laterAllocation.ValueRelation (.tagged value) (.long (taggedWord value))

/-- Existence of the exact world-indexed natural assignment witness. -/
abbrev Clight1NaturalAssignmentOutcome
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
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
    (value : Nat) : Prop :=
  Nonempty
    (Clight1NaturalAssignmentExecution program runtime header
      projectionIds caller continuation locals temps allocation source
      initialMemory result destination fvarId value)

/--
The concrete helper call and generated local assignment implement one source
write of an immediate natural in an extended target world.
-/
theorem clight1NaturalAssignmentOutcome
    {moduleName : Lean.Name}
    {declarationNames : Array Lean.Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (checkedProgramInput : program.input = certified.program)
    (header :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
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
    {value : Nat}
    (range : value < UInt32.size)
    (arguments :
      LiteralCallExecution.UnsignedArgumentExecution
        (clightModel program runtime) LP64ClightContext.context
        locals temps initialMemory value)
    (target :
      GeneratedMainSimulation.ResolvedGlobalCallTarget
        (clightModel program runtime) locals temps initialMemory
        header.literalIds.unsignedToNat
        [RuntimeHeaderClight.uint32Type]
        (RuntimeHeaderClight.objectPointerType
          LP64ClightContext.context)
        Clight.defaultCallingConvention)
    (targetFunction_eq :
      target.calledFunction =
        .internal
          (Clight1.LiteralHeader.unsignedToNatFunction
            LP64ClightContext.context header.literalIds))
    (parameter_ne_first :
      header.literalIds.parameter ≠
        header.literalIds.firstCallTemporary)
    (result : Clight.Ident)
    (destination : ToClight.LocalBinding)
    (destinationKind : destination.kind = .variable)
    (destinationBlock : Block)
    (destinationLookup :
      locals destination.identifier =
        some (destinationBlock, destination.type))
    (destinationByValue :
      ClightSemantics.ByValueType destination.type)
    (resultCast :
      ∀ memory,
        (clightModel program runtime).cast
            (.long (taggedWord value))
            (RuntimeHeaderClight.objectPointerType
              LP64ClightContext.context)
            destination.type memory =
          some (.long (taggedWord value)))
    (fvarId : Lean.FVarId) :
    Clight1NaturalAssignmentOutcome program runtime header projectionIds
      caller continuation locals temps allocation source initialMemory result
      destination fvarId value := by
  obtain ⟨calleeMemory, callMemory, bodyNonempty, callPreservation⟩ :=
    Clight1Literal.unsignedExecution_nonempty certified program runtime
      checkedProgramInput header (UInt32.ofNat value) initialMemory
  obtain ⟨body⟩ := bodyNonempty
  have argumentValue_eq :
      arguments.converted = .int (UInt32.ofNat value) :=
    Clight1Literal.unsignedArgumentConverted_eq program runtime arguments range
  have taggedValue_eq :
      taggedWord (UInt32.ofNat value).toNat =
        taggedWord value :=
    taggedWord_toNat_ofNat range
  have bodyEq :
      Clight1.LiteralExecution.UnsignedExecution
        LP64ClightContext.context
        (clightModel program runtime)
        (Clight1FunctionEntry program runtime)
        header.initializationIds header.literalIds
        arguments.converted
        (.long
          (Clight1Literal.widenedUInt32 (UInt32.ofNat value)))
        (.long (taggedWord value))
        (.long (taggedWord value))
        initialMemory calleeMemory callMemory := by
    simpa only [argumentValue_eq, taggedValue_eq] using body
  obtain
      ⟨laterAllocation, allocationExtension, sourceFrontier, callRelation⟩ :=
    relation.preserveTarget callPreservation
  obtain ⟨finalMemory, assignResult⟩ :=
    callRelation.callerLocals.toStoresAvailable.scalar
      (value := .long (taggedWord value))
      destinationByValue destinationLookup
  have concreteAssignment :
      Memory.assign program.composites destination.type callMemory
        destinationBlock
        (clightModel program runtime).zeroOffset
        (clightModel program runtime).fullBitfield
        (.long (taggedWord value)) finalMemory := by
    simpa [clightModel] using assignResult
  have finalRelation :
      GeneratedFunctionStateRelation projectionIds program.composites
        locals laterAllocation
        (source.write fvarId (.tagged value)) finalMemory :=
    callRelation.writeAssignLocal destinationLookup fvarId
      (.tagged value) concreteAssignment
  have valueRelated :
      laterAllocation.ValueRelation
        (.tagged value) (.long (taggedWord value)) := {
    representation :=
      .tagged value (by
        rw [Runtime.smallNatBound_lean64]
        have width : UInt32.size < 2 ^ 63 := by
          have last : UInt32.size - 1 < 2 ^ 32 :=
            UInt32.toNat_ofNat_of_lt' (Nat.sub_one_lt_of_lt range) ▸
              (UInt32.ofNat (UInt32.size - 1)).toBitVec.isLt
          have size32 : UInt32.size ≤ 2 ^ 32 :=
            Nat.sub_add_cancel (Nat.one_le_of_lt range) ▸ Nat.add_one_le_of_lt last
          exact Nat.lt_of_le_of_lt size32 (Nat.pow_lt_pow_right Nat.one_lt_two (by decide))
        omega)
    allocated := trivial
  }
  let assignment :
      Clight1.LiteralCallExecution.UnsignedCallAssignmentExecution
        header (Clight1FunctionEntry program runtime)
        caller locals temps initialMemory calleeMemory callMemory
        finalMemory result (ToClight.localExpr destination) value := {
    target := target
    targetFunction_eq := targetFunction_eq
    arguments := arguments
    usizeArgumentValue :=
      .long (Clight1Literal.widenedUInt32 (UInt32.ofNat value))
    calleeResultValue := .long (taggedWord value)
    resultValue := .long (taggedWord value)
    convertedValue := .long (taggedWord value)
    body := bodyEq
    parameter_ne_first := parameter_ne_first
    block := destinationBlock
    offset := (clightModel program runtime).zeroOffset
    bitfield := (clightModel program runtime).fullBitfield
    evaluateLeft := by
      simpa [ToClight.localExpr, destinationKind] using
        (ClightSemantics.EvalLValue.local
          (temps := temps.set result (.long (taggedWord value)))
          (memory := callMemory)
          destinationLookup)
    castResult := by
      simpa [ToClight.localExpr, destinationKind, Clight.Expr.typeOf] using
        resultCast callMemory
    assignResult := by
      simpa [ToClight.localExpr, destinationKind, Clight.Expr.typeOf,
        clightModel] using assignResult
  }
  exact ⟨{
    calleeMemory := calleeMemory
    callMemory := callMemory
    finalMemory := finalMemory
    laterAllocation := laterAllocation
    assignment := assignment
    destinationLookup := by
      change
        locals destination.identifier =
          some (destinationBlock, destination.type)
      exact destinationLookup
    callPreservation := callPreservation
    resultValue_eq := rfl
    convertedValue_eq := rfl
    allocationExtension := allocationExtension
    sourceFrontier := sourceFrontier
    targetFrontier := callRelation.runtime.targetNext_eq.symm
    finalRelation := finalRelation
    valueRelated := valueRelated
  }⟩

/--
The exact small-natural call and assignment for an object-represented
let, with local access and casts derived from its compiler
certificate.
-/
theorem clight1NaturalLetAssignmentOutcome
    {moduleName : Lean.Name}
    {declarationNames : Array Lean.Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (checkedProgramInput : program.input = certified.program)
    (header :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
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
    {value : Nat}
    (range : value < UInt32.size)
    (arguments :
      LiteralCallExecution.UnsignedArgumentExecution
        (clightModel program runtime) LP64ClightContext.context
        locals temps initialMemory value)
    (target :
      GeneratedMainSimulation.ResolvedGlobalCallTarget
        (clightModel program runtime) locals temps initialMemory
        header.literalIds.unsignedToNat
        [RuntimeHeaderClight.uint32Type]
        (RuntimeHeaderClight.objectPointerType
          LP64ClightContext.context)
        Clight.defaultCallingConvention)
    (targetFunction_eq :
      target.calledFunction =
        .internal
          (Clight1.LiteralHeader.unsignedToNatFunction
            LP64ClightContext.context header.literalIds))
    (parameter_ne_first :
      header.literalIds.parameter ≠
        header.literalIds.firstCallTemporary)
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
            destination.generatedLocal.binding.type)) :
    Clight1NaturalAssignmentOutcome program runtime header projectionIds
      caller continuation locals temps allocation source initialMemory result
      destination.generatedLocal.binding declaration.fvarId value := by
  have destinationType :=
    letObjectDestinationType destination objectType
  apply
    clight1NaturalAssignmentOutcome certified program runtime
      checkedProgramInput header projectionIds caller continuation relation
      range arguments target targetFunction_eq parameter_ne_first result
      destination.generatedLocal.binding destination.generatedLocal.kind
      destinationBlock destinationLookup
  · rw [destinationType]
    exact
      .pointer LP64ClightContext.context.leanObjectType
        Clight.noAttr
  · intro memory
    rw [destinationType]
    rfl

end CertiLean.CompCert.V318.Concrete.Runtime

/-!
## World-indexed execution of small naturals

This module joins the real `.nat value` emitter, the source runtime literal
step, the restored Clight1 `lean_unsigned_to_nat` helper stack, and the
generated destination assignment for every `value < UInt32.size`.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- Source, lowering, and target witness for one small-natural let. -/
structure Clight1NaturalLetExecution
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (primitives : Runtime.Primitives)
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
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
    (value : Nat) : Type where
  lowering :
    Clight1.NaturalUnsignedLiteralLowering
      header destination value fresh
  sourceEvaluation :
    EvalLet (Runtime.model primitives) source declaration.type
      declaration.value source (.tagged value)
  objectType :
    Direct.isObjectType declaration.type = true
  initialRelation :
    GeneratedFunctionStateRelation projectionIds program.composites
      locals allocation source initialMemory
  targetExecution :
    Clight1NaturalAssignmentExecution program runtime header
      projectionIds caller continuation locals temps allocation source
      initialMemory fresh.identifier destination.generatedLocal.binding
      declaration.fvarId value

/--
**The assignment of a tagged word to the object local of a `let`.** From `initialMemory`, a
call leaves the memory `callMemory`, which preserves every existing block (`callPreservation`),
and the result temporary `fresh.identifier` holds `resultValue`. The generated local of
`destination` is the variable at `block` (`destinationLookup`, `evaluateLeft`); `resultValue`, cast
to the type of the local (`castResult`), is the tagged word of `value` (`convertedValue_eq`), and
its store at `block` gives `finalMemory` (`assignResult`). The world `laterAllocation` extends
`allocation` (`allocationExtension`) and relates the tagged `value` to its word (`valueRelated`).
The small-natural and boxed-scalar `let` executions give one each
(`Clight1NaturalLetExecution.toTagged`, `Clight1BoxedScalarLetExecution.toTagged`).
-/
structure TaggedLocalAssignment
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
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
    (value : Nat) : Type where
  /-- The destination has an object type. -/
  objectType :
    Direct.isObjectType declaration.type = true
  /-- The initial relation. -/
  initialRelation :
    GeneratedFunctionStateRelation projectionIds program.composites
      locals allocation source initialMemory
  /-- The memory after the call. -/
  callMemory : Memory.State
  /-- The memory after the store. -/
  finalMemory : Memory.State
  /-- The world after the call. -/
  laterAllocation : BlockAllocation
  /-- The value of the result temporary. -/
  resultValue : (clightModel program runtime).Value
  /-- The result value cast to the type of the local. -/
  convertedValue : (clightModel program runtime).Value
  /-- The block of the local. -/
  block : (clightModel program runtime).Block
  /-- The offset of the local. -/
  offset : (clightModel program runtime).Offset
  /-- The bitfield of the local. -/
  bitfield : (clightModel program runtime).Bitfield
  /-- The evaluation of the local as an lvalue after the call. -/
  evaluateLeft :
    ClightSemantics.EvalLValue (clightModel program runtime) locals
      (temps.set fresh.identifier resultValue) callMemory
      (ToClight.localExpr destination.generatedLocal.binding) block offset bitfield
  /-- The cast of the result value to the type of the local. -/
  castResult :
    (clightModel program runtime).cast resultValue
        (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)
        (ToClight.localExpr destination.generatedLocal.binding).typeOf callMemory =
      some convertedValue
  /-- The store of the cast value. -/
  assignResult :
    (clightModel program runtime).assign
      (ToClight.localExpr destination.generatedLocal.binding).typeOf callMemory block offset
      bitfield convertedValue finalMemory
  /-- The cast value is the tagged word of `value`. -/
  convertedValue_eq :
    convertedValue = .long (taggedWord value)
  /-- The local is the variable at `block`. -/
  destinationLookup :
    locals destination.generatedLocal.binding.identifier =
      some (block, destination.generatedLocal.binding.type)
  /-- The call preserves every existing block. -/
  callPreservation :
    initialMemory.PreservesExistingBlocks callMemory
  /-- The later world extends the initial one. -/
  allocationExtension :
    allocation.Extends laterAllocation
  /-- The tagged `value` is related to its word. -/
  valueRelated :
    laterAllocation.ValueRelation (.tagged value) (.long (taggedWord value))

namespace TaggedLocalAssignment

/--
After the assignment, the newly bound tagged `value` is readable through the generated Clight
local of `destination`.
-/
noncomputable def capturedRead
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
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
    {value : Nat}
    (execution :
      TaggedLocalAssignment program runtime projectionIds locals temps allocation source
        initialMemory destination fresh value) :
    AllocationCapturedLocalRead program runtime directContext fresh.finalState
      locals
      (temps.set fresh.identifier (.long (taggedWord value)))
      execution.laterAllocation
      execution.finalMemory declaration.fvarId
      (.tagged value) := by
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
        execution.convertedValue :=
    (byValueAssignment program runtime).castedAfterCast
      (by
        simpa [ToClight.localExpr, destination.generatedLocal.kind,
          Clight.Expr.typeOf] using
            execution.castResult)
  have assignResult :
      (clightModel program runtime).assign
          destination.generatedLocal.binding.type
          execution.callMemory
          execution.block
          (clightModel program runtime).zeroOffset
          (clightModel program runtime).fullBitfield
          execution.convertedValue
          execution.finalMemory := by
    have evaluateLeft :
        ClightSemantics.EvalLValue (clightModel program runtime)
          locals
          (temps.set fresh.identifier
            execution.resultValue)
          execution.callMemory
          (.variable destination.generatedLocal.binding.identifier
            destination.generatedLocal.binding.type)
          execution.block
          execution.offset
          execution.bitfield := by
      simpa [ToClight.localExpr, destination.generatedLocal.kind] using
        execution.evaluateLeft
    have location :=
      ClightSemantics.EvalLValue.variable_location_of_local
        evaluateLeft execution.destinationLookup
    rcases location with ⟨_, offset_eq, bitfield_eq⟩
    simpa [ToClight.localExpr, destination.generatedLocal.kind,
      Clight.Expr.typeOf, offset_eq, bitfield_eq] using
      execution.assignResult
  have assignedDereference :=
    (byValueAssignment program runtime).byValueReadback
      byValue convertedCasted assignResult
  rw [convertedValue_eq] at assignedDereference
  exact {
    sourceName := Direct.binderName declaration.binderName
    sourceSurfaceType := rebased.destinationSurfaceType
    sourceBinding := rebased.generatedLocal.binding
    readBlock := execution.block
    targetValue := .long (taggedWord value)
    argumentEmission := rebased.localEmission
    sourceBindingLookup := rebased.generatedLocal.resolves
    sourceTypeTranslation := rebased.generatedLocal.typeTranslation
    sourceKind := rebased.generatedLocal.kind
    sourceLocalLookup := by
      change
        locals destination.generatedLocal.binding.identifier =
          some
            (execution.block,
              destination.generatedLocal.binding.type)
      exact execution.destinationLookup
    valueRelated := execution.valueRelated
    targetObjectCasted := by
      intro surfaceType_eq
      rw [convertedValue_eq] at convertedCasted
      simpa [rebased] using convertedCasted
    evaluation := by
      have variableRead :
          ClightSemantics.EvalExpr (clightModel program runtime)
            locals
            (temps.set fresh.identifier (.long (taggedWord value)))
            execution.finalMemory
            (.variable destination.generatedLocal.binding.identifier
              destination.generatedLocal.binding.type)
            (.long (taggedWord value)) :=
        .lvalue
          (.local execution.destinationLookup)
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
The assignment preserves every older lexical read of `scope` and adds the newly bound local to
the child scope.
-/
noncomputable def afterCapturedReads
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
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
    {value : Nat}
    (execution :
      TaggedLocalAssignment program runtime projectionIds locals temps allocation source
        initialMemory destination fresh value)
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
      (temps.set fresh.identifier (.long (taggedWord value)))
      execution.laterAllocation
      execution.finalMemory
      (source.write declaration.fvarId (.tagged value)) := by
  let readsAfterCall :
      ScopedCapturedReadBoundary program runtime directContext scope
        loweringState locals
        (temps.set fresh.identifier (.long (taggedWord value)))
        execution.laterAllocation
        execution.callMemory source :=
    reads.transport execution.initialRelation.callerLocals
      execution.allocationExtension
      execution.callPreservation
  let readsAfterAssignment :
      ScopedCapturedReadBoundary program runtime directContext scope
        loweringState locals
        (temps.set fresh.identifier (.long (taggedWord value)))
        execution.laterAllocation
        execution.finalMemory source :=
    readsAfterCall.ofDistinctBlockAssignment
      (assignment :=
        execution.assignResult)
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
            execution.destinationLookup
            read.sourceLocalLookup blocks_eq))
  let rebasedReads :
      ScopedCapturedReadBoundary program runtime directContext scope
        fresh.finalState locals
        (temps.set fresh.identifier (.long (taggedWord value)))
        execution.laterAllocation
        execution.finalMemory source :=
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
            argumentValue = .tagged value := by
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
            source declaration.fvarId argumentId (.tagged value)
            name_ne] at sourceRead
          exact sourceRead
        exact rebasedReads.capture previouslyInScope priorRead
  }

end TaggedLocalAssignment

namespace Clight1NaturalLetExecution

/--
The assignment conversion leaves the canonical tagged natural word
unchanged.
-/
theorem convertedValue_eq
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {runtimeHeader : Program.HeaderBoundary}
    {header :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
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
    {value : Nat}
    (execution :
      Clight1NaturalLetExecution program runtime primitives
        header projectionIds caller continuation locals temps allocation source
        initialMemory destination fresh value) :
    execution.targetExecution.assignment.convertedValue =
      .long (taggedWord value) :=
  execution.targetExecution.convertedValue_eq

/-- The tagged-local assignment of a small-natural `let` execution. -/
noncomputable def toTagged
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {runtimeHeader : Program.HeaderBoundary}
    {header :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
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
    {value : Nat}
    (execution :
      Clight1NaturalLetExecution program runtime primitives
        header projectionIds caller continuation locals temps allocation source
        initialMemory destination fresh value) :
    TaggedLocalAssignment program runtime projectionIds locals temps allocation source
      initialMemory destination fresh value where
  objectType := execution.objectType
  initialRelation := execution.initialRelation
  callMemory := execution.targetExecution.callMemory
  finalMemory := execution.targetExecution.finalMemory
  laterAllocation := execution.targetExecution.laterAllocation
  resultValue := execution.targetExecution.assignment.resultValue
  convertedValue := execution.targetExecution.assignment.convertedValue
  block := execution.targetExecution.assignment.block
  offset := execution.targetExecution.assignment.offset
  bitfield := execution.targetExecution.assignment.bitfield
  evaluateLeft := execution.targetExecution.assignment.evaluateLeft
  castResult := execution.targetExecution.assignment.castResult
  assignResult := execution.targetExecution.assignment.assignResult
  convertedValue_eq := execution.convertedValue_eq
  destinationLookup := execution.targetExecution.destinationLookup
  callPreservation := execution.targetExecution.callPreservation
  allocationExtension := execution.targetExecution.allocationExtension
  valueRelated := execution.targetExecution.valueRelated

/--
After the generated assignment, the newly bound natural is readable through
its exact generated Clight local.
It is `TaggedLocalAssignment.capturedRead` at `toTagged`.
-/
noncomputable def capturedRead
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {runtimeHeader : Program.HeaderBoundary}
    {header :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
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
    {value : Nat}
    (execution :
      Clight1NaturalLetExecution program runtime primitives
        header projectionIds caller continuation locals temps allocation source
        initialMemory destination fresh value) :
    AllocationCapturedLocalRead program runtime directContext fresh.finalState
      locals
      (temps.set fresh.identifier (.long (taggedWord value)))
      execution.targetExecution.laterAllocation
      execution.targetExecution.finalMemory declaration.fvarId
      (.tagged value) :=
  execution.toTagged.capturedRead

/--
The small-natural assignment preserves every older lexical read and adds the
newly bound natural local to the child scope.
It is `TaggedLocalAssignment.afterCapturedReads` at `toTagged`.
-/
noncomputable def afterCapturedReads
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {runtimeHeader : Program.HeaderBoundary}
    {header :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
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
    {value : Nat}
    (execution :
      Clight1NaturalLetExecution program runtime primitives
        header projectionIds caller continuation locals temps allocation source
        initialMemory destination fresh value)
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
      (temps.set fresh.identifier (.long (taggedWord value)))
      execution.targetExecution.laterAllocation
      execution.targetExecution.finalMemory
      (source.write declaration.fvarId (.tagged value)) :=
  execution.toTagged.afterCapturedReads scope binderFresh variableNamesAccounted
    loweringIdentifiers localNamesInjective localBlocksInjective reads

end Clight1NaturalLetExecution

/--
The real small-natural emission and concrete source-stage runtime assemble
into one exact world-indexed edge.
-/
theorem clight1NaturalLetExecution
    {moduleName : Lean.Name}
    {declarationNames : Array Lean.Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (primitives : Runtime.Primitives)
    (checkedProgramInput : program.input = certified.program)
    (header :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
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
    {source evaluatedState : Runtime.State}
    {sourceValue : Runtime.Value}
    {initialMemory : Memory.State}
    (relation :
      GeneratedFunctionStateRelation projectionIds program.composites
        locals allocation source initialMemory)
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {value : Nat}
    (range : value < UInt32.size)
    (valueStep :
      EvalLet (Runtime.model primitives) source declaration.type
        declaration.value evaluatedState sourceValue)
    (target :
      GeneratedMainSimulation.ResolvedGlobalCallTarget
        (clightModel program runtime) locals temps initialMemory
        header.literalIds.unsignedToNat
        [RuntimeHeaderClight.uint32Type]
        (RuntimeHeaderClight.objectPointerType
          LP64ClightContext.context)
        Clight.defaultCallingConvention)
    (targetFunction_eq :
      target.calledFunction =
        .internal
          (Clight1.LiteralHeader.unsignedToNatFunction
            LP64ClightContext.context header.literalIds))
    (destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration)
    (fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState
        (RuntimeHeaderClight.objectPointerType
          LP64ClightContext.context))
    (valueShape : declaration.value = .lit (.nat value))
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
      (Clight1NaturalLetExecution program runtime primitives
        header projectionIds caller continuation locals temps allocation source
        initialMemory destination fresh value) := by
  have literalStep :
      EvalLet (Runtime.model primitives) source declaration.type
        (.lit (.nat value)) evaluatedState sourceValue := by
    simpa only [valueShape] using valueStep
  have small :
      value < Runtime.smallNatBound RuntimeLimits.lean64 := by
    rw [Runtime.smallNatBound_lean64]
    have fit32 : value < 2 ^ 32 :=
      UInt32.toNat_ofNat_of_lt' range ▸ (UInt32.ofNat value).toBitVec.isLt
    omega
  obtain ⟨evaluatedState_eq, sourceValue_eq⟩ :=
    naturalImmediateSourceResult literalRefinement small literalStep
  subst evaluatedState
  subst sourceValue
  obtain ⟨lowering⟩ :=
    Clight1.NaturalUnsignedLiteralLowering.ofEmission
      compatibility header destination range valueShape emission fresh
  obtain ⟨arguments⟩ :=
    Clight1Literal.unsignedArgumentExecution_nonempty
      program runtime locals temps initialMemory value range
  obtain ⟨targetExecution⟩ :=
    clight1NaturalLetAssignmentOutcome certified program runtime
      checkedProgramInput header projectionIds caller continuation relation
      range arguments target targetFunction_eq
      (Clight1Literal.IdentifierFacts.parameter_ne_firstCallTemporary header)
      fresh.identifier destination objectType destinationBlock
      destinationLookup
  exact ⟨{
    lowering := lowering
    sourceEvaluation := valueStep
    objectType := objectType
    initialRelation := relation
    targetExecution := targetExecution
  }⟩

end CertiLean.CompCert.V318.Concrete.Runtime

/-!
## Recursive world-indexed entry after a small-natural let

This module connects the exact source/lowering/Clight execution theorem for a
small `.nat value` let to the lexical certificate expected by the recursive
continuation.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/--
A tagged `let` assignment produces a complete world-indexed lexical entry for its continuation:
the entry of the `let` becomes the entry of `next` with the binder bound to the tagged `value`,
the result temporary set to its tagged word, the world `laterAllocation` and the memory
`finalMemory`.
-/
theorem TaggedLocalAssignment.afterLexicalEntry
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {returnType : Clight.CType}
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
    {value : Nat}
    {root : Option LexicalRoot}
    (assignment :
      TaggedLocalAssignment program runtime projectionIds locals temps allocation source
        initialMemory destination fresh value)
    (entry :
      AllocationLexicalEntry program runtime directContext
        returnType loweringState locals temps allocation initialMemory
        sourceJoins source (.let declaration next) root)
    (loweringIdentifiers :
      loweringState.SourceIdentifiersAgree LP64ClightContext.context)
    (localNamesInjective :
      LocalNamesInjective directContext)
    (localBlocksInjective :
      locals.BlocksInjective) :
    Nonempty
      (AllocationLexicalEntry program runtime directContext
        returnType fresh.finalState locals
        (temps.set fresh.identifier (.long (taggedWord value)))
        assignment.laterAllocation assignment.finalMemory sourceJoins
        (source.write declaration.fvarId (.tagged value)) next root) := by
  have binderFresh :
      entry.scope.Fresh declaration.fvarId := by
    cases entry.ready with
    | letDecl valueReady fresh nextReady =>
        exact fresh
  let rebasedDestination :=
    LetLocal.rebaseAfterFreshTemporary fresh destination
  let childReads :=
    assignment.afterCapturedReads entry.scope binderFresh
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
The exact small-natural edge produces a complete world-indexed lexical entry
for its continuation.
It is `TaggedLocalAssignment.afterLexicalEntry` at `toTagged`.
-/
theorem
    Clight1NaturalLetExecution.afterLexicalEntry
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {runtimeHeader : Program.HeaderBoundary}
    {header :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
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
    {value : Nat}
    {root : Option LexicalRoot}
    (execution :
      Clight1NaturalLetExecution program runtime primitives
        header projectionIds caller continuation locals temps allocation source
        initialMemory destination fresh value)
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
        (temps.set fresh.identifier (.long (taggedWord value)))
        execution.targetExecution.laterAllocation
        execution.targetExecution.finalMemory sourceJoins
        (source.write declaration.fvarId (.tagged value)) next root) :=
  execution.toTagged.afterLexicalEntry entry loweringIdentifiers localNamesInjective
    localBlocksInjective

end CertiLean.CompCert.V318.Concrete.Runtime
