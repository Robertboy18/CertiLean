/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Data.ProjLet
import LeanCodegen.Simulation.Let.BoxLowering

/-!
# Unboxing a tagged `UInt32` on the concrete model

The two halves of `let y : UInt32 := unbox x` on the concrete model:

* `ValueRelation.unboxUInt32`: a concrete `UInt32` unbox of a value represented
  by a target value reads a tagged immediate `.long (taggedWord payload)`, leaves
  the source state unchanged, and its result `UInt32.ofNat payload` is
  represented by `.int (UInt32.ofNat payload)`;
* `Represented.Inline.unboxUInt32Tagged`: the exact source-stage
  `lean_unbox_uint32` helper of the generated-main inline header, called on
  `.long (taggedWord payload)` with `payload < 2 ^ 63`, returns
  `.int (UInt32.ofNat payload)` under `function_entry1`.

`unboxUInt32Tagged` generalizes `Represented.Inline.unboxUInt32` from the boxed
words `taggedWord value.toNat` of a `UInt32` value to every tagged immediate the
value relation admits: the field of a constructor read by `oproj` has an object
type, so the relation bounds its payload only by `2 ^ 63`.

`GeneratedFunctionStateRelation.unboxUInt32Assignment` joins them with the
caller: the generated statement `{ ; t = lean_unbox_uint32(x); } y = t;`
executes the call and the destination assignment, with a `LetCallOutcome`
that re-establishes the block-world relation at the written source state.

`LocatedEntryRelation.unboxUInt32LetSimulation` (last section) is the
`let y : UInt32 := unbox x` step for every result relation, the unbox
counterpart of `projectionLetSimulation` in `Data.ProjLet`;
`LocatedRecursiveWith.unboxUInt32Let` instantiates it for recursive generated-body
simulations at every root frame and invariant (`LocatedRecursiveWith`).
-/

namespace LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Scalar

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC
open LeanCodegen.EmitC.GeneratedMain
open LeanCodegen.CompCert.V318.Concrete.Runtime (taggedWord)

/-- Pointer-to-word cast of a tagged immediate on LP64. -/
theorem taggedPointerCast
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (memory : Memory.State)
    (payload : Nat) :
    (clightModel program runtime).cast
        (.long (taggedWord payload))
        (InlineHeaderClight.objectPointerType ids)
        LeanObjectTagClight.uint64Type memory =
      some (.long (taggedWord payload)) := by
  rfl

/-- Shifting a tagged immediate right by one recovers its payload word. -/
theorem taggedShift
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (memory : Memory.State)
    {payload : Nat}
    (fits : payload < 2 ^ 63) :
    (clightModel program runtime).binary .shiftRight
        (.long (taggedWord payload))
        LeanObjectTagClight.uint64Type
        ((clightModel program runtime).intValue (UInt32.ofNat 1))
        LeanObjectTagClight.signedIntType memory =
      some (.long (UInt64.ofNat payload)) := by
  simp [clightModel, Scalar.binary, Scalar.shift,
    Word64.shiftRightInt, FixedWidth.shiftRight?,
    FixedWidth.unsignedShiftRight,
    LeanObjectTagClight.uint64Type, LeanObjectTagClight.signedIntType,
    classifyShift, typeConversion, removeAttributes, changeAttributes]
  apply UInt64.toNat.inj
  have oddFit : 2 * payload + 1 < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
      (Nat.le_trans (Nat.mul_le_mul_left 2 fits) (Nat.le_of_eq (Nat.pow_succ' (m := 2) (n := 63)).symm))
  have word : (taggedWord payload).toNat = 2 * payload + 1 := by
    simp only [taggedWord, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt oddFit
  simp only [Word64.ofBits, UInt64.toNat_ofBitVec,
    BitVec.toNat_ushiftRight, UInt64.toNat_toBitVec, word,
    UInt64.toNat_ofNat', Nat.shiftRight_eq_div_pow, Nat.pow_one]
  rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le fits (Nat.pow_le_pow_right (by decide) (by decide))),
    Nat.mul_add_div (by decide : 2 > 0), Nat.div_eq_of_lt (by decide : 1 < 2), Nat.add_zero]

/-- The `lean_unbox` return conversion preserves a 64-bit word. -/
theorem untaggedLongCast
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (memory : Memory.State)
    (word : UInt64) :
    (clightModel program runtime).cast
        (.long word)
        LeanObjectTagClight.uint64Type
        LeanObjectTagClight.uint64Type memory =
      some (.long word) := by
  rfl

/-- The `lean_unbox_uint32` result conversion keeps the low 32 bits. -/
theorem untaggedUInt32ResultCast
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (memory : Memory.State)
    (payload : Nat) :
    (clightModel program runtime).cast
        (.long (UInt64.ofNat payload))
        LeanObjectTagClight.uint64Type
        LeanObjectTagClight.uint32Type memory =
      some (.int (UInt32.ofNat payload)) := by
  simp [clightModel, Scalar.cast, classifyCast,
    LeanObjectTagClight.uint64Type, LeanObjectTagClight.uint32Type,
    Word64.toInt, Word64.lowWord]

end LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Scalar

namespace LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Represented.ObjectTag

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC
open LeanCodegen.EmitC.GeneratedMain
open LeanCodegen.CompCert.V318.Concrete.Runtime (taggedWord)

/--
The exact source-stage `lean_unbox` helper, called on a tagged immediate with
payload below `2 ^ 63`, returns the payload word and preserves every existing
block.
-/
theorem unboxTagged
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {payload : Nat}
    {initialMemory : Memory.State}
    (fits : payload < 2 ^ 63) :
    ∃ bodyMemory finalMemory,
      Nonempty
          (Clight1Execution.ObjectTag.UnboxExecution
            (clightModel program runtime)
            (Clight1FunctionEntry program runtime)
            ids (.long (taggedWord payload)) (.long (UInt64.ofNat payload))
            initialMemory bodyMemory finalMemory) ∧
        initialMemory.PreservesExistingBlocks finalMemory := by
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    Entry.unary_nonempty program runtime (Clight1Header.unboxFunction ids) _ _
      (.long (taggedWord payload)) initialMemory rfl rfl (.pointer _ _)
  let parameter :=
    Parameters.singleton entry rfl
      (Parameters.taggedObjectPointerReadback
        program runtime (taggedWord payload))
  obtain ⟨finalMemory, execution, preservation⟩ :=
    ObjectTag.unboxWithCleanup
      program runtime locals temps entry parameter
      (Scalar.taggedPointerCast program runtime bodyMemory payload)
      (Scalar.taggedShift program runtime bodyMemory fits)
      (Scalar.untaggedLongCast program runtime bodyMemory
        (UInt64.ofNat payload))
  exact
    ⟨bodyMemory, finalMemory, execution, preservation⟩

end LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Represented.ObjectTag

namespace LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Represented.Inline

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC
open LeanCodegen.EmitC.GeneratedMain
open LeanCodegen.CompCert.V318.Concrete.Runtime (taggedWord)

/--
The exact source-stage `lean_unbox_uint32` wrapper, called on a tagged
immediate with payload below `2 ^ 63`, returns the low 32 bits
`UInt32.ofNat payload` of the payload and preserves every existing block.
-/
theorem unboxUInt32Tagged
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (certificate :
      LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate
        program)
    {payload : Nat}
    {initialMemory : Memory.State}
    (fits : payload < 2 ^ 63) :
    ∃ bodyMemory callMemory finalMemory,
      Nonempty
          (LeanCodegen.EmitC.GeneratedMain.Clight1Execution.Inline.UnboxUInt32Execution
            (clightModel program runtime)
            (Clight1FunctionEntry program runtime)
            ids (.long (taggedWord payload))
            (.long (UInt64.ofNat payload))
            (.int (UInt32.ofNat payload))
            initialMemory bodyMemory callMemory finalMemory) ∧
        initialMemory.PreservesExistingBlocks finalMemory := by
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    Entry.unary_nonempty program runtime (Clight1Header.unboxUInt32Function ids) _ _
      (.long (taggedWord payload)) initialMemory rfl rfl (.pointer _ _)
  let parameter :=
    Parameters.singleton entry rfl
      (Parameters.taggedObjectPointerReadback
        program runtime (taggedWord payload))
  let resolution :=
    certificate.unboxResolution runtime entry
  obtain
      ⟨nestedBodyMemory, callMemory, ⟨nestedExecution⟩,
        unboxPreservation⟩ :=
    Represented.ObjectTag.unboxTagged
      program runtime (initialMemory := bodyMemory) fits
  let callee :=
    nestedExecution.callee
      ids.secondCallTemporary locals temps
  obtain ⟨finalMemory, execution, preservation⟩ :=
    LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Inline.unboxUInt32WithCleanup
      program runtime locals temps entry
      (Scalar.wordSizeComparison program runtime bodyMemory)
      (Scalar.wordSizeTestFalse program runtime bodyMemory)
      parameter
      (Scalar.taggedObjectPointerIdentityCast
        program runtime bodyMemory (taggedWord payload))
      (by rfl)
      resolution callee
      (Scalar.untaggedUInt32ResultCast
        program runtime callMemory payload)
      unboxPreservation
  exact
    ⟨bodyMemory, callMemory, finalMemory, execution, preservation⟩

end LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Represented.Inline

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open Lean.Compiler.LCNF

/--
A concrete `UInt32` unbox of a source value represented by `target` in a block
world reads a tagged immediate: the source state is unchanged, `target` is
`.long (taggedWord payload)` with `payload < 2 ^ 63`, and the result
`.scalar (.uint32 (UInt32.ofNat payload))` is represented by
`.int (UInt32.ofNat payload)`.
-/
theorem BlockAllocation.ValueRelation.unboxUInt32
    {allocation : BlockAllocation}
    {byteOrder : LeanCodegen.Runtime.ByteOrder}
    {value result : SourceValue}
    {source evaluated : LeanCodegen.Runtime.State}
    {target : Value}
    (unbox :
      LeanCodegen.Runtime.UnboxEvaluation byteOrder ImpureType.uint32 value
        source evaluated result)
    (related : allocation.ValueRelation value target) :
    evaluated = source ∧
      ∃ payload,
        payload < 2 ^ 63 ∧
          target = .long (taggedWord payload) ∧
          result = .scalar (.uint32 (UInt32.ofNat payload)) ∧
          allocation.ValueRelation result (.int (UInt32.ofNat payload)) := by
  generalize type_eq : ImpureType.uint32 = type at unbox
  cases unbox <;> try (simp [ImpureType.uint32, ImpureType.uint8,
    ImpureType.uint16, ImpureType.uint64, ImpureType.usize,
    ImpureType.float, ImpureType.float32] at type_eq)
  case uint32 payload =>
    have representation := related.representation
    cases representation with
    | tagged _ fits =>
        refine ⟨rfl, payload, ?_, rfl, rfl, ?_⟩
        · rw [LeanCodegen.Runtime.smallNatBound_lean64] at fits
          exact fits
        · exact ⟨.uint32 _, trivial⟩

end LeanCodegen.CompCert.V318.Concrete.Runtime

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC
open LeanCodegen.EmitC.GeneratedMain
open Lean.Compiler.LCNF

namespace GeneratedFunctionStateRelation

/--
A concrete `UInt32` unbox `let y := unbox x` under the identifiers of the
generated-main inline header, in a caller whose locals do not shadow
`lean_unbox_uint32`. If the argument expression evaluates to the target value
related to `x`, then the evaluated value is the source value and there is a
`LetCallOutcome`, whose call memory preserves every block of `memory`, such that,
under every continuation, the generated statement
`{ ; t = lean_unbox_uint32(argument); } y = t;` runs under `function_entry1` to `skip`
with `t` holding the outcome's assigned value.
-/
theorem unboxUInt32Assignment
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (certificate :
      LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate
        program)
    {caller : Clight.Function}
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {source evaluated : LeanCodegen.Runtime.State}
    {memory : Memory.State}
    (relation :
      GeneratedFunctionStateRelation
        Program.GeneratedMainInlineHeader.identifiers.projection
        program.composites locals allocation source memory)
    {byteOrder : LeanCodegen.Runtime.ByteOrder}
    {value result : SourceValue}
    {target : Value}
    (unbox :
      LeanCodegen.Runtime.UnboxEvaluation byteOrder ImpureType.uint32 value
        source evaluated result)
    (related : allocation.ValueRelation value target)
    {argument : Clight.Expr}
    (argumentEvaluation :
      ClightSemantics.EvalExprList (clightModel program runtime) locals
        temps memory [argument]
        [InlineHeaderClight.objectPointerType
          Program.GeneratedMainInlineHeader.identifiers]
        [target])
    (unboxAbsent :
      locals Program.GeneratedMainInlineHeader.identifiers.unboxUInt32 =
        none)
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      LeanCodegen.EmitC.Simulation.LetLocal directContext
        LP64ClightContext.context loweringState declaration)
    (fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState LeanObjectTagClight.uint32Type)
    (destinationType :
      destination.generatedLocal.binding.type =
        LeanObjectTagClight.uint32Type)
    {destinationBlock : Block}
    (destinationLookup :
      locals destination.generatedLocal.binding.identifier =
        some (destinationBlock, destination.generatedLocal.binding.type)) :
    evaluated = source ∧
      ∃ outcome :
          LetCallOutcome program runtime
            Program.GeneratedMainInlineHeader.identifiers.projection locals
            allocation source evaluated memory destination result,
        memory.PreservesExistingBlocks outcome.callMemory ∧
        ∀ continuation :
          ClightSemantics.Continuation (clightModel program runtime),
        ∃ traces,
          ClightSemantics.Steps (clightModel program runtime)
            (Laws.Clight1FunctionEntry program runtime)
            (.executing caller
              (LeanCodegen.EmitC.Simulation.scalarBoxingClightStatement
                destination
                (.variable
                  Program.GeneratedMainInlineHeader.identifiers.unboxUInt32
                  (ProjectionHeaderClight.unaryFunctionType
                    (InlineHeaderClight.objectPointerType
                      Program.GeneratedMainInlineHeader.identifiers)
                    LeanObjectTagClight.uint32Type))
                argument LeanObjectTagClight.uint32Type fresh)
              continuation locals temps memory)
            traces
            (.executing caller .skip continuation locals
              (temps.set fresh.identifier outcome.resultValue)
              outcome.finalMemory) := by
  obtain ⟨evaluated_eq, payload, fits, target_eq, result_eq,
      resultRelated⟩ :=
    BlockAllocation.ValueRelation.unboxUInt32 unbox related
  subst target_eq
  subst result_eq
  subst evaluated_eq
  obtain ⟨bodyMemory, callMemory, calleeMemory, ⟨execution⟩,
      preservation⟩ :=
    LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Represented.Inline.unboxUInt32Tagged
      program runtime certificate (initialMemory := memory) fits
  obtain ⟨laterAllocation, extension, _sourceNext, laterRelation⟩ :=
    relation.preserveTarget preservation
  have parameter_ne_temporary :
      Program.GeneratedMainInlineHeader.identifiers.projection.objectParameter ≠
        Program.GeneratedMainInlineHeader.identifiers.inlineCallTemporary := by
    change
      LP64ClightContext.sourceIdentifier "o" ≠
        LP64ClightContext.freshIdentifier 0
    simp [LP64ClightContext.sourceIdentifier,
      LP64ClightContext.freshIdentifier]
  have parameter_ne_secondTemporary :
      Program.GeneratedMainInlineHeader.identifiers.projection.objectParameter ≠
        Program.GeneratedMainInlineHeader.identifiers.secondCallTemporary := by
    change
      LP64ClightContext.sourceIdentifier "o" ≠
        LP64ClightContext.freshIdentifier 1
    simp [LP64ClightContext.sourceIdentifier,
      LP64ClightContext.freshIdentifier]
  let callee :=
    execution.callee parameter_ne_temporary parameter_ne_secondTemporary
      fresh.identifier locals temps
  let resolution :
      LeanCodegen.EmitC.InternalFunctionExecution.Resolution
        (clightModel program runtime) locals memory
        Program.GeneratedMainInlineHeader.identifiers.unboxUInt32
        (ProjectionHeaderClight.unaryFunctionType
          (InlineHeaderClight.objectPointerType
            Program.GeneratedMainInlineHeader.identifiers)
          LeanObjectTagClight.uint32Type)
        (Clight1Header.unboxUInt32Function
          Program.GeneratedMainInlineHeader.identifiers) :=
    certificate.resolveInternal runtime rfl certificate.unboxUInt32Member
      unboxAbsent
  have destinationByValue :
      ClightSemantics.ByValueType
        destination.generatedLocal.binding.type := by
    rw [destinationType]
    exact .int _ _ _
  obtain ⟨finalMemory, assignResult⟩ :=
    laterRelation.callerLocals.toStoresAvailable.scalar
      (value := .int (UInt32.ofNat payload))
      destinationByValue destinationLookup
  have concreteAssignment :
      Memory.assign program.composites
        destination.generatedLocal.binding.type calleeMemory
        destinationBlock
        (clightModel program runtime).zeroOffset
        (clightModel program runtime).fullBitfield
        (.int (UInt32.ofNat payload)) finalMemory := by
    simpa [clightModel] using assignResult
  have canonical :
      Scalar.CanonicalFor LeanObjectTagClight.uint32Type
        (.int (UInt32.ofNat payload)) := by
    simp [Scalar.CanonicalFor, LeanObjectTagClight.uint32Type, Word32.cast]
  have castResult :
      (clightModel program runtime).cast (.int (UInt32.ofNat payload))
          LeanObjectTagClight.uint32Type
          destination.generatedLocal.binding.type calleeMemory =
        some (.int (UInt32.ofNat payload)) := by
    rw [destinationType]
    simpa [clightModel] using
      (Scalar.cast_canonical
        (Memory.scalarContext program.composites) canonical)
  have destinationExprType :
      (ToClight.localExpr
        destination.generatedLocal.binding).typeOf =
        destination.generatedLocal.binding.type := by
    rw [ToClight.localExpr, destination.generatedLocal.kind]
    rfl
  have targetSteps :=
    fun continuation : ClightSemantics.Continuation (clightModel program runtime) =>
    ClightSemantics.Steps.sequence_skip_resolved_call_result_assign
      (function := caller)
      (result := fresh.identifier)
      (functionExpression :=
        .variable
          Program.GeneratedMainInlineHeader.identifiers.unboxUInt32
          (ProjectionHeaderClight.unaryFunctionType
            (InlineHeaderClight.objectPointerType
              Program.GeneratedMainInlineHeader.identifiers)
            LeanObjectTagClight.uint32Type))
      (arguments := [argument])
      (argumentTypes :=
        [InlineHeaderClight.objectPointerType
          Program.GeneratedMainInlineHeader.identifiers])
      (resultType := LeanObjectTagClight.uint32Type)
      (convention := Clight.defaultCallingConvention)
      (calledFunction :=
        .internal
          (Clight1Header.unboxUInt32Function
            Program.GeneratedMainInlineHeader.identifiers))
      (left := ToClight.localExpr destination.generatedLocal.binding)
      (continuation := continuation)
      (locals := locals)
      (temps := temps)
      (memory := memory)
      (memory' := calleeMemory)
      (memory'' := finalMemory)
      (resultValue := .int (UInt32.ofNat payload))
      (converted := .int (UInt32.ofNat payload))
      (argumentValues := [.long (taggedWord payload)])
      (calleeTraces := callee.traces)
      (block := destinationBlock)
      (offset := (clightModel program runtime).zeroOffset)
      (bitfield := (clightModel program runtime).fullBitfield)
      ⟨resolution.value, rfl, resolution.evaluation temps, argumentEvaluation,
       resolution.findFunction, rfl⟩
      (callee.execute caller _)
      (by
        simpa [ToClight.localExpr, destination.generatedLocal.kind] using
          (ClightSemantics.EvalLValue.local
            (temps :=
              temps.set fresh.identifier (.int (UInt32.ofNat payload)))
            (memory := calleeMemory)
            destinationLookup))
      (by
        rw [destinationExprType]
        exact castResult)
      (by
        simpa [ToClight.localExpr, destination.generatedLocal.kind,
          Clight.Expr.typeOf, clightModel] using assignResult)
  have canonicalDestination :
      Scalar.CanonicalFor destination.generatedLocal.binding.type
        (.int (UInt32.ofNat payload)) := by
    rw [destinationType]
    exact canonical
  have casted :
      ClightSemantics.CastedValue (clightModel program runtime)
        destination.generatedLocal.binding.type
        (.int (UInt32.ofNat payload)) := by
    intro castMemory
    simpa [clightModel] using
      (Scalar.cast_canonical
        (Memory.scalarContext program.composites) canonicalDestination)
  exact
    ⟨rfl,
      { resultValue := .int (UInt32.ofNat payload)
        laterAllocation
        callMemory := calleeMemory
        finalMemory
        block := destinationBlock
        initialRelation := relation
        allocationExtension := extension
        frame := preservation.preservesReservedBlocks
          (fun _ ⟨_, _, lookup⟩ => relation.callerLocals.blockValid lookup)
        destinationLookup
        assignment := concreteAssignment
        valueRelated :=
          BlockAllocation.ValueRelation.transport extension resultRelated
        byValue := destinationByValue
        casted
        evaluatedRead_eq := fun _ => rfl
        finalRelation :=
          laterRelation.writeAssignLocal destinationLookup
            declaration.fvarId _ concreteAssignment },
      preservation, fun continuation => ⟨_, targetSteps continuation⟩⟩

end GeneratedFunctionStateRelation

end LeanCodegen.CompCert.V318.Concrete.Runtime

/-!
## The unbox step of recursive generated-body simulations

`LocatedRecursiveWith.unboxUInt32Let` extends a
recursive simulation (`LocatedRecursiveWith`) of a continuation `next` to
`let y : UInt32 := unbox x; next` at the projection identifiers of the
generated-main inline header, for every checked program with the members of
`EmittedProgram.Certificate` and every primitive interface whose unbox field
refines the concrete `UnboxEvaluation` (`Runtime.BoxingRefinement`). The step
has three parts:

* `unboxUInt32Lowering`: the real emission of the `let` and its lowering at
  the LP64 context give the statement `{ ; t = lean_unbox_uint32(x); } y = t;`
  with the generated-main `lean_unbox_uint32` designator;
* `unboxUInt32Argument`: its argument evaluates to the object read from `x`;
* `GeneratedFunctionStateRelation.unboxUInt32Assignment` runs the
  statement and returns the `LetCallOutcome` that
  `LocatedEntryRelation.afterLetCall` turns into a located
  entry of `next`.

`LocatedEntryRelation.unboxUInt32LetSimulation` proves the step for every
result relation, given a simulation of `next` from that entry;
`LocatedRecursiveWith.unboxUInt32Let` instantiates it at every root frame and invariant.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.GeneratedMain
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation

/-- A `let` of an unbox is never selected as a self tail call. -/
theorem isTailCall_let_unbox
    {context : Direct.Context}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {valueId : FVarId}
    (value : declaration.value = .unbox valueId) :
    Direct.isTailCall context (.let declaration next) = false := by
  cases next <;> simp [Direct.isTailCall, value]

/--
A concrete `UInt32` unbox reads a tagged immediate `.tagged payload` and
returns `.scalar (.uint32 payload.toUInt32)`.
-/
theorem UnboxEvaluation.tagged_of_uint32
    {byteOrder : LeanCodegen.Runtime.ByteOrder}
    {value result : LeanCodegen.Runtime.Value}
    {source evaluated : LeanCodegen.Runtime.State}
    (unbox :
      LeanCodegen.Runtime.UnboxEvaluation byteOrder ImpureType.uint32 value
        source evaluated result) :
    ∃ payload,
      value = .tagged payload ∧ result = .scalar (.uint32 payload.toUInt32) := by
  generalize type_eq : ImpureType.uint32 = type at unbox
  cases unbox <;> try (simp [ImpureType.uint32, ImpureType.uint8,
    ImpureType.uint16, ImpureType.uint64, ImpureType.usize,
    ImpureType.float, ImpureType.float32] at type_eq)
  case uint32 payload => exact ⟨payload, rfl, rfl⟩

/--
A local whose source value is a tagged immediate in a typed source state is
emitted with the Surface-C object-pointer type.
-/
theorem SourceStateTyped.surfaceType_of_tagged
    {directContext : Direct.Context}
    {sourceState : LeanCodegen.Runtime.State}
    (typed : SourceStateTyped directContext sourceState)
    {localId : FVarId}
    {payload : Nat}
    (read : sourceState.read localId = some (.tagged payload))
    {name : String}
    {surfaceType : Surface.CType}
    (emission :
      directContext.local localId = .ok (.local name surfaceType)) :
    surfaceType = .leanObjectPointer := by
  obtain ⟨sourceType, typeLookup, valueTyped⟩ := typed read
  obtain ⟨localType, localTypeLookup, localTypeEmission⟩ :=
    Direct.Context.local_source_type emission
  have type_eq : localType = sourceType :=
    Option.some.inj (localTypeLookup.symm.trans typeLookup)
  subst type_eq
  cases valueTyped with
  | tagged _ _ objectEmission =>
      exact Except.ok.inj (localTypeEmission.symm.trans objectEmission)

/-- The LP64 context lowers `uint32_t` to the generated-main `uint32_t`. -/
theorem ofType_uint32_generatedMain :
    ToClight.ofType LP64ClightContext.context .uint32 =
      .ok LeanObjectTagClight.uint32Type := by
  simp [ToClight.ofType, LeanObjectTagClight.uint32Type, ToClight.intType,
    ToClight.ofSignedness, Pure.pure, Except.pure]

/--
The LP64 context lowers the emitted `lean_unbox_uint32` designator, without
setup, to the generated-main `lean_unbox_uint32` designator.
-/
theorem lowerUnboxUInt32Function_generatedMain
    (state : ToClight.State) :
    (ToClight.lowerExpr LP64ClightContext.context
      (Direct.runtimeFunctionWithPrototype
        "lean_unbox_uint32" .uint32 [.leanObjectPointer])).run state =
      .ok
        ({ setup := []
           value :=
             .variable
               Program.GeneratedMainInlineHeader.identifiers.unboxUInt32
               (ProjectionHeaderClight.unaryFunctionType
                 (InlineHeaderClight.objectPointerType
                   Program.GeneratedMainInlineHeader.identifiers)
                 LeanObjectTagClight.uint32Type) },
          state) := by
  have typeLowering :
      ToClight.ofType LP64ClightContext.context
          (.function .uint32 [.leanObjectPointer]) =
        .ok
          (ProjectionHeaderClight.unaryFunctionType
            (InlineHeaderClight.objectPointerType
              Program.GeneratedMainInlineHeader.identifiers)
            LeanObjectTagClight.uint32Type) := by
    simp [ProjectionHeaderClight.unaryFunctionType, ToClight.ofType,
      ToClight.ofTypes, InlineHeaderClight.objectPointerType,
      ofType_objectPointer_generatedMain,
      ofType_uint32_generatedMain,
      Bind.bind, Pure.pure, Except.bind, Except.pure]
  simpa [Direct.runtimeFunctionWithPrototype,
    ProjectionHeaderClight.unaryFunctionType,
    ToClight.decayArray, Clight.Expr.typeOf] using
    (ToClight.lower_global_expression LP64ClightContext.context state
      "lean_unbox_uint32" (.function .uint32 [.leanObjectPointer])
      Program.GeneratedMainInlineHeader.identifiers.unboxUInt32
      (ProjectionHeaderClight.unaryFunctionType
        (InlineHeaderClight.objectPointerType
          Program.GeneratedMainInlineHeader.identifiers)
        LeanObjectTagClight.uint32Type)
      rfl typeLowering)

/--
The real emission of `let y : UInt32 := unbox x` is one assignment whose LP64
lowering is `{ ; t = lean_unbox_uint32(x); } y = t;`, with the generated-main
`lean_unbox_uint32` designator and the generated local read of `x`.
-/
theorem unboxUInt32Lowering
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {memory : Memory.State}
    {valueId : FVarId}
    {sourceValue : LeanCodegen.Runtime.Value}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration)
    (argumentRead :
      AllocationCapturedLocalRead program runtime directContext loweringState
        targetLocals targetTemps allocation memory valueId sourceValue)
    (valueShape : declaration.value = .unbox valueId)
    (declarationType : declaration.type = ImpureType.uint32)
    (fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState LeanObjectTagClight.uint32Type) :
    Direct.emitLet directContext declaration =
        .ok
          [scalarBoxingSurfaceStatement destination
            (Direct.runtimeFunctionWithPrototype
              "lean_unbox_uint32" .uint32 [.leanObjectPointer])
            (.local argumentRead.sourceName argumentRead.sourceSurfaceType)
            .uint32] ∧
      (ToClight.lowerStatement LP64ClightContext.context
          (scalarBoxingSurfaceStatement destination
            (Direct.runtimeFunctionWithPrototype
              "lean_unbox_uint32" .uint32 [.leanObjectPointer])
            (.local argumentRead.sourceName argumentRead.sourceSurfaceType)
            .uint32)).run loweringState =
        .ok
          (scalarBoxingClightStatement destination
            (.variable
              Program.GeneratedMainInlineHeader.identifiers.unboxUInt32
              (ProjectionHeaderClight.unaryFunctionType
                (InlineHeaderClight.objectPointerType
                  Program.GeneratedMainInlineHeader.identifiers)
                LeanObjectTagClight.uint32Type))
            (ToClight.decayArray
              (ToClight.localExpr argumentRead.sourceBinding))
            LeanObjectTagClight.uint32Type fresh,
            fresh.finalState) := by
  constructor
  · have emitted :=
      SemanticBridge.emitLet_unbox_assignment valueShape
        destination.typeEmission argumentRead.argumentEmission
    have operationName :
        Direct.unboxOperationName ImpureType.uint32 = "lean_unbox_uint32" :=
      rfl
    have operationResultType :
        Direct.unboxOperationResultType ImpureType.uint32 = .uint32 :=
      rfl
    rw [declarationType, operationName, operationResultType] at emitted
    simpa [scalarBoxingSurfaceStatement,
      Direct.objectParameterTypes,
      Direct.runtimeCallWithPrototype] using emitted
  · have leftLowering :=
      SemanticBridge.lower_local_lvalue LP64ClightContext.context
        loweringState destination.generatedLocal.binding
        (Direct.binderName declaration.binderName)
        destination.destinationSurfaceType
        destination.generatedLocal.resolves destination.generatedLocal.kind
    have argumentLowering :=
      ScalarBoxing.lowerExprList_singleton LP64ClightContext.context
        loweringState
        (.local argumentRead.sourceName argumentRead.sourceSurfaceType)
        (ToClight.decayArray
          (ToClight.localExpr argumentRead.sourceBinding))
        argumentRead.lowerExpression
    have assignmentLowering :=
      ToClight.lower_assignment_call_no_setup
        LP64ClightContext.context loweringState loweringState loweringState
        loweringState fresh.finalState
        (.local (Direct.binderName declaration.binderName)
          destination.destinationSurfaceType)
        (Direct.runtimeFunctionWithPrototype
          "lean_unbox_uint32" .uint32 [.leanObjectPointer])
        [.local argumentRead.sourceName argumentRead.sourceSurfaceType]
        .uint32
        (.variable
          (ToClight.localExpr destination.generatedLocal.binding))
        (.variable
          Program.GeneratedMainInlineHeader.identifiers.unboxUInt32
          (ProjectionHeaderClight.unaryFunctionType
            (InlineHeaderClight.objectPointerType
              Program.GeneratedMainInlineHeader.identifiers)
            LeanObjectTagClight.uint32Type))
        [ToClight.decayArray
          (ToClight.localExpr argumentRead.sourceBinding)]
        LeanObjectTagClight.uint32Type
        fresh.identifier
        (by intro equality; cases equality)
        leftLowering (lowerUnboxUInt32Function_generatedMain loweringState)
        argumentLowering ofType_uint32_generatedMain
        fresh.lower
    simpa [scalarBoxingSurfaceStatement,
      scalarBoxingClightStatement,
      ToClight.assignLValue] using assignmentLowering

/--
The argument `x` of the generated `lean_unbox_uint32` call evaluates, at its
object-pointer parameter type, to the target value read from the
object-pointer local `x`.
-/
theorem unboxUInt32Argument
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {memory : Memory.State}
    {valueId : FVarId}
    {sourceValue : LeanCodegen.Runtime.Value}
    (argumentRead :
      AllocationCapturedLocalRead program runtime directContext loweringState
        targetLocals targetTemps allocation memory valueId sourceValue)
    (sourceType : argumentRead.sourceSurfaceType = .leanObjectPointer) :
    ClightSemantics.EvalExprList (clightModel program runtime) targetLocals
      targetTemps memory
      [ToClight.decayArray (ToClight.localExpr argumentRead.sourceBinding)]
      [InlineHeaderClight.objectPointerType
        Program.GeneratedMainInlineHeader.identifiers]
      [argumentRead.targetValue] :=
  .cons argumentRead.evaluation
    (argumentRead.toTargetRead.objectPointerCast sourceType) .nil

namespace LocatedEntryRelation

/--
The `UInt32` `unbox` step for every result relation: a `let y : UInt32 := unbox x`, from a located
entry of the `let` at lexical root `root` with no Clight tail, at the projection identifiers of the
generated-main inline header, a source state typed by `directContext` and a source execution of
the `let`, has a recursive generated-body simulation under `resultRelation` and
`executionContinuation` when its continuation `next` has one from the entry after the call
(`nextSimulation`). `nextSimulation` receives the call outcome, the source step of the `let`, the
preservation of every existing block by the call memory, the located entry of `next`, the typed
written source state and the execution of `next`. `certificate` gives the generated-main
definitions of the program, `functionNames` the function's emitted names, and `boxing` that the
unbox field of `primitives` refines the concrete `UnboxEvaluation`. The step calls
`lean_unbox_uint32` and assigns its result to the destination local; the source unbox leaves the
state unchanged.
-/
theorem unboxUInt32LetSimulation
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {loweringState : ToClight.State}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {root : Option LexicalRoot}
    (certificate :
      GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (boxing : LeanCodegen.Runtime.BoxingRefinement primitives)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {valueId : FVarId}
    (valueShape : declaration.value = .unbox valueId)
    (declarationType : declaration.type = ImpureType.uint32)
    (located :
      LocatedEntryRelation program runtime
        Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered.function
        lowered.stringTable functionContinuation loweringState targetLocals targetTemps
        allocation targetMemory sourceJoins sourceState (.let declaration next) [] root)
    (sourceTyped : SourceStateTyped directContext sourceState)
    (sourceExecution :
      Exec (Runtime.model primitives) sourceJoins sourceState (.let declaration next)
        sourceResult)
    (nextSimulation :
      ∀ {value : Runtime.Value} {childLowering : ToClight.State}
        {childTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
        {destination :
          LetLocal directContext LP64ClightContext.context loweringState declaration}
        (outcome :
          LetCallOutcome program runtime Program.GeneratedMainInlineHeader.identifiers.projection
            targetLocals allocation sourceState sourceState targetMemory destination value),
        EvalLet (Runtime.model primitives) sourceState declaration.type declaration.value
          sourceState value →
        targetMemory.PreservesExistingBlocks outcome.callMemory →
        LocatedEntryRelation program runtime
          Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered.function
          lowered.stringTable functionContinuation childLowering targetLocals childTemps
          outcome.laterAllocation outcome.finalMemory sourceJoins
          (sourceState.write declaration.fvarId value) next [] root →
        SourceStateTyped directContext (sourceState.write declaration.fvarId value) →
        Exec (Runtime.model primitives) sourceJoins (sourceState.write declaration.fvarId value)
          next sourceResult →
        Nonempty
          (RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation directContext
            LP64ClightContext.context childLowering (Clight1FunctionEntry program runtime)
            lowered.function executionContinuation targetLocals childTemps outcome.finalMemory
            sourceJoins (sourceState.write declaration.fvarId value) next sourceResult [])) :
    Nonempty
      (RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation directContext
        LP64ClightContext.context loweringState (Clight1FunctionEntry program runtime)
        lowered.function executionContinuation targetLocals targetTemps targetMemory
        sourceJoins sourceState (.let declaration next) sourceResult []) := by
  have notTail :
      Direct.isTailCall directContext (.let declaration next) = false :=
    isTailCall_let_unbox valueShape
  obtain ⟨evaluatedState, value, valueStep, nextExecution⟩ :=
    (Exec.let_iff _ _ _ _ _ _).mp sourceExecution
  have unboxStep :
      EvalLet (Runtime.model primitives) sourceState declaration.type
        (.unbox valueId) evaluatedState value := by
    simpa only [valueShape] using valueStep
  have inversion :
      ∀ {rt : RuntimeModel} {state state' : rt.State} {resultType : Expr}
        {result : rt.Value},
        EvalLet rt state resultType (.unbox valueId) state' result →
          ∃ input,
            rt.read state valueId = some input ∧
              rt.unbox resultType input state state' result := by
    intro rt state state' resultType result evaluation
    cases evaluation with
    | unbox sourceRead sourceUnbox => exact ⟨_, sourceRead, sourceUnbox⟩
  obtain ⟨input, sourceRead, sourceUnbox⟩ := inversion unboxStep
  have unbox :
      LeanCodegen.Runtime.UnboxEvaluation primitives.byteOrder
        ImpureType.uint32 input sourceState evaluatedState value := by
    have refined := boxing.unbox _ _ _ _ _ sourceUnbox
    rwa [declarationType] at refined
  obtain ⟨payload, input_eq, value_eq⟩ :=
    UnboxEvaluation.tagged_of_uint32 unbox
  rcases located.entry.invariant.lexicalEntry with ⟨lexicalEntry⟩
  have inScope : lexicalEntry.scope.variables valueId := by
    have letReady := LeanCodegen.CodeReady.letDecl_value lexicalEntry.ready
    rw [valueShape] at letReady
    exact letReady.1
  let read := lexicalEntry.capturedReads.capture inScope sourceRead
  have sourceSurfaceType :
      read.sourceSurfaceType = .leanObjectPointer := by
    rw [input_eq] at sourceRead
    exact sourceTyped.surfaceType_of_tagged sourceRead read.argumentEmission
  rcases located.entry.leadingLetLocal notTail with ⟨destination⟩
  obtain ⟨destinationBlock, destinationLookup⟩ :=
    located.letTargetLookup destination
  let fresh :=
    LP64ClightContext.freshIdentifierSupply.certificate loweringState
      LeanObjectTagClight.uint32Type
  obtain ⟨prefixEmission, statementLowering⟩ :=
    unboxUInt32Lowering destination read valueShape declarationType fresh
  have unboxAbsent :
      targetLocals
          Program.GeneratedMainInlineHeader.identifiers.unboxUInt32 =
        none :=
    ClightSemantics.FunctionEntry1LocalAllocation.localAbsent
      located.entry.invariant.localEntry.functionAllocation
      (functionNames.runtimeIdentifierAbsent "lean_unbox_uint32"
        Program.GeneratedMainInlineHeader.identifiers.unboxUInt32
        (RuntimeFunctionNames.generatedNameSeparation "lean_unbox_uint32"
          (by decide))
        rfl)
  have destinationSurfaceType :
      destination.destinationSurfaceType = .uint32 := by
    have emitted := destination.typeEmission
    rw [declarationType] at emitted
    exact (Except.ok.inj emitted).symm
  have destinationType :
      destination.generatedLocal.binding.type =
        LeanObjectTagClight.uint32Type := by
    have lowering := ofType_uint32_generatedMain
    rw [← destinationSurfaceType] at lowering
    exact
      Except.ok.inj
        (destination.generatedLocal.typeTranslation.symm.trans lowering)
  obtain ⟨evaluated_eq, outcome, preservation, outcomeSteps⟩ :=
    GeneratedFunctionStateRelation.unboxUInt32Assignment program
      runtime certificate
      (caller := lowered.function)
      located.entry.invariant.state unbox read.valueRelated
      (unboxUInt32Argument read sourceSurfaceType)
      unboxAbsent destination fresh destinationType destinationLookup
  subst evaluated_eq
  have childTyped :
      SourceStateTyped directContext
        (evaluatedState.write declaration.fvarId value) := by
    have valueTyped : GeneratedValueType value declaration.type := by
      rw [value_eq, declarationType]
      exact .scalar (.uint32 payload.toUInt32)
    intro localId sourceValue childRead
    exact
      sourceTyped.writeEmitted destination.localEmission
        destination.typeEmission valueTyped childRead
  obtain ⟨child⟩ :=
    nextSimulation outcome valueStep preservation
      (located.afterLetCall notTail prefixEmission statementLowering
        (by simp [scalarBoxingClightStatement,
          Clight.StatementList.declaredLabels,
          Clight.Statement.declaredLabels])
        outcome)
      childTyped nextExecution
  obtain ⟨_, steps⟩ :=
    outcomeSteps
      (.sequence
        (Clight.Statement.sourceSeq
          (child.simulation.clightStatements ++ []))
        executionContinuation)
  let resources :=
    RecursiveSimulation.BasicBlockSuccessor.Resources.singleStatement
      child.simulation
      (.ordinaryLet notTail valueStep child.simulation.sourceExecution)
      (emitBasicBlock_let_singleton notTail prefixEmission
        child.simulation.emission)
      statementLowering steps
      (by simp [scalarBoxingClightStatement])
      (recursiveBasicBlockSimulation_sourceSeq_append_ne_skip child)
  exact
    ⟨{
      simulation := resources.toSimulation
      derivation :=
        .successor child.derivation (.ordinaryLet notTail) resources
    }⟩

end LocatedEntryRelation

namespace LocatedRecursiveWith

/--
A `let y : UInt32 := unbox x` extends a recursive simulation `LocatedRecursiveWith` of its
continuation code at every root frame, invariant and result relation to the `let`, under the same
execution continuation, at the projection identifiers of the generated-main inline header, when
the `let` preserves the invariant (`preserves`, `LetPreservesWith`, `True` at `none`).
`certificate` gives the generated-main definitions of the program, `functionNames` the function's
emitted names, and `boxing` that the unbox field of `primitives` refines the concrete
`UnboxEvaluation`. The step calls `lean_unbox_uint32`, which preserves every existing block, and
assigns its result to the destination local, whose block is not reserved.
-/
theorem unboxUInt32Let
    {frame : Option RootFrame}
    {invariant : Option (Runtime.State → Prop)}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    (certificate :
      GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (boxing : LeanCodegen.Runtime.BoxingRefinement primitives)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {valueId : FVarId}
    (valueShape : declaration.value = .unbox valueId)
    (declarationType : declaration.type = ImpureType.uint32)
    (preserves : LetPreservesWith invariant primitives declaration)
    (nextRecursive :
      LocatedRecursiveWith frame invariant program runtime primitives
        Program.GeneratedMainInlineHeader.identifiers.projection directContext
        lowered functionContinuation executionContinuation targetLocals
        rootAllocation sourceJoins sourceResult resultRelation next) :
    LocatedRecursiveWith frame invariant program runtime primitives
      Program.GeneratedMainInlineHeader.identifiers.projection directContext
      lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation (.let declaration next) :=
  intro fun premises located sourceTyped holds rootExtension preserved sourceExecution =>
    LocatedEntryRelation.unboxUInt32LetSimulation certificate functionNames boxing valueShape
      declarationType located sourceTyped sourceExecution
      fun outcome valueStep preservation childLocated childTyped nextExecution =>
        nextRecursive.elim premises childLocated childTyped (preserves.holds holds valueStep)
          (rootExtension.trans outcome.allocationExtension)
          ((preserved.existing premises preservation).assignLocation
            (assignedMemory := outcome.finalMemory) premises outcome.destinationLookup
            outcome.assignment)
          nextExecution

end LocatedRecursiveWith

end LeanCodegen.CompCert.V318.Concrete.Runtime
