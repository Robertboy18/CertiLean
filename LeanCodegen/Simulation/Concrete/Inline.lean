/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.CompCert.V318.Concrete.Laws
import LeanCodegen.Simulation.Concrete.State
import LeanCodegen.Simulation.Call.Literal

/-!
# Concrete inline helpers

The Clight1 executions of the header helpers on the concrete model: the internal
execution laws, `lean_box(0)`, and the natural-literal helpers with their
arguments, arithmetic, identifier separation and local readback.
-/

/-!
## Concrete Clight1 internal execution laws

This module closes the concrete memory obligations left abstract by the
source-stage Clight1 execution combinators. A nested internal helper may
advance the allocation frontier while preserving every caller block. That
preservation transfers memory-bound local reads and is sufficient to
construct exact local cleanup at return.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Laws

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Clight1.InternalExecution

/-- Concrete pre-`SimplLocals` function-entry relation. -/
abbrev Clight1FunctionEntry
    (program : CheckedProgram)
    (runtime : Runtime.Interface) :
    ClightSemantics.FunctionEntry (clightModel program runtime) :=
  ClightSemantics.FunctionEntry1
    (clightModel program runtime)
    (allocator program runtime)

/-- A memory-bound read exists for a singleton by-value parameter. -/
theorem singletonParameterRead_nonempty
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {function : Clight.Function}
    {argument : Value}
    {initialMemory bodyMemory : Memory.State}
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {identifier : Clight.Ident}
    {type : Clight.CType}
    (entry :
      Clight1FunctionEntry program runtime function [argument]
        initialMemory locals temps bodyMemory)
    (parameters_eq : function.parameters = [(identifier, type)])
    (readback :
      ClightSemantics.AssignmentReadback
        (clightModel program runtime) type argument) :
    Nonempty
      (LocalRead (clightModel program runtime) locals bodyMemory
        identifier type argument) := by
  obtain ⟨block, lookup, dereference⟩ :=
    entry.singletonParameterDereference parameters_eq rfl readback
  exact ⟨⟨block, lookup, dereference⟩⟩

/-- A read from a preserved caller block remains valid after an inner call. -/
def localReadOfPreservesExistingBlocks
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {earlier later : Memory.State}
    {identifier : Clight.Ident}
    {type : Clight.CType}
    {value : Value}
    (read :
      LocalRead (clightModel program runtime) locals earlier
        identifier type value)
    (preservation :
      earlier.PreservesExistingBlocks later)
    (valid : earlier.validBlock read.block) :
    LocalRead (clightModel program runtime) locals later
      identifier type value where
  block := read.block
  lookup := read.lookup
  dereference := by
    have earlierDereference :
        Memory.dereferenceLocation type earlier read.block Offset.zero
            .full =
          some value := by
      exact read.dereference
    change
      Memory.dereferenceLocation type later read.block Offset.zero
          .full =
        some value
    rw [← preservation.dereferenceLocation
      valid type Offset.zero .full]
    exact earlierDereference

/--
A memory-bound local read established immediately after function entry
survives any later execution preserving the entry blocks.
-/
def LocalRead.afterEntryPreservation
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {function : Clight.Function}
    {arguments : List Value}
    {initialMemory bodyMemory laterMemory : Memory.State}
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {identifier : Clight.Ident}
    {type : Clight.CType}
    {value : Value}
    (entry :
      Clight1FunctionEntry program runtime function arguments
        initialMemory locals temps bodyMemory)
    (read :
      LocalRead (clightModel program runtime) locals bodyMemory
        identifier type value)
    (preservation :
      bodyMemory.PreservesExistingBlocks laterMemory) :
    LocalRead (clightModel program runtime) locals laterMemory
      identifier type value :=
  localReadOfPreservesExistingBlocks read preservation
    ((Memory.functionEntry_localAllocationInvariant
      program runtime entry).blockValid read.lookup)

/--
Close any concrete execution record whose only missing field is exact local
cleanup after a block-preserving body execution.
-/
theorem executionWithCleanup
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {function : Clight.Function}
    {arguments : List Value}
    {initialMemory bodyMemory laterMemory : Memory.State}
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    (entry :
      Clight1FunctionEntry program runtime function arguments
        initialMemory locals temps bodyMemory)
    (bodyPreservation :
      bodyMemory.PreservesExistingBlocks laterMemory)
    (Execution : Memory.State → Type)
    (build :
      ∀ finalMemory,
        (clightModel program runtime).freeLocals
            ((clightModel program runtime).blocksOfLocals locals)
            laterMemory finalMemory →
          Execution finalMemory) :
    ∃ finalMemory,
      Nonempty (Execution finalMemory) ∧
        initialMemory.PreservesExistingBlocks finalMemory := by
  obtain ⟨finalMemory, freeLocals, preservation⟩ :=
    Memory.functionEntry_freeLocalsAfterPreservation
      program runtime entry bodyPreservation
  exact
    ⟨finalMemory, ⟨build finalMemory freeLocals⟩, preservation⟩

/-- Direct-return specialization of `executionWithCleanup`. -/
theorem executionWithDirectCleanup
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {function : Clight.Function}
    {arguments : List Value}
    {initialMemory bodyMemory : Memory.State}
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    (entry :
      Clight1FunctionEntry program runtime function arguments
        initialMemory locals temps bodyMemory)
    (Execution : Memory.State → Type)
    (build :
      ∀ finalMemory,
        (clightModel program runtime).freeLocals
            ((clightModel program runtime).blocksOfLocals locals)
            bodyMemory finalMemory →
          Execution finalMemory) :
    ∃ finalMemory,
      Nonempty (Execution finalMemory) ∧
        initialMemory.PreservesExistingBlocks finalMemory :=
  executionWithCleanup program runtime entry
    (Memory.State.PreservesExistingBlocks.refl bodyMemory)
    Execution build

end LeanCodegen.CompCert.V318.Concrete.Laws

/-!
## The post-`SimplLocals` entry relation and the `lean_box(0)` argument

`Clight2FunctionEntry` is CompCert's `function_entry2` on the concrete LP64 model;
`boxZeroArgument_eq` reads the generated argument of `lean_box(0)` as the unsigned
64-bit zero.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.EmitC.Simulation

/-- Post-`SimplLocals` function-entry relation for generated Clight. -/
abbrev Clight2FunctionEntry
    (program : CheckedProgram)
    (runtime : Runtime.Interface) :
    ClightSemantics.FunctionEntry (clightModel program runtime) :=
  ClightSemantics.FunctionEntry2
    (clightModel program runtime)
    (allocator program runtime)

/--
The generated zero argument of `lean_box(0)` is the concrete unsigned
64-bit zero consumed by the helper body.
-/
theorem boxZeroArgument_eq
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {memory : Memory.State}
    (arguments :
      BoxExecution.ArgumentExecution
        (clightModel program runtime) LP64ClightContext.context
        targetLocals targetTemps memory) :
    arguments.value = .long Word64.zero := by
  have expressionShape :=
    emittedNatLiteralClightExpr_lp64
      LP64ClightContext.context 0 rfl (by omega)
  have valueShape :=
    emittedNatLiteralValue_lp64
      (clightModel program runtime) LP64ClightContext.context 0 rfl
        (by omega)
  have cast_eq := arguments.cast
  rw [valueShape, expressionShape] at cast_eq
  simp [Clight.Expr.typeOf, clightModel, Scalar.cast, classifyCast,
    InitializationHeaderClight.sizeType, LP64ClightContext.context,
    Surface.TargetModel.lp64,
    ToClight.intType, ToClight.ofSignedness, Word32.toLong] at cast_eq
  exact cast_eq.symm

end LeanCodegen.CompCert.V318.Concrete.Runtime

/-!
## Concrete Clight1 execution of `lean_box(0)`

This module executes the exact source-stage helper used by complete CompCert
composition. Function entry allocates the `size_t` parameter in memory, the
restored body reads that block, and function return frees all helper-local
blocks. The resulting memory need not be definitionally equal to the caller
memory, but every block valid before the call remains valid with unchanged
contents and permissions.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.EmitC

/-- 64-bit word produced by the shift in `lean_box`. -/
def boxShiftedWord (argument : UInt64) : UInt64 :=
  Word64.ofBits (FixedWidth.shiftLeft argument.toBitVec 1)

/-- Tagged word returned by `lean_box` on LP64. -/
def boxTaggedWord (argument : UInt64) : UInt64 :=
  Word64.bitOr (boxShiftedWord argument) Word64.one

/-- Assignment readback for an arbitrary concrete LP64 `size_t` argument. -/
theorem boxSizeReadback
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (argument : UInt64) :
    ClightSemantics.AssignmentReadback
      (clightModel program runtime)
      (InitializationHeaderClight.sizeType LP64ClightContext.context)
      (.long argument) := by
  change
    ClightSemantics.AssignmentReadback
      (clightModel program runtime)
      (.long .unsigned Clight.noAttr)
      (.long argument)
  apply
    (byValueAssignment program runtime).byValueReadback
      (.long .unsigned Clight.noAttr)
  intro memory
  rfl

/--
Source-stage execution of `lean_box` on an arbitrary LP64 word,
including cleanup and caller memory preservation.
-/
theorem clight1BoxExecution_nonempty
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (ids : InitializationHeaderClight.Identifiers)
    (argument : UInt64)
    (initialMemory : Memory.State) :
    ∃ finalMemory,
      Nonempty
        (Clight1.BoxExecution.BodyExecution
          LP64ClightContext.context
          (clightModel program runtime)
          (Clight1FunctionEntry program runtime)
          ids (.long argument) (.long (boxTaggedWord argument))
          initialMemory finalMemory) ∧
        initialMemory.PreservesExistingBlocks finalMemory := by
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    functionEntry_nonempty program runtime
      (Clight1.InitializationHeader.boxFunction
        LP64ClightContext.context ids)
      [.long argument] initialMemory
      (by simp)
      (by
        intro parameter member
        simp only [
          Clight1.InitializationHeader.boxFunction_parameters,
          List.mem_singleton] at member
        subst parameter
        exact .long _ _)
      (by simp)
  obtain ⟨parameter⟩ :=
    singletonParameterRead_nonempty entry
      (Clight1.InitializationHeader.boxFunction_parameters
        LP64ClightContext.context ids)
      (boxSizeReadback program runtime argument)
  exact
    executionWithDirectCleanup program runtime entry
      (fun finalMemory =>
        Clight1.BoxExecution.BodyExecution
          LP64ClightContext.context
          (clightModel program runtime)
          (Clight1FunctionEntry program runtime)
          ids (.long argument) (.long (boxTaggedWord argument))
          initialMemory finalMemory)
      (fun finalMemory freeLocals => {
        bodyMemory
        locals
        temps
        shiftedValue := .long (boxShiftedWord argument)
        taggedValue := .long (boxTaggedWord argument)
        pointerValue := .long (boxTaggedWord argument)
        entry
        parameter
        parameterCast := by rfl
        shift := by rfl
        combine := by rfl
        pointerCast := by rfl
        returnCast := by rfl
        freeLocals
      })

/--
Source-stage execution of `lean_box(0)`, including cleanup and caller
memory preservation.
-/
theorem clight1BoxZeroExecution_nonempty
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (ids : InitializationHeaderClight.Identifiers)
    (initialMemory : Memory.State) :
    ∃ finalMemory,
      Nonempty
        (Clight1.BoxExecution.BodyExecution
          LP64ClightContext.context
          (clightModel program runtime)
          (Clight1FunctionEntry program runtime)
          ids (.long Word64.zero) (.long Word64.one)
          initialMemory finalMemory) ∧
        initialMemory.PreservesExistingBlocks finalMemory := by
  have taggedZero :
      boxTaggedWord Word64.zero = Word64.one := by
    decide
  obtain ⟨finalMemory, execution, preservation⟩ :=
    clight1BoxExecution_nonempty
      program runtime ids Word64.zero initialMemory
  rw [taggedZero] at execution
  exact ⟨finalMemory, execution, preservation⟩

/--
Concrete automatic-variable allocation advances the block frontier by
exactly the number of declarations allocated.
-/
private theorem allocateVariables_nextBlock_toNat
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {initialLocals finalLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {initialMemory finalMemory : Memory.State}
    {variables : List (Clight.Ident × Clight.CType)}
    (allocation :
      ClightSemantics.AllocateVariables
        (clightModel program runtime)
        (allocator program runtime)
        initialLocals initialMemory variables
        finalLocals finalMemory) :
    finalMemory.nextBlock.toNat =
      initialMemory.nextBlock.toNat + variables.length := by
  induction allocation with
  | nil =>
      rfl
  | cons locals memory identifier type variables allocatedMemory
      finalMemory block finalLocals allocationStep allocationTail
      inductionHypothesis =>
      have allocationFrontier :
          allocatedMemory.nextBlock.toNat =
            memory.nextBlock.toNat + 1 := by
        have equation :=
          congrArg (fun result => result.1.nextBlock.toNat)
            allocationStep
        simpa [allocator, Memory.State.allocate,
          FrontendHelpers.positiveSucc_toNat] using equation.symm
      rw [inductionHypothesis, allocationFrontier]
      simp only [List.length_cons]
      omega

/--
Concrete parameter binding writes existing blocks and therefore leaves the
allocation frontier unchanged.
-/
private theorem bindParameters_nextBlock
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {initialMemory finalMemory : Memory.State}
    {parameters : List (Clight.Ident × Clight.CType)}
    {arguments : List Value}
    (binding :
      ClightSemantics.BindParameters
        (clightModel program runtime) locals initialMemory
        parameters arguments finalMemory) :
    finalMemory.nextBlock = initialMemory.nextBlock := by
  apply
    binding.preservesMemoryInvariantWithLookup
      (fun memory =>
        memory.nextBlock = initialMemory.nextBlock)
  · intro memory assignedMemory identifier type block value _ assignment invariant
    exact
      (Memory.nextBlock_assignLocation assignment).trans invariant
  · rfl

/--
Concrete Clight1 function entry advances the frontier only through local
allocation; binding incoming parameter values does not allocate.
-/
private theorem functionEntry1_nextBlock_toNat
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {function : Clight.Function}
    {arguments : List Value}
    {initialMemory finalMemory : Memory.State}
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    (entry :
      Clight1FunctionEntry program runtime function arguments
        initialMemory locals temps finalMemory) :
    finalMemory.nextBlock.toNat =
      initialMemory.nextBlock.toNat +
        (function.parameters ++ function.variables).length := by
  cases entry with
  | intro allocatedMemory namesNodup allocation parameters temporaries =>
      rw [bindParameters_nextBlock program runtime parameters]
      exact
        allocateVariables_nextBlock_toNat
          program runtime allocation

/--
Every exact source-stage `lean_box` execution advances the concrete
allocation frontier by its one memory-bound parameter. Parameter assignment
and local cleanup leave that frontier unchanged.
-/
theorem clight1BoxExecution_nextBlock
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (ids : InitializationHeaderClight.Identifiers)
    (argumentValue resultValue : Value)
    (initialMemory finalMemory : Memory.State)
    (execution :
      Clight1.BoxExecution.BodyExecution
        LP64ClightContext.context
        (clightModel program runtime)
        (Clight1FunctionEntry program runtime)
        ids argumentValue resultValue initialMemory finalMemory) :
    finalMemory.nextBlock =
      FrontendHelpers.positiveSucc initialMemory.nextBlock := by
  apply Clight.Positive.toNat_injective
  rw [Memory.State.nextBlock_freeList execution.freeLocals]
  rw [functionEntry1_nextBlock_toNat program runtime execution.entry]
  simp only [
    Clight1.InitializationHeader.boxFunction_parameters,
    Clight1.InitializationHeader.boxFunction_variables,
    List.append_nil,
    List.length_singleton,
    FrontendHelpers.positiveSucc_toNat]

end LeanCodegen.CompCert.V318.Concrete.Runtime

/-!
## Concrete arguments for source-stage natural-literal calls

This module discharges the LP64 cast performed at a generated
`lean_unsigned_to_nat` call site. It also packages the emitted singleton
argument as the execution record consumed by the source-stage call theorem.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime.Clight1Literal

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC

/--
Every generated unsigned natural below `UInt32.size` casts to its exact
`UInt32` representation in the concrete LP64 model.
-/
theorem unsignedArgumentCastAvailable
    (program : CheckedProgram)
    (runtime : Runtime.Interface) :
    LiteralCallExecution.UnsignedArgumentCastAvailable
      (clightModel program runtime) LP64ClightContext.context := by
  intro value memory range
  refine ⟨.int (UInt32.ofNat value), ?_⟩
  have fit : value < 2 ^ 32 := by
    have bound := UInt32.toNat_lt (UInt32.ofNat value)
    rwa [UInt32.toNat_ofNat_of_lt' range] at bound
  simp [-Nat.reducePow, LiteralLowering.emittedIntegerLiteralValue,
    LiteralLowering.emittedIntegerLiteralClightExpr,
    Surface.integerLiteralType, Surface.fitsUnsignedDecimal,
    LP64ClightContext.context, Surface.IntegerModel.lp64,
    Surface.TargetModel.lp64, fit,
    Clight.Expr.typeOf, ToClight.intType, ToClight.ofSignedness,
    RuntimeHeaderClight.uint32Type,
    InitializationHeaderClight.uint32Type,
    clightModel, Scalar.cast, classifyCast]

/--
The exact emitted singleton argument evaluates and casts to
`UInt32.ofNat value`.
-/
theorem unsignedArgumentExecution_nonempty
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (temps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (memory : Memory.State)
    (value : Nat)
    (range : value < UInt32.size) :
    Nonempty
      (Clight1.LiteralCallExecution.UnsignedArgumentExecution
        (clightModel program runtime) LP64ClightContext.context
        locals temps memory value) := by
  exact
    LiteralCallExecution.unsignedArgumentExecutes range
      (unsignedArgumentCastAvailable program runtime)

/--
The converted value stored in any concrete unsigned-argument execution record
is uniquely the `UInt32` representation of the emitted natural.
-/
theorem unsignedArgumentConverted_eq
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {memory : Memory.State}
    {value : Nat}
    (execution :
      Clight1.LiteralCallExecution.UnsignedArgumentExecution
        (clightModel program runtime) LP64ClightContext.context
        locals temps memory value)
    (range : value < UInt32.size) :
    execution.converted = .int (UInt32.ofNat value) := by
  have fit : value < 2 ^ 32 := by
    have bound := UInt32.toNat_lt (UInt32.ofNat value)
    rwa [UInt32.toNat_ofNat_of_lt' range] at bound
  have cast := execution.cast
  simp [-Nat.reducePow, LiteralLowering.emittedIntegerLiteralValue,
    LiteralLowering.emittedIntegerLiteralClightExpr,
    Surface.integerLiteralType, Surface.fitsUnsignedDecimal,
    LP64ClightContext.context, Surface.IntegerModel.lp64,
    Surface.TargetModel.lp64, fit,
    Clight.Expr.typeOf, ToClight.intType, ToClight.ofSignedness,
    RuntimeHeaderClight.uint32Type,
    InitializationHeaderClight.uint32Type,
    clightModel, Scalar.cast, classifyCast] at cast
  exact cast.symm

end LeanCodegen.CompCert.V318.Concrete.Runtime.Clight1Literal

namespace LeanCodegen.Tactic.Header.Division

/-- The literals of `INT64_MAX`, `INT64_MIN` and the 64-bit word with every bit set (`SIZE_MAX` at
LP64), as powers of two: the only facts about 64-bit literals that
`Clight1Literal.sizeMaximum_shiftRight` below and the values of `Tactic.Header.SignedArithmetic`
(`Division.longMinimum_value`, ...) use. It is stated here, upstream of both. -/
theorem int64_literals : 2 ^ (64 - 1) - 1 = 9223372036854775807 ∧
    2 ^ (64 - 1) = 9223372036854775808 ∧ 2 ^ 64 - 1 = 18446744073709551615 :=
  ⟨rfl, rfl, rfl⟩

end LeanCodegen.Tactic.Header.Division

/-!
## Concrete LP64 arithmetic for source-stage natural literals

This module normalizes the fixed-width operations used by the restored
`lean_unsigned_to_nat`, `lean_usize_to_nat`, and `lean_box` helpers. The
results are independent of memory and are reused by the concrete call and
cleanup certificates.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime.Clight1Literal

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC

/-- LP64 widening performed at the unsigned-to-`size_t` call boundary. -/
def widenedUInt32 (value : UInt32) : UInt64 :=
  Word32.toLong .unsigned value

/-- Unsigned 32-to-64 extension preserves the mathematical value exactly. -/
theorem widenedUInt32_eq_ofNat
    (value : UInt32) :
    widenedUInt32 value = UInt64.ofNat value.toNat := by
  apply UInt64.toBitVec_inj.mp
  simp [widenedUInt32, Word32.toLong]

/-- The LP64 small-natural bound is the largest signed 64-bit word. -/
def smallNatLimitWord : UInt64 :=
  UInt64.ofNat (2 ^ 63 - 1)

/-- Shifting the exact LP64 `SIZE_MAX` expression computes the small bound. -/
theorem sizeMaximum_shiftRight
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (memory : Memory.State) :
    (clightModel program runtime).binary .shiftRight
        (Clight1.LiteralExecution.sizeMaximumValue
          LP64ClightContext.context (clightModel program runtime))
        (LiteralInlineClight.sizeType LP64ClightContext.context)
        (.int (UInt32.ofNat 1))
        LiteralInlineClight.signedIntType memory =
      some (.long smallNatLimitWord) := by
  show ((FixedWidth.shiftRight? .unsigned (UInt64.ofNat 18446744073709551615).toBitVec
      (UInt32.ofNat 1).toNat).map Word64.ofBits).map Value.long = _
  have one : (UInt32.ofNat 1).toNat = 1 :=
    UInt32.toNat_ofNat'.trans (Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by decide)))
  have maximum : (UInt64.ofNat 18446744073709551615).toNat = 2 ^ 64 - 1 := by
    rewrite [← LeanCodegen.Tactic.Header.Division.int64_literals.2.2]
    exact UInt64.toNat_ofNat'.trans (Nat.mod_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos 64) Nat.one_pos))
  have limit : smallNatLimitWord.toNat = 2 ^ 63 - 1 :=
    UInt64.toNat_ofNat'.trans (Nat.mod_eq_of_lt
      (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by decide) (by decide))))
  have half : (2 ^ 64 - 1) / 2 ^ 1 = 2 ^ 63 - 1 := by
    rewrite [Nat.pow_one, (Nat.pow_succ 2 63 : (2 : Nat) ^ 64 = 2 ^ 63 * 2)]
    have positive := Nat.two_pow_pos 63
    generalize 2 ^ 63 = k at positive ⊢
    omega
  have word :
      Word64.ofBits (FixedWidth.unsignedShiftRight
        (UInt64.ofNat 18446744073709551615).toBitVec 1) = smallNatLimitWord := by
    apply UInt64.toNat_inj.mp
    rewrite [limit]
    show ((UInt64.ofNat 18446744073709551615).toBitVec >>> 1).toNat = _
    rewrite [BitVec.toNat_ushiftRight]
    show (UInt64.ofNat 18446744073709551615).toNat >>> 1 = _
    rewrite [maximum, Nat.shiftRight_eq_div_pow]
    exact half
  have unfold :
      ∀ (bits : FixedWidth.Word 64) (amount : Nat),
        FixedWidth.shiftRight? .unsigned bits amount =
          if amount < 64 then
            some (FixedWidth.unsignedShiftRight bits amount)
          else
            none :=
    fun _ _ => rfl
  rewrite [one, unfold, ite_eq_left (by decide : 1 < 64)]
  exact congrArg (fun bits => some (Value.long bits)) word

/-- Unsigned 32-to-64 extension keeps the natural value. -/
theorem widenedUInt32_toNat (value : UInt32) :
    (widenedUInt32 value).toNat = value.toNat := by
  rw [widenedUInt32_eq_ofNat]
  have : value.toNat < 2 ^ 32 := value.toNat_lt_size
  exact UInt64.toNat_ofNat_of_lt' (by change _ < 2 ^ 64; omega)

/-- Every zero-extended `UInt32` lies below the LP64 small-natural bound `2 ^ 63`. -/
theorem widenedUInt32_toNat_lt (value : UInt32) :
    (widenedUInt32 value).toNat <
      LeanCodegen.Runtime.smallNatBound LeanCodegen.RuntimeLimits.lean64 := by
  rw [widenedUInt32_toNat, LeanCodegen.Runtime.smallNatBound_lean64]
  exact Nat.lt_of_lt_of_le (UInt32.toNat_lt value) (Nat.pow_le_pow_right (by decide) (by decide))

/-- A 64-bit word `n` with `n.toNat < smallNatBound lean64` (`2 ^ 63`) is at most
`smallNatLimitWord` (`LEAN_MAX_SMALL_NAT`, `SIZE_MAX >> 1`) as an unsigned word. -/
theorem unsignedLessEqual_smallNatLimitWord {n : UInt64}
    (small : n.toNat < LeanCodegen.Runtime.smallNatBound LeanCodegen.RuntimeLimits.lean64) :
    Word64.unsignedLessEqual n smallNatLimitWord = true := by
  rw [LeanCodegen.Runtime.smallNatBound_lean64] at small
  have fit : 2 ^ 63 - 1 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by decide) (by decide))
  have limit : smallNatLimitWord.toNat = 2 ^ 63 - 1 :=
    (UInt64.toNat_ofNat' (n := 2 ^ 63 - 1)).trans (Nat.mod_eq_of_lt fit)
  show decide (n.toNat ≤ smallNatLimitWord.toNat) = true
  rw [limit]
  exact decide_eq_true (Nat.le_sub_one_of_lt small)

/-- The comparison `n <= LEAN_MAX_SMALL_NAT` of `lean_usize_to_nat` is true (`1`) in C semantics
for every `size_t` word `n` with `n.toNat < smallNatBound lean64`, in every memory. -/
theorem smallNat_compare_of_lt
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (memory : Memory.State)
    {n : UInt64}
    (small : n.toNat < LeanCodegen.Runtime.smallNatBound LeanCodegen.RuntimeLimits.lean64) :
    (clightModel program runtime).binary .lessEqual
        (.long n)
        (LiteralInlineClight.sizeType LP64ClightContext.context)
        (.long smallNatLimitWord)
        (LiteralInlineClight.sizeType LP64ClightContext.context)
        memory =
      some (.int Word32.one) := by
  simp [
    clightModel,
    Scalar.binary,
    Scalar.compare,
    Scalar.binaryArithmetic,
    Scalar.evaluateWord64,
    Scalar.cast,
    Scalar.valueOfBool,
    Scalar.compareWord64,
    LiteralInlineClight.sizeType,
    InitializationHeaderClight.sizeType,
    LP64ClightContext.context,
    Surface.TargetModel.lp64,
    Surface.IntegerModel.lp64,
    typeConversion,
    removeAttributes,
    changeAttributes,
    classifyCompare,
    classifyBinaryArithmetic,
    binaryArithmeticType,
    classifyCast,
    Scalar.comparisonOfOperation,
    unsignedLessEqual_smallNatLimitWord small]

/-- The comparison result used for the small branch is true in C semantics. -/
theorem smallNat_boolValue
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (memory : Memory.State) :
    (clightModel program runtime).boolValue
        (.int Word32.one) LiteralInlineClight.signedIntType memory =
      some true :=
  Scalar.boolValue_int (Memory.scalarContext program.composites)
    (type := LiteralInlineClight.signedIntType) rfl Word32.one memory

/-- **`lean_box` of a `size_t` word is its tagged word.** For every 64-bit word `n`,
`(n << 1) | 1` is `taggedWord n.toNat`, the word `2 * n.toNat + 1` modulo `2 ^ 64`. -/
theorem boxTaggedWord_eq_taggedWord (n : UInt64) :
    boxTaggedWord n = taggedWord n.toNat := by
  apply UInt64.toBitVec_inj.mp
  simp [boxTaggedWord, boxShiftedWord, taggedWord, Word64.bitOr, Word64.one,
    Word64.repr, Word64.ofBits, FixedWidth.bitOr, FixedWidth.shiftLeft, FixedWidth.repr]
  have hand : (n.toBitVec <<< 1) &&& 1#64 = 0#64 := by
    ext i hi
    simp
    intro hi0 _
    exact hi0
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ hand]
  have hshift : n.toBitVec <<< 1 = 2#64 * n.toBitVec := by
    rw [← BitVec.twoPow_mul_eq_shiftLeft]
    rfl
  rw [hshift]

/-- Boxing the widened word yields the canonical tagged natural encoding. -/
theorem boxTaggedWord_widenedUInt32
    (value : UInt32) :
    boxTaggedWord (widenedUInt32 value) = taggedWord value.toNat :=
  (boxTaggedWord_eq_taggedWord _).trans (congrArg taggedWord (widenedUInt32_toNat value))

end LeanCodegen.CompCert.V318.Concrete.Runtime.Clight1Literal

/-!
## LP64 identifier separation for source-stage literal helpers

The concrete lowering context assigns source names and compiler-generated
temporaries to disjoint identifier spaces. This module extracts the exact
equalities and inequalities needed by the restored literal-helper bodies from
the checked runtime-header certificate.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime.Clight1Literal

open LeanCodegen.EmitC

namespace IdentifierFacts

/-- The restored literal parameter is the concrete LP64 atom for `n`. -/
theorem parameterIdentifier_eq
    {header : Program.HeaderBoundary}
    (certificate :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
        LP64ClightContext.context header) :
    certificate.literalIds.parameter =
      LP64ClightContext.sourceIdentifier "n" := by
  have resolved :=
    certificate.inline.literalIdentifiers.parameterIdentifier_eq
  change
    some (LP64ClightContext.sourceIdentifier "n") =
      some certificate.literalIds.parameter at resolved
  exact (Option.some.inj resolved).symm

/-- The first literal call result uses concrete fresh identifier zero. -/
theorem firstCallTemporaryIdentifier_eq
    {header : Program.HeaderBoundary}
    (certificate :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
        LP64ClightContext.context header) :
    certificate.literalIds.firstCallTemporary =
      LP64ClightContext.freshIdentifier 0 := by
  have resolved :=
    certificate.inline.literalIdentifiers.firstCallTemporaryIdentifier_eq
  change
    some (LP64ClightContext.freshIdentifier 0) =
      some certificate.literalIds.firstCallTemporary at resolved
  exact (Option.some.inj resolved).symm

/-- The second literal call result uses concrete fresh identifier one. -/
theorem secondCallTemporaryIdentifier_eq
    {header : Program.HeaderBoundary}
    (certificate :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
        LP64ClightContext.context header) :
    certificate.literalIds.secondCallTemporary =
      LP64ClightContext.freshIdentifier 1 := by
  have resolved :=
    certificate.inline.literalIdentifiers.secondCallTemporaryIdentifier_eq
  change
    some (LP64ClightContext.freshIdentifier 1) =
      some certificate.literalIds.secondCallTemporary at resolved
  exact (Option.some.inj resolved).symm

/-- The source parameter cannot alias the first generated call temporary. -/
theorem parameter_ne_firstCallTemporary
    {header : Program.HeaderBoundary}
    (certificate :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
        LP64ClightContext.context header) :
    certificate.literalIds.parameter ≠
      certificate.literalIds.firstCallTemporary := by
  rw [parameterIdentifier_eq certificate,
    firstCallTemporaryIdentifier_eq certificate]
  exact LP64ClightContext.sourceIdentifier_ne_freshIdentifier "n" 0

/-- The source parameter cannot alias the second generated call temporary. -/
theorem parameter_ne_secondCallTemporary
    {header : Program.HeaderBoundary}
    (certificate :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
        LP64ClightContext.context header) :
    certificate.literalIds.parameter ≠
      certificate.literalIds.secondCallTemporary := by
  rw [parameterIdentifier_eq certificate,
    secondCallTemporaryIdentifier_eq certificate]
  exact LP64ClightContext.sourceIdentifier_ne_freshIdentifier "n" 1

/-- The global `lean_box` atom cannot be shadowed by the literal parameter. -/
theorem boxIdentifier_ne_parameter
    {header : Program.HeaderBoundary}
    (certificate :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
        LP64ClightContext.context header) :
    certificate.initializationIds.box ≠
      certificate.literalIds.parameter := by
  have boxResolved := certificate.boxIdentifier_eq
  change
    some (LP64ClightContext.sourceIdentifier "lean_box") =
      some certificate.initializationIds.box at boxResolved
  rw [← Option.some.inj boxResolved, parameterIdentifier_eq certificate]
  intro equality
  have namesEqual :=
    LP64ClightContext.sourceIdentifier_injective equality
  exact (by decide : "lean_box" ≠ "n") namesEqual

/--
The global `lean_usize_to_nat` atom cannot be shadowed by the restored
`lean_unsigned_to_nat` parameter.
-/
theorem usizeToNatIdentifier_ne_parameter
    {header : Program.HeaderBoundary}
    (certificate :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
        LP64ClightContext.context header) :
    certificate.literalIds.usizeToNat ≠
      certificate.literalIds.parameter := by
  have usizeResolved := certificate.usizeToNatIdentifier_eq
  change
    some
        (LP64ClightContext.sourceIdentifier
          LiteralInlineClight.usizeToNatName) =
      some certificate.literalIds.usizeToNat at usizeResolved
  rw [← Option.some.inj usizeResolved,
    parameterIdentifier_eq certificate]
  intro equality
  have namesEqual :=
    LP64ClightContext.sourceIdentifier_injective equality
  exact
    (by decide :
      LiteralInlineClight.usizeToNatName ≠ "n") namesEqual

end IdentifierFacts

end LeanCodegen.CompCert.V318.Concrete.Runtime.Clight1Literal

/-!
## Concrete local readback for source-stage literal helpers

The restored literal wrappers bind source parameters in memory. This module
provides the concrete assignment-readback facts used to recover those values
after Clight1 function entry.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime.Clight1Literal

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.EmitC

/-- A concrete unsigned 32-bit word reads back from a `uint32_t` parameter. -/
theorem uint32Readback
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (value : UInt32) :
    ClightSemantics.AssignmentReadback
      (clightModel program runtime)
      LiteralInlineClight.uint32Type
      (.int value) := by
  apply
    (byValueAssignment program runtime).byValueReadback
      (.int _ _ _)
  intro memory
  rfl

end LeanCodegen.CompCert.V318.Concrete.Runtime.Clight1Literal

/-!
## Concrete Clight1 execution of the small natural-literal branch

This module executes the exact restored `lean_usize_to_nat` helper for every
`size_t` word below `2 ^ 63` (`usizeSmallExecution_of_lt`), in particular for
every zero-extended `UInt32` (`usizeSmallExecution_nonempty`). Function entry
allocates and binds its memory parameter, the condition selects the small
branch, complete-program resolution finds `lean_box`, the nested helper
executes, and both helper frames are freed while preserving every caller block.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime.Clight1Literal

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.EmitC

/-- **The tagged branch of `lean_usize_to_nat` for every small word, over every temporaries.** For
the program of a certificate and its literal header, at every runtime interface, every two
identifiers `first` and `second` of the temporaries of the calls, every identifier `big` of the
function of the large branch, every `size_t` word `n` with `n.toNat < smallNatBound lean64` and every
memory, the body of `lean_usize_to_nat` over the identifiers of the header with `first`, `second`
and `big` for its own has an execution of its tagged branch (`USizeSmallExecution`) on `.long n`
whose `lean_box` result and returned value are `.long (taggedWord n.toNat)`, in a final memory that
keeps every block of the initial memory: the function entry binds only the parameter of the
header, and the temporaries are not read before the call of `lean_box` sets `first`. The instances
are `lean_usize_to_nat` (`usizeSmallExecution_of_lt`) and the body of `lean_uint64_to_nat` of the
lowered file (`Clight1Literal.uint64ToNat_internalSteps`). -/
theorem usizeSmallExecution_of_lt_temporaries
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
    (first second big : Clight.Ident)
    {n : UInt64}
    (small : n.toNat < LeanCodegen.Runtime.smallNatBound LeanCodegen.RuntimeLimits.lean64)
    (initialMemory : Memory.State) :
    ∃ boxMemory finalMemory,
      Nonempty
        (Clight1.LiteralExecution.USizeSmallExecution
          LP64ClightContext.context
          (clightModel program runtime)
          (Clight1FunctionEntry program runtime)
          header.initializationIds
          { header.literalIds with
            firstCallTemporary := first
            secondCallTemporary := second
            bigUSizeToNat := big }
          (.long n)
          (.long (taggedWord n.toNat))
          (.long (taggedWord n.toNat))
          initialMemory boxMemory finalMemory) ∧
      initialMemory.PreservesExistingBlocks finalMemory := by
  obtain ⟨locals, temps, entryMemory, entry⟩ :=
    functionEntry_nonempty program runtime
      (Clight1.LiteralHeader.usizeToNatFunction
        LP64ClightContext.context header.initializationIds
        { header.literalIds with
            firstCallTemporary := first
            secondCallTemporary := second
            bigUSizeToNat := big })
      [.long n] initialMemory
      (by simp)
      (by
        intro parameter member
        simp only [
          Clight1.LiteralHeader.usizeToNatFunction_parameters,
          List.mem_singleton] at member
        subst parameter
        exact .long _ _)
      (by
        simp)
  obtain ⟨parameter⟩ :=
    singletonParameterRead_nonempty entry
      (Clight1.LiteralHeader.usizeToNatFunction_parameters
        LP64ClightContext.context header.initializationIds
        { header.literalIds with
            firstCallTemporary := first
            secondCallTemporary := second
            bigUSizeToNat := big })
      (boxSizeReadback program runtime n)
  obtain ⟨boxMemory, boxBody, boxPreservation⟩ :=
    clight1BoxExecution_nonempty program runtime
      header.initializationIds n entryMemory
  rw [boxTaggedWord_eq_taggedWord n] at boxBody
  obtain ⟨boxBody⟩ := boxBody
  have boxAbsent :
      locals header.initializationIds.box = none := by
    apply entry.localAbsent
    simp [IdentifierFacts.boxIdentifier_ne_parameter header]
  let boxTarget :=
    Clight1.LiteralResolution.resolvedBoxTarget (temps := temps)
      certified header
      (by
        rw [← checkedProgramInput]
        exact globalEnvironment program runtime entryMemory)
      (functionClassification program runtime) boxAbsent
  obtain ⟨finalMemory, execution, preservation⟩ :=
    executionWithCleanup program runtime entry boxPreservation
      (fun finalMemory =>
        Clight1.LiteralExecution.USizeSmallExecution
          LP64ClightContext.context
          (clightModel program runtime)
          (Clight1FunctionEntry program runtime)
          header.initializationIds
          { header.literalIds with
            firstCallTemporary := first
            secondCallTemporary := second
            bigUSizeToNat := big }
          (.long n)
          (.long (taggedWord n.toNat))
          (.long (taggedWord n.toNat))
          initialMemory boxMemory finalMemory)
      (fun finalMemory freeLocals => {
        locals
        temps
        entryMemory
        conditionValue := .int Word32.one
        entry
        condition := {
          limitValue := .long smallNatLimitWord
          parameter
          shift := sizeMaximum_shiftRight program runtime entryMemory
          compare := smallNat_compare_of_lt program runtime entryMemory small
          boolValue := smallNat_boolValue program runtime entryMemory
        }
        boxTarget
        boxFunction_eq := rfl
        argumentCast := by rfl
        boxBody
        returnCast := by rfl
        freeLocals
      })
  exact ⟨boxMemory, finalMemory, execution, preservation⟩

/-- **The tagged branch of `lean_usize_to_nat` for every small word.** For the program of a
certificate and its literal header, at every runtime interface, every `size_t` word `n` with
`n.toNat < smallNatBound lean64` and every memory, `lean_usize_to_nat` has an execution of its
tagged branch (`USizeSmallExecution`) on `.long n` whose `lean_box` result and returned value are
`.long (taggedWord n.toNat)`, in a final memory that keeps every block of the initial memory. -/
theorem usizeSmallExecution_of_lt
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
    {n : UInt64}
    (small : n.toNat < LeanCodegen.Runtime.smallNatBound LeanCodegen.RuntimeLimits.lean64)
    (initialMemory : Memory.State) :
    ∃ boxMemory finalMemory,
      Nonempty
        (Clight1.LiteralExecution.USizeSmallExecution
          LP64ClightContext.context
          (clightModel program runtime)
          (Clight1FunctionEntry program runtime)
          header.initializationIds header.literalIds
          (.long n)
          (.long (taggedWord n.toNat))
          (.long (taggedWord n.toNat))
          initialMemory boxMemory finalMemory) ∧
      initialMemory.PreservesExistingBlocks finalMemory :=
  usizeSmallExecution_of_lt_temporaries certified program runtime checkedProgramInput header
    header.literalIds.firstCallTemporary header.literalIds.secondCallTemporary
    header.literalIds.bigUSizeToNat small initialMemory

/--
Concrete execution of the small `lean_usize_to_nat` branch for one
zero-extended `UInt32`.
-/
theorem usizeSmallExecution_nonempty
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
    (value : UInt32)
    (initialMemory : Memory.State) :
    ∃ boxMemory finalMemory,
      Nonempty
        (Clight1.LiteralExecution.USizeSmallExecution
          LP64ClightContext.context
          (clightModel program runtime)
          (Clight1FunctionEntry program runtime)
          header.initializationIds header.literalIds
          (.long (widenedUInt32 value))
          (.long (taggedWord value.toNat))
          (.long (taggedWord value.toNat))
          initialMemory boxMemory finalMemory) ∧
      initialMemory.PreservesExistingBlocks finalMemory :=
  widenedUInt32_toNat value ▸ usizeSmallExecution_of_lt certified program runtime
    checkedProgramInput header (widenedUInt32_toNat_lt value) initialMemory

end LeanCodegen.CompCert.V318.Concrete.Runtime.Clight1Literal

/-!
## Concrete Clight1 execution of `lean_unsigned_to_nat`

This module executes the exact restored unsigned-natural wrapper for every
`UInt32`. The source `uint32_t` parameter is allocated and read from memory,
the LP64 argument cast is checked, the complete program resolves
`lean_usize_to_nat`, the nested small-natural helper executes, and both
frames are freed while preserving every caller block.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime.Clight1Literal

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.EmitC

/--
Concrete execution of `lean_unsigned_to_nat` for one `UInt32`.
-/
theorem unsignedExecution_nonempty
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
    (value : UInt32)
    (initialMemory : Memory.State) :
    ∃ calleeMemory finalMemory,
      Nonempty
        (Clight1.LiteralExecution.UnsignedExecution
          LP64ClightContext.context
          (clightModel program runtime)
          (Clight1FunctionEntry program runtime)
          header.initializationIds header.literalIds
          (.int value)
          (.long (widenedUInt32 value))
          (.long (taggedWord value.toNat))
          (.long (taggedWord value.toNat))
          initialMemory calleeMemory finalMemory) ∧
      initialMemory.PreservesExistingBlocks finalMemory := by
  obtain ⟨locals, temps, entryMemory, entry⟩ :=
    functionEntry_nonempty program runtime
      (Clight1.LiteralHeader.unsignedToNatFunction
        LP64ClightContext.context header.literalIds)
      [.int value] initialMemory
      (by simp)
      (by
        intro parameter member
        simp only [
          Clight1.LiteralHeader.unsignedToNatFunction_parameters,
          List.mem_singleton] at member
        subst parameter
        exact .int _ _ _)
      (by simp)
  obtain ⟨parameter⟩ :=
    singletonParameterRead_nonempty entry
      (Clight1.LiteralHeader.unsignedToNatFunction_parameters
        LP64ClightContext.context header.literalIds)
      (uint32Readback program runtime value)
  have usizeAbsent :
      locals header.literalIds.usizeToNat = none := by
    apply entry.localAbsent
    simp [IdentifierFacts.usizeToNatIdentifier_ne_parameter header]
  let target :=
    Clight1.LiteralResolution.resolvedUSizeTarget (temps := temps)
      certified header
      (by
        rw [← checkedProgramInput]
        exact globalEnvironment program runtime entryMemory)
      (functionClassification program runtime) usizeAbsent
  obtain
      ⟨boxMemory, calleeMemory, smallExecution, calleePreservation⟩ :=
    usizeSmallExecution_nonempty certified program runtime
      checkedProgramInput header value entryMemory
  obtain ⟨smallExecution⟩ := smallExecution
  let callee :=
    Clight1.LiteralExecution.USizeCalleeExecution.ofSmall
      smallExecution
      (IdentifierFacts.parameter_ne_firstCallTemporary header)
      (IdentifierFacts.parameter_ne_secondCallTemporary header)
      (Clight1.LiteralHeader.unsignedToNatFunction
        LP64ClightContext.context header.literalIds)
      locals temps header.literalIds.firstCallTemporary
  obtain ⟨finalMemory, execution, preservation⟩ :=
    executionWithCleanup program runtime entry calleePreservation
      (fun finalMemory =>
        Clight1.LiteralExecution.UnsignedExecution
          LP64ClightContext.context
          (clightModel program runtime)
          (Clight1FunctionEntry program runtime)
          header.initializationIds header.literalIds
          (.int value)
          (.long (widenedUInt32 value))
          (.long (taggedWord value.toNat))
          (.long (taggedWord value.toNat))
          initialMemory calleeMemory finalMemory)
      (fun finalMemory freeLocals => {
        locals
        temps
        entryMemory
        entry
        parameter
        argumentCast := by rfl
        target
        targetFunction_eq := rfl
        callee
        returnCast := by rfl
        freeLocals
      })
  exact ⟨calleeMemory, finalMemory, execution, preservation⟩

end LeanCodegen.CompCert.V318.Concrete.Runtime.Clight1Literal

/-!
## World-indexed source-stage boxing runtime law

This module connects the exact pre-`SimplLocals` execution of `lean_box(0)`
to the evolving allocation world used by the direct generated-C simulation.
The helper allocates and frees its memory-bound parameter, so it advances only
the concrete block frontier while preserving the Lean heap and caller frame.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen
open LeanCodegen.EmitC

/--
Result proposition for one generated `lean_box(0)` call while
executing inside a world-indexed generated function.
-/
def Clight1ErasedOutcome
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (boxIds : InitializationHeaderClight.Identifiers)
    (locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (temps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (allocation : BlockAllocation)
    (source : Runtime.State)
    (initialMemory : Memory.State)
    (arguments :
      BoxExecution.ArgumentExecution
        (clightModel program runtime) LP64ClightContext.context
        locals temps initialMemory) : Prop :=
  ∃ finalMemory laterAllocation,
    Nonempty
        (Clight1.BoxExecution.BodyExecution
          LP64ClightContext.context
          (clightModel program runtime)
          (Clight1FunctionEntry program runtime)
          boxIds arguments.value (.long Word64.one)
          initialMemory finalMemory) ∧
      initialMemory.PreservesExistingBlocks finalMemory ∧
      allocation.Extends laterAllocation ∧
      laterAllocation.sourceNext = allocation.sourceNext ∧
      laterAllocation.targetNext =
        FrontendHelpers.positiveSucc allocation.targetNext ∧
      GeneratedFunctionStateRelation projectionIds program.composites
        locals laterAllocation source finalMemory ∧
      laterAllocation.ValueRelation Runtime.Value.erased (.long Word64.one)

/--
The exact source-stage `lean_box(0)` execution advances the target world once,
preserves the source world and generated caller frame, and returns the exact
LP64 representation of the erased source value.
-/
theorem clight1BoxErasedOutcome
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (boxIds : InitializationHeaderClight.Identifiers)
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
    (arguments :
      BoxExecution.ArgumentExecution
        (clightModel program runtime) LP64ClightContext.context
        locals temps initialMemory) :
    Clight1ErasedOutcome program runtime projectionIds boxIds
      locals temps allocation source initialMemory arguments := by
  have argument_eq := boxZeroArgument_eq arguments
  obtain ⟨finalMemory, ⟨body⟩, preservation⟩ :=
    clight1BoxZeroExecution_nonempty
      program runtime boxIds initialMemory
  obtain
      ⟨laterAllocation, allocationExtension, sourceFrontier, stateRelated⟩ :=
    relation.preserveTarget preservation
  refine
    ⟨finalMemory, laterAllocation, ?_, preservation, allocationExtension,
      sourceFrontier, ?_,
      stateRelated, ?_⟩
  · constructor
    rw [argument_eq]
    exact body
  · calc
      laterAllocation.targetNext = finalMemory.nextBlock :=
        stateRelated.runtime.targetNext_eq.symm
      _ = FrontendHelpers.positiveSucc initialMemory.nextBlock :=
        clight1BoxExecution_nextBlock
          program runtime boxIds (.long Word64.zero) (.long Word64.one)
          initialMemory finalMemory body
      _ = FrontendHelpers.positiveSucc allocation.targetNext := by
        rw [relation.runtime.targetNext_eq]
  · change
      EmbeddedValueRelation laterAllocation.embedding
        (.tagged 0) (.long Word64.one)
    exact
      ⟨.tagged 0
        (Nat.two_pow_pos _), trivial⟩

end LeanCodegen.CompCert.V318.Concrete.Runtime
