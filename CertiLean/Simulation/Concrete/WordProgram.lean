/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.UnsignedToNat
public import CertiLean.Simulation.Concrete.WordNat
public import CertiLean.Simulation.Let.Word

/-! Exact word-literal calls in any checked program with the certified wrapper. -/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete

open Lean.Compiler.LCNF CertiLean.EmitC CertiLean.EmitC.Simulation
open Laws Runtime.Clight1Literal

local notation "ctx" => LP64ClightContext.context
local notation "wordBody" => UIntHeaderClight.uint64ToNatFunction LP64ClightContext.sourceIdentifier
local notation "bigBody" => RuntimeHeaderClight.externalFundef ctx (WordBoundary.bigSpec ctx)
local notation "objectType" => RuntimeHeaderClight.objectPointerType ctx
local notation "wordName" => LP64ClightContext.sourceIdentifier "lean_uint64_to_nat"
local notation "secondResult" => LP64ClightContext.sourceIdentifier UIntHeaderClight.bigTemporaryName

/-- Checked assembly and actual definition membership, without an execution premise. -/
structure WordProgramBoundary (program : CheckedProgram) where
  moduleName : Lean.Name
  declarationNames : Array Lean.Name
  output : String
  resolved : Resolve.FunctionSection
  runtimeBoundary : Resolve.RuntimeBoundary
  runtimeHeader : Program.HeaderBoundary
  main : Clight.Ident
  certified : Program.Certificate moduleName declarationNames output resolved runtimeBoundary
    ctx runtimeHeader main
  checkedInput : program.input = certified.program
  literalHeader : Clight1.LiteralRuntimeHeader.BoundaryCertificate ctx runtimeHeader
  wrapperMember : WordBoundary.wrapperEntry ctx ∈ program.input.definitions
  allocatorMember : WordBoundary.bigEntry ctx ∈ program.input.definitions

namespace WordProgramBoundary

variable {program : CheckedProgram}

/-- The complete certificate's assembly excludes ambiguous definition lookup. -/
theorem definitionNamesNodup (boundary : WordProgramBoundary program) :
    (program.input.definitions.map Prod.fst).Nodup := by
  rw [boundary.checkedInput]
  exact boundary.certified.definitionNamesNodup

/-- The concrete wrapper member resolves to its exact registered body. -/
theorem wrapperResolution (boundary : WordProgramBoundary program) :
    ∃ block, (Global.ofProgram program.input).findSymbol wordName = some block ∧
      (Global.ofProgram program.input).findFunction (.pointer block Offset.zero) =
        some (.internal wordBody) := by
  obtain ⟨block, symbol, found⟩ := Global.ofDefinitions_member_resolution
    program.input.publicNames _ boundary.definitionNamesNodup _ _ boundary.wrapperMember
  change (Global.ofProgram program.input).findDefinition block =
    some (.function (.internal _)) at found
  exact ⟨block, symbol, by
    simp [Global.Environment.findFunction, Global.Environment.findFunctionPointer, found]
    rfl⟩

/-- Tagged words return internally at every runtime interface. -/
theorem smallWordReturns (boundary : WordProgramBoundary program) (runtime : Runtime.Interface)
    {word : UInt64} (small : word.toNat < 2 ^ 63) (memory : Memory.State) :
    ReturnsInternally program runtime wordBody [.long word]
      (.long (Runtime.taggedWord word.toNat)) memory := by
  rw [uint64ToNatFunction_eq boundary.literalHeader]
  exact uint64ToNat_internalSteps boundary.literalHeader boundary.certified program
    boundary.checkedInput runtime small memory

/-- The demanded symbol resolves to the body that actually runs, for any caller frame and initial memory. -/
theorem smallWordCall (boundary : WordProgramBoundary program) (runtime : Runtime.Interface)
    {word : UInt64} (small : word.toNat < 2 ^ 63) (memory : Memory.State) (caller : Clight.Function)
    (result : Clight.Ident) (locals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (temps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (continuation : ClightSemantics.Continuation (clightModel program runtime)) :
    ∃ block, (Global.ofProgram program.input).findSymbol (LP64ClightContext.sourceIdentifier "lean_uint64_to_nat") =
        some block ∧ (Global.ofProgram program.input).findFunction (.pointer block Offset.zero) =
        some (.internal wordBody) ∧ ∃ traces finalMemory,
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.calling (.internal wordBody) [.long word] (.call (some result) caller locals temps continuation) memory)
        traces (.executing caller .skip continuation locals (temps.set result (.long (Runtime.taggedWord word.toNat)))
          finalMemory) ∧ (∀ trace ∈ traces, trace = runtime.emptyTrace) ∧ memory.PreservesExistingBlocks finalMemory := by
  obtain ⟨block, symbol, found⟩ := boundary.wrapperResolution
  obtain ⟨traces, finalMemory, steps, empty, preserves, -⟩ := boundary.smallWordReturns runtime small memory
  refine ⟨block, symbol, found, _, finalMemory, steps.toSteps.callReturn (some result) caller locals temps continuation,
    ?_, preserves⟩
  intro trace member
  rcases List.mem_append.mp member with original | last
  · exact empty trace original
  · exact List.mem_singleton.mp last

/-- The emitted designator and constant argument resolve at any word, before the wrapper branches. -/
theorem wordCallResolution (boundary : WordProgramBoundary program) (runtime : Runtime.Interface)
    (locals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (temps : ClightSemantics.TempEnvironment (clightModel program runtime)) (memory : Memory.State)
    (absent : locals wordName = none) (value : Nat) :
    Nonempty (ClightSemantics.CallResolution (clightModel program runtime) locals temps memory
      WordNatural.functionExpression [WordNatural.argument value] [ScalarClight.uint64Type] objectType
      Clight.defaultCallingConvention [.long (UInt64.ofNat value)] (.internal wordBody)) := by
  obtain ⟨block, symbol, found⟩ := boundary.wrapperResolution
  exact ⟨⟨.pointer block Offset.zero, rfl, .lvalue (.global absent symbol) rfl,
    .cons .constLong rfl .nil, found, rfl⟩⟩

private theorem largeWordComparison (program : CheckedProgram) (runtime : Runtime.Interface)
    {word : UInt64} (large : 2 ^ 63 ≤ word.toNat) (memory : Memory.State) :
    (clightModel program runtime).binary .lessEqual (.long word) ScalarClight.uint64Type
      (.long smallNatLimitWord) ScalarClight.uint64Type memory = some (.int Word32.zero) := by
  have comparison : FixedWord.unsignedLessEqual word smallNatLimitWord = false := by
    change decide (word.toNat ≤ smallNatLimitWord.toNat) = false
    have limit : smallNatLimitWord.toNat = 2 ^ 63 - 1 := by decide +kernel
    rw [limit, decide_eq_false_iff_not]; omega
  exact congrArg (fun bit => some (Scalar.valueOfBool bit)) comparison

/-- On the allocating branch the linked wrapper forwards its original word to the typed external. -/
theorem largeWordEntersAllocator (boundary : WordProgramBoundary program) (runtime : Runtime.Interface)
    {word : UInt64} (large : 2 ^ 63 ≤ word.toNat) (memory : Memory.State)
    (continuation : ClightSemantics.Continuation (clightModel program runtime)) :
    ∃ locals temps entryMemory,
      Clight1FunctionEntry program runtime wordBody [.long word] memory locals temps entryMemory ∧
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.calling (.internal wordBody) [.long word] continuation memory) (List.replicate 4 runtime.emptyTrace)
        (.calling bigBody [.long word] (.call (some secondResult) wordBody locals temps
          (.sequence (.return (some (.tempVariable secondResult objectType))) continuation)) entryMemory) ∧
      memory.PreservesExistingBlocks entryMemory := by
  have params : (wordBody).parameters = [(LP64ClightContext.sourceIdentifier "n", ScalarClight.uint64Type)] := rfl
  have vars : (wordBody).variables = [] := rfl
  obtain ⟨locals, temps, entryMemory, entry⟩ := functionEntry_nonempty program runtime wordBody [.long word]
    memory (by simp [params, vars]) (by
      intro param member
      rw [params, List.mem_singleton] at member
      subst param
      exact .long _ _) rfl
  obtain ⟨parameter⟩ := singletonParameterRead_nonempty entry params (Runtime.boxSizeReadback _ runtime word)
  have different : LP64ClightContext.sourceIdentifier "lean_big_uint64_to_nat" ≠
      LP64ClightContext.sourceIdentifier "n" := fun equality =>
    (by decide : "lean_big_uint64_to_nat" ≠ "n") (LP64ClightContext.sourceIdentifier_injective equality)
  have absent : locals (LP64ClightContext.sourceIdentifier "lean_big_uint64_to_nat") = none :=
    entry.localAbsent (by simp [params, vars, different])
  let resolved := (globalEnvironment program runtime entryMemory).resolveFunctionMember
    boundary.definitionNamesNodup
    (function := bigBody) boundary.allocatorMember locals absent
  refine ⟨locals, temps, entryMemory, entry, .cons (.internalFunction entry) (.cons
    (.ifThenElse (decision := false) (.binary parameter.evaluation (.binary .constLong .constInt
      (sizeMaximum_shiftRight program runtime entryMemory)) (largeWordComparison _ runtime large entryMemory))
      rfl) (.cons .sequence (.cons (.call rfl (resolved.evaluation temps) (parameter.singletonArgument rfl)
        resolved.findFunction rfl) (.refl _)))), Memory.functionEntry_preservesExistingBlocks _ runtime entry⟩


/-- At a runtime admitting the typed allocator, the large branch returns the last freshly allocated block. -/
theorem largeWordReturns (boundary : WordProgramBoundary program) (runtime : Runtime.Interface)
    (allocator : Runtime.Includes Runtime.WordNatRuntimeLayer.Call runtime)
    {word : UInt64} (large : 2 ^ 63 ≤ word.toNat) (memory : Memory.State)
    (continuation : ClightSemantics.Continuation (clightModel program runtime)) :
    ∃ block finalMemory, ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
      (.calling (.internal wordBody) [.long word] continuation memory) (List.replicate 8 runtime.emptyTrace)
      (.returning (.pointer block Offset.zero) continuation.callContinuation finalMemory) ∧
      memory.PreservesExistingBlocks finalMemory ∧ memory.nextBlock.toNat ≤ block.toNat ∧
      finalMemory.validBlock block ∧ finalMemory.nextBlock = FrontendHelpers.positiveSucc block := by
  obtain ⟨locals, temps, entryMemory, entry, initialSteps, entryPreserves⟩ :=
    boundary.largeWordEntersAllocator runtime large memory continuation
  obtain ⟨allocated, transition⟩ := Runtime.ObjectAllocationMemory.exists_transition entryMemory
  obtain ⟨finalMemory, freeLocals, preserves⟩ := Memory.functionEntry_freeLocalsAfterPreservation _ runtime entry
    transition.preservesExistingBlocks
  have frontier := Memory.State.nextBlock_freeList freeLocals
  refine ⟨entryMemory.nextBlock, finalMemory, ?_, preserves, entryPreserves.frontierMonotone,
    ?_, frontier.trans transition.nextBlock⟩
  · refine initialSteps.trans (secondTraces := List.replicate 4 runtime.emptyTrace) ?_
    refine .cons (Runtime.WordNatRuntimeLayer.step allocator large transition _) ?_
    refine .cons .returnState (.cons .skipSequence (.cons (.returnSome (value := Value.pointer entryMemory.nextBlock Offset.zero)
      (.temp ?_) rfl freeLocals) (.refl _)))
    simp [ClightSemantics.setOptionalTemp, ClightSemantics.TempEnvironment.set]
  · simpa only [Memory.State.validBlock, frontier] using transition.freshBlockValid

end WordProgramBoundary
end CertiLean.CompCert.V318.Concrete
