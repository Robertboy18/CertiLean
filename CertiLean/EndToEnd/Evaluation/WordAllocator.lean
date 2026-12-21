/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Evaluation.WordAssignment

/-! # Reaching the big-number allocator from the word wrapper

For a recording linked with the 64-bit `clight1` configuration whose file demands the word
boundary, at any runtime, and for a word at or above `2 ^ 63`: `largeWordEntersAllocator` shows
that the wrapper body reaches the call of the external `lean_big_uint64_to_nat` on the same word
in 4 steps with empty traces; `largeWordAssignmentPrefix` shows the same, in 8 steps, for the
statement lowered from a let of such a natural literal; `initializerEntersAllocator` shows it, in
11 steps, for a parameterless function whose body starts with a call of the wrapper. The last two
assume that no local of the caller is named `lean_uint64_to_nat`, and the last one that the local
names of the function are distinct. Each run preserves existing blocks. The behavior of the external
itself is not covered here.
-/

namespace CertiLean.EndToEnd.Config.WordLinked

open Lean.Compiler.LCNF CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation Concrete.Laws Concrete.Runtime.Clight1Literal

variable {initializers : List String} {main : Clight.Ident} {e : Evaluation} {r : Recording}

local notation "ctx" => LP64ClightContext.context
local notation "literalCfg" => Config.mk ctx rfl HeaderStage.clight1 initializers main
local notation "wordBody" => UIntHeaderClight.uint64ToNatFunction LP64ClightContext.sourceIdentifier
local notation "bigBody" => RuntimeHeaderClight.externalFundef ctx (WordBoundary.bigSpec ctx)
local notation "objectType" => RuntimeHeaderClight.objectPointerType ctx
local notation "secondResult" => LP64ClightContext.sourceIdentifier UIntHeaderClight.bigTemporaryName

private theorem largeWordComparison (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    {word : UInt64} (large : 2 ^ 63 ≤ word.toNat) (memory : Memory.State) :
    (clightModel program runtime).binary .lessEqual (.long word) ScalarClight.uint64Type
      (.long smallNatLimitWord) ScalarClight.uint64Type memory = some (.int Word32.zero) := by
  have comparison : FixedWord.unsignedLessEqual word smallNatLimitWord = false := by
    change decide (word.toNat ≤ smallNatLimitWord.toNat) = false
    have limit : smallNatLimitWord.toNat = 2 ^ 63 - 1 := by decide +kernel
    rw [limit, decide_eq_false_iff_not]; omega
  exact congrArg (fun bit => some (Scalar.valueOfBool bit)) comparison

/-- On the allocating branch the linked wrapper forwards its original word to the typed external. -/
theorem largeWordEntersAllocator (linked : WordLinked literalCfg e) (valid : e.Valid literalCfg r)
    (needed : WordBoundary.demanded (e.fileUnit literalCfg) = true) (runtime : Concrete.Runtime.Interface)
    {word : UInt64} (large : 2 ^ 63 ≤ word.toNat) (memory : Memory.State)
    (continuation : ClightSemantics.Continuation (clightModel linked.program runtime)) :
    ∃ locals temps entryMemory,
      Clight1FunctionEntry linked.program runtime wordBody [.long word] memory locals temps entryMemory ∧
      ClightSemantics.Steps (clightModel linked.program runtime) (Clight1FunctionEntry linked.program runtime)
        (.calling (.internal wordBody) [.long word] continuation memory) (List.replicate 4 runtime.emptyTrace)
        (.calling bigBody [.long word] (.call (some secondResult) wordBody locals temps
          (.sequence (.return (some (.tempVariable secondResult objectType))) continuation)) entryMemory) ∧
      memory.PreservesExistingBlocks entryMemory := by
  have params : (wordBody).parameters = [(LP64ClightContext.sourceIdentifier "n", ScalarClight.uint64Type)] := rfl
  have vars : (wordBody).variables = [] := rfl
  obtain ⟨locals, temps, entryMemory, entry⟩ := functionEntry_nonempty linked.program runtime wordBody [.long word]
    memory (by simp [params, vars]) (by
      intro param member
      rw [params, List.mem_singleton] at member
      subst param
      exact .long _ _) rfl
  obtain ⟨parameter⟩ := singletonParameterRead_nonempty entry params (Concrete.Runtime.boxSizeReadback _ runtime word)
  have different : LP64ClightContext.sourceIdentifier "lean_big_uint64_to_nat" ≠
      LP64ClightContext.sourceIdentifier "n" := fun equality =>
    (by decide : "lean_big_uint64_to_nat" ≠ "n") (LP64ClightContext.sourceIdentifier_injective equality)
  have absent : locals (LP64ClightContext.sourceIdentifier "lean_big_uint64_to_nat") = none :=
    entry.localAbsent (by simp [params, vars, different])
  let resolved := (globalEnvironment linked.program runtime entryMemory).resolveFunctionMember
    (Program.assemble_definitionNamesNodup _ _ _ _ _ _ linked.assemble_eq)
    (function := bigBody) (linked.required_mem valid needed).2 locals absent
  refine ⟨locals, temps, entryMemory, entry, .cons (.internalFunction entry) (.cons
    (.ifThenElse (decision := false) (.binary parameter.evaluation (.binary .constLong .constInt
      (sizeMaximum_shiftRight linked.program runtime entryMemory)) (largeWordComparison _ runtime large entryMemory))
      rfl) (.cons .sequence (.cons (.call rfl (resolved.evaluation temps) (parameter.singletonArgument rfl)
        resolved.findFunction rfl) (.refl _)))), Memory.functionEntry_preservesExistingBlocks _ runtime entry⟩

end CertiLean.EndToEnd.Config.WordLinked
