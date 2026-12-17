/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Evaluation.WordAssignment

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

/-- The actual large literal reaches the slow call before its destination is touched. -/
theorem largeWordAssignmentPrefix (linked : WordLinked literalCfg e) (valid : e.Valid literalCfg r)
    (needed : WordBoundary.demanded (e.fileUnit literalCfg) = true) (runtime : Concrete.Runtime.Interface)
    {direct : Direct.Context} {state : ToClight.State} {decl : LetDecl .impure}
    (target : direct.target = LP64ClightContext.context.target) (destination : LetLocal direct ctx state decl) {value : Nat}
    (large : 2 ^ 63 ≤ value) (fits : value < UInt64.size) (shape : decl.value = .lit (.nat value))
    (caller : Clight.Function) (locals : ClightSemantics.LocalEnvironment (clightModel linked.program runtime))
    (temps : ClightSemantics.TempEnvironment (clightModel linked.program runtime)) (memory : Memory.State)
    (continuation : ClightSemantics.Continuation (clightModel linked.program runtime))
    (absent : locals (LP64ClightContext.sourceIdentifier "lean_uint64_to_nat") = none) :
    ∃ surface statement pending entryMemory, Direct.emitLet direct decl = .ok surface ∧
      (ToClight.lowerStatements ctx surface).run state = .ok ([statement], (WordNatural.fresh state).finalState) ∧
      ClightSemantics.Steps (clightModel linked.program runtime) (Clight1FunctionEntry linked.program runtime)
        (.executing caller statement continuation locals temps memory) (List.replicate 8 runtime.emptyTrace)
        (.calling bigBody [.long (UInt64.ofNat value)] pending entryMemory) ∧ memory.PreservesExistingBlocks entryMemory := by
  have notSmall : ¬ value < UInt32.size := Nat.not_lt.mpr (Nat.le_trans (by decide : UInt32.size ≤ 2 ^ 63) large)
  obtain ⟨call⟩ := linked.wordCallResolution valid needed runtime locals temps memory absent value
  let fresh := (WordNatural.fresh state).identifier
  let waiting := ClightSemantics.Continuation.sequence (model := clightModel linked.program runtime)
    (.assign (ToClight.localExpr destination.generatedLocal.binding) (.tempVariable fresh objectType)) continuation
  obtain ⟨_, _, _, _, run, preserves⟩ := linked.largeWordEntersAllocator valid needed runtime (word := UInt64.ofNat value)
    (by rwa [UInt64.toNat_ofNat_of_lt' fits]) memory (.call (some fresh) caller locals temps waiting)
  exact ⟨_, _, _, _, WordNatural.emitLet target destination notSmall fits shape, WordNatural.lowerPrefix destination fits,
    .cons .sequence (.cons .sequence (.cons .skipSequence (.cons (.call call.classify call.evaluateFunction
      call.evaluateArguments call.findFunction call.functionType) run))), preserves⟩

/-- Enter a parameterless initializer whose first lowered expression calls the wrapper. -/
theorem initializerEntersAllocator (linked : WordLinked literalCfg e) (valid : e.Valid literalCfg r)
    (needed : WordBoundary.demanded (e.fileUnit literalCfg) = true) (runtime : Concrete.Runtime.Interface)
    (function : Clight.Function) (parameters : function.parameters = []) (names : (function.variables.map Prod.fst).Nodup)
    (absent : LP64ClightContext.sourceIdentifier "lean_uint64_to_nat" ∉ function.variables.map Prod.fst)
    {label temporary : Clight.Ident} {afterCall rest : Clight.Statement} {word : UInt64} (large : 2 ^ 63 ≤ word.toNat)
    (body : function.body = .label label (.sequence (.sequence (.sequence .skip (.call (some temporary)
      WordNatural.functionExpression [WordNatural.argument word.toNat])) afterCall) rest)) (memory : Memory.State)
    (continuation : ClightSemantics.Continuation (clightModel linked.program runtime)) :
    ∃ pending entryMemory, ClightSemantics.Steps (clightModel linked.program runtime) (Clight1FunctionEntry linked.program runtime)
      (.calling (.internal function) [] continuation memory) (List.replicate 11 runtime.emptyTrace)
      (.calling bigBody [.long word] pending entryMemory) ∧ memory.PreservesExistingBlocks entryMemory := by
  obtain ⟨locals, temps, bodyMemory, entry⟩ := functionEntry_nonempty linked.program runtime function [] memory
    (by simpa only [parameters, List.nil_append] using names) (by simp [parameters]) (by simp [parameters])
  obtain ⟨call⟩ := linked.wordCallResolution valid needed runtime locals temps bodyMemory
    (entry.localAbsent (by simpa only [parameters, List.nil_append] using absent)) word.toNat
  let waiting := ClightSemantics.Continuation.call (model := clightModel linked.program runtime)
    (some temporary) function locals temps (.sequence afterCall (.sequence rest continuation))
  obtain ⟨wordLocals, wordTemps, entryMemory, _, slow, preserves⟩ := linked.largeWordEntersAllocator valid needed runtime large bodyMemory waiting
  refine ⟨.call (some secondResult) wordBody wordLocals wordTemps
    (.sequence (.return (some (.tempVariable secondResult objectType))) waiting), entryMemory,
    .cons (.internalFunction entry) ?_, (Memory.functionEntry_preservesExistingBlocks _ runtime entry).trans preserves⟩
  rw [body]
  exact .cons .label (.cons .sequence (.cons .sequence (.cons .sequence (.cons .skipSequence (.cons
    (.call call.classify call.evaluateFunction call.evaluateArguments call.findFunction call.functionType)
    (by simpa only [UInt64.ofNat_toNat] using slow))))))

end CertiLean.EndToEnd.Config.WordLinked
