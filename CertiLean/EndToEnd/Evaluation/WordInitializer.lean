/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Evaluation.WordAllocation
import CertiLean.CompCert.V318.Concrete.Memory.ActiveLocals

namespace CertiLean.EndToEnd.Config.WordLinked

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete CertiLean.EmitC CertiLean.EmitC.Simulation Concrete.Laws

local notation "ctx" => LP64ClightContext.context
local notation "objectType" => RuntimeHeaderClight.objectPointerType ctx

/-- Run a parameterless, word-literal initializer through its local assignment, return and frame cleanup. -/
theorem initializerReturns {initializers : List String} {main : Clight.Ident} {e : Evaluation} {r : Recording}
    (linked : WordLinked (Config.mk ctx rfl HeaderStage.clight1 initializers main) e)
    (valid : e.Valid (Config.mk ctx rfl HeaderStage.clight1 initializers main) r)
    (needed : WordBoundary.demanded (e.fileUnit (Config.mk ctx rfl HeaderStage.clight1 initializers main)) = true)
    (runtime : Concrete.Runtime.Interface) (allocator : Concrete.Runtime.Includes Concrete.Runtime.WordNatRuntimeLayer.Call runtime)
    (function : Clight.Function) (parameters : function.parameters = []) (names : (function.variables.map Prod.fst).Nodup)
    (absent : LP64ClightContext.sourceIdentifier "lean_uint64_to_nat" ∉ function.variables.map Prod.fst)
    {label temporary destination : Clight.Ident} (member : (destination, objectType) ∈ function.variables)
    (resultType : function.returnType = objectType) {word : UInt64} (large : 2 ^ 63 ≤ word.toNat)
    (body : function.body = .label label (.sequence (.sequence (.sequence .skip (.call (some temporary)
      WordNatural.functionExpression [WordNatural.argument word.toNat]))
      (.assign (.variable destination objectType) (.tempVariable temporary objectType)))
      (.sequence .skip (.return (some (.variable destination objectType)))))) (memory : Memory.State)
    (continuation : ClightSemantics.Continuation (clightModel linked.program runtime)) :
    ∃ block finalMemory, ClightSemantics.Steps (clightModel linked.program runtime) (Clight1FunctionEntry linked.program runtime)
      (.calling (.internal function) [] continuation memory) (List.replicate 22 runtime.emptyTrace)
      (.returning (.pointer block Offset.zero) continuation.callContinuation finalMemory) ∧
      memory.PreservesExistingBlocks finalMemory ∧ memory.nextBlock.toNat ≤ block.toNat ∧
      finalMemory.validBlock block ∧ finalMemory.nextBlock = FrontendHelpers.positiveSucc block := by
  obtain ⟨locals, temps, bodyMemory, entry⟩ := functionEntry_nonempty linked.program runtime function [] memory
    (by simpa only [parameters, List.nil_append] using names) (by simp [parameters]) (by simp [parameters])
  have frame := Memory.ActiveLocals.ofEntry entry
  obtain ⟨destinationBlock, lookup⟩ := entry.variableLookup member
  let rest := Clight.Statement.sequence .skip (.return (some (.variable destination objectType)))
  obtain ⟨block, afterCall, stored, run, effect⟩ := linked.largeWordStore valid needed runtime allocator large word.toNat_lt
    function locals temps bodyMemory (.sequence rest continuation)
    (entry.localAbsent (by simpa only [parameters, List.nil_append] using absent)) frame.allocated temporary lookup rfl
  have fresh : ¬ memory.validBlock destinationBlock := fun old =>
    (functionEntryPreexistingBlockDistinctFromLocals linked.program runtime entry old lookup) rfl
  have wrote : Memory.ActiveLocals linked.program runtime locals memory stored :=
    ⟨effect.allocated, (frame.preserved.trans effect.preserved).assignLocation fresh effect.assigned⟩
  obtain ⟨finalMemory, freed, preserves⟩ := wrote.free entry
  have frontier := (Memory.State.nextBlock_freeList freed).trans effect.frontier
  have readBack : ClightSemantics.EvalExpr (clightModel linked.program runtime) locals
      (temps.set temporary (.pointer block Offset.zero)) stored (.variable destination objectType) (.pointer block Offset.zero) := by
    apply ClightSemantics.EvalExpr.lvalue (.local lookup)
    exact Memory.assign_readback_of_canonical (type := objectType) (chunk := .int64) (value := Value.pointer block Offset.zero)
      rfl trivial effect.assigned
  have suffix : ClightSemantics.Steps (clightModel linked.program runtime) (Clight1FunctionEntry linked.program runtime)
      (.executing function .skip (.sequence rest continuation) locals (temps.set temporary (.pointer block Offset.zero)) stored)
      (List.replicate 4 runtime.emptyTrace) (.returning (.pointer block Offset.zero) continuation.callContinuation finalMemory) := by
    exact .cons .skipSequence (.cons .sequence (.cons .skipSequence (.cons (.returnSome readBack
      (by rw [resultType]; rfl) freed) (.refl _))))
  refine ⟨block, finalMemory, .cons (.internalFunction entry) ?_, preserves,
    Nat.le_trans frame.preserved.frontierMonotone effect.bound,
    by simpa only [Memory.State.validBlock, frontier] using effect.valid, frontier.trans effect.last⟩
  rw [body]
  exact .cons .label (.cons .sequence (run.trans suffix))

end CertiLean.EndToEnd.Config.WordLinked
