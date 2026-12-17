/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Evaluation.WordAllocation
import CertiLean.Simulation.Concrete.State

namespace CertiLean.CompCert.V318.Concrete.Runtime.GeneratedFunctionStateRelation

open CertiLean.EmitC

/-- Pair a source MPZ with the last target block even when the wrapper also allocated stack blocks. -/
theorem allocateMPZAtLast {ids : ProjectionHeaderClight.Identifiers} {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block} {world : BlockAllocation} {source : CertiLean.Runtime.State}
    {before after : Memory.State} (relation : GeneratedFunctionStateRelation ids composites locals world source before)
    (value : Nat) {block : Block} (preserved : before.PreservesExistingBlocks after)
    (bound : before.nextBlock.toNat ≤ block.toNat) (valid : after.validBlock block)
    (last : after.nextBlock = FrontendHelpers.positiveSucc block) :
    ∃ later, world.Extends later ∧ GeneratedFunctionStateRelation ids composites locals later
      (source.allocate (CertiLean.Runtime.HeapObject.initialMPZ value)).1 after ∧
      later.ValueRelation (source.allocate (CertiLean.Runtime.HeapObject.initialMPZ value)).2 (.pointer block Offset.zero) := by
  let atBlock : Memory.State := { after with nextBlock := block }
  have first : before.PreservesExistingBlocks atBlock := ⟨bound, fun old oldValid =>
    let same := preserved.agrees old oldValid; ⟨same.contents, same.currentPermission, same.maximumPermission⟩⟩
  have second : ObjectAllocationMemory atBlock after :=
    ⟨⟨Nat.le_of_lt valid, fun _ _ => ⟨rfl, rfl, rfl⟩⟩, valid, last⟩
  obtain ⟨middle, extension, _, related⟩ := relation.preserveTarget first
  obtain ⟨paired, result⟩ := related.allocateMPZ value second
  exact ⟨middle.extend, extension.trans middle.extend_extends, paired, result⟩

end CertiLean.CompCert.V318.Concrete.Runtime.GeneratedFunctionStateRelation

namespace CertiLean.EndToEnd.Config.WordLinked

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete CertiLean.EmitC Concrete.Laws

local notation "ctx" => LP64ClightContext.context
local notation "wordBody" => UIntHeaderClight.uint64ToNatFunction LP64ClightContext.sourceIdentifier

/-- At the explicit word allocator, the source literal and the actual linked wrapper return related pointers. -/
theorem largeWordRelatedReturn {initializers : List String} {main : Clight.Ident} {e : Evaluation} {r : Recording}
    (linked : WordLinked (Config.mk ctx rfl HeaderStage.clight1 initializers main) e)
    (valid : e.Valid (Config.mk ctx rfl HeaderStage.clight1 initializers main) r)
    (needed : WordBoundary.demanded (e.fileUnit (Config.mk ctx rfl HeaderStage.clight1 initializers main)) = true)
    (runtime : Concrete.Runtime.Interface) (allocator : Concrete.Runtime.Includes Concrete.Runtime.WordNatRuntimeLayer.Call runtime)
    {word : UInt64} (large : 2 ^ 63 ≤ word.toNat) (memory : Memory.State)
    (continuation : ClightSemantics.Continuation (clightModel linked.program runtime))
    {ids : ProjectionHeaderClight.Identifiers} {locals : ClightSemantics.LocalEnvironmentData Block}
    {world : Concrete.Runtime.BlockAllocation} {source : CertiLean.Runtime.State}
    (relation : Concrete.Runtime.GeneratedFunctionStateRelation ids linked.program.composites locals world source memory) :
    ∃ block finalMemory later evaluated sourceValue,
      CertiLean.Runtime.LiteralEvaluation RuntimeLimits.lean64 (.nat word.toNat) source evaluated sourceValue ∧
      ClightSemantics.Steps (clightModel linked.program runtime) (Clight1FunctionEntry linked.program runtime)
        (.calling (.internal wordBody) [.long word] continuation memory) (List.replicate 8 runtime.emptyTrace)
        (.returning (.pointer block Offset.zero) continuation.callContinuation finalMemory) ∧
      memory.PreservesExistingBlocks finalMemory ∧ world.Extends later ∧
      Concrete.Runtime.GeneratedFunctionStateRelation ids linked.program.composites locals later evaluated finalMemory ∧
      later.ValueRelation sourceValue (.pointer block Offset.zero) := by
  obtain ⟨block, finalMemory, run, preserved, bound, newValid, last⟩ :=
    linked.largeWordReturns valid needed runtime allocator large memory continuation
  obtain ⟨later, ext, paired, value⟩ := relation.allocateMPZAtLast word.toNat preserved bound newValid last
  exact ⟨block, finalMemory, later, _, _, .natMPZ large, run, preserved, ext, paired, value⟩

end CertiLean.EndToEnd.Config.WordLinked
