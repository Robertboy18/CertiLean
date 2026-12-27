/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Evaluation.WordAllocation
public import CertiLean.Simulation.Concrete.State

/-! # Relating the allocated natural to the source

`GeneratedFunctionStateRelation.allocateMPZAtLast` extends a generated function state relation by
pairing a fresh source MPZ object with the last valid block of a later memory, when that memory
preserves the existing blocks and the block lies at or above the old frontier.
-/

@[expose] public section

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
