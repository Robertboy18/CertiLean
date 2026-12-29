/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Simulation.Concrete.Layers.SharedPrefix
import CertiLean.Simulation.Concrete.Layers.RefCountFunctional

/-! # Interleaving closure copies and retains

The simulation first establishes a fully initialized fresh block. Move
each retain back to the point just after its word is stored. A count
access may touch any old block, including one already retained by a
previous iteration. It cannot touch the fresh block.
-/

@[expose] public section
namespace CertiLean.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer

open CertiLean.CompCert.V318

variable {m stored done : Memory.State} {fresh block : Block} {index : Nat}
    {values : List Value} {v : Value}

private theorem FixedIncrements.first
    (steps : FixedIncrements m (v :: values) done) :
    ∃ mid, FixedIncrements m [v] mid ∧ FixedIncrements mid values done := by
  cases steps with
  | scalar odd tail => exact ⟨_, .scalar odd .nil, tail⟩
  | object inc tail => exact ⟨_, .object inc .nil, tail⟩

/-- A single retain may precede writes to the rest of the new closure. -/
theorem FixedIncrements.beforeStores
    (old : ∀ b, v = .pointer b Offset.zero → b ≠ fresh)
    (stores : closureSetMemory fresh index values m = some stored)
    (step : FixedIncrements stored [v] done) :
    ∃ mid, FixedIncrements m [v] mid ∧ closureSetMemory fresh index values mid = some done := by
  cases step with
  | scalar odd tail =>
    cases tail
    exact ⟨_, .scalar odd .nil, stores⟩
  | object inc tail =>
    cases tail
    have other := old _ rfl
    obtain ⟨rc, read, effect⟩ := inc
    have before := ((closureSetMemory_other other stores).load .int32 0).trans read
    rcases effect with update | ⟨same, rfl⟩
    · obtain ⟨_, update', rest⟩ := closureSetMemory_store other stores update
      exact ⟨_, .object ⟨rc, before, .inl update'⟩ .nil, rest⟩
    · exact ⟨_, .object ⟨rc, before, .inr ⟨same, rfl⟩⟩ .nil, stores⟩

/-- Every saved word is now followed immediately by its retain. The
supplied suffix remains a consecutive sequence of stores. -/
theorem CopyShared.of_stores {saved args : List Value}
    (old : ∀ b, Value.pointer b Offset.zero ∈ saved → b ≠ fresh)
    (stores : closureSetMemory fresh index (saved ++ args) m = some stored)
    (steps : FixedIncrements stored saved done) :
    ∃ mid, CopyShared fresh index saved m mid ∧
      closureSetMemory fresh (index + saved.length) args mid = some done := by
  induction saved generalizing index m stored with
  | nil =>
    cases steps
    exact ⟨_, .nil, stores⟩
  | cons v vs ih =>
    obtain ⟨_, first, tail⟩ := closureSetMemory_cons stores
    obtain ⟨_, retain, rest⟩ := steps.first
    obtain ⟨_, before, later⟩ :=
      retain.beforeStores (fun b eq => old b (List.mem_cons.mpr (.inl eq.symm))) tail
    obtain ⟨_, copy, finish⟩ := ih (fun b member => old b (.tail _ member)) later rest
    refine ⟨_, .cons first before copy, ?_⟩
    rwa [List.length_cons, show index + (vs.length + 1) = index + 1 + vs.length by omega]

/-- The nonfinal drop precedes the suffix writes in the operational
rule. Determinism identifies the simulated release with the one
described by the nonfinal word update. -/
theorem release_beforeStores {rc next : Int32}
    (other : block ≠ fresh)
    (stores : closureSetMemory fresh index values m = some stored)
    (read : DecRef.CountAt stored block Offset.zero rc)
    (drop : CertiLean.Runtime.RcModel.decRef rc = some next)
    (writable : next ≠ rc → stored.validAccess .int32 block 0 .writable = true)
    (release : DecRefRuntimeLayer.Release stored block done) :
    ∃ mid, DecRefRuntimeLayer.Release m block mid ∧
      closureSetMemory fresh index values mid = some done := by
  have before := ((closureSetMemory_other other stores).load .int32 0).trans read
  by_cases same : next = rc
  · have eq := release.functional (.of_decRef read drop (.inl ⟨same, rfl⟩))
    exact ⟨_, .of_decRef before drop (.inl ⟨same, rfl⟩), eq.symm ▸ stores⟩
  obtain ⟨_, update⟩ := DecRef.store_some (.int next.toUInt32) (writable same)
  have eq := release.functional (.of_decRef read drop (.inr ⟨same, update⟩))
  obtain ⟨_, first, later⟩ := closureSetMemory_store other stores update
  exact ⟨_, .of_decRef before drop (.inr ⟨same, first⟩), eq.symm ▸ later⟩

end CertiLean.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer
