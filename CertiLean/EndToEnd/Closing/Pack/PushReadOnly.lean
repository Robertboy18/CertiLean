/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Certify.ArrayPersistent.PushMemory
public import CertiLean.EndToEnd.Closing.Ground.String

/-! # The copying runtime preserves static read-only objects -/

@[expose] public section

namespace CertiLean.EndToEnd.Closing.Pack

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Source.Claim
open Contract

/-- The dispatcher extended only by the copying branch of lean_array_push. -/
noncomputable def pushRuntime (program : CheckedProgram) (ghost : MpzGhost) :=
  externalUnion (dispatcher program) (ContractLayer.Call [arrayPushCopyEntry] ghost
    (dispatcher program))

/-- Each copied slot and its optional increment preserve read-only blocks. -/
private theorem copy_keeps {block : Block} {inc : Bool} {i : Nat} {xs : List Value}
    {m n : Memory.State} (copy : ArrayCopySlots block inc i xs m n) :
    m.PreservesReadOnlyBlocks n := by
  induction copy with
  | nil => exact .refl _
  | cons store count _ ih =>
    refine (Memory.State.preservesReadOnlyBlocks_store store).trans
      (Memory.State.PreservesReadOnlyBlocks.trans ?_ ih)
    cases inc
    · cases count
      exact .refl _
    · change IncrementWord _ _ _ at count
      rcases count with ⟨_, _, _, rfl⟩ | ⟨_, _, step⟩
      · exact .refl _
      · exact step.preservesReadOnlyBlocks

/-- This holds for both the exclusive full array and the shared input.
Even the free in the exclusive branch can affect only a freeable block. -/
theorem copyPush_keeps {args : List Value} {m n : Memory.State} {result : Value}
    (call : ArrayPushCopy args m result n) : m.PreservesReadOnlyBlocks n := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _,
    ⟨_, _, _, alloc, sized, branch⟩, _, size, _, x, _, _, _, _, _, stores, _⟩ := call
  obtain ⟨_, write, setSize⟩ := Option.bind_eq_some_iff.mp stores
  have before := (arrayAllocationMemory_preservesExistingBlocks alloc).preservesReadOnlyBlocks.trans
    (Memory.State.preservesReadOnlyBlocks_store sized)
  have after := (Memory.State.preservesReadOnlyBlocks_store write).trans
    (Memory.State.preservesReadOnlyBlocks_store setSize)
  refine before.trans (Memory.State.PreservesReadOnlyBlocks.trans ?_ after)
  rcases branch with ⟨_, copy, free⟩ | ⟨_, copy, _, _, _, _, ⟨_, rfl⟩ | ⟨_, store⟩⟩
  · obtain ⟨_, _, freed⟩ := Memory.State.mallocFree_eq_some free
    exact (copy_keeps copy).trans (Memory.State.preservesReadOnlyBlocks_free freed)
  · exact copy_keeps copy
  · exact (copy_keeps copy).trans (Memory.State.preservesReadOnlyBlocks_store store)

/-- Every call of the extended dispatcher keeps all earlier read-only blocks. -/
theorem pushRuntime_keeps (program : CheckedProgram) (ghost : MpzGhost) :
    (pushRuntime program ghost).PreservesReadOnlyBlocks := by
  refine Interface.PreservesReadOnlyBlocks.externalUnion (dispatcher_preservesReadOnlyBlocks program) ?_
  intro _ _ _ _ _ _ call
  cases call with
  | entry member _ _ rule =>
    obtain rfl := List.mem_singleton.mp member
    exact copyPush_keeps rule

end CertiLean.EndToEnd.Closing.Pack
