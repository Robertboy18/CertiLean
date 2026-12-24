/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Simulation.Claim.Fresh

/-!
# A temporary output buffer copied into a Lean string

Model the initialized part of a local C buffer, including the terminator.
The caller passes it to the string allocator, then releases the buffer. The
result lives in a different block and keeps its header and bytes.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract.PrintBuffer

open CertiLean.EmitC CertiLean.Source.Claim

/-- The API writes the terminated UTF-8 bytes before the runtime reads them. -/
def prepare (m : Memory.State) (text : String) : Option Memory.State :=
  let bytes := Global.generatedStringBytes text
  (m.allocate 0 bytes.length).1.storeBytes m.nextBlock 0 (Memory.injectBytes bytes)

/-- Copy the bytes to the result and release the local buffer. -/
def run (m : Memory.State) (text : String) : Option (Value × Memory.State) := do
  let tmp ← prepare m text
  let allocated ← stringAllocationMemory tmp m.nextBlock 0 text.utf8ByteSize text.length
  let out ← allocated.free m.nextBlock 0 (Global.generatedStringBytes text).length
  return (.pointer tmp.nextBlock Offset.zero, out)

/-- Initialization gives a readable, freeable C string in a fresh block. -/
private theorem initialized (m : Memory.State) (text : String) :
    ∃ tmp, prepare m text = some tmp ∧ m.PreservesExistingBlocks tmp ∧
      LiteralStringArgumentMemory tmp (.pointer m.nextBlock Offset.zero) text ∧
      tmp.rangePermission .current m.nextBlock 0
        (Global.generatedStringBytes text).length .freeable = true := by
  let bs := Global.generatedStringBytes text
  obtain ⟨tmp, store⟩ := Memory.State.storeBytes_exists_of_rangePermission
    (m.allocate 0 bs.length).1 m.nextBlock 0 (Memory.injectBytes bs)
    (by simpa [Memory.injectBytes] using m.allocate_rangePermission 0 bs.length .writable)
  refine ⟨tmp, store, ((Memory.State.PreservesExistingBlocks.refl m).allocate _ _).storeBytes
    (by simp [Memory.State.validBlock]) store, ⟨_, rfl, ?_, ?_⟩, ?_⟩
  · unfold Memory.State.validBlock
    rw [Memory.State.nextBlock_storeBytes store]
    exact m.allocate_validBlock_new _ _
  · unfold Global.GeneratedStringReadback Global.BytesReadback
    simpa [Memory.injectBytes, Int.ofNat_eq_natCast] using
      Memory.State.loadBytes_storeBytes_same store
  · rw [Memory.State.rangePermission_storeBytes store]
    exact m.allocate_rangePermission 0 bs.length .freeable

/-- The result points above the starting frontier. The temporary block is
released, all older blocks survive, and the copy remains intact. -/
theorem exists_copy (m : Memory.State) (text : String)
    (fit : stringDataOffset + (text.utf8ByteSize + 1) < UInt64.size) :
    ∃ tmp out allocated : Memory.State, let b := tmp.nextBlock
      run m text = some (.pointer b Offset.zero, out) ∧
      m.PreservesExistingBlocks out ∧ m.nextBlock.toNat ≤ b.toNat ∧ out.validBlock b ∧
      stringRep.holds allocated text (.pointer b Offset.zero) ∧ allocated.AgreesAt out b ∧
      stringAllocationMemory tmp m.nextBlock 0 text.utf8ByteSize text.length = some allocated := by
  obtain ⟨tmp, init, keeps, reads, freeable⟩ := initialized m text
  have valid := reads
  obtain ⟨_, eq, live, _⟩ := valid
  cases eq
  obtain ⟨_, allocated, eq, alloc, holds, _⟩ := stringAllocationMemory_fresh reads fit
  cases eq
  have allocKeeps := stringAllocationMemory_preservesExistingBlocks alloc
  rw [(allocKeeps.agrees _ live).rangePermission] at freeable
  obtain ⟨out, free⟩ := Memory.State.free_exists_of_rangePermission _ _ _ _ freeable
  have earlier := keeps.trans allocKeeps
  refine ⟨tmp, out, allocated, ?_, ?_, keeps.frontierMonotone, ?_, holds,
    Memory.State.free_agreesAt_of_ne ?_ free, alloc⟩
  · simp [run, init, alloc, free]
  · refine ⟨?_, fun b h => (earlier.agrees _ h).trans
      (Memory.State.free_agreesAt_of_ne (by intro e; subst b; exact Nat.lt_irrefl _ h) free)⟩
    rw [Memory.State.nextBlock_free free]
    exact earlier.frontierMonotone
  · unfold Memory.State.validBlock
    rw [Memory.State.nextBlock_free free]
    exact (stringAllocationMemory_objectAllocationMemory alloc).freshBlockValid
  · intro e
    unfold Memory.State.validBlock at live
    rw [← e] at live
    exact Nat.lt_irrefl _ live

/-- The result points above the starting frontier. The temporary block is
released, all older blocks survive, and the copy remains intact. -/
theorem exists_run (m : Memory.State) (text : String)
    (fit : stringDataOffset + (text.utf8ByteSize + 1) < UInt64.size) :
    ∃ b out allocated, run m text = some (.pointer b Offset.zero, out) ∧
      m.PreservesExistingBlocks out ∧ m.nextBlock.toNat ≤ b.toNat ∧ out.validBlock b ∧
      stringRep.holds allocated text (.pointer b Offset.zero) ∧ allocated.AgreesAt out b := by
  obtain ⟨tmp, out, allocated, eq, keeps, above, live, held, same, -⟩ := exists_copy m text fit
  exact ⟨tmp.nextBlock, out, allocated, eq, keeps, above, live, held, same⟩

end CertiLean.CompCert.V318.Concrete.Runtime.Contract.PrintBuffer
