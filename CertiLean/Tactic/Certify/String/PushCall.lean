/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.String.Push
public import CertiLean.Tactic.Certify.String.Writes

/-! # Appending a character and preserving the other blocks -/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Source.Model (StringWriteOp stringObject_valid)
open Contract (ArrayHeaderKept StringPush)

/-- Push one character at the old terminating zero, preserving all other blocks. -/
theorem StringBlock.push {m : Memory.State} {b : Block} {s : String} {cap : Nat}
    (block : StringBlock m b s cap) (c : Char) (room : s.utf8ByteSize + 1 + 4 ≤ cap) :
    ∃ later, StringPush [.pointer b Offset.zero, .int c.val] m (.pointer b Offset.zero) later ∧
      InPlaceWrite b m later ∧ StringBlock later b (s.push c) cap := by
  have width : (String.singleton c).utf8ByteSize ≤ 4 := by
    rw [String.utf8ByteSize_singleton]; exact c.utf8Size_le_four
  have length : (Memory.injectBytes (String.singleton c).toUTF8.data.toList).length =
      (String.singleton c).utf8ByteSize := by simp [Memory.injectBytes, List.utf8Encode_singleton]
  obtain ⟨copied, copy⟩ := m.storeBytes_exists_of_rangePermission b
    (stringDataOffset + s.utf8ByteSize : Nat) (Memory.injectBytes (String.singleton c).toUTF8.data.toList)
    (by rw [length]
        apply Memory.State.rangePermission_of_subrange _ _ _ _ _ _ _ _ block.writable
        all_goals first | omega | simp only [stringDataOffset, Int.ofNat_eq_natCast]; omega)
  obtain ⟨ended, zero⟩ := copied.store_exists_of_validAccess .int8Unsigned b
    (stringDataOffset + (s.utf8ByteSize + (String.singleton c).utf8ByteSize) : Nat) (.int 0)
    (by rw [Memory.State.validAccess_storeBytes copy]
        exact block.validAccess (by omega) (by simp [Memory.chunkSize, stringDataOffset]; have := c.utf8Size_le_four; omega)
          (by simp [Memory.aligned, Memory.chunkAlignment]))
  obtain ⟨sized, size⟩ := ended.store_exists_of_validAccess .int64 b 8
    (.long (UInt64.ofNat (s.utf8ByteSize + (String.singleton c).utf8ByteSize + 1)))
    (by rw [Memory.State.validAccess_store zero, Memory.State.validAccess_storeBytes copy]
        exact block.validAccess (by decide) (by simp [Memory.chunkSize]; omega) (by decide))
  obtain ⟨later, len⟩ := sized.store_exists_of_validAccess .int64 b 24
    (.long (UInt64.ofNat (s.length + 1)))
    (by rw [Memory.State.validAccess_store size, Memory.State.validAccess_store zero,
          Memory.State.validAccess_storeBytes copy]
        exact block.validAccess (by decide) (by simp [Memory.chunkSize]; omega) (by decide))
  have fits := block.fits
  have cast := UInt64.toNat_ofNat_of_lt' (show cap < UInt64.size by omega)
  have call := StringPush.of_stores block.rep block.one block.cap
    (by rw [cast]; exact fits) (by rw [cast]; exact room) copy zero size len
  have same : ArrayHeaderKept b m later := by
    refine ⟨fun chunk offset apart => ?_, fun kind low high perm => ?_⟩
    · have eight : Int.ofNat (Memory.chunkSize .int64) = 8 := rfl
      rw [Memory.State.load_store_other_same_block len (by right; omega),
        Memory.State.load_store_other_same_block size (by omega),
        Memory.State.load_store_other_same_block zero (by right; unfold stringDataOffset; omega),
        Memory.State.load_storeBytes_of_le copy (by unfold stringDataOffset; omega)]
    · rw [Memory.State.rangePermission_store len, Memory.State.rangePermission_store size,
        Memory.State.rangePermission_store zero, Memory.State.rangePermission_storeBytes copy]
  refine ⟨later, call, ⟨?_, fun other ne => ?_, same.load _ (.inl (by decide)), same.validAccess ..⟩,
    block.kept same (StringPush.result_rep block.rep call).1⟩
  · rw [Memory.State.nextBlock_store len, Memory.State.nextBlock_store size,
      Memory.State.nextBlock_store zero, Memory.State.nextBlock_storeBytes copy]
  · exact (Memory.State.storeBytes_agreesAt_of_ne ne copy).trans
      ((Memory.State.store_agreesAt_of_ne ne zero).trans
      ((Memory.State.store_agreesAt_of_ne ne size).trans (Memory.State.store_agreesAt_of_ne ne len)))

/-- Both the fast and cold paths push the scalar and consume the input reference. -/
theorem StringWriteLaws.push
    {fresh : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {ids : ProjectionHeaderClight.Identifiers} {s later : CertiLean.Runtime.State}
    (laws : StringWriteLaws fresh good) {args : List CertiLean.Runtime.Value}
    {r : CertiLean.Runtime.Value} (step : StringWriteOp.Step .push args s later r) :
    RuleRefines (WithCounts 0 good) ids StringPush.counted args s later r := by
  intro reserved world memory words relation held valid related
  obtain ⟨a, o, text, old, _, rfl, found, payload, _, _, c, rfl, write⟩ := step
  cases related with
  | cons head tail =>
  cases tail with
  | cons other tail =>
  cases tail
  obtain ⟨_, rfl⟩ := EmbeddedValueRelation.heap_iff.mp head
  cases other.representation
  cases write with
  | inPlace one enough room =>
    obtain ⟨finalMemory, call, kept, result⟩ :=
      (laws.exclusive held (relation.heapAddressBelow found) found payload one).push c enough
    exact ⟨_, world, finalMemory, .inl call,
      .replaceInPlace laws.replacement.keepsWrite relation held found one.symm
        (fun _ _ _ => nofun) (stringObject_valid room) kept (laws.new result), head⟩
  | @copy _ _ exclusive middle grow give fits room =>
    obtain ⟨finalMemory, call, steps, result⟩ := laws.copy relation held valid found payload give
      (words := [.int c.val]) (write := StringPush) grow fits room
      (fun _ _ block => block.push c (by cases exclusive <;> simp [Contract.StringCopyRule.capacity] <;> omega))
    exact ⟨_, _, finalMemory, .inr call, steps, result⟩

end CertiLean.CompCert.V318.Concrete.Runtime
