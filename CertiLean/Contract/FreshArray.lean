/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Contract.Byte.Array
import CertiLean.Contract.Array.Held

/-! # Building the byte array that holds a string’s UTF-8 payload -/

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract.FreshBytes

open CertiLean.EmitC CertiLean.Source.Claim

/-- Lean 4.37.0 object.cpp:2175–2180 allocates a scalar array of one-byte elements
with exactly enough space for the string payload. -/
def array (m : Memory.State) (bs : List UInt8) : Option Memory.State := do
  let a ← m.malloc (((24 + bs.length : Nat) : Int))
  let c ← a.store .int32 m.nextBlock 0 (.int Word32.one)
  let h ← c.store .int32 m.nextBlock 4
    (.int (setHeaderTagOther 0 LeanHeader.constants.scalarArrayTag 1))
  let s ← h.store .int64 m.nextBlock 8 (.long (UInt64.ofNat bs.length))
  let k ← s.store .int64 m.nextBlock 16 (.long (UInt64.ofNat bs.length))
  k.storeBytes m.nextBlock 24 (Memory.injectBytes bs)

/-- The copy leaves one writable count, the bytes and a correctly sized release header. -/
theorem array_exists (m : Memory.State) (bs : List UInt8) (fit : 24 + bs.length < UInt64.size) :
    ∃ out, array m bs = some out ∧ ObjectAllocationMemory m out ∧
      DecRef.CountAt out m.nextBlock Offset.zero 1 ∧
      out.validAccess .int32 m.nextBlock 0 .writable = true ∧
      HeaderTagRelation out m.nextBlock CertiLean.Runtime.SpecialTag.scalarArray.encode ∧
      SpecialHeader .scalarArray out m.nextBlock ∧
      out.load .int64 m.nextBlock 8 = some (.long (UInt64.ofNat bs.length)) ∧
      ∃ k : Memory.State, k.storeBytes m.nextBlock 24 (Memory.injectBytes bs) = some out := by
  obtain ⟨a, ma⟩ := m.malloc_exists (((24 + bs.length : Nat) : Int)) (by omega)
  have access : ∀ (ch : Clight.MemoryChunk) (i : Int), 0 ≤ i →
      i + Int.ofNat (Memory.chunkSize ch) ≤ 24 → Memory.aligned ch i = true →
      a.validAccess ch m.nextBlock i .writable = true := by
    intro ch i lo hi al
    rw [Memory.State.validAccess_malloc ma]
    exact m.allocate_validAccess (-8) _ ch i .writable (by omega) (by omega) al
  have rc := access .int32 0 (by decide) (by decide) (by decide)
  obtain ⟨c, mc⟩ := a.store_exists_of_validAccess _ _ _ (.int Word32.one) rc
  obtain ⟨h, mh⟩ := c.store_exists_of_validAccess .int32 m.nextBlock 4
    (.int (setHeaderTagOther 0 LeanHeader.constants.scalarArrayTag 1)) (by
      rw [Memory.State.validAccess_store mc]
      exact access _ _ (by decide) (by decide) (by decide))
  obtain ⟨s, ms⟩ := h.store_exists_of_validAccess .int64 m.nextBlock 8
    (.long (UInt64.ofNat bs.length)) (by
      rw [Memory.State.validAccess_store mh, Memory.State.validAccess_store mc]
      exact access _ _ (by decide) (by decide) (by decide))
  obtain ⟨k, mk⟩ := s.store_exists_of_validAccess .int64 m.nextBlock 16
    (.long (UInt64.ofNat bs.length)) (by
      rw [Memory.State.validAccess_store ms, Memory.State.validAccess_store mh,
        Memory.State.validAccess_store mc]
      exact access _ _ (by decide) (by decide) (by decide))
  have perms : ∀ p, k.rangePermission .current m.nextBlock (-8)
      (((24 + bs.length : Nat) : Int)) p = true := by
    intro p
    rw [Memory.State.rangePermission_store mk, Memory.State.rangePermission_store ms,
      Memory.State.rangePermission_store mh, Memory.State.rangePermission_store mc,
      Memory.State.rangePermission_store ma]
    exact m.allocate_rangePermission _ _ p
  obtain ⟨out, mb⟩ := k.storeBytes_exists_of_rangePermission m.nextBlock 24
    (Memory.injectBytes bs) (by
      apply Memory.State.rangePermission_of_subrange _ _ _ _ _ _ _ _ (perms .writable)
      all_goals simp [Memory.injectBytes] <;> omega)
  have next := Memory.State.nextBlock_storeBytes mb
  rw [Memory.State.nextBlock_store mk, Memory.State.nextBlock_store ms,
    Memory.State.nextBlock_store mh, Memory.State.nextBlock_store mc,
    Memory.State.nextBlock_malloc ma] at next
  have valid : out.validBlock m.nextBlock := by
    unfold Memory.State.validBlock
    rw [next, FrontendHelpers.positiveSucc_toNat]
    omega
  have fresh : ¬ m.validBlock m.nextBlock := by simp [Memory.State.validBlock]
  have hdr : out.load .int32 m.nextBlock 4 =
      some (.int (setHeaderTagOther 0 LeanHeader.constants.scalarArrayTag 1)) := by
    rw [Memory.State.load_storeBytes_of_le mb (by decide),
      Memory.State.load_store_other_same_block mk (by decide),
      Memory.State.load_store_other_same_block ms (by decide), Memory.State.load_store_same mh]
    rfl
  have tag := HeaderTagRelation.ofHeaderWord valid (tag := CertiLean.Runtime.SpecialTag.scalarArray.encode)
    (by decide) hdr (extractBitfield_setHeaderTagOther 0 LeanHeader.constants.scalarArrayTag 1
      (by decide))
  have word : out.load .int64 m.nextBlock (-8) =
      some (.long (Offset.ofInt (((24 + bs.length : Nat) : Int)))) := by
    rw [Memory.State.load_storeBytes_of_le mb (by decide),
      Memory.State.load_store_other_same_block mk (by decide),
      Memory.State.load_store_other_same_block ms (by decide),
      Memory.State.load_store_other_same_block mh (by decide),
      Memory.State.load_store_other_same_block mc (by decide), Memory.State.load_malloc ma]
  have read : Memory.decode .int64 (Memory.encode .int64 (.long (UInt64.ofNat bs.length))) =
      .long (UInt64.ofNat bs.length) :=
    Memory.decode_encode_of_canonical (type := ProjectionHeaderClight.uint64Type)
      (chunk := .int64) (value := .long _) rfl trivial
  refine ⟨out, by simp only [array, bind, Option.bind, ma, mc, mh, ms, mk, mb],
    ⟨(((((Memory.State.malloc_preservesExistingBlocks ma).store fresh mc).store fresh mh).store
      fresh ms).store fresh mk).storeBytes fresh mb, valid, next⟩, ?_, ?_, tag,
    ⟨tag.tagRead, ⟨_, word, ?_⟩, (1 : UInt32), UInt64.ofNat bs.length, ?_, ?_, ?_⟩,
    ?_, k, mb⟩
  · change out.load .int32 m.nextBlock 0 = some (.int Word32.one)
    rw [Memory.State.load_storeBytes_of_le mb (by decide),
      Memory.State.load_store_other_same_block mk (by decide),
      Memory.State.load_store_other_same_block ms (by decide),
      Memory.State.load_store_other_same_block mh (by decide), Memory.State.load_store_same mc]
    rfl
  · rw [Memory.State.validAccess_storeBytes mb, Memory.State.validAccess_store mk,
      Memory.State.validAccess_store ms, Memory.State.validAccess_store mh,
      Memory.State.validAccess_store mc]
    exact rc
  · rw [Offset.intOfNat_toNat_ofInt (by omega) (by simp [UInt64.size] at fit; omega),
      Memory.State.rangePermission_storeBytes mb]
    exact perms _
  · exact dereference_headerField (position := 16) (width := 8) hdr (by decide) (by decide)
  · rw [Memory.State.load_storeBytes_of_le mb (by decide), Memory.State.load_store_same mk, read]
  · rw [word, ← Int.ofNat_eq_natCast, Offset.ofInt_natCast, UInt64.ofNat_add,
      show ((1 : UInt32) &&& 0x7f).toUInt64 = 1 by decide, UInt64.one_mul]
    rfl
  · rw [Memory.State.load_storeBytes_of_le mb (by decide),
      Memory.State.load_store_other_same_block mk (by decide), Memory.State.load_store_same ms, read]

end CertiLean.CompCert.V318.Concrete.Runtime.Contract.FreshBytes
