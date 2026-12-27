/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Concrete.Memory.Lemmas

/-!
# Byte-level readback of concrete stores

A store whose encoding is a list of concrete bytes can be read back one byte at
a time with the `Mint8unsigned` chunk (`State.load_int8Unsigned_store`), and
`bytesOfNat_uint8/16/32/64` spell out the little-endian bytes the integer
chunks encode. The constructor scalar area (`Simulation.Concrete.Data.ScalarArea`)
is related byte by byte through these lemmas.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Memory

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- Cell `start + index` of `setCells cells start contents` is `cells[index]` when `index < cells.length`. -/
theorem setCells_inside
    (cells : List Memory.MemValue)
    (contents : Int → Memory.MemValue)
    (start : Int)
    (index : Nat)
    (inside : index < cells.length) :
    Memory.setCells cells start contents (start + index) = cells[index] := by
  induction cells generalizing start contents index with
  | nil => simp at inside
  | cons cell cells inductionHypothesis =>
      cases index with
      | zero =>
          simp only [Memory.setCells]
          rw [Memory.setCells_of_lt cells _ (by omega)]
          simp
      | succ index =>
          simp only [Memory.setCells]
          have shifted : start + ((index + 1 : Nat) : Int) = (start + 1) + (index : Int) := by
            omega
          rw [shifted, inductionHypothesis _ _ _ (by simpa using inside)]
          rfl

/-- One concrete byte decodes with `Mint8unsigned` to its zero extension. -/
theorem decode_byte (byte : UInt8) :
    Memory.decode .int8Unsigned [.byte byte] = .int byte.toUInt32 := by
  simp only [Memory.decode, Memory.projectBytes, Option.map, Memory.natOfBytes]
  congr 1
  apply UInt32.toNat.inj
  simp [Word32.cast, Word32.ofBits, FixedWidth.zeroExtend]

/--
After a store whose encoding is the concrete bytes `bytes`, the unsigned byte
load at `start + index` (for `index < bytes.length`) reads `bytes[index]`.
-/
theorem State.load_int8Unsigned_store
    {memory stored : Memory.State}
    {chunk : Clight.MemoryChunk}
    {block : Block}
    {start : Int}
    {value : Value}
    {bytes : List UInt8}
    (storedEquation : memory.store chunk block start value = some stored)
    (encoded : Memory.encode chunk value = Memory.injectBytes bytes)
    (index : Nat)
    (inside : index < bytes.length) :
    stored.load .int8Unsigned block (start + index) =
      some (.int bytes[index].toUInt32) := by
  have size : Memory.chunkSize chunk = bytes.length := by
    rw [← Memory.encode_length chunk value, encoded]
    simp [Memory.injectBytes]
  have writable :
      memory.validAccess chunk block start .writable = true := by
    simp only [Memory.State.store] at storedEquation
    split at storedEquation
    · assumption
    · contradiction
  have contents :
      stored.contents block =
        Memory.setCells (Memory.encode chunk value) start
          (memory.contents block) := by
    simp only [Memory.State.store, writable, ite_true,
      Option.some.injEq] at storedEquation
    subst stored
    exact Memory.updateBlock_same _ _ _
  have readable :
      stored.validAccess .int8Unsigned block (start + index) .readable =
        true := by
    rw [Memory.State.validAccess_store storedEquation]
    simp only [Memory.State.validAccess, Bool.and_eq_true] at writable ⊢
    refine ⟨Memory.State.rangePermission_readable_of_writable _ _ _ _ _
      (Memory.State.rangePermission_of_subrange _ _ _ _ _ _ _ _ writable.1
        ?_ ?_ ?_ ?_), ?_⟩
    iterate 4
      · try rw [size]
        try simp only [Memory.chunkSize, Int.ofNat_eq_natCast]
        omega
    · unfold Memory.aligned Memory.chunkAlignment
      simp
  unfold Memory.State.load
  rw [ite_eq_left_iff.mpr (fun notReadable => absurd readable notReadable)]
  simp only [Memory.chunkSize, Memory.getCells, contents]
  rw [setCells_inside _ _ _ index
    (by rw [encoded]; simpa [Memory.injectBytes] using inside)]
  simp only [encoded, Memory.injectBytes, List.getElem_map]
  rw [decode_byte]

/-- The four little-endian bytes of a `UInt32`. -/
theorem bytesOfNat_uint32 (value : UInt32) :
    Memory.bytesOfNat 4 value.toNat =
      [value.toUInt8, (value >>> 8).toUInt8, (value >>> 16).toUInt8,
        (value >>> 24).toUInt8] := by
  have e256 : (256 : Nat) = 2 ^ 8 := by decide
  have byte : ∀ s : Nat, s < 32 →
      ((value >>> UInt32.ofNat s).toUInt8).toNat = value.toNat / 2 ^ s % 2 ^ 8 := by
    intro s hs
    rw [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, UInt32.toNat_ofNat',
      Nat.mod_eq_of_lt (Nat.lt_trans hs (Nat.lt_two_pow_self (n := 32))), Nat.mod_eq_of_lt hs,
      Nat.shiftRight_eq_div_pow]
  simp only [Memory.bytesOfNat, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat.inj <;>
    rewrite [UInt8.toNat_ofNat', e256]
  · rewrite [UInt32.toNat_toUInt8, Nat.mod_mod]
    rfl
  · rewrite [show value >>> 8 = value >>> UInt32.ofNat 8 from rfl, byte 8 (by decide),
      Nat.mod_mod]
    rfl
  · rewrite [show value >>> 16 = value >>> UInt32.ofNat 16 from rfl, byte 16 (by decide),
      Nat.mod_mod]
    repeat rewrite [Nat.div_div_eq_div_mul]
    repeat rewrite [← Nat.pow_add]
    rfl
  · rewrite [show value >>> 24 = value >>> UInt32.ofNat 24 from rfl, byte 24 (by decide),
      Nat.mod_mod]
    repeat rewrite [Nat.div_div_eq_div_mul]
    repeat rewrite [← Nat.pow_add]
    rfl

/-- The eight little-endian bytes of a `UInt64`. -/
theorem bytesOfNat_uint64 (value : UInt64) :
    Memory.bytesOfNat 8 value.toNat =
      [value.toUInt8, (value >>> 8).toUInt8, (value >>> 16).toUInt8,
        (value >>> 24).toUInt8, (value >>> 32).toUInt8,
        (value >>> 40).toUInt8, (value >>> 48).toUInt8,
        (value >>> 56).toUInt8] := by
  have e256 : (256 : Nat) = 2 ^ 8 := by decide
  have byte : ∀ s : Nat, s < 64 →
      ((value >>> UInt64.ofNat s).toUInt8).toNat = value.toNat / 2 ^ s % 2 ^ 8 := by
    intro s hs
    rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (Nat.lt_trans hs (Nat.lt_two_pow_self (n := 64))), Nat.mod_eq_of_lt hs,
      Nat.shiftRight_eq_div_pow]
  simp only [Memory.bytesOfNat, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat.inj <;>
    rewrite [UInt8.toNat_ofNat', e256]
  · rewrite [UInt64.toNat_toUInt8, Nat.mod_mod]
    rfl
  · rewrite [show value >>> 8 = value >>> UInt64.ofNat 8 from rfl, byte 8 (by decide),
      Nat.mod_mod]
    rfl
  · rewrite [show value >>> 16 = value >>> UInt64.ofNat 16 from rfl, byte 16 (by decide),
      Nat.mod_mod]
    repeat rewrite [Nat.div_div_eq_div_mul]
    repeat rewrite [← Nat.pow_add]
    rfl
  · rewrite [show value >>> 24 = value >>> UInt64.ofNat 24 from rfl, byte 24 (by decide),
      Nat.mod_mod]
    repeat rewrite [Nat.div_div_eq_div_mul]
    repeat rewrite [← Nat.pow_add]
    rfl
  · rewrite [show value >>> 32 = value >>> UInt64.ofNat 32 from rfl, byte 32 (by decide),
      Nat.mod_mod]
    repeat rewrite [Nat.div_div_eq_div_mul]
    repeat rewrite [← Nat.pow_add]
    rfl
  · rewrite [show value >>> 40 = value >>> UInt64.ofNat 40 from rfl, byte 40 (by decide),
      Nat.mod_mod]
    repeat rewrite [Nat.div_div_eq_div_mul]
    repeat rewrite [← Nat.pow_add]
    rfl
  · rewrite [show value >>> 48 = value >>> UInt64.ofNat 48 from rfl, byte 48 (by decide),
      Nat.mod_mod]
    repeat rewrite [Nat.div_div_eq_div_mul]
    repeat rewrite [← Nat.pow_add]
    rfl
  · rewrite [show value >>> 56 = value >>> UInt64.ofNat 56 from rfl, byte 56 (by decide),
      Nat.mod_mod]
    repeat rewrite [Nat.div_div_eq_div_mul]
    repeat rewrite [← Nat.pow_add]
    rfl

/-- The two little-endian bytes of a `UInt16` widened to 32 bits. -/
theorem bytesOfNat_uint16 (value : UInt16) :
    Memory.bytesOfNat 2 value.toUInt32.toNat =
      [value.toUInt8, (value >>> 8).toUInt8] := by
  simp only [Memory.bytesOfNat, List.cons.injEq, and_true]
  refine ⟨?_, ?_⟩ <;> apply UInt8.toNat.inj <;>
    simp [UInt16.toNat_shiftRight, Nat.shiftRight_eq_div_pow]

/-- The single byte of a `UInt8` widened to 32 bits. -/
theorem bytesOfNat_uint8 (value : UInt8) :
    Memory.bytesOfNat 1 value.toUInt32.toNat = [value] := by
  simp only [Memory.bytesOfNat, List.cons.injEq, and_true]
  apply UInt8.toNat.inj
  simp

/-- A store of an `int32` at offset 0 of a block, the count word, keeps every load at offset 4 or
above, in every block. -/
theorem State.load_store_count {memory stored : Memory.State} {block : Block} {value : Value}
    (store : memory.store .int32 block 0 value = some stored) (other : Block)
    (chunk : Clight.MemoryChunk) {offset : Int} (above : 4 ≤ offset) :
    stored.load chunk other offset = memory.load chunk other offset := by
  by_cases same : other = block
  · subst same
    exact Memory.State.load_store_other_same_block store
      (Or.inl (by simp [Memory.chunkSize]; omega))
  · exact ((Memory.State.store_agreesAt_of_ne same store).load chunk offset).symm

end CertiLean.CompCert.V318.Concrete.Memory
