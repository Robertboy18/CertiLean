/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Concrete.Value

/-!
# The LP64 tagged word of `lean_box`

Lean 4.37's `lean.h` defines `lean_box(n)` as `(lean_object*)(((size_t)(n) << 1) | 1)`. This
module defines the 64-bit words of that computation:

* `taggedWord payload`: the word `2 * payload + 1` modulo `2 ^ 64`, which is odd
  (`taggedWord_mod_two`);
* `boxShiftedWord` and `boxTaggedWord`: the shift left by one and the bitwise or with one in the
  word operations of the CompCert model (`FixedWidth.shiftLeft`, `FixedWord.bitOr`);
* `Clight1Literal.widenedUInt32`: the unsigned extension of a 32-bit word to 64 bits, the
  conversion of an `unsigned` argument to `size_t`.

`Clight1Literal.boxTaggedWord_eq_taggedWord` proves `boxTaggedWord n = taggedWord n.toNat` for
every 64-bit word `n`, and `widenedUInt32_eq_ofNat` and `widenedUInt32_toNat` that the extension
keeps the natural value. Every word here is 64 bits wide, so the module covers the LP64 layout only.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

/-- LP64 word produced by `lean_box payload`. -/
def taggedWord (payload : Nat) : UInt64 :=
  UInt64.ofNat (2 * payload + 1)

/-- A tagged word is odd. -/
theorem taggedWord_mod_two (payload : Nat) : taggedWord payload % 2 = 1 := by
  apply UInt64.toNat_inj.mp
  simp [taggedWord, UInt64.toNat_mod, UInt64.toNat_ofNat]

/-- 64-bit word produced by the shift in `lean_box`. -/
def boxShiftedWord (argument : UInt64) : UInt64 :=
  Word64.ofBits (FixedWidth.shiftLeft argument.toBitVec 1)

/-- Tagged word returned by `lean_box` on LP64. -/
def boxTaggedWord (argument : UInt64) : UInt64 :=
  FixedWord.bitOr (boxShiftedWord argument) Word64.one

namespace Clight1Literal

/-- **`lean_box` of a `size_t` word is its tagged word.** For every 64-bit word `n`,
`(n << 1) | 1` is `taggedWord n.toNat`, the word `2 * n.toNat + 1` modulo `2 ^ 64`. -/
theorem boxTaggedWord_eq_taggedWord (n : UInt64) :
    boxTaggedWord n = taggedWord n.toNat := by
  apply UInt64.toBitVec_inj.mp
  simp [boxTaggedWord, boxShiftedWord, taggedWord, FixedWord.bitOr, Word64.one,
    FixedWord.ofBits, Word64.ofBits, FixedWidth.bitOr, FixedWidth.shiftLeft, FixedWidth.repr]
  have hand : (n.toBitVec <<< 1) &&& 1#64 = 0#64 := by
    ext i hi
    simp
    intro hi0 _
    exact hi0
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ hand]
  have hshift : n.toBitVec <<< 1 = 2#64 * n.toBitVec := by
    rw [← BitVec.twoPow_mul_eq_shiftLeft]
    rfl
  rw [hshift]

/-- LP64 widening performed at the unsigned-to-`size_t` call boundary. -/
def widenedUInt32 (value : UInt32) : UInt64 :=
  Word32.toLong .unsigned value

/-- Unsigned 32-to-64 extension preserves the mathematical value exactly. -/
theorem widenedUInt32_eq_ofNat
    (value : UInt32) :
    widenedUInt32 value = UInt64.ofNat value.toNat := by
  apply UInt64.toBitVec_inj.mp
  simp [widenedUInt32, Word32.toLong]

/-- Unsigned 32-to-64 extension keeps the natural value. -/
theorem widenedUInt32_toNat (value : UInt32) :
    (widenedUInt32 value).toNat = value.toNat := by
  rw [widenedUInt32_eq_ofNat]
  have : value.toNat < 2 ^ 32 := value.toNat_lt_size
  exact UInt64.toNat_ofNat_of_lt' (by change _ < 2 ^ 64; omega)

end Clight1Literal

end CertiLean.CompCert.V318.Concrete.Runtime
