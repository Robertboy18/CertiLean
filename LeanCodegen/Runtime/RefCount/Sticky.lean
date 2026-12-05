/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Runtime.RefCount.Headroom

/-!
# The drop band of the `m_rc` word

This module proves that the inline path of `lean_inc_ref_n` refines `RefCount.increment` for every
count. The words at or below `LEAN_RC_STICKY_DROP` (`RcModel.isDropStopped`,
`rc.toInt ≤ -0x60000000`), which Lean 4.35 never frees and `RefCount.Encodes .stuck` relates to
the stuck count, are closed under the increments and decrements of the runtime, and an increment
that a source count has no room for (`RefCount.IncrementFits`) lands in them.

* `RcModel.isDropStopped_incRefN` (`Runtime.RefCount.Headroom`): an increment by at most
  `LEAN_RC_INC_MAX` keeps a word of the band in the band. A word at or below `LEAN_RC_STICKY` is
  left alone; a thread-shared word above it decreases and cannot wrap.
  `RcModel.decRef_of_isDropStopped` (upstream) shows that `lean_dec_ref` leaves every word of the
  band as it is.
* `RefCount.Encodes.isDropStopped_incRefN`: on a word that encodes a count without room for an
  increment by `n ≤ LEAN_RC_INC_MAX`, the inline path of `lean_inc_ref_n` gives a word of the
  band: a single-threaded count wraps past `INT_MAX` into the range of `RcModel.isStuckSt`, and a
  thread-shared count reaches `-0x60000000` or below.
* `RefCount.Encodes.incRefN_or_isDropStopped`: every such increment either keeps the encoding of
  the incremented count (`RefCount.Encodes.incRefN_of_incrementFits`) or, when the count has no
  room, gives a word of the band.
* `RefCount.Encodes.incrementFits_zero`: an encoded count has room for no increment, so
  `CountsReady 0` asks nothing beyond the encoding and the writable word
  (`Simulation/Concrete/Heap/Tracked.lean`).
* `RefCount.Encodes.incRefN`: on a word that encodes `references`, an increment by
  `n ≤ LEAN_RC_INC_MAX` yields the encoding of `references.increment n.toNat`, with no room
  premise. Without room the increment is `stuck` (`RefCount.increment_eq_stuck_of_not_incrementFits`)
  and the word is in the band.
-/

namespace LeanCodegen.Runtime

/--
An encoded count has room for no increment: a single-threaded count is the value of a positive
32-bit word, so it is below `2 ^ 31`, and a thread-shared count is below `0x60000000` by
`RefCount.Encodes`.
-/
theorem RefCount.Encodes.incrementFits_zero {references : RefCount} {rc : Int32}
    (encodes : references.Encodes rc) : references.IncrementFits 0 := by
  cases references with
  | uncounted => trivial
  | singleThreaded current =>
      obtain ⟨_, value⟩ := encodes
      have upper := Int32.toInt_lt rc
      simp only [RefCount.IncrementFits]
      omega
  | multiThreaded current =>
      obtain ⟨_, below, _⟩ := encodes
      simp only [RefCount.IncrementFits]
      omega
  | stuck => trivial

/--
On a word `rc` that encodes `references`, an increment by `n ≤ LEAN_RC_INC_MAX` that the count has
no room for (`¬ references.IncrementFits n.toNat`) gives a word of the drop band
(`RcModel.isDropStopped`): a single-threaded count wraps past `INT_MAX` into the range of
`RcModel.isStuckSt` (`RcModel.incRefN_of_isSt`), and a thread-shared count `m` with
`m + n ≥ 0x60000000` moves to `-(m + n) ≤ -0x60000000`.
-/
theorem RefCount.Encodes.isDropStopped_incRefN {references : RefCount} {rc : Int32} {n : USize}
    (encodes : references.Encodes rc) (small : n ≤ RcModel.LEAN_RC_INC_MAX)
    (full : ¬ references.IncrementFits n.toNat) :
    RcModel.isDropStopped (RcModel.incRefN rc n) = true := by
  have bound := RcModel.toNat_le_of_le_inc_max small
  cases references with
  | uncounted => exact absurd trivial full
  | singleThreaded current =>
      obtain ⟨positive, value⟩ := encodes
      simp only [RefCount.IncrementFits] at full
      have singleThreaded : RcModel.isSt rc = true := (RcModel.isSt_iff rc).mpr (by omega)
      rcases RcModel.incRefN_of_isSt singleThreaded n with ⟨_, exact⟩ | stuck
      · have upper := Int32.toInt_lt (RcModel.incRefN rc n)
        omega
      · have low := (RcModel.isStuckSt_iff _).mp stuck
        rw [RcModel.isDropStopped_iff]
        omega
  | multiThreaded current =>
      obtain ⟨positive, below, value⟩ := encodes
      simp only [RefCount.IncrementFits] at full
      have notSingleThreaded : RcModel.isSt rc = false := by
        rw [Bool.eq_false_iff, ne_eq, RcModel.isSt_iff]
        omega
      have unstuck : rc.toUInt32 > RcModel.LEAN_RC_STICKY.toUInt32 :=
        (RcModel.gt_sticky_iff rc).mpr ⟨by omega, by omega⟩
      have difference := RcModel.toInt_sub_chunk (rc := rc) (c := n) (by omega) bound
      rw [RcModel.incRefN_of_le small]
      simp only [notSingleThreaded, unstuck, Bool.false_eq_true, ↓reduceIte]
      rw [RcModel.isDropStopped_iff, difference, value]
      omega
  | stuck => exact absurd trivial full

/--
On a word `rc` that encodes `references`, the inline path of `lean_inc_ref_n` for an amount
`n ≤ LEAN_RC_INC_MAX` either yields the encoding of `references.increment n.toNat`, when the count
has room (`RefCount.Encodes.incRefN_of_incrementFits`), or a word of the drop band
(`RcModel.isDropStopped`) when it has none (`RefCount.Encodes.isDropStopped_incRefN`).
-/
theorem RefCount.Encodes.incRefN_or_isDropStopped {references : RefCount} {rc : Int32}
    {n : USize} (encodes : references.Encodes rc) (small : n ≤ RcModel.LEAN_RC_INC_MAX) :
    (references.IncrementFits n.toNat ∧
        (references.increment n.toNat).Encodes (RcModel.incRefN rc n)) ∨
      (¬ references.IncrementFits n.toNat ∧
        RcModel.isDropStopped (RcModel.incRefN rc n) = true) := by
  by_cases fits : references.IncrementFits n.toNat
  · exact .inl ⟨fits, encodes.incRefN_of_incrementFits small fits⟩
  · exact .inr ⟨fits, encodes.isDropStopped_incRefN small fits⟩

/--
On a word `rc` that encodes `references`, the inline path of `lean_inc_ref_n` for an amount
`n ≤ LEAN_RC_INC_MAX` yields the encoding of `references.increment n.toNat`, for every count: with
room by `RefCount.Encodes.incRefN_of_incrementFits`, and without room the increment is `stuck`
and the word is in the drop band (`RefCount.Encodes.isDropStopped_incRefN`).
-/
theorem RefCount.Encodes.incRefN {references : RefCount} {rc : Int32} {n : USize}
    (encodes : references.Encodes rc) (small : n ≤ RcModel.LEAN_RC_INC_MAX) :
    (references.increment n.toNat).Encodes (RcModel.incRefN rc n) := by
  by_cases fits : references.IncrementFits n.toNat
  · exact encodes.incRefN_of_incrementFits small fits
  · rw [RefCount.increment_eq_stuck_of_not_incrementFits fits]
    exact encodes.isDropStopped_incRefN small fits

end LeanCodegen.Runtime
