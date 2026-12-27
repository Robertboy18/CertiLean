/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.RefCount.Encoding

/-!
# Increment headroom of a logical reference count

`RefCount.IncrementFits references n` says that `references.increment n` is not `stuck` unless
`references` already is: a single-threaded count stays below `2 ^ 31`, a thread-shared one below
`0x60000000`, and an uncounted or stuck object needs no room.

`RefCount.Encodes.incRefN_of_incrementFits` shows that on such a count the inline path of
`lean_inc_ref_n` (`RcModel.incRefN` for amounts up to `LEAN_RC_INC_MAX`) yields the encoding of the
incremented count, so a relation that pins the `m_rc` field to the encoding of the source count
survives the increment. `RefCount.IncrementFits.increment` gives the room left after an increment,
which lets several increments run in sequence, and `RefCount.IncrementFits.increment_zero` that room
0 is left after every increment. On the decrement side,
`RefCount.Encodes.decrementNonfinal_of_decRef` shows that a field that a drop leaves alive at
`rc'` (`rc - 1` above 1, `rc + 1` on a thread-shared count) encodes a count with a non-final
decrement whose result `rc'` encodes, and
`RefCount.IncrementFits.decrementNonfinal` that such a decrement keeps the room for increments.
The concrete reference-count simulation
(`Simulation.Concrete.Data.RefCount`) uses both.

## The sticky band

Lean 4.37 never overflows a count: `lean_internal_add_rc` adds in unsigned arithmetic, so a
single-threaded count past `INT_MAX` wraps into the sticky range at or below `LEAN_RC_STICKY`
(`lean.h:408-422`, `:659-672`), where increments and decrements stop and the object is never
freed. The Clight runtime layer models the wrap: `RefCountRuntimeLayer.IncrementMemory` stores
`RcModel.incRefN rc n` for every count, so a generated increment always has a transition. The
source model follows it: `RefCount.increment` gives `stuck` exactly when `IncrementFits` fails
(`RefCount.increment_eq_stuck_of_not_incrementFits`), and `RefCount.Encodes .stuck` is the drop
band (`RcModel.isDropStopped`), which `RcModel.isDropStopped_incRefN` shows is closed under
increments. `RefCount.Encodes.incRefN` (`Runtime.RefCount.Sticky`) is therefore the increment
step for every count, with no `IncrementFits` premise. The counted simulations still carry room as
an upper bound at entry (`CountsReady headroom`, `HeadroomFits`); they keep their statements.
-/

@[expose] public section

namespace CertiLean.Runtime

/--
`references.IncrementFits n`: the increment `references.increment n` stays below the point where
Lean 4.37 stops counting, so it is not `stuck` unless `references` is. A single-threaded count `m`
needs `m + n < 2 ^ 31`, a thread-shared count `m` needs `m + n < 0x60000000`, and an uncounted or
stuck object always fits.
-/
def RefCount.IncrementFits : RefCount → Nat → Prop
  | .uncounted, _ => True
  | .singleThreaded references, n => references + n < 2 ^ 31
  | .multiThreaded references, n => references + n < 0x60000000
  | .stuck, _ => True

/-- An increment with room adds to a single-threaded count. -/
theorem RefCount.increment_singleThreaded_of_lt {current count : Nat}
    (room : current + count < 2 ^ 31) :
    (RefCount.singleThreaded current).increment count = .singleThreaded (current + count) :=
  ite_eq_left room

/-- An increment with room adds to a thread-shared count. -/
theorem RefCount.increment_multiThreaded_of_lt {current count : Nat}
    (room : current + count < 0x60000000) :
    (RefCount.multiThreaded current).increment count = .multiThreaded (current + count) :=
  ite_eq_left room

/-- An increment without room gives `stuck`. -/
theorem RefCount.increment_eq_stuck_of_not_incrementFits {references : RefCount} {count : Nat}
    (full : ¬ references.IncrementFits count) : references.increment count = .stuck := by
  cases references with
  | uncounted => exact absurd trivial full
  | singleThreaded current | multiThreaded current => exact ite_eq_right full
  | stuck => rfl

namespace RefCount.IncrementFits

/-- Room for an increment by `n` is room for every smaller increment. -/
theorem mono {references : RefCount} {n m : Nat}
    (fits : references.IncrementFits n) (le : m ≤ n) :
    references.IncrementFits m := by
  cases references with
  | uncounted => trivial
  | singleThreaded current | multiThreaded current =>
      simp only [RefCount.IncrementFits] at fits ⊢
      omega
  | stuck => trivial

/-- After an increment by `first`, room for `first + second` leaves room for `second`. -/
theorem increment {references : RefCount} {first second : Nat}
    (fits : references.IncrementFits (first + second)) :
    (references.increment first).IncrementFits second := by
  cases references with
  | uncounted | stuck => trivial
  | singleThreaded current =>
      have total : current + (first + second) < 2 ^ 31 := fits
      rw [RefCount.increment_singleThreaded_of_lt (by omega)]
      show current + first + second < 2 ^ 31
      omega
  | multiThreaded current =>
      have total : current + (first + second) < 0x60000000 := fits
      rw [RefCount.increment_multiThreaded_of_lt (by omega)]
      show current + first + second < 0x60000000
      omega

/-- Every increment leaves room 0: below the bound it adds, at the bound it saturates to `stuck`. -/
theorem increment_zero (references : RefCount) (count : Nat) :
    (references.increment count).IncrementFits 0 := by
  cases references with
  | uncounted | stuck => trivial
  | singleThreaded current =>
      by_cases room : current + count < 2 ^ 31
      · rw [RefCount.increment_singleThreaded_of_lt room]
        show current + count + 0 < 2 ^ 31
        omega
      · rw [show (RefCount.singleThreaded current).increment count = .stuck from ite_eq_right room]
        trivial
  | multiThreaded current =>
      by_cases room : current + count < 0x60000000
      · rw [RefCount.increment_multiThreaded_of_lt room]
        show current + count + 0 < 0x60000000
        omega
      · rw [show (RefCount.multiThreaded current).increment count = .stuck from ite_eq_right room]
        trivial

end RefCount.IncrementFits

/--
An increment by at most `LEAN_RC_INC_MAX` keeps a word of the drop band (`isDropStopped`) in the
band: a word at or below `LEAN_RC_STICKY` is left alone, and a thread-shared word above it moves
down by the amount without wrapping.
-/
theorem RcModel.isDropStopped_incRefN {rc : Int32} {n : USize}
    (band : RcModel.isDropStopped rc = true) (small : n ≤ RcModel.LEAN_RC_INC_MAX) :
    RcModel.isDropStopped (RcModel.incRefN rc n) = true := by
  have bound := RcModel.toNat_le_of_le_inc_max small
  have below := (RcModel.isDropStopped_iff rc).mp band
  have notSingleThreaded : RcModel.isSt rc = false := by
    rw [Bool.eq_false_iff, ne_eq, RcModel.isSt_iff]
    omega
  rw [RcModel.incRefN_of_le small]
  simp only [notSingleThreaded, Bool.false_eq_true, ↓reduceIte]
  by_cases unstuck : rc.toUInt32 > RcModel.LEAN_RC_STICKY.toUInt32
  · simp only [unstuck, ↓reduceIte]
    have range := (RcModel.gt_sticky_iff rc).mp unstuck
    rw [RcModel.isDropStopped_iff, RcModel.toInt_sub_chunk range.1 bound]
    omega
  · simp only [unstuck, ↓reduceIte]
    exact band

/--
On a field `rc` that encodes `references`, an increment by `n ≤ LEAN_RC_INC_MAX` with room
(`references.IncrementFits n.toNat`) yields the encoding of `references.increment n.toNat`.
`RefCount.Encodes.incRefN` (`Runtime.RefCount.Sticky`) drops the room premise.
-/
theorem RefCount.Encodes.incRefN_of_incrementFits
    {references : RefCount} {rc : Int32} {n : USize}
    (encodes : references.Encodes rc)
    (small : n ≤ RcModel.LEAN_RC_INC_MAX)
    (fits : references.IncrementFits n.toNat) :
    (references.increment n.toNat).Encodes (RcModel.incRefN rc n) := by
  have bound := RcModel.toNat_le_of_le_inc_max small
  have cast := RcModel.toInt_toInt32_toUInt32 n (by omega)
  cases references with
  | uncounted =>
      simp only [RefCount.Encodes] at encodes
      subst encodes
      exact RcModel.incRefN_zero n
  | singleThreaded current =>
      obtain ⟨positive, value⟩ := encodes
      simp only [RefCount.IncrementFits] at fits
      rw [RefCount.increment_singleThreaded_of_lt fits]
      have singleThreaded : RcModel.isSt rc = true :=
        (RcModel.isSt_iff rc).mpr (by omega)
      have sum : (rc + n.toUInt32.toInt32).toInt = rc.toInt + n.toNat := by
        rw [Int32.toInt_add, cast]
        exact Int.bmod_eq_of_le (by omega) (by omega)
      rw [RcModel.incRefN_of_le small]
      simp only [singleThreaded, ↓reduceIte]
      refine ⟨by omega, ?_⟩
      rw [sum, value]
      omega
  | multiThreaded current =>
      obtain ⟨positive, below, value⟩ := encodes
      simp only [RefCount.IncrementFits] at fits
      rw [RefCount.increment_multiThreaded_of_lt fits]
      have notSingleThreaded : RcModel.isSt rc = false := by
        rw [Bool.eq_false_iff, ne_eq, RcModel.isSt_iff]
        omega
      have unstuck : rc.toUInt32 > RcModel.LEAN_RC_STICKY.toUInt32 :=
        (RcModel.gt_sticky_iff rc).mpr ⟨by omega, by omega⟩
      have difference := RcModel.toInt_sub_chunk (rc := rc) (c := n) (by omega) bound
      rw [RcModel.incRefN_of_le small]
      simp only [notSingleThreaded, unstuck, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by omega, by omega, ?_⟩
      rw [difference, value]
      omega
  | stuck => exact RcModel.isDropStopped_incRefN encodes small

/--
A non-final decrement keeps the room for an increment by `n`: the decremented count is smaller.
-/
theorem RefCount.IncrementFits.decrementNonfinal {references next : RefCount} {n : Nat}
    (fits : references.IncrementFits n)
    (decrement : references.decrementNonfinal = some next) :
    next.IncrementFits n := by
  cases references with
  | uncounted =>
      simp only [RefCount.decrementNonfinal, Option.some.injEq] at decrement
      subst decrement
      trivial
  | singleThreaded current | multiThreaded current =>
      rcases current with _ | _ | current
      · simp [RefCount.decrementNonfinal] at decrement
      · simp [RefCount.decrementNonfinal] at decrement
      · simp only [RefCount.decrementNonfinal, Option.some.injEq] at decrement
        subst decrement
        simp only [RefCount.IncrementFits] at fits ⊢
        omega
  | stuck =>
      simp only [RefCount.decrementNonfinal, Option.some.injEq] at decrement
      subst decrement
      trivial

/--
On a field `rc` that encodes `references` and that a drop leaves at `rc'`
(`RcModel.decRef rc = some rc'`), the non-final decrement of `references` exists and its result
encodes `rc'`: `rc - 1` from the inline path of `lean_dec_ref` above 1, `rc + 1` from
`lean_dec_ref_cold` on a thread-shared count.
-/
theorem RefCount.Encodes.decrementNonfinal_of_decRef
    {references : RefCount} {rc rc' : Int32}
    (encodes : references.Encodes rc) (dropped : RcModel.decRef rc = some rc') :
    ∃ next, references.decrementNonfinal = some next ∧ next.Encodes rc' := by
  rcases encodes.decRef with ⟨none_eq, _⟩ | ⟨next, rc'', some_eq, decrement, nextEncodes⟩
  · rw [dropped] at none_eq
    cases none_eq
  · rw [dropped, Option.some.injEq] at some_eq
    subst some_eq
    exact ⟨next, decrement, nextEncodes⟩

end CertiLean.Runtime
