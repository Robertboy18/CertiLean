/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.RefCount.Machine
public import CertiLean.Runtime.Release

/-!
# Logical reference counts and the 32-bit `m_rc` field

`RefCount` is the view of an object's count used by the source runtime model. `RcModel` is the
Lean FRO's model of the `int` field `m_rc` that `lean.h` reads and adjusts. This module says when a
field value encodes a logical count and proves that, on encoded counts, the model's drop is
`RefCount.decrementNonfinal` and `RefCount.Final` (`Encodes.decRef`) and `lean_is_exclusive` is
`RefCount.isExclusive` (`Encodes.isExclusive`); the increment is related to `RefCount.increment`
in `Runtime.RefCount.Headroom` and `Runtime.RefCount.Sticky`.

`RefCount.stuck` encodes every word of the drop band, at or below `LEAN_RC_STICKY_DROP`
(`RcModel.isDropStopped`, `lean.h:659-672`), which no drop ever frees; the other counts encode
words outside the band. So the four cases of `RefCount.Encodes` are disjoint in the word, but a
stuck count has many encodings: `Encodes.unique` and `Encodes.refCountNat` exclude it.
`Encodes.run` restates the model's `run_spec` for a count that a `RefCount` encodes; for a stuck
count it holds because the word never leaves the never-freed range (`RcModel.run_never_frees`).
-/

@[expose] public section

namespace CertiLean.Runtime

/--
`rc` is the `m_rc` field of an object whose logical count is `references`: zero for an uncounted
object, the count itself for a single-threaded one, the negated count, above
`LEAN_RC_STICKY_DROP`, for a thread-shared one, and any word at or below `LEAN_RC_STICKY_DROP`
(`RcModel.isDropStopped`, the drop band of `lean.h:659-672`) for a stuck one.
-/
def RefCount.Encodes : RefCount → Int32 → Prop
  | .uncounted, rc => rc = 0
  | .singleThreaded references, rc => 0 < references ∧ rc.toInt = references
  | .multiThreaded references, rc =>
      0 < references ∧ references < 0x60000000 ∧ rc.toInt = -references
  | .stuck, rc => RcModel.isDropStopped rc = true

/-- The number of references a logical count stands for; zero for an uncounted object and for a
stuck one, whose number of references is no longer known. -/
def RefCount.count : RefCount → Nat
  | .uncounted | .stuck => 0
  | .singleThreaded references | .multiThreaded references => references

namespace RefCount.Encodes

variable {references : RefCount} {rc : Int32}

/-- A logical count other than `stuck` has one encoding; `stuck` encodes every word of the drop
band. -/
theorem unique {rc' : Int32} (h : references.Encodes rc) (h' : references.Encodes rc')
    (hne : references ≠ .stuck) : rc = rc' := by
  rw [RcModel.toInt_eq_iff]
  cases references with
  | uncounted => simp only [Encodes] at h h'; rw [h, h']
  | singleThreaded n => rw [h.2, h'.2]
  | multiThreaded n => rw [h.2.2, h'.2.2]
  | stuck => exact absurd rfl hne

/-- The model's count of references is the logical one, for every count other than `stuck`. -/
theorem refCountNat (h : references.Encodes rc) (hne : references ≠ .stuck) :
    RcModel.refCountNat rc = references.count := by
  have hr := RcModel.refCountNat_eq rc
  cases references with
  | uncounted =>
      simp only [Encodes] at h
      subst h
      rfl
  | singleThreaded n =>
      obtain ⟨hpos, hv⟩ := h
      simp only [count]
      split at hr <;> omega
  | multiThreaded n =>
      obtain ⟨hpos, _, hv⟩ := h
      simp only [count]
      split at hr <;> omega
  | stuck => exact absurd rfl hne

end RefCount.Encodes

/-- A final count (one reference, single-threaded or thread-shared) has no non-final decrement:
`RefCount.decrementNonfinal` is `none`. -/
theorem RefCount.Final.decrementNonfinal_eq_none {references : RefCount}
    (h : references.Final) : references.decrementNonfinal = none := by
  cases h <;> rfl

/-- A final count is encoded by `1` when single-threaded and by `-1` when thread-shared. -/
theorem RefCount.Final.encodes_eq {references : RefCount} {rc : Int32}
    (final : references.Final) (encodes : references.Encodes rc) : rc = 1 ∨ rc = -1 := by
  cases final with
  | singleThreaded =>
      obtain ⟨_, value⟩ := encodes
      exact .inl (by rw [RcModel.toInt_eq_iff, Int32.toInt_one]; simpa using value)
  | multiThreaded =>
      obtain ⟨_, _, value⟩ := encodes
      exact .inr (by rw [RcModel.toInt_eq_iff, RcModel.toInt_neg_one]; simpa using value)

namespace RefCount.Encodes

variable {references : RefCount} {rc : Int32}

/--
One drop of the field is the logical decrement: `RcModel.decRef` frees exactly on a final count,
and otherwise leaves the encoding of `RefCount.decrementNonfinal`.
-/
theorem decRef (h : references.Encodes rc) :
    (RcModel.decRef rc = none ∧ references.Final) ∨
      ∃ next rc', RcModel.decRef rc = some rc' ∧
        references.decrementNonfinal = some next ∧ next.Encodes rc' := by
  cases references with
  | uncounted =>
      simp only [Encodes] at h
      subst h
      exact .inr ⟨.uncounted, 0, RcModel.decRef_zero, rfl, rfl⟩
  | singleThreaded n =>
      obtain ⟨hpos, hv⟩ := h
      rcases n with _ | _ | k
      · omega
      · have : rc = 1 := by rw [RcModel.toInt_eq_iff, Int32.toInt_one]; simpa using hv
        subst this
        exact .inl ⟨RcModel.decRef_one, .singleThreaded⟩
      · have hgt : 1 < rc := by rw [Int32.lt_iff_toInt_lt, Int32.toInt_one]; omega
        refine .inr ⟨.singleThreaded (k + 1), rc - 1, RcModel.decRef_of_one_lt hgt, rfl, ?_, ?_⟩
        · omega
        · rw [RcModel.toInt_sub_one hgt]; omega
  | multiThreaded n =>
      obtain ⟨hpos, hlt, hv⟩ := h
      rcases n with _ | _ | k
      · omega
      · have : rc = -1 := by rw [RcModel.toInt_eq_iff, RcModel.toInt_neg_one]; simpa using hv
        subst this
        exact .inl ⟨RcModel.decRef_neg_one, .multiThreaded⟩
      · have hlo : RcModel.LEAN_RC_STICKY_DROP < rc := by
          rw [Int32.lt_iff_toInt_lt, RcModel.toInt_LEAN_RC_STICKY_DROP]; omega
        have hhi : rc < -1 := by rw [Int32.lt_iff_toInt_lt, RcModel.toInt_neg_one]; omega
        refine .inr ⟨.multiThreaded (k + 1), rc + 1, RcModel.decRef_of_live_mt hlo hhi, rfl,
          ?_, ?_, ?_⟩
        · omega
        · omega
        · rw [RcModel.toInt_add_one hhi]; omega
  | stuck =>
      exact .inr ⟨.stuck, rc, RcModel.decRef_of_isDropStopped h, rfl, h⟩

/--
`RcModel.run_spec` from a field that encodes `references`: every sequence of increments and drops
keeps the field and the count that cannot overflow, started at `references.count`, in
`RcModel.tracks`. For a stuck count the field stays in the never-freed range
(`RcModel.run_never_frees`), which `RcModel.tracks` accepts against every count.
-/
theorem run (h : references.Encodes rc) (ops : List RcModel.Op) :
    RcModel.tracks (RcModel.run (some rc) ops) (RcModel.runIdeal (some references.count) ops) := by
  cases references with
  | stuck =>
      have never : RcModel.isNeverFreed rc = true := by
        rw [RcModel.isNeverFreed_iff]
        exact .inr ((RcModel.isDropStopped_iff rc).mp h)
      obtain ⟨rc', hrun, hnever⟩ := RcModel.run_never_frees rc ops never
      rw [hrun]
      cases RcModel.runIdeal (some (RefCount.stuck.count)) ops <;> simp [RcModel.tracks, hnever]
  | uncounted | singleThreaded _ | multiThreaded _ =>
      rw [← h.refCountNat nofun]
      exact RcModel.run_spec rc ops

/-- A count whose non-final decrement has the same encoding is the same count: an uncounted object
or a stuck one. -/
theorem eq_of_decrementNonfinal {next : RefCount} (h : references.Encodes rc)
    (decremented : references.decrementNonfinal = some next) (same : next.Encodes rc) :
    next = references := by
  cases references with
  | uncounted => exact (Option.some.inj decremented).symm
  | stuck => exact (Option.some.inj decremented).symm
  | singleThreaded n =>
    rcases n with _ | _ | n
    · cases decremented
    · cases decremented
    · obtain rfl := Option.some.inj decremented
      have left := h.2
      have right := same.2
      omega
  | multiThreaded n =>
    rcases n with _ | _ | n
    · cases decremented
    · cases decremented
    · obtain rfl := Option.some.inj decremented
      have left := h.2.2
      have right := same.2.2
      omega

/-- `lean_is_exclusive` reads an encoded count as `RefCount.isExclusive` does. -/
theorem isExclusive (h : references.Encodes rc) :
    references.isExclusive = RcModel.isExclusive rc := by
  cases references with
  | uncounted =>
      simp only [Encodes] at h
      subst h
      rfl
  | singleThreaded n =>
      obtain ⟨hpos, hv⟩ := h
      have hst : RcModel.isSt rc = true := by
        simp only [RcModel.isSt, GT.gt, decide_eq_true_eq, Int32.lt_iff_toInt_lt,
          Int32.toInt_zero]
        omega
      simp only [RcModel.isExclusive, hst, ↓reduceIte]
      rcases n with _ | _ | k
      · omega
      · have : rc = 1 := by rw [RcModel.toInt_eq_iff, Int32.toInt_one]; simpa using hv
        subst this
        rfl
      · have hne : rc ≠ 1 := by
          intro e; rw [RcModel.toInt_eq_iff, Int32.toInt_one] at e; omega
        simp [RefCount.isExclusive, hne]
  | multiThreaded n =>
      obtain ⟨hpos, hlt, hv⟩ := h
      have hst : RcModel.isSt rc = false := by
        simp only [RcModel.isSt, GT.gt, decide_eq_false_iff_not, Int32.lt_iff_toInt_lt,
          Int32.toInt_zero]
        omega
      simp only [RcModel.isExclusive, hst, Bool.false_eq_true, ↓reduceIte]
      rfl
  | stuck =>
      have hst : RcModel.isSt rc = false := by
        have hband := (RcModel.isDropStopped_iff rc).mp h
        simp only [RcModel.isSt, GT.gt, decide_eq_false_iff_not, Int32.lt_iff_toInt_lt,
          Int32.toInt_zero]
        omega
      simp only [RcModel.isExclusive, hst, Bool.false_eq_true, ↓reduceIte]
      rfl

end RefCount.Encodes

end CertiLean.Runtime
