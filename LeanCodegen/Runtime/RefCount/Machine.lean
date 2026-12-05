/-
This module is a copy of `tests/elab/rc_model.lean` from the Lean 4
repository (https://github.com/leanprover/lean4) at tag `v4.35.0`, commit
eb6cafb7290e8bd5f2937522d8d804f58f02bafc. There the file is blob
1055c24d78ab21cdf2166bda145038bda5349723, last changed by commit
b5e7a35d5a92fc402f63fdf5d794681f84454c43. The Lean 4 repository, and so this
file, is distributed under the Apache License, Version 2.0; see the `LICENSE`
file of the Lean 4 repository.

Changes made in this copy:
* the declarations live in the namespace `LeanCodegen.Runtime.RcModel`;
* `Std.Tactic.BVDecide` is not imported, and no proof uses `bv_decide` or
  `native_decide`: the upstream theorems proved with `bv_decide`, and the
  closing examples proved with `native_decide`, are re-proved with their
  upstream statements by `omega`, `decide` and `grind`, using integer
  readings of counts added here;
* some upstream `private` theorems are public;
* `isExclusive`, a model of `lean_is_exclusive`, is added;
* `mvcgen` is kept as upstream writes it, so the deprecation linter for its
  syntax (Lean 4.35 prefers the experimental `vcgen`) is turned off here.
-/
import Std.Tactic.Do

open Std Do
set_option mvcgen.warning false
set_option linter.deprecated.syntax false

set_option doc.verso true

namespace LeanCodegen.Runtime.RcModel

/-!
# Lean reference counting model

A model of what {lit}`lean_inc_ref_n` and {lit}`lean_dec_ref` do to a reference count, and proofs of
the properties they exist to provide: that a count tracks the references it stands for, that an
object is freed only when its last reference disappears, and that a count which cannot track them
any more (because of overflow) leaks the object rather than freeing it too early.

A count is an {name}`Int32` representing four different kinds of "counts". A positive one counts
references from the single thread that owns the object. A negative one counts them from any number
of threads, stored negated, so that an increment is a {lit}`fetch_sub`. Zero marks an object that is
never freed. And deeply negative ones are counts that over- or underflowed, which the two sticky
thresholds park there and leave alone. Most of what is proved here is about what separates those
kinds and what crosses between them.

## What is modelled, and what is not

{lit}`incRefN` and {lit}`decRef` are pure functions of the count, mirroring their C counterparts.

An increment only ever leaves a count behind, so {lit}`incRefN` yields an {name}`Int32`. A drop can
also free the object, so {lit}`decRef` yields {lit}`Option Int32`: the count left behind, or
{lit}`none` if it was freed.

{lit}`run` folds a whole sequence of those adjustments, and {lit}`runIdeal` folds the same sequence
against a {name}`Nat` reference count, which no increment can overflow and no threshold can freeze.
{lit}`run_spec` proves that {lit}`run` refines {lit}`runIdeal`.

What an adjustment decides is a function of the count alone, but running it is not one step: the
thread-shared paths test the count and only then run their {lit}`atomic_fetch_sub` or
{lit}`atomic_fetch_add`, against a count another thread may have moved in between. The last section
fractures an adjustment at that point and runs arbitrary interleavings of the halves. That costs
exactness, which survives only while no threshold has discarded an adjustment.
-/

/-!
## This copy

The description above announces a last section that runs interleavings of the halves of an
adjustment. The upstream file at {lit}`v4.35.0` has no such section: it ends with the section on
sequences of adjustments and the examples.

Every upstream definition and theorem is here under its upstream name and statement, and no proof
uses {lit}`bv_decide` or {lit}`native_decide`. These keep their upstream proofs:
{lit}`incRefHugeMt_id`, {lit}`incRefN_eq`, {lit}`decRef_spec`,
{lit}`frozen_shared_count_stays_shared`, {lit}`toNatClampNeg_add`, {lit}`toNatClampNeg_toInt64`,
{lit}`incRefN_spec_nat`, {lit}`tracks_step`, {lit}`run_spec` and {lit}`run_never_frees`. The others
read counts as integers ({lit}`toNat_toUInt32`, {lit}`toInt_refCount` and the lemmas next to them)
and conclude with {lit}`omega`; the two loop proofs keep upstream's {lit}`mvcgen` invariants. The
examples at the end read their {name}`USize` amounts as numbers and then use {lit}`decide`.

{lit}`isExclusive`, a model of {lit}`lean_is_exclusive`, is not upstream.
-/

/-- {lit}`#define LEAN_RC_STICKY      (INT_MIN + 0x10000000)` -/
abbrev LEAN_RC_STICKY : Int32 := Int32.minValue + 0x10000000

/-- {lit}`#define LEAN_RC_STICKY_DROP (INT_MIN + 0x20000000)` -/
abbrev LEAN_RC_STICKY_DROP : Int32 := Int32.minValue + 0x20000000

/-- {lit}`#define LEAN_RC_INC_MAX ((size_t)0x10000)` -/
abbrev LEAN_RC_INC_MAX : USize := 0x10000

/-- {lit}`#define LEAN_RC_STUCK_ST (INT_MIN + (int)LEAN_RC_INC_MAX)` -/
abbrev LEAN_RC_STUCK_ST : Int32 := Int32.minValue + LEAN_RC_INC_MAX.toUInt32.toInt32

theorem toNat_LEAN_RC_INC_MAX : LEAN_RC_INC_MAX.toNat = 0x10000 := by
  cases System.Platform.numBits_eq <;> simp [LEAN_RC_INC_MAX, USize.toNat_ofNat, *]

theorem toUInt32_LEAN_RC_INC_MAX : LEAN_RC_INC_MAX.toUInt32 = 0x10000 := by
  apply UInt32.toNat_inj.mp
  rw [USize.toNat_toUInt32, toNat_LEAN_RC_INC_MAX]
  rfl

/--
The value of {name}`LEAN_RC_STUCK_ST`, which {lit}`decide` cannot compute through {name}`USize`.
-/
theorem LEAN_RC_STUCK_ST_eq : LEAN_RC_STUCK_ST = Int32.minValue + 0x10000 := by
  show Int32.minValue + LEAN_RC_INC_MAX.toUInt32.toInt32 = _
  rw [toUInt32_LEAN_RC_INC_MAX]
  rfl

/-! ### Counts read as integers

The facts below replace the bit-blasting of upstream's {lit}`bv_decide` proofs: each turns a
comparison or an adjustment of a count into a statement about {name}`Int` or {name}`Nat` that
{lit}`omega` decides.
-/

theorem toInt_LEAN_RC_STICKY : LEAN_RC_STICKY.toInt = -0x70000000 := by decide

theorem toInt_LEAN_RC_STICKY_DROP : LEAN_RC_STICKY_DROP.toInt = -0x60000000 := by decide

theorem toInt_LEAN_RC_STUCK_ST : LEAN_RC_STUCK_ST.toInt = -0x7fff0000 := by
  rw [LEAN_RC_STUCK_ST_eq]; decide

theorem toNat_toUInt32_LEAN_RC_STICKY : LEAN_RC_STICKY.toUInt32.toNat = 0x90000000 := by
  decide

theorem toNat_toUInt32_LEAN_RC_STICKY_DROP :
    LEAN_RC_STICKY_DROP.toUInt32.toNat = 0xA0000000 := by
  decide

theorem toInt_eq_iff (a b : Int32) : a = b ↔ a.toInt = b.toInt := Int32.toInt_inj.symm

theorem toInt_neg_one : (-1 : Int32).toInt = -1 := rfl

/-- The unsigned reading of a count: its value, or its value plus {lit}`2^32` when negative. -/
theorem toNat_toUInt32 (rc : Int32) :
    (rc.toUInt32.toNat : Int) = if 0 ≤ rc.toInt then rc.toInt else rc.toInt + 2 ^ 32 := by
  have h := BitVec.toInt_eq_toNat_cond rc.toBitVec
  rw [Int32.toInt_toBitVec, Int32.toNat_toBitVec] at h
  have hlt := UInt32.toNat_lt rc.toUInt32
  split at h <;> split <;> omega

/-- An amount below {lit}`2^31` reads back as itself after the casts {lit}`incRefN` applies. -/
theorem toInt_toInt32_toUInt32 (n : USize) (h : n.toNat < 2 ^ 31) :
    n.toUInt32.toInt32.toInt = n.toNat := by
  have hb := BitVec.toInt_eq_toNat_cond n.toUInt32.toInt32.toBitVec
  rw [Int32.toInt_toBitVec, Int32.toNat_toBitVec, UInt32.toUInt32_toInt32,
    USize.toNat_toUInt32, Nat.mod_eq_of_lt (by omega)] at hb
  rw [hb]
  split <;> omega

/-- {lit}`lean_is_st`. -/
abbrev isSt (rc : Int32) : Bool := rc > 0

/-- {lit}`lean_is_mt`. Note this holds of stuck counts too; they are also negative. -/
abbrev isMt (rc : Int32) : Bool := rc < 0

/-- {lit}`lean_is_persistent`. -/
abbrev isPersistent (rc : Int32) : Bool := rc == 0

/-- Stuck in the sticky range: never adjusted or freed again. -/
abbrev isStuck (rc : Int32) : Bool := rc ≤ LEAN_RC_STICKY

/-- A single-threaded count that overflowed: stuck, and still owned by one thread. -/
abbrev isStuckSt (rc : Int32) : Bool := rc ≤ LEAN_RC_STUCK_ST

/--
{lit}`is_unshared`, whether an object is owned by one thread:
```
    return rc > 0 || rc <= LEAN_RC_STUCK_ST;
```
-/
abbrev isUnshared (rc : Int32) : Bool := rc > 0 || rc ≤ LEAN_RC_STUCK_ST

/-- A thread-shared count that is not stuck, so one that still tracks references. -/
abbrev isUnstuckMt (rc : Int32) : Bool := isMt rc && !isStuck rc

/--
{lit}`lean_is_unstuck_mt` is the single comparison
{lit}`(unsigned)lean_internal_get_rc(o) > (unsigned)LEAN_RC_STICKY`: read as unsigned, a persistent,
a single-threaded and a stuck count all fall below every unstuck thread-shared count.
-/
theorem isUnstuckMt_unsigned (rc : Int32) :
    decide (rc.toUInt32 > LEAN_RC_STICKY.toUInt32) = isUnstuckMt rc := by
  have hn := toNat_toUInt32 rc
  have hlo := Int32.le_toInt rc
  have hhi := Int32.toInt_lt rc
  rw [Bool.eq_iff_iff]
  simp only [isUnstuckMt, isMt, isStuck, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, GT.gt, UInt32.lt_iff_toNat_lt,
    Int32.lt_iff_toInt_lt, Int32.le_iff_toInt_le, toInt_LEAN_RC_STICKY,
    toNat_toUInt32_LEAN_RC_STICKY, Int32.toInt_zero]
  split at hn <;> omega

theorem isMt_iff (rc : Int32) : isMt rc = true ↔ rc.toInt < 0 := by
  simp only [isMt, decide_eq_true_eq, Int32.lt_iff_toInt_lt, Int32.toInt_zero]

theorem isSt_iff (rc : Int32) : isSt rc = true ↔ 0 < rc.toInt := by
  simp only [isSt, GT.gt, decide_eq_true_eq, Int32.lt_iff_toInt_lt, Int32.toInt_zero]

theorem isStuck_iff (rc : Int32) : isStuck rc = true ↔ rc.toInt ≤ -0x70000000 := by
  simp only [isStuck, decide_eq_true_eq, Int32.le_iff_toInt_le, toInt_LEAN_RC_STICKY]

theorem isStuckSt_iff (rc : Int32) : isStuckSt rc = true ↔ rc.toInt ≤ -0x7fff0000 := by
  simp only [isStuckSt, decide_eq_true_eq]
  rw [Int32.le_iff_toInt_le, toInt_LEAN_RC_STUCK_ST]

theorem isPersistent_iff (rc : Int32) : isPersistent rc = true ↔ rc.toInt = 0 := by
  simp only [isPersistent, beq_iff_eq, toInt_eq_iff, Int32.toInt_zero]

theorem isUnstuckMt_iff (rc : Int32) :
    isUnstuckMt rc = true ↔ -0x70000000 < rc.toInt ∧ rc.toInt < 0 := by
  simp only [isUnstuckMt, Bool.and_eq_true, Bool.not_eq_true', isMt_iff]
  rw [Bool.eq_false_iff, ne_eq, isStuck_iff]
  omega

theorem gt_sticky_iff (rc : Int32) :
    rc.toUInt32 > LEAN_RC_STICKY.toUInt32 ↔ -0x70000000 < rc.toInt ∧ rc.toInt < 0 := by
  rw [← isUnstuckMt_iff, ← isUnstuckMt_unsigned]
  simp

/-- A count minus an amount of at most {lit}`2^16`, from above the sticky threshold. -/
theorem toInt_sub_chunk {rc : Int32} {c : USize} (hrc : -0x70000000 < rc.toInt)
    (hc : c.toNat ≤ 0x10000) :
    (rc - c.toUInt32.toInt32).toInt = rc.toInt - c.toNat := by
  have hhi := Int32.toInt_lt rc
  rw [Int32.toInt_sub, toInt_toInt32_toUInt32 c (by omega)]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem toNat_le_of_le_inc_max {c : USize} (h : c ≤ LEAN_RC_INC_MAX) : c.toNat ≤ 0x10000 := by
  rw [USize.le_iff_toNat_le, toNat_LEAN_RC_INC_MAX] at h
  exact h

/--
The number of references a count stands for: {lit}`rc` when single-threaded, {lit}`-rc` when
thread-shared, since a thread-shared count is stored negated. Widened, because
{lit}`-Int32.minValue` does not fit in {name}`Int32`. Signed, though no count is ever negative: the
bridges to {name}`Nat` need the count bounded on both sides, and one non-negativity hypothesis
supplies both, its upper bound coming from the type.
-/
abbrev refCount (rc : Int32) : Int64 := if isSt rc then rc.toInt64 else -rc.toInt64

/-- The same count as a {name}`Nat`: no count stands for a negative number of references. -/
abbrev refCountNat (rc : Int32) : Nat := (refCount rc).toNatClampNeg

/-- {name}`refCount` read as an integer: the count itself, or its negation when not positive. -/
theorem toInt_refCount (rc : Int32) :
    (refCount rc).toInt = if 0 < rc.toInt then rc.toInt else -rc.toInt := by
  have hlo := Int32.le_toInt rc
  have hhi := Int32.toInt_lt rc
  simp only [refCount, isSt, GT.gt, Int32.lt_iff_toInt_lt, Int32.toInt_zero, decide_eq_true_eq]
  split
  · rw [Int32.toInt_toInt64]
  · rw [Int64.toInt_neg, Int32.toInt_toInt64, Int.bmod_def]
    split <;> omega

/-- {name}`refCountNat` read as an integer, as {name}`toInt_refCount` gives it. -/
theorem refCountNat_eq (rc : Int32) :
    (refCountNat rc : Int) = if 0 < rc.toInt then rc.toInt else -rc.toInt := by
  have h := toInt_refCount rc
  simp only [refCountNat, Int64.toNatClampNeg]
  split <;> split at h <;> omega

/-- An amount, read as a signed 64-bit integer. -/
theorem toInt_toUInt64_toInt64 (n : USize) :
    (n.toUInt64.toInt64).toInt = (n.toNat : Int).bmod (2 ^ 64) := by
  rw [← Int64.toInt_toBitVec, UInt64.toBitVec_toInt64, BitVec.toInt_eq_toNat_bmod,
    UInt64.toNat_toBitVec, USize.toNat_toUInt64]

/-- Two sums of a count and an amount agree in {name}`Int64` when they agree as integers. -/
theorem refCount_add_eq {a b : Int32} {m n : USize}
    (h : (refCount a).toInt + m.toNat = (refCount b).toInt + n.toNat) :
    refCount a + m.toUInt64.toInt64 = refCount b + n.toUInt64.toInt64 := by
  apply Int64.toInt_inj.mp
  rw [Int64.toInt_add, Int64.toInt_add, toInt_toUInt64_toInt64, toInt_toUInt64_toInt64,
    Int.add_bmod_bmod, Int.add_bmod_bmod, h]

/--
The thread-shared arm of {lit}`lean_inc_ref_huge_n`, sans concurrent semantics:
```
    while (n > 0 && lean_is_unstuck_mt(o)) {
        size_t chunk = std::min(n, LEAN_RC_INC_MAX);
        std::atomic_fetch_sub_explicit(lean_get_rc_mt_addr(o), (int)chunk, std::memory_order_relaxed);
        n -= chunk;
    }
```
-/
def incRefHugeMt (rc : Int32) (n : USize) : Int32 := Id.run do
  let mut rc := rc
  let mut n := n
  while n > 0 && rc.toUInt32 > LEAN_RC_STICKY.toUInt32 do
    let chunk := min n LEAN_RC_INC_MAX
    rc := rc - chunk.toUInt32.toInt32
    n := n - chunk
  return rc

/-- A persistent or stuck count is left alone: the loop's guard stops it before any step. -/
theorem incRefHugeMt_id (rc : Int32) (n : USize)
    (h : !(rc.toUInt32 > LEAN_RC_STICKY.toUInt32)) : incRefHugeMt rc n = rc := by
  generalize hh : incRefHugeMt rc n = r
  apply Id.of_wp_run_eq hh
  mvcgen invariants
    | inv1 => fun p => ⟨p.2.toNat⟩
    | inv2 => ⇓ x => match x with
        | .inl (rc', _) => ⌜rc' = rc ∧ ¬(rc'.toUInt32 > LEAN_RC_STICKY.toUInt32)⌝
        | .inr (rc', _) => ⌜rc' = rc⌝
  all_goals grind

/--
The loop takes the whole increment and leaves a live thread-shared count, or the count freezes.
-/
theorem incRefHugeMt_spec (rc : Int32) (n : USize) (h : isUnstuckMt rc) :
    (isUnstuckMt (incRefHugeMt rc n)
        && refCount (incRefHugeMt rc n) == refCount rc + n.toUInt64.toInt64)
      || (isStuck (incRefHugeMt rc n) && !isStuckSt (incRefHugeMt rc n)) := by
  -- Strengthened for the loop invariant: a step may land stuck, so `isUnstuckMt` would not survive
  -- as a hypothesis and `isMt` is carried instead.
  have haux : isMt rc → !isStuckSt rc →
      isMt (incRefHugeMt rc n) && !isStuckSt (incRefHugeMt rc n) &&
        (refCount (incRefHugeMt rc n) == refCount rc + n.toUInt64.toInt64
         || isStuck (incRefHugeMt rc n)) := by
    intro h hst
    generalize hh : incRefHugeMt rc n = r
    apply Id.of_wp_run_eq hh
    mvcgen invariants
      | inv1 => fun p => ⟨p.2.toNat⟩
      | inv2 => ⇓ x => match x with
          | .inl (rc', n') => ⌜isMt rc' ∧ !isStuckSt rc' ∧ (refCount rc' + n'.toUInt64.toInt64
              = refCount rc + n.toUInt64.toInt64 ∨ isStuck rc')⌝
          | .inr (rc', _) => ⌜isMt rc' ∧ !isStuckSt rc' ∧ (refCount rc'
              = refCount rc + n.toUInt64.toInt64 ∨ isStuck rc')⌝
    case vc3.pre => exact ⟨h, hst, Or.inl trivial⟩
    case vc4.post.success =>
      rename_i r' hinv
      obtain ⟨hmt, hsst, hex⟩ := hinv
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
      exact ⟨⟨hmt, hsst⟩, hex⟩
    case vc2.step.isFalse =>
      rename_i b nb hg hinv
      obtain ⟨-, hmt, hsst, hex⟩ := hinv
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_lt] at hg
      refine ⟨hmt, hsst, ?_⟩
      have hex' :
          refCount b + nb.toUInt64.toInt64 = refCount rc + n.toUInt64.toInt64 ∨
            isStuck b = true := hex
      have hmt' : b.toInt < 0 := (isMt_iff b).mp hmt
      by_cases hz : nb.toNat = 0
      · have hzero : nb.toUInt64.toInt64 = 0 := by
          apply Int64.toInt_inj.mp
          rw [toInt_toUInt64_toInt64, hz]
          rfl
        rw [hzero, Int64.add_zero] at hex'
        exact hex'
      · right
        have hpos : nb > 0 := by
          rw [GT.gt, USize.lt_iff_toNat_lt, USize.toNat_zero]
          omega
        have hle := hg hpos
        have hn := toNat_toUInt32 b
        rw [UInt32.le_iff_toNat_le, toNat_toUInt32_LEAN_RC_STICKY] at hle
        rw [isStuck_iff]
        split at hn <;> omega
    case vc1.step.isTrue =>
      rename_i b mb rc1 n1 hg chunk rc2 n2 hinv
      obtain ⟨hvar, hmt, hsst, hex⟩ := hinv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
      have hle : chunk ≤ n1 := Std.min_le_left
      have hle2 : chunk ≤ LEAN_RC_INC_MAX := Std.min_le_right
      have h1 : n2.toNat = n1.toNat - chunk.toNat := BitVec.toNat_sub_of_le hle
      have h2 : 0 < chunk.toNat := by
        show 0 < (min n1 LEAN_RC_INC_MAX).toNat
        rw [Std.min_eq_ite]; split <;> grind
      simp only [WhileVariant.eval, SVal.evalsTo] at hvar ⊢
      have hc := toNat_le_of_le_inc_max hle2
      have hst := (gt_sticky_iff rc1).mp hg.2
      have hsub : rc2.toInt = rc1.toInt - chunk.toNat := toInt_sub_chunk hst.1 hc
      have hle' : chunk.toNat ≤ n1.toNat := USize.le_iff_toNat_le.mp hle
      refine ⟨_, rfl, by grind, ?_, ?_, ?_⟩
      · rw [isMt_iff, hsub]
        omega
      · rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, isStuckSt_iff, hsub]
        omega
      · left
        have hnotstuck : ¬ isStuck rc1 = true := by
          rw [isStuck_iff]
          omega
        have hex' := hex.resolve_right hnotstuck
        rw [← hex']
        apply refCount_add_eq
        show (refCount rc2).toInt + n2.toNat = (refCount rc1).toInt + n1.toNat
        rw [toInt_refCount, toInt_refCount, hsub]
        split <;> split <;> omega
  have hu := (isUnstuckMt_iff rc).mp h
  have hmt : isMt rc = true := (isMt_iff rc).mpr hu.2
  have hsst : (!isStuckSt rc) = true := by
    rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, isStuckSt_iff]
    omega
  have haux := haux hmt hsst
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at haux ⊢
  obtain ⟨⟨hmt', hsst'⟩, hex'⟩ := haux
  by_cases hs : isStuck (incRefHugeMt rc n) = true
  · exact .inr ⟨hs, hsst'⟩
  · refine .inl ⟨?_, hex'.resolve_right hs⟩
    simp only [Bool.not_eq_true']
    exact ⟨hmt', by simpa using hs⟩

/--
{lit}`lean_inc_ref_huge_n`:
```
    if (lean_is_st(o)) {
        int rc = lean_internal_get_rc(o);
        if (n > (size_t)(INT_MAX - rc)) lean_internal_set_rc(o, LEAN_RC_STUCK_ST);
        else                            lean_internal_set_rc(o, rc + (int)n);
    } else {
        <the loop transcribed by `incRefHugeMt` above>
    }
```
-/
abbrev incRefHugeN (rc : Int32) (n : USize) : Int32 :=
  if isSt rc then
    if n > (Int32.maxValue - rc).toUInt32.toUSize then LEAN_RC_STUCK_ST
    else rc + n.toUInt32.toInt32
  else incRefHugeMt rc n

/--
{lit}`lean_inc_ref_n(o, n)`, sans concurrent semantics:
```
    if (LEAN_UNLIKELY(n > LEAN_RC_INC_MAX)) { lean_inc_ref_huge_n(o, n); return; }
    if (LEAN_LIKELY(lean_is_st(o))) {
        lean_internal_add_rc(o, n);
    } else if (lean_is_unstuck_mt(o)) {
        std::atomic_fetch_sub_explicit(lean_get_rc_mt_addr(o), n, std::memory_order_relaxed);
    }
```
-/
abbrev incRefN (rc : Int32) (n : USize) : Int32 := Id.run do
  if n > LEAN_RC_INC_MAX then return incRefHugeN rc n
  let mut rc := rc
  if isSt rc then
    rc := rc + n.toUInt32.toInt32
  else if rc.toUInt32 > LEAN_RC_STICKY.toUInt32 then
    rc := rc - n.toUInt32.toInt32
  return rc

theorem incRefN_eq (rc : Int32) (n : USize) :
    incRefN rc n =
      (if n > LEAN_RC_INC_MAX then incRefHugeN rc n
       else if isSt rc then rc + n.toUInt32.toInt32
       else if rc.toUInt32 > LEAN_RC_STICKY.toUInt32 then rc - n.toUInt32.toInt32
       else rc) := rfl

/-- The inline path of {name}`incRefN`, which amounts up to {name}`LEAN_RC_INC_MAX` take. -/
theorem incRefN_of_le {rc : Int32} {n : USize} (hn : n ≤ LEAN_RC_INC_MAX) :
    incRefN rc n =
      if isSt rc then rc + n.toUInt32.toInt32
      else if rc.toUInt32 > LEAN_RC_STICKY.toUInt32 then rc - n.toUInt32.toInt32
      else rc := by
  have hle : ¬ n > LEAN_RC_INC_MAX := by
    rw [GT.gt, USize.lt_iff_toNat_lt]
    rw [USize.le_iff_toNat_le] at hn
    omega
  rw [incRefN_eq]
  simp only [hle, ↓reduceIte]

/-- No increment moves a persistent count. -/
theorem incRefN_zero (n : USize) : incRefN 0 n = 0 := by
  rw [incRefN_eq]
  have hst : isSt 0 = false := by decide
  have hmt : ¬ (0 : Int32).toUInt32 > LEAN_RC_STICKY.toUInt32 := by decide
  by_cases hbig : n > LEAN_RC_INC_MAX
  · simp only [hbig, ↓reduceIte, incRefHugeN, hst, Bool.false_eq_true]
    exact incRefHugeMt_id 0 n (by decide)
  · simp only [hbig, hst, hmt, Bool.false_eq_true, ↓reduceIte]

/-- A non-single-threaded count the unsigned sticky test rejects is left alone by any increment. -/
theorem incRefN_of_not_gt_sticky {rc : Int32} (hst : isSt rc = false)
    (h : ¬ rc.toUInt32 > LEAN_RC_STICKY.toUInt32) (n : USize) : incRefN rc n = rc := by
  rw [incRefN_eq]
  by_cases hbig : n > LEAN_RC_INC_MAX
  · simp only [hbig, ↓reduceIte, incRefHugeN, hst, Bool.false_eq_true]
    exact incRefHugeMt_id rc n (by simpa using h)
  · simp only [hbig, hst, h, Bool.false_eq_true, ↓reduceIte]

/--
An increment of a single-threaded count, by any amount, is exact or overflows into the range
{name}`isStuckSt` reserves for overflowed single-threaded counts.
-/
theorem incRefN_of_isSt {rc : Int32} (h : isSt rc = true) (n : USize) :
    (0 < (incRefN rc n).toInt ∧ (incRefN rc n).toInt = rc.toInt + n.toNat) ∨
      isStuckSt (incRefN rc n) = true := by
  have hpos := (isSt_iff rc).mp h
  have hhi := Int32.toInt_lt rc
  have hnb := USize.toNat_lt n
  rw [incRefN_eq]
  by_cases hbig : n > LEAN_RC_INC_MAX
  · have hdiff : ((Int32.maxValue - rc).toUInt32.toUSize).toNat = (2 ^ 31 - 1 - rc.toInt).toNat := by
      have hu := toNat_toUInt32 (Int32.maxValue - rc)
      have hs : (Int32.maxValue - rc).toInt = 2 ^ 31 - 1 - rc.toInt := by
        rw [Int32.toInt_sub, Int32.toInt_maxValue]
        exact Int.bmod_eq_of_le (by omega) (by omega)
      rw [UInt32.toNat_toUSize]
      rw [hs] at hu
      split at hu <;> omega
    simp only [hbig, ↓reduceIte, incRefHugeN, h]
    by_cases hover : n > (Int32.maxValue - rc).toUInt32.toUSize
    · simp only [hover, ↓reduceIte]
      exact .inr (decide_eq_true (Int32.le_refl _))
    · simp only [hover, ↓reduceIte]
      rw [GT.gt, USize.lt_iff_toNat_lt, hdiff] at hover
      have hc := toInt_toInt32_toUInt32 n (by omega)
      have hsum : (rc + n.toUInt32.toInt32).toInt = rc.toInt + n.toNat := by
        rw [Int32.toInt_add, hc]
        exact Int.bmod_eq_of_le (by omega) (by omega)
      exact .inl ⟨by omega, hsum⟩
  · have hn : n.toNat ≤ 0x10000 := by
      rw [GT.gt, USize.lt_iff_toNat_lt, toNat_LEAN_RC_INC_MAX] at hbig
      omega
    simp only [hbig, h, ↓reduceIte]
    have hc := toInt_toInt32_toUInt32 n (by omega)
    by_cases hfit : rc.toInt + n.toNat < 2 ^ 31
    · have hsum : (rc + n.toUInt32.toInt32).toInt = rc.toInt + n.toNat := by
        rw [Int32.toInt_add, hc]
        exact Int.bmod_eq_of_le (by omega) (by omega)
      exact .inl ⟨by omega, hsum⟩
    · refine .inr ?_
      rw [isStuckSt_iff, Int32.toInt_add, hc, Int.bmod_def]
      split <;> omega

/--
{lit}`lean_inc_ref_n` spec: a single-threaded count takes the increment exactly or overflows into
the range {name}`isStuckSt` reserves for it, never into thread-shared. Persistent and stuck counts
are untouched. An unstuck thread-shared count takes the increment exactly or gets stuck, and either
way never wraps into the single-threaded range nor reaches {name}`isStuckSt`, so it never reads as
unshared again.
-/
theorem incRefN_spec (rc : Int32) (n : USize) :
    let rc' := incRefN rc n
    let ni := n.toUInt64.toInt64
    if isSt rc then
      (isSt rc' && refCount rc' == refCount rc + ni) || isStuckSt rc'
    else if isPersistent rc || isStuck rc then
      rc' == rc
    else
      isUnstuckMt rc
        && ((isUnstuckMt rc' && refCount rc' == refCount rc + ni)
          || (isStuck rc' && !isStuckSt rc')) := by
  dsimp only
  have hlo := Int32.le_toInt rc
  have hhi := Int32.toInt_lt rc
  by_cases hst : isSt rc = true
  · simp only [hst, ↓reduceIte]
    have hpos' := (isSt_iff rc).mp hst
    rcases incRefN_of_isSt hst n with ⟨hpos, hv⟩ | hs
    · have hsum : refCount (incRefN rc n) = refCount rc + n.toUInt64.toInt64 := by
        apply Int64.toInt_inj.mp
        rw [Int64.toInt_add, toInt_refCount, toInt_refCount, toInt_toUInt64_toInt64, hv]
        have hn : (n.toNat : Int) < 2 ^ 31 := by
          have := Int32.toInt_lt (incRefN rc n)
          omega
        rw [Int.bmod_eq_of_le (n := (n.toNat : Int)) (by omega) (by omega)]
        simp only [show 0 < rc.toInt + n.toNat from by omega, hpos', ↓reduceIte]
        exact (Int.bmod_eq_of_le (by omega) (by omega)).symm
      have hst' : isSt (incRefN rc n) = true := (isSt_iff _).mpr hpos
      rw [hst', hsum]
      simp
    · rw [hs]
      simp
  · have hst' : isSt rc = false := by simpa using hst
    have hnp : ¬ 0 < rc.toInt := fun h => hst ((isSt_iff rc).mpr h)
    simp only [hst', Bool.false_eq_true, ↓reduceIte]
    by_cases hps : (isPersistent rc || isStuck rc) = true
    · have hgt : ¬ rc.toUInt32 > LEAN_RC_STICKY.toUInt32 := by
        rw [gt_sticky_iff]
        simp only [Bool.or_eq_true, isPersistent_iff, isStuck_iff] at hps
        omega
      simp only [hps, ↓reduceIte, incRefN_of_not_gt_sticky hst' hgt n]
      simp
    · have hps' : (isPersistent rc || isStuck rc) = false := by simpa using hps
      simp only [hps', Bool.false_eq_true, ↓reduceIte]
      have hrange : -0x70000000 < rc.toInt ∧ rc.toInt < 0 := by
        simp only [Bool.or_eq_true, isPersistent_iff, isStuck_iff, not_or] at hps
        omega
      have hu : isUnstuckMt rc = true := (isUnstuckMt_iff rc).mpr hrange
      have hgt : rc.toUInt32 > LEAN_RC_STICKY.toUInt32 := (gt_sticky_iff rc).mpr hrange
      rw [hu, Bool.true_and, incRefN_eq]
      by_cases hbig : n > LEAN_RC_INC_MAX
      · simp only [hbig, ↓reduceIte, incRefHugeN, hst', Bool.false_eq_true]
        exact incRefHugeMt_spec rc n hu
      · have hn : n.toNat ≤ 0x10000 := by
          rw [GT.gt, USize.lt_iff_toNat_lt, toNat_LEAN_RC_INC_MAX] at hbig
          omega
        simp only [hbig, hst', hgt, Bool.false_eq_true, ↓reduceIte]
        have hsub := toInt_sub_chunk hrange.1 hn
        by_cases hlive : -0x70000000 < rc.toInt - n.toNat
        · have hu' : isUnstuckMt (rc - n.toUInt32.toInt32) = true :=
            (isUnstuckMt_iff _).mpr (by rw [hsub]; omega)
          have hsum :
              refCount (rc - n.toUInt32.toInt32) = refCount rc + n.toUInt64.toInt64 := by
            apply Int64.toInt_inj.mp
            rw [Int64.toInt_add, toInt_refCount, toInt_refCount, toInt_toUInt64_toInt64, hsub]
            rw [Int.bmod_eq_of_le (n := (n.toNat : Int)) (by omega) (by omega)]
            simp only [show ¬ 0 < rc.toInt - n.toNat from by omega,
              show ¬ 0 < rc.toInt from by omega, ↓reduceIte]
            rw [Int.bmod_eq_of_le (n := -rc.toInt + (n.toNat : Int)) (by omega) (by omega)]
            omega
          rw [hu', hsum]
          simp
        · have hs : isStuck (rc - n.toUInt32.toInt32) = true :=
            (isStuck_iff _).mpr (by rw [hsub]; omega)
          have hss : isStuckSt (rc - n.toUInt32.toInt32) = false := by
            rw [Bool.eq_false_iff, ne_eq, isStuckSt_iff, hsub]
            omega
          rw [hs, hss]
          simp

/-- Drops have stopped: at or below the drop threshold. Implied by {name}`isStuck`, but wider. -/
abbrev isDropStopped (rc : Int32) : Bool := rc ≤ LEAN_RC_STICKY_DROP

section DecidableEqBEq

/- `rc != 1` takes `BEq Int32`, which Lean finds first through the projection `Std.PreorderPackage.toBEq` of `Int32`'s
`Std.LinearOrderPackage`, and so names `Std.LawfulOrderOrd`, `Std.LawfulOrderBEq` and four more Std order classes;
the package keeps the existing instance, so it is the same `BEq`. `decRefCold` takes the decidable equality's
`instBEqOfDecidableEq` directly; `decRefCold_eq` states it with the instance Lean finds outside this section. -/
attribute [local instance high] instBEqOfDecidableEq

/--
{lit}`lean_dec_ref_cold`, as the count it leaves behind or {lit}`none` if the object was freed:
```
    if (lean_internal_get_rc(o) != 1) {
        if (LEAN_UNLIKELY(lean_is_never_freed(o))) return;
        if (std::atomic_fetch_add_explicit(lean_get_rc_mt_addr(o), 1,
                                          std::memory_order_acq_rel) != -1) return;
    }
    <free>
```
{lit}`atomic_fetch_add` returns the count from *before* the increment, so the test that decides
whether to free is against {lit}`-1` while the count the object keeps is {lit}`0`.
-/
abbrev decRefCold (rc : Int32) : Option Int32 := Id.run do
  let mut rc := rc
  if rc != 1 then
    if rc.toUInt32 ≤ LEAN_RC_STICKY_DROP.toUInt32 then return some rc
    let old := rc
    rc := rc + 1
    if old != -1 then return some rc
  return none

end DecidableEqBEq

/--
{lit}`lean_dec_ref`:
```
    if (LEAN_LIKELY(lean_internal_get_rc(o) > 1)) {
        lean_internal_sub_rc(o, 1);
    } else if (lean_internal_get_rc(o) != 0) {
        lean_dec_ref_cold(o);
    }
```
-/
abbrev decRef (rc : Int32) : Option Int32 :=
  if rc > 1 then some (rc - 1)
  else if rc != 0 then decRefCold rc
  else some rc

theorem isDropStopped_iff (rc : Int32) : isDropStopped rc = true ↔ rc.toInt ≤ -0x60000000 := by
  simp only [isDropStopped, decide_eq_true_eq]
  rw [Int32.le_iff_toInt_le, toInt_LEAN_RC_STICKY_DROP]

/-- {name}`decRefCold` as nested conditionals. -/
theorem decRefCold_eq (rc : Int32) : decRefCold rc =
    (if rc != 1 then
      (if rc.toUInt32 ≤ LEAN_RC_STICKY_DROP.toUInt32 then some rc
       else if rc != -1 then some (rc + 1) else none)
     else none) := rfl

/-- A drop above one subtracts one. -/
theorem decRef_of_one_lt {rc : Int32} (h : 1 < rc) : decRef rc = some (rc - 1) := by
  simp [decRef, h]

/-- A drop leaves a persistent count alone. -/
theorem decRef_zero : decRef 0 = some 0 := by decide

/-- A drop frees the last single-threaded reference. -/
theorem decRef_one : decRef 1 = none := by decide

/-- A drop frees the last thread-shared reference. -/
theorem decRef_neg_one : decRef (-1) = none := by decide

/-- A drop leaves a count at or below the drop threshold alone. -/
theorem decRef_of_isDropStopped {rc : Int32} (h : isDropStopped rc) : decRef rc = some rc := by
  have hn := toNat_toUInt32 rc
  simp only [isDropStopped, decide_eq_true_eq, Int32.le_iff_toInt_le,
    toInt_LEAN_RC_STICKY_DROP] at h
  have hgt : ¬ 1 < rc := by rw [Int32.lt_iff_toInt_lt, Int32.toInt_one]; omega
  have hne0 : (rc != 0) = true := by
    rw [bne_iff_ne]; intro e; rw [toInt_eq_iff, Int32.toInt_zero] at e; omega
  have hne1 : (rc != 1) = true := by
    rw [bne_iff_ne]; intro e; rw [toInt_eq_iff, Int32.toInt_one] at e; omega
  have hle : rc.toUInt32 ≤ LEAN_RC_STICKY_DROP.toUInt32 := by
    rw [UInt32.le_iff_toNat_le, toNat_toUInt32_LEAN_RC_STICKY_DROP]
    split at hn <;> omega
  simp only [decRef, decRefCold_eq, GT.gt, hgt, hne0, hne1, hle, ↓reduceIte]

/--
A drop on a thread-shared count above the drop threshold, other than the last reference, adds one
to the stored count.
-/
theorem decRef_of_live_mt {rc : Int32} (h1 : LEAN_RC_STICKY_DROP < rc) (h2 : rc < -1) :
    decRef rc = some (rc + 1) := by
  have hn := toNat_toUInt32 rc
  have hlo := Int32.le_toInt rc
  rw [Int32.lt_iff_toInt_lt, toInt_LEAN_RC_STICKY_DROP] at h1
  rw [Int32.lt_iff_toInt_lt, toInt_neg_one] at h2
  have hgt : ¬ 1 < rc := by rw [Int32.lt_iff_toInt_lt, Int32.toInt_one]; omega
  have hne0 : (rc != 0) = true := by
    rw [bne_iff_ne]; intro e; rw [toInt_eq_iff, Int32.toInt_zero] at e; omega
  have hne1 : (rc != 1) = true := by
    rw [bne_iff_ne]; intro e; rw [toInt_eq_iff, Int32.toInt_one] at e; omega
  have hnem1 : (rc != -1) = true := by
    rw [bne_iff_ne]; intro e; rw [toInt_eq_iff, toInt_neg_one] at e; omega
  have hle : ¬ rc.toUInt32 ≤ LEAN_RC_STICKY_DROP.toUInt32 := by
    rw [UInt32.le_iff_toNat_le, toNat_toUInt32_LEAN_RC_STICKY_DROP]
    split at hn <;> omega
  simp only [decRef, decRefCold_eq, GT.gt, hgt, hne0, hne1, hle, hnem1, ↓reduceIte]

/-- Subtracting one from a count above one does not wrap. -/
theorem toInt_sub_one {rc : Int32} (h : 1 < rc) : (rc - 1).toInt = rc.toInt - 1 := by
  have hhi := Int32.toInt_lt rc
  rw [Int32.lt_iff_toInt_lt, Int32.toInt_one] at h
  rw [Int32.toInt_sub, Int32.toInt_one, Int.bmod_def]
  split <;> omega

/-- Adding one to a count below minus one does not wrap. -/
theorem toInt_add_one {rc : Int32} (h : rc < -1) : (rc + 1).toInt = rc.toInt + 1 := by
  have hlo := Int32.le_toInt rc
  rw [Int32.lt_iff_toInt_lt, toInt_neg_one] at h
  rw [Int32.toInt_add, Int32.toInt_one, Int.bmod_def]
  split <;> omega

/--
Every drop, read as integers: it subtracts one above one, frees at {lit}`1` and {lit}`-1`, leaves
zero and drop-stopped counts alone, and otherwise adds one to the stored thread-shared count.
-/
theorem decRef_cases (rc : Int32) :
    (1 < rc.toInt ∧ ∃ rc', decRef rc = some rc' ∧ rc'.toInt = rc.toInt - 1) ∨
    ((rc.toInt = 1 ∨ rc.toInt = -1) ∧ decRef rc = none) ∨
    ((rc.toInt = 0 ∨ rc.toInt ≤ -0x60000000) ∧ decRef rc = some rc) ∨
    (-0x60000000 < rc.toInt ∧ rc.toInt < -1 ∧
      ∃ rc', decRef rc = some rc' ∧ rc'.toInt = rc.toInt + 1) := by
  have hlo := Int32.le_toInt rc
  have hhi := Int32.toInt_lt rc
  by_cases h1 : 1 < rc.toInt
  · have h1' : 1 < rc := by rw [Int32.lt_iff_toInt_lt, Int32.toInt_one]; exact h1
    exact .inl ⟨h1, rc - 1, decRef_of_one_lt h1', toInt_sub_one h1'⟩
  by_cases hone : rc.toInt = 1
  · have : rc = 1 := by rw [toInt_eq_iff, Int32.toInt_one]; exact hone
    subst this
    exact .inr (.inl ⟨.inl hone, decRef_one⟩)
  by_cases hm : rc.toInt = -1
  · have : rc = -1 := by rw [toInt_eq_iff, toInt_neg_one]; exact hm
    subst this
    exact .inr (.inl ⟨.inr hm, decRef_neg_one⟩)
  by_cases h0 : rc.toInt = 0
  · have : rc = 0 := by rw [toInt_eq_iff, Int32.toInt_zero]; exact h0
    subst this
    exact .inr (.inr (.inl ⟨.inl h0, decRef_zero⟩))
  by_cases hd : rc.toInt ≤ -0x60000000
  · have hd' : isDropStopped rc := by
      simp only [isDropStopped, decide_eq_true_eq, Int32.le_iff_toInt_le,
        toInt_LEAN_RC_STICKY_DROP]
      exact hd
    exact .inr (.inr (.inl ⟨.inr hd, decRef_of_isDropStopped hd'⟩))
  have hlt : rc < -1 := by rw [Int32.lt_iff_toInt_lt, toInt_neg_one]; omega
  refine .inr (.inr (.inr ⟨by omega, by omega, rc + 1, ?_, toInt_add_one hlt⟩))
  exact decRef_of_live_mt (by rw [Int32.lt_iff_toInt_lt, toInt_LEAN_RC_STICKY_DROP]; omega) hlt

/--
{lit}`lean_is_exclusive`, which the upstream file does not model:
```
    if (LEAN_LIKELY(lean_is_st(o))) {
        return lean_internal_get_rc(o) == 1;
    } else {
        return false;
    }
```
-/
abbrev isExclusive (rc : Int32) : Bool := if isSt rc then rc == 1 else false

/-! ## The never-freed range -/

/-- A count no drop will ever free: persistent, or at or below the drop threshold. -/
abbrev isNeverFreed (rc : Int32) : Bool := isPersistent rc || isDropStopped rc

/-- {name}`isNeverFreed` read as integers. -/
theorem isNeverFreed_iff (rc : Int32) :
    isNeverFreed rc = true ↔ rc.toInt = 0 ∨ rc.toInt ≤ -0x60000000 := by
  simp only [isNeverFreed, isPersistent, isDropStopped, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq, Int32.le_iff_toInt_le, toInt_LEAN_RC_STICKY_DROP, toInt_eq_iff,
    Int32.toInt_zero]

theorem isNeverFreed_eq_false {rc : Int32} (h1 : rc.toInt ≠ 0) (h2 : -0x60000000 < rc.toInt) :
    isNeverFreed rc = false := by
  rw [Bool.eq_false_iff, ne_eq, isNeverFreed_iff]; omega

/--
Each iteration subtracts its chunk from a count the guard keeps clear of {name}`Int32.minValue`.
-/
private theorem incRefHugeMt_descends (rc : Int32) (n : USize) :
    isMt rc → incRefHugeMt rc n ≤ rc := by
  intro h
  generalize hh : incRefHugeMt rc n = r
  apply Id.of_wp_run_eq hh
  mvcgen invariants
    | inv1 => fun p => ⟨p.2.toNat⟩
    | inv2 => ⇓ x => match x with
        | .inl (rc', _) => ⌜isMt rc' ∧ rc' ≤ rc⌝
        | .inr (rc', _) => ⌜isMt rc' ∧ rc' ≤ rc⌝
  case vc3.pre => exact ⟨h, Int32.le_refl rc⟩
  case vc4.post.success =>
    rename_i r' hinv
    obtain ⟨hmt, hle⟩ := hinv
    exact hle
  case vc2.step.isFalse =>
    rename_i b _ hg hinv
    exact hinv.2
  case vc1.step.isTrue =>
    rename_i b mb rc1 n1 hg chunk rc2 n2 hinv
    obtain ⟨hvar, hmt, hdesc⟩ := hinv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
    have hle : chunk ≤ n1 := Std.min_le_left
    have hle2 : chunk ≤ LEAN_RC_INC_MAX := Std.min_le_right
    have h1 : n2.toNat = n1.toNat - chunk.toNat := BitVec.toNat_sub_of_le hle
    have h2 : 0 < chunk.toNat := by
      show 0 < (min n1 LEAN_RC_INC_MAX).toNat
      rw [Std.min_eq_ite]; split <;> grind
    simp only [WhileVariant.eval, SVal.evalsTo] at hvar ⊢
    refine ⟨_, rfl, by grind, ?_, ?_⟩
    · have hc := toNat_le_of_le_inc_max hle2
      have hst := (gt_sticky_iff rc1).mp hg.2
      have hsub : rc2.toInt = rc1.toInt - chunk.toNat := toInt_sub_chunk hst.1 hc
      rw [isMt_iff, hsub]
      omega
    · have hc := toNat_le_of_le_inc_max hle2
      have hst := (gt_sticky_iff rc1).mp hg.2
      have hsub : rc2.toInt = rc1.toInt - chunk.toNat := toInt_sub_chunk hst.1 hc
      have hdesc' : rc1.toInt ≤ rc.toInt := Int32.le_iff_toInt_le.mp hdesc
      rw [Int32.le_iff_toInt_le, hsub]
      omega

/-- A thread-shared increment is a {lit}`fetch_sub`, so it only ever moves the count down. -/
theorem incRefN_descends (rc : Int32) (n : USize) (h : isMt rc) : incRefN rc n ≤ rc := by
  have hneg := (isMt_iff rc).mp h
  have hst : isSt rc = false := by
    rw [Bool.eq_false_iff, ne_eq, isSt_iff]
    omega
  by_cases hgt : rc.toUInt32 > LEAN_RC_STICKY.toUInt32
  · rw [incRefN_eq]
    by_cases hbig : n > LEAN_RC_INC_MAX
    · simp only [hbig, ↓reduceIte, incRefHugeN, hst, Bool.false_eq_true]
      exact incRefHugeMt_descends rc n h
    · have hn : n.toNat ≤ 0x10000 := by
        rw [GT.gt, USize.lt_iff_toNat_lt, toNat_LEAN_RC_INC_MAX] at hbig
        omega
      simp only [hbig, hst, hgt, Bool.false_eq_true, ↓reduceIte]
      have hrange := (gt_sticky_iff rc).mp hgt
      rw [Int32.le_iff_toInt_le, toInt_sub_chunk hrange.1 hn]
      omega
  · rw [incRefN_of_not_gt_sticky hst hgt n]
    exact Int32.le_refl rc

/--
The never-freed range is absorbing under both adjustments: a drop leaves such a count alone, and an
increment cannot bring it back out. It does not pin the count, though: one in the band between the
two thresholds still moves under increments, just never back above the drop threshold. Only a
persistent or stuck count stops moving altogether.
-/
theorem never_freed_is_absorbing (rc : Int32) (n : USize) (h : isNeverFreed rc) :
    isNeverFreed (incRefN rc n) && decRef rc == some rc := by
  have hnf := (isNeverFreed_iff rc).mp h
  rcases hnf with h0 | hd
  · have hrc : rc = 0 := (toInt_eq_iff _ _).mpr (by rw [h0, Int32.toInt_zero])
    subst hrc
    rw [incRefN_zero, decRef_zero]
    decide
  · have hmt : isMt rc = true := (isMt_iff rc).mpr (by omega)
    have hdesc := Int32.le_iff_toInt_le.mp (incRefN_descends rc n hmt)
    have hinc : isNeverFreed (incRefN rc n) = true := by
      rw [isNeverFreed_iff]
      omega
    rw [hinc, decRef_of_isDropStopped ((isDropStopped_iff rc).mpr hd)]
    simp

/--
The count {lit}`lean_mark_mt` leaves on each object it visits when sharing it with other threads.
Which objects it visits is not modelled.
```
        if (!lean_is_scalar(o) && is_unshared(o)) {
            int rc = lean_internal_get_rc(o);
            lean_internal_set_rc(o, rc < 0 || -rc <= LEAN_RC_STICKY_DROP ? LEAN_RC_STICKY : -rc);
```
-/
abbrev markMtRc (rc : Int32) : Int32 :=
  if isUnshared rc then
    if rc < 0 || -rc ≤ LEAN_RC_STICKY_DROP then LEAN_RC_STICKY else -rc
  else rc

/-! ## Counts that cannot overflow -/

/-- Addition that stays non-negative in {name}`Int64` is addition in {name}`Nat`. -/
private theorem toNatClampNeg_add (a a' ni : Int64) (h0 : 0 ≤ a.toInt) (h1 : 0 ≤ ni.toInt)
    (h2 : a' = a + ni) (h3 : 0 ≤ a'.toInt) :
    a'.toNatClampNeg = a.toNatClampNeg + ni.toNatClampNeg := by
  have b1 := Int64.toInt_lt a
  have b3 := Int64.toInt_lt ni
  grind [Int64.toNatClampNeg, Int64.toInt_add, Int.bmod]

/-- An increment that reads as non-negative signed is the increment itself. -/
private theorem toNatClampNeg_toInt64 (n : USize) (h : 0 ≤ (n.toUInt64.toInt64).toInt) :
    (n.toUInt64.toInt64).toNatClampNeg = n.toNat := by
  have hb := USize.toNat_lt n
  grind [Int64.toNatClampNeg, Int64.toInt, UInt64.toInt64, Int64.toBitVec,
    BitVec.toInt_eq_toNat_bmod, Int.bmod]

/-- No count stands for a negative number of references, whatever range it has reached. -/
theorem refCount_nonneg (rc : Int32) : 0 ≤ (refCount rc).toInt := by
  rw [toInt_refCount]; split <;> omega

/-- A single-threaded increment adds to the count, so it only ever moves up. -/
theorem incRefN_ascends (rc : Int32) (n : USize) (h : isSt rc) (h' : isSt (incRefN rc n)) :
    rc ≤ incRefN rc n := by
  rcases incRefN_of_isSt h n with ⟨_, hv⟩ | hs
  · rw [Int32.le_iff_toInt_le, hv]
    omega
  · exfalso
    rw [isStuckSt_iff] at hs
    rw [isSt_iff] at h'
    omega

/--
Short of the never-freed range an increment is exact, and its amount reads the same signed as
unsigned: {name}`incRefN_ascends` and {name}`incRefN_descends` rule out the wrapped reading that
{name}`incRefN_spec` alone would leave open.
-/
private theorem incRefN_refCount_eq (rc : Int32) (n : USize) (h : !isNeverFreed (incRefN rc n)) :
    refCount (incRefN rc n) = refCount rc + n.toUInt64.toInt64
      ∧ (0 : Int64) ≤ n.toUInt64.toInt64 := by
  have hnf : ¬ ((incRefN rc n).toInt = 0 ∨ (incRefN rc n).toInt ≤ -0x60000000) := by
    rw [← isNeverFreed_iff]
    simpa using h
  have hlo := Int32.le_toInt rc
  have hhi := Int32.toInt_lt rc
  have hnb := USize.toNat_lt n
  by_cases hst : isSt rc = true
  · have hpos' := (isSt_iff rc).mp hst
    rcases incRefN_of_isSt hst n with ⟨hpos, hv⟩ | hs
    · have hn : (n.toNat : Int) < 2 ^ 31 := by
        have := Int32.toInt_lt (incRefN rc n)
        omega
      refine ⟨?_, ?_⟩
      · apply Int64.toInt_inj.mp
        rw [Int64.toInt_add, toInt_refCount, toInt_refCount, toInt_toUInt64_toInt64, hv]
        rw [Int.bmod_eq_of_le (n := (n.toNat : Int)) (by omega) (by omega)]
        simp only [show 0 < rc.toInt + n.toNat from by omega, hpos', ↓reduceIte]
        exact (Int.bmod_eq_of_le (by omega) (by omega)).symm
      · rw [Int64.le_iff_toInt_le, Int64.toInt_zero, toInt_toUInt64_toInt64,
          Int.bmod_eq_of_le (by omega) (by omega)]
        omega
    · exfalso
      rw [isStuckSt_iff] at hs
      omega
  · have hst' : isSt rc = false := by simpa using hst
    have hnp : ¬ 0 < rc.toInt := fun h => hst ((isSt_iff rc).mpr h)
    by_cases hgt : rc.toUInt32 > LEAN_RC_STICKY.toUInt32
    · have hrange := (gt_sticky_iff rc).mp hgt
      have hu : isUnstuckMt rc = true := (isUnstuckMt_iff rc).mpr hrange
      rw [incRefN_eq] at hnf ⊢
      by_cases hbig : n > LEAN_RC_INC_MAX
      · simp only [hbig, ↓reduceIte, incRefHugeN, hst', Bool.false_eq_true] at hnf ⊢
        have hspec := incRefHugeMt_spec rc n hu
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hspec
        rcases hspec with ⟨hu', heq⟩ | ⟨hs, _⟩
        · refine ⟨heq, ?_⟩
          have hdesc := Int32.le_iff_toInt_le.mp
            (incRefHugeMt_descends rc n ((isMt_iff rc).mpr hrange.2))
          obtain ⟨hmt', hns'⟩ := hu'
          have hr1 := (isMt_iff _).mp hmt'
          have hr2 : -0x70000000 < (incRefHugeMt rc n).toInt := by
            rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, isStuck_iff] at hns'
            omega
          have heq' := congrArg Int64.toInt heq
          rw [Int64.toInt_add, toInt_refCount, toInt_refCount] at heq'
          simp only [show ¬ 0 < (incRefHugeMt rc n).toInt from by omega,
            show ¬ 0 < rc.toInt from by omega, ↓reduceIte] at heq'
          have hb := Int64.toInt_lt n.toUInt64.toInt64
          have hb2 := Int64.le_toInt n.toUInt64.toInt64
          rw [Int64.le_iff_toInt_le, Int64.toInt_zero]
          rw [Int.bmod_def] at heq'
          split at heq' <;> omega
        · exfalso
          rw [isStuck_iff] at hs
          omega
      · have hn : n.toNat ≤ 0x10000 := by
          rw [GT.gt, USize.lt_iff_toNat_lt, toNat_LEAN_RC_INC_MAX] at hbig
          omega
        simp only [hbig, hst', hgt, Bool.false_eq_true, ↓reduceIte] at hnf ⊢
        have hsub := toInt_sub_chunk hrange.1 hn
        refine ⟨?_, ?_⟩
        · apply Int64.toInt_inj.mp
          rw [Int64.toInt_add, toInt_refCount, toInt_refCount, toInt_toUInt64_toInt64, hsub]
          rw [Int.bmod_eq_of_le (n := (n.toNat : Int)) (by omega) (by omega)]
          simp only [show ¬ 0 < rc.toInt - n.toNat from by omega,
            show ¬ 0 < rc.toInt from by omega, ↓reduceIte]
          rw [Int.bmod_eq_of_le (n := -rc.toInt + (n.toNat : Int)) (by omega) (by omega)]
          omega
        · rw [Int64.le_iff_toInt_le, Int64.toInt_zero, toInt_toUInt64_toInt64,
            Int.bmod_eq_of_le (by omega) (by omega)]
          omega
    · exfalso
      rw [incRefN_of_not_gt_sticky hst' hgt n] at hnf
      rw [gt_sticky_iff] at hgt
      omega

/--
What {lit}`lean_inc_ref_n` does to a reference count that cannot overflow: it takes the whole
increment, exactly, or the count reaches the never-freed range. {name}`incRefN_spec` says this in
the widths the C uses, where a large enough increment wraps; over {name}`Nat` no case is excused by
width.
-/
theorem incRefN_spec_nat (rc : Int32) (n : USize) :
    isNeverFreed (incRefN rc n) || refCountNat (incRefN rc n) == refCountNat rc + n.toNat := by
  by_cases hnf : isNeverFreed (incRefN rc n)
  · simp [hnf]
  · obtain ⟨hex, hni⟩ := incRefN_refCount_eq rc n (by grind)
    have hni' : 0 ≤ (n.toUInt64.toInt64).toInt := by simpa [Int64.le_iff_toInt_le] using hni
    have hadd := toNatClampNeg_add (refCount rc) (refCount (incRefN rc n)) (n.toUInt64.toInt64)
      (refCount_nonneg rc) hni' hex (refCount_nonneg _)
    have hnn := toNatClampNeg_toInt64 n hni'
    grind

/-- A drop that does not free either leaves a never-freed count alone or removes one reference. -/
theorem decRef_keeps (rc rc' : Int32) (h : decRef rc = some rc') :
    (isNeverFreed rc && rc' == rc)
      || (!isNeverFreed rc && refCount rc' == refCount rc - 1 && !(refCount rc == 1)) := by
  have hr := toInt_refCount rc
  have hr' := toInt_refCount rc'
  have hlo := Int32.le_toInt rc
  have hhi := Int32.toInt_lt rc
  have hsub : (refCount rc - 1).toInt = (refCount rc).toInt - 1 := by
    rw [Int64.toInt_sub, Int64.toInt_one, Int.bmod_def]
    split at hr <;> split <;> omega
  rcases decRef_cases rc with ⟨h1, rc'', h', hv⟩ | ⟨hc, h'⟩ | ⟨hc, h'⟩ | ⟨h1, h2, rc'', h', hv⟩
  · rw [h'] at h
    cases h
    rw [isNeverFreed_eq_false (by omega) (by omega)]
    simp only [Bool.false_and, Bool.false_or, Bool.not_false, Bool.true_and, Bool.and_eq_true,
      beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, ← Int64.toInt_inj, hsub,
      Int64.toInt_one]
    split at hr <;> split at hr' <;> omega
  · rw [h'] at h; cases h
  · rw [h'] at h
    cases h
    have hnf : isNeverFreed rc = true := (isNeverFreed_iff rc).mpr hc
    simp [hnf]
  · rw [h'] at h
    cases h
    rw [isNeverFreed_eq_false (by omega) (by omega)]
    simp only [Bool.false_and, Bool.false_or, Bool.not_false, Bool.true_and, Bool.and_eq_true,
      beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, ← Int64.toInt_inj, hsub,
      Int64.toInt_one]
    split at hr <;> split at hr' <;> omega

/-- A drop frees exactly on the last reference. -/
theorem decRef_frees_nat (rc : Int32) (h : decRef rc = none) : refCountNat rc = 1 := by
  have hr := refCountNat_eq rc
  rcases decRef_cases rc with ⟨_, rc', h', _⟩ | ⟨hc, _⟩ | ⟨_, h'⟩ | ⟨_, _, rc', h', _⟩
  · rw [h'] at h; cases h
  · split at hr <;> omega
  · rw [h'] at h; cases h
  · rw [h'] at h; cases h

/-- {name}`decRef_keeps` over the count that cannot overflow. -/
theorem decRef_keeps_nat (rc rc' : Int32) (h : decRef rc = some rc') :
    (isNeverFreed rc && rc' == rc)
      || (!isNeverFreed rc && refCountNat rc == refCountNat rc' + 1
            && !(refCountNat rc == 1)) := by
  have hr := refCountNat_eq rc
  have hr' := refCountNat_eq rc'
  rcases decRef_cases rc with ⟨h1, rc'', h', hv⟩ | ⟨hc, h'⟩ | ⟨hc, h'⟩ | ⟨h1, h2, rc'', h', hv⟩
  · rw [h'] at h
    cases h
    rw [isNeverFreed_eq_false (by omega) (by omega)]
    simp only [Bool.false_and, Bool.false_or, Bool.not_false, Bool.true_and, Bool.and_eq_true,
      beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    split at hr <;> split at hr' <;> omega
  · rw [h'] at h; cases h
  · rw [h'] at h
    cases h
    have hnf : isNeverFreed rc = true := (isNeverFreed_iff rc).mpr hc
    simp [hnf]
  · rw [h'] at h
    cases h
    rw [isNeverFreed_eq_false (by omega) (by omega)]
    simp only [Bool.false_and, Bool.false_or, Bool.not_false, Bool.true_and, Bool.and_eq_true,
      beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    split at hr <;> split at hr' <;> omega

/-! ## Sequences of adjustments -/

/-- One adjustment: {lit}`lean_inc_ref_n(o, n)` or {lit}`lean_dec_ref(o)`. -/
inductive Op where
  | inc (n : USize)
  | dec

/-- The count an adjustment leaves behind, or {lit}`none` if it freed the object. -/
abbrev Op.apply : Op → Int32 → Option Int32
  | .inc n, rc => some (incRefN rc n)
  | .dec, rc => decRef rc

/--
The same adjustment against a count that cannot overflow: an increment adds its whole amount, a drop
frees on the last reference and otherwise subtracts one.
-/
abbrev Op.applyIdeal : Op → Nat → Option Nat
  | .inc n, k => some (k + n.toNat)
  | .dec, k => if k == 1 then none else some (k - 1)

/-- A sequence of adjustments. {lit}`none` propagates: a freed object is never adjusted again. -/
def run : Option Int32 → List Op → Option Int32
  | s, [] => s
  | s, op :: ops => run (s.bind op.apply) ops

/-- The same sequence, against the count that cannot overflow. -/
def runIdeal : Option Nat → List Op → Option Nat
  | t, [] => t
  | t, op :: ops => runIdeal (t.bind op.applyIdeal) ops

/--
The relation a sequence maintains between the two counts, one row per outcome:

* the object was freed, and the count that cannot overflow agrees the last reference had gone;
* the object outlived that count reaching zero, which only a never-freed count can do;
* both are still live, and they agree exactly unless the count has reached the never-freed range.

Freeing while references remain is the combination no row admits, and it is the one the sticky range
exists to rule out.
-/
abbrev tracks : Option Int32 → Option Nat → Bool
  | none, t => t.isNone
  | some rc, none => isNeverFreed rc
  | some rc, some k => isNeverFreed rc || refCountNat rc == k

/-- One adjustment preserves {name}`tracks`, which is the whole content of {lit}`run_spec`. -/
private theorem tracks_step (op : Op) (s : Option Int32) (t : Option Nat) (h : tracks s t) :
    tracks (s.bind op.apply) (t.bind op.applyIdeal) := by
  match s, t with
  | none, none => simp
  | none, some k => simp at h
  | some rc, t =>
    have habs := never_freed_is_absorbing rc
    have hspec := incRefN_spec_nat rc
    have hfrees := decRef_frees_nat rc
    have hkeeps := decRef_keeps_nat rc
    cases op <;> cases t <;>
      simp only [tracks, Op.apply, Op.applyIdeal, Option.bind] at h ⊢ <;> grind

/-- Every sequence of adjustments maintains {name}`tracks`, from every count it can start at. -/
theorem run_spec (rc : Int32) (ops : List Op) :
    tracks (run (some rc) ops) (runIdeal (some (refCountNat rc)) ops) :=
  by
  have aux : ∀ (ops : List Op) (s : Option Int32) (t : Option Nat),
      tracks s t → tracks (run s ops) (runIdeal t ops) := by
    intro ops
    induction ops with
    | nil => exact fun _ _ h => h
    | cons op ops ih => exact fun s t h => ih _ _ (tracks_step op s t h)
  exact aux ops _ _ (by simp [tracks])

/--
Once a count reaches the never-freed range no sequence ever frees the object, however long, and it
stays in that range. This is the leak rather than crash guarantee the sticky range exists for, and
{name}`run_spec` does not give it: {name}`tracks` is satisfied when both counts have freed, and a
stuck count stands for enough references that the count that cannot overflow does reach zero, given
enough drops.
-/
theorem run_never_frees (rc : Int32) (ops : List Op) (h : isNeverFreed rc) :
    ∃ rc', run (some rc) ops = some rc' ∧ isNeverFreed rc' := by
  induction ops generalizing rc with
  | nil => exact ⟨rc, rfl, h⟩
  | cons op ops ih =>
    have habs := never_freed_is_absorbing rc
    cases op with
    | inc n => exact ih (incRefN rc n) (by grind)
    | dec =>
      show ∃ rc', run (decRef rc) ops = some rc' ∧ isNeverFreed rc'
      rw [show decRef rc = some rc by grind]
      exact ih rc h

/-!
Concrete sequences, to pin down that the model is not vacuous. Upstream proves them with
{lit}`native_decide`; here the {name}`USize` amounts are first read as numbers, after which
{lit}`decide` evaluates the rest in the kernel.
-/

/-- A numeral amount below {lit}`2^32` reads back as itself on either word size. -/
theorem toNat_ofNat_usize {k : Nat} (hk : k < 2 ^ 32) : (OfNat.ofNat k : USize).toNat = k := by
  rw [USize.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  cases System.Platform.numBits_eq <;> simp_all <;> omega

theorem toUInt32_ofNat_usize {k : Nat} (hk : k < 2 ^ 32) :
    (OfNat.ofNat k : USize).toUInt32 = OfNat.ofNat k := by
  apply UInt32.toNat_inj.mp
  rw [USize.toNat_toUInt32, toNat_ofNat_usize hk, UInt32.toNat_ofNat, Nat.mod_eq_of_lt hk]

theorem incRefN_ofNat (rc : Int32) {k : Nat} (hk : k ≤ 0x10000) :
    incRefN rc (OfNat.ofNat k) =
      if isSt rc then rc + (OfNat.ofNat k : UInt32).toInt32
      else if rc.toUInt32 > LEAN_RC_STICKY.toUInt32 then rc - (OfNat.ofNat k : UInt32).toInt32
      else rc := by
  rw [incRefN_of_le (by rw [USize.le_iff_toNat_le, toNat_LEAN_RC_INC_MAX,
    toNat_ofNat_usize (by omega)]; exact hk), toUInt32_ofNat_usize (by omega)]

/-- Ordinary reference counting: the object is freed exactly when the last reference goes. -/
example : run (some 3) [.inc 2, .dec, .dec, .dec, .dec] = some 1 := by
  simp only [run, Option.bind, Op.apply, incRefN_ofNat 3 (k := 2) (by decide)]
  decide
example : run (some 3) [.inc 2, .dec, .dec, .dec, .dec, .dec] = none := by
  simp only [run, Option.bind, Op.apply, incRefN_ofNat 3 (k := 2) (by decide)]
  decide

/--
One increment can overflow a live count. The implementation freezes at {name}`LEAN_RC_STUCK_ST`,
where no drop frees it again; the count that cannot overflow goes on tracking, and the two never
meet again.
-/
example : run (some 1) [.inc 0x7fffffff, .dec, .dec] = some LEAN_RC_STUCK_ST := by
  have hbig : (0x7fffffff : USize) > LEAN_RC_INC_MAX := by
    rw [GT.gt, USize.lt_iff_toNat_lt, toNat_LEAN_RC_INC_MAX, toNat_ofNat_usize (by decide)]
    decide
  have hover : (0x7fffffff : USize) > (Int32.maxValue - 1).toUInt32.toUSize := by
    rw [GT.gt, USize.lt_iff_toNat_lt, UInt32.toNat_toUSize, toNat_ofNat_usize (by decide)]
    decide
  have hinc : incRefN 1 0x7fffffff = LEAN_RC_STUCK_ST := by
    rw [incRefN_eq]
    simp only [hbig, ↓reduceIte, incRefHugeN, show isSt 1 = true by decide, hover]
  simp only [run, Option.bind, Op.apply, hinc, LEAN_RC_STUCK_ST_eq]
  decide
example : runIdeal (some 1) [.inc 0x7fffffff, .dec, .dec] = some 0x7ffffffe := by
  simp only [runIdeal, Option.bind, Op.applyIdeal, toNat_ofNat_usize (k := 0x7fffffff) (by decide)]
  decide

/--
The never-freed range is wide enough to move around in: a count in the band between the two
thresholds still takes increments. That is why {name}`run_never_frees` can only say the count stays
in the range, not that it stays put.
-/
example : run (some LEAN_RC_STICKY_DROP) [.inc 1] = some (LEAN_RC_STICKY_DROP - 1) := by
  simp only [run, Option.bind, Op.apply, incRefN_ofNat LEAN_RC_STICKY_DROP (k := 1) (by decide)]
  decide

/-- Sharing an object whose single-threaded count wrapped freezes it as a shared count. -/
example : markMtRc (incRefN Int32.maxValue 1) = LEAN_RC_STICKY := by
  rw [incRefN_ofNat Int32.maxValue (k := 1) (by decide)]
  simp only [markMtRc, isUnshared, LEAN_RC_STUCK_ST_eq]
  decide

/--
Sharing a count too large for the live thread-shared range freezes it at the same count, rather than
where negating it lands, among the overflowed single-threaded counts.
-/
example : markMtRc Int32.maxValue = LEAN_RC_STICKY := by
  simp only [markMtRc, isUnshared, LEAN_RC_STUCK_ST_eq]
  decide

end LeanCodegen.Runtime.RcModel
