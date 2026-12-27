/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Base.ListEntries
public import CertiLean.Runtime.Box
public import CertiLean.Runtime.DecrementRefinement
public import CertiLean.Runtime.PartialApply
public import CertiLean.Source.Det
public import CertiLean.Source.ReferenceEffects
public import CertiLean.Source.Root

import all CertiLean.Source.Extern
import all Init.Meta.Defs
import all Init.Prelude
import all Lean.Compiler.LCNF.Basic

/-!
# The concrete source model

The top half on CertiLean's heap model `Runtime.model` (a state is locals, heap and next
address), with the 64-bit literal semantics, the little-endian boxing relations
(`Runtime.BoxEvaluation`, `Runtime.UnboxEvaluation`), the modeled externs as the primitive
calls (`prims.call = Prim`), the concrete reference effects of `lean.h` as the steps of `dec` and
`del` (`Runtime.ReferenceDecrement`, `Runtime.DeleteObject`), and the partial applications, closure
applications, `reset` and `reuse` empty.

* `prims_decrementRefinement`: the decrement and delete steps of `prims` are the concrete ones.
  `exec_dec_persistent`: a persistent `dec` keeps the state; `exec_dec_nonfinal`: a `dec` of a
  heap object whose count stays live (`RefCount.decrementNonfinal`) lowers the count and frees
  nothing; both at the models `Runtime.model (prims.withPartialApply globals)` of the claims of
  certify, for every continuation. A `dec` of a count of one runs the release of `lean_dec_ref_cold`
  (`Runtime.SynchronousRelease`) and frees the object.
* `exec_model_iff_of_releaseFree`: code without `dec` and `del` has the same runs at the model of
  any primitives and at the model of the same primitives with empty decrement and delete relations
  (`Source.exec_withReferenceEffects_iff`).

* `frame`: the `Frame` laws, with `Grow` heap extension and `Inv` = `State.HeapBelowNext` (every
  allocation is fresh, `allocate_frame`).
* `boolVal`, `NatRep`: the F0⁻ representations (`Bool` as `UInt8`; `Nat` tagged below `2^63`,
  otherwise one MPZ object). A `Nat`-valued extern returns what the `Nat` literal rule
  (`Runtime.LiteralEvaluation`) returns: a tagged value, or one fresh MPZ object
  (`natLiteral_frame`, `natLiteral_exists`).
* `IntRep`: the representation of `Int`, a small `Int` (`IntSmall`, from `INT_MIN` to `INT_MAX`)
  tagged with its payload `lean_box((unsigned)i)` (`intPayload`, read back by `intOfPayload` as
  `lean_scalar_to_int` reads it), every other one an MPZ object.
* `IntOfNatResult`: the result of `Int.ofNat` (`lean_nat_to_int`, lean.h:1977-1987), which
  consumes its argument: the argument itself, or one fresh MPZ object for a tagged `Nat` above
  `INT_MAX` (`IntOfNatResult.frame`, `IntOfNatResult.unique`).
* `IntResult`: the result of an `Int`-valued extern with value `i` that builds it, for every
  `Int` `i`: the tagged payload of a small `i` with the state kept, otherwise one fresh MPZ object
  of `i` (`intObject`; `IntResult.frame`, `IntResult.unique`, `IntResult.exists`).
* `IntOp`: the one table of the `Int` arithmetic externs `Int.neg`, `Int.add`, `Int.sub`,
  `Int.mul`, `Int.tdiv`, `Int.tmod`, `Int.ediv` and `Int.emod`, each with its name
  (`IntOp.name`), its meaning on the `Int`s of its arguments (`IntOp.eval`) and the argument its
  step returns itself (`IntOp.retained?`: the remainders `Int.tmod` and `Int.emod` of a heap
  object by the tagged zero, which `lean_int_big_mod` and `lean_int_big_emod` return with
  `lean_inc`). `IntOp.Result` is the result of a step: that argument with one more reference
  (`Increment`, nothing allocated) when it is retained, otherwise the `IntResult` of the value
  (`IntOp.Result.frame`: the value represented, the state grown or the result incremented, the
  invariant and the locals kept; `IntOp.Result.unique`, `IntOp.Result.exists`).
* `rowCall?`: the externs with a header row (`Source.rowOf?`, `Source.rowTable`), each by the
  kernel function of its row on the words of its unboxed arguments (`RowKind.words?`).
* `Prim`, `prim`: the modeled externs, each defined by its kernel function, the header rows
  by one constructor (`Prim.row`, whose premise is `rfl` at every row and words), the `Int`
  comparisons `Int.decEq`, `Int.decLt` and `Int.decLe` on represented arguments
  (`Prim.intDecEq`, `intDecLt`, `intDecLe`), `Int.ofNat` (`Prim.intOfNat`), the `Int`
  arithmetic of `IntOp` on represented arguments by one constructor over the table
  (`Prim.intArith`: the `IntOp.Result` of `IntOp.eval`; `Prim.intArith_inv`, `intArith_contract`),
  `USize.toNat` on a
  word below `2 ^ 63` (`Prim.usizeToNat`, the small branch of `lean_usize_to_nat`, lean.h:1708:
  the tagged `Nat`; a larger word has no step, so every claim over a source run is silent about
  `USize.toNat` of a word of `2 ^ 63` or more), `UInt64.toNat` on a word below `2 ^ 63`
  (`Prim.uint64ToNat`, the small branch of `lean_uint64_to_nat`, lean.h:1717, likewise silent
  about a larger word), `UInt8.toNat`, `UInt16.toNat` and `UInt32.toNat`
  on every word, by one constructor over the narrow kinds (`Prim.uintToNat`,
  `ScalarKind.narrowToNat?`: the tagged `Nat` of the word, below `2 ^ 32`; its premises are the
  conversion of the kind and a word of the kind, with no additional small-Nat-bound premise),
  `getObjTagNat` on a constructor value (`Prim.objTagNat`, `lean_obj_tag_nat`, lean.h:768-770:
  the state kept and the tagged tag `objectTag?` of a tagged scalar below `2 ^ 32` or of a heap
  constructor; every other value has no step, so a claim over source runs says nothing about
  `getObjTagNat` of it), and every
  other constant with the C function of one of these externs as that extern (`Prim.cAlias`, over the
  table `Source.externTable` generated from the `@[extern]` attributes: `Nat.beq` steps as
  `Nat.decEq`, `Nat.ble` as `Nat.decLe`, `USize.toBitVec` as `USize.toNat`, `UInt8.toBitVec`,
  `UInt16.toBitVec`, `UInt32.toBitVec` and `UInt64.toBitVec` as `UInt8.toNat`, `UInt16.toNat`,
  `UInt32.toNat` and `UInt64.toNat`;
  `Prim.of_canonical`, `Prim.toCanonical`); the `Nat`
  contract theorems (`natAdd_contract` ... `natDecLe_contract`), `Prim.frame` (every step grows
  the state, except a retained `Int` or `Nat` remainder, which increments its result, and
  `Int.natAbs` on a nonnegative heap argument, which increments and drops that argument first),
  and `Prim.eq_none`,
  `Prim.not_of_not_mem` for names outside `primNames`.
* `Prim.det`, `literal_det`, `Program.det`: the externs and the literals are deterministic, so the
  closed relation of every program accepted by the guard is deterministic (results and final
  states).
* `natLiteral_contract`: the literal rule. A `Nat` literal evaluates exactly like a `Nat`-valued
  extern result. EmitC uses `lean_unsigned_to_nat` below `2^32`, `lean_uint64_to_nat` from
  `2^32` to `2^64 - 1`, and `lean_cstr_to_nat` thereafter (`LCNF/EmitC.lean:704-709`).
* `natSpec`, `natBoolSpec`, `redArgSpec`: the specifications of compiled `Nat → Nat` and
  `Nat → Bool` functions and of a compiled root's `_redArg` (erased argument, `boolVal` result).
* `uint32Spec`, `uint32_step`, `uint32_source`: the specification of a function `f : A → UInt32`
  whose argument is passed as the values `enc a` from a state with `holds s a` (the heap
  objects `enc a` points to), its `Step` from the body alone, and the closed run of a
  one-declaration program that meets it without calls, from any valid state
  (`Source.adequacy_body`).
* `abi`, `Certificate`: the root ABI (`lean_box(0)`, `boolVal`) and a certificate with frame,
  primitives and ABI pinned to these definitions; `Certificate.topHalf` is its conclusion from
  the empty state, and `Certificate.sound` proves `p` from one observed closed run of the root
  that returned `boolVal true`.
-/

@[expose] public section

open Lean Lean.Compiler.LCNF CertiLean.Runtime

namespace CertiLean.Source.Model

/-- The small-`Nat` bound of the 64-bit runtime, `2^63`. -/
abbrev bound : Nat := smallNatBound RuntimeLimits.lean64

/-- A fresh frame: no locals, the same heap. -/
def enter (s : State) : State := { s with locals := fun _ => none }

/-- Back in the caller: the caller's locals, the callee's heap. -/
def leave (s s₁ : State) : State := { s₁ with locals := s.locals }

/-- Heap extension: `next` grows and every object stays. -/
def Grow (s s' : State) : Prop :=
  s.next ≤ s'.next ∧ ∀ a o, s.heap a = some o → s'.heap a = some o

/-- Every object lies below `next`. -/
def Inv (s : State) : Prop := s.HeapBelowNext

/-- `Grow` is reflexive. -/
theorem Grow.refl (s : State) : Grow s s := ⟨Nat.le_refl _, fun _ _ h => h⟩

/-- `Grow` is transitive. -/
theorem Grow.trans {s₁ s₂ s₃ : State} (h₁ : Grow s₁ s₂) (h₂ : Grow s₂ s₃) : Grow s₁ s₃ :=
  ⟨Nat.le_trans h₁.1 h₂.1, fun a o h => h₂.2 a o (h₁.2 a o h)⟩

/-- Writing a local grows the state. -/
theorem Grow.write (s : State) (x : FVarId) (v : Value) : Grow s (s.write x v) :=
  ⟨Nat.le_refl _, fun _ _ h => h⟩

/-- The empty state satisfies the invariant. -/
theorem inv_empty : Inv State.empty := fun _ _ h => by simp [State.empty, Heap.empty] at h

/-- Reading the local just written. -/
theorem read_write_same (s : State) (x : FVarId) (v : Value) : (s.write x v).read x = some v := by
  simp [State.read, State.write]

/-- Allocation from a valid state grows it and keeps the invariant and the locals. -/
theorem allocate_frame (s : State) (hs : Inv s) (o : HeapObject) :
    Grow s (s.allocate o).1 ∧ Inv (s.allocate o).1 ∧ ∀ x, (s.allocate o).1.read x = s.read x := by
  refine ⟨⟨Nat.le_succ _, fun a o' h => ?_⟩, fun a o' h => ?_, fun _ => rfl⟩
  · have hne : a ≠ s.next := fun he => Nat.lt_irrefl _ (he ▸ hs a o' h)
    simp [State.allocate, Heap.insert, hne, h]
  · simp only [State.allocate, Heap.insert] at h
    by_cases he : a = s.next
    · subst he; exact Nat.lt_succ_self _
    · simp only [he, ite_false] at h; exact Nat.lt_succ_of_lt (hs a o' h)

/-! ## Representations -/

/-- A `Bool` as the `UInt8` the emitted C uses. -/
def boolVal (b : Bool) : Value := .scalar (.uint8 (if b then 1 else 0))

/-- `boolVal` is injective. -/
theorem boolVal_inj {b b' : Bool} (h : boolVal b = boolVal b') : b = b' := by
  cases b <;> cases b' <;> first | rfl | (simp [boolVal] at h)

/-- The case tag of `boolVal b` is `1` for `true` and `0` for `false`. -/
theorem boolVal_tag (b : Bool) (s : State) :
    (boolVal b).caseTag? s = some (if b then 1 else 0) := by
  cases b <;> rfl

/-- `v` represents `n` at `s`: tagged below `2^63`, otherwise an MPZ object of the heap. -/
def NatRep (s : State) (n : Nat) (v : Value) : Prop :=
  (n < bound ∧ v = .tagged n) ∨
  (bound ≤ n ∧ ∃ a o, v = .heap a ∧ s.heap a = some o ∧ o.payload = .mpz (Int.ofNat n))

/-- Representations are stable under heap extension. -/
theorem NatRep.grow {s s' : State} {n : Nat} {v : Value} (hg : Grow s s') :
    NatRep s n v → NatRep s' n v
  | .inl h => .inl h
  | .inr ⟨hb, a, o, hv, ho, hp⟩ => .inr ⟨hb, a, o, hv, hg.2 a o ho, hp⟩

/-- A `Nat` below `bound` is represented by its immediate. -/
theorem NatRep.small {s : State} {n : Nat} (h : n < bound) : NatRep s n (.tagged n) :=
  .inl ⟨h, rfl⟩

/-- A value represents at most one `Nat` at a given state. -/
theorem NatRep.unique {s : State} {n n' : Nat} {v : Value} (h : NatRep s n v)
    (h' : NatRep s n' v) : n = n' := by
  rcases h with ⟨_, rfl⟩ | ⟨_, a, o, rfl, ho, hp⟩ <;>
    rcases h' with ⟨_, h'⟩ | ⟨_, a', o', h', ho', hp'⟩
  · cases h'; rfl
  · cases h'
  · cases h'
  · cases h'
    rw [ho] at ho'
    cases ho'
    have := hp.symm.trans hp'
    injection this with h
    exact Int.ofNat.inj h

/-- A `Nat` literal from a valid state (a tagged value, or one fresh MPZ object; also the result
of a `Nat`-valued extern) grows it, keeps the invariant and the locals, and represents its
value. -/
theorem natLiteral_frame {s s' : State} {n : Nat} {v : Value} (hs : Inv s)
    (h : LiteralEvaluation RuntimeLimits.lean64 (.nat n) s s' v) :
    NatRep s' n v ∧ Grow s s' ∧ Inv s' ∧ ∀ x, s'.read x = s.read x := by
  cases h with
  | natImmediate hn => exact ⟨.small hn, Grow.refl _, hs, fun _ => rfl⟩
  | natMPZ hn =>
    obtain ⟨hg, hi, hr⟩ := allocate_frame s hs (HeapObject.initialMPZ n)
    exact ⟨.inr ⟨hn, s.next, HeapObject.initialMPZ n, rfl, by simp [State.allocate], rfl⟩,
      hg, hi, hr⟩

/-- Every `Nat` literal evaluates from every state. -/
theorem natLiteral_exists (s : State) (n : Nat) :
    ∃ s' v, LiteralEvaluation RuntimeLimits.lean64 (.nat n) s s' v := by
  by_cases hn : n < bound
  · exact ⟨s, .tagged n, .natImmediate hn⟩
  · exact ⟨_, _, .natMPZ (Nat.le_of_not_lt hn)⟩

/-- The `Int`s that `lean.h` boxes on 64-bit platforms: `LEAN_MIN_SMALL_INT ≤ i ≤
LEAN_MAX_SMALL_INT`, that is `INT_MIN ≤ i ≤ INT_MAX` (lean.h:1923-1924). -/
def IntSmall (i : Int) : Prop := -2 ^ 31 ≤ i ∧ i < 2 ^ 31

/-- `IntSmall` is decidable: it is a conjunction of two `Int` comparisons. -/
instance : DecidablePred IntSmall := fun _ => instDecidableAnd

/-- The payload of a boxed `Int`, `lean_box((unsigned)i)` (`lean_int_to_int`, `lean_int64_to_int`,
lean.h:1945-1959): the residue of `i` modulo `2^32`. -/
def intPayload (i : Int) : Nat := (i % 2 ^ 32).toNat

/-- The `Int` of the payload `n` of a boxed `Int`, `(int)((unsigned)lean_unbox(a))`
(`lean_scalar_to_int`, lean.h:1969-1975): `n` below `2^31`, otherwise `n - 2^32`. -/
def intOfPayload (n : Nat) : Int := if n < 2 ^ 31 then n else n - 2 ^ 32

/-- The payload of a boxed `Int` is below `2^32`. -/
theorem intPayload_lt (i : Int) : intPayload i < 2 ^ 32 := by
  have hP : (0 : Int) < 2 ^ 32 := Int.pow_pos (by decide)
  have hc : ((2 ^ 32 : Nat) : Int) = 2 ^ 32 := Int.natCast_pow 2 32
  unfold intPayload
  exact (Int.toNat_lt (Int.emod_nonneg i (Int.ne_of_gt hP))).2 (hc ▸ Int.emod_lt_of_pos i hP)

/-- `lean_scalar_to_int` inverts `lean_box((unsigned)i)` on the small `Int`s. -/
theorem intOfPayload_intPayload {i : Int} (h : IntSmall i) : intOfPayload (intPayload i) = i := by
  obtain ⟨hlo, hhi⟩ := h
  have hP : (0 : Int) < 2 ^ 32 := Int.pow_pos (by decide)
  have hM : (0 : Int) < 2 ^ 31 := Int.pow_pos (by decide)
  have h32 : (2 : Int) ^ 32 = 2 ^ 31 * 2 := Int.pow_succ 2 31
  have hc : ((2 ^ 31 : Nat) : Int) = 2 ^ 31 := Int.natCast_pow 2 31
  have h0 : 0 ≤ i % 2 ^ 32 := Int.emod_nonneg i (Int.ne_of_gt hP)
  have ht : ((i % 2 ^ 32).toNat : Int) = i % 2 ^ 32 := Int.toNat_of_nonneg h0
  unfold intOfPayload intPayload
  by_cases hi : 0 ≤ i
  · have hr : i % 2 ^ 32 = i := Int.emod_eq_of_lt hi (by
      rw [h32]; generalize (2 : Int) ^ 31 = M at hhi hM ⊢; clear ht h0 hc h32 hP hlo; omega)
    rw [ite_eq_left ((Int.toNat_lt h0).2 (by rw [hc, hr]; exact hhi)), ht, hr]
  · have hr : i % 2 ^ 32 = i + 2 ^ 32 := by
      have e := Int.add_mul_emod_self_right i 1 (2 ^ 32)
      rw [Int.one_mul] at e
      rw [← e]
      exact Int.emod_eq_of_lt
        (by rw [h32]; generalize (2 : Int) ^ 31 = M at hlo hM ⊢; clear e ht h0 hc h32 hP hhi hi; omega)
        (by rw [h32]; generalize (2 : Int) ^ 31 = M at hi hM ⊢; clear e ht h0 hc h32 hP hhi hlo; omega)
    have hn : ¬ (i % 2 ^ 32).toNat < 2 ^ 31 := fun hlt => by
      have := (Int.toNat_lt h0).1 hlt
      rw [hc, hr, h32] at this
      generalize (2 : Int) ^ 31 = M at this hlo hM
      clear hlt hr ht h0 hc h32 hP hhi hi
      omega
    rw [ite_eq_right hn, ht, hr, Int.add_sub_cancel]

/-- Every payload below `2^32` is the payload of the small `Int` that `lean_scalar_to_int` reads
from it. -/
theorem intPayload_intOfPayload {n : Nat} (h : n < 2 ^ 32) :
    IntSmall (intOfPayload n) ∧ intPayload (intOfPayload n) = n := by
  have hM : (0 : Int) < 2 ^ 31 := Int.pow_pos (by decide)
  have h32 : (2 : Int) ^ 32 = 2 ^ 31 * 2 := Int.pow_succ 2 31
  have hc : ((2 ^ 31 : Nat) : Int) = 2 ^ 31 := Int.natCast_pow 2 31
  have hc2 : ((2 ^ 32 : Nat) : Int) = 2 ^ 32 := Int.natCast_pow 2 32
  have hn32 : (n : Int) < 2 ^ 32 := hc2 ▸ Int.ofNat_lt.2 h
  have hn0 : (0 : Int) ≤ n := Int.natCast_nonneg n
  have hmod : (n : Int) % 2 ^ 32 = n := Int.emod_eq_of_lt hn0 hn32
  unfold intOfPayload intPayload IntSmall
  by_cases hs : n < 2 ^ 31
  · have hn31 : (n : Int) < 2 ^ 31 := hc ▸ Int.ofNat_lt.2 hs
    rw [ite_eq_left hs, hmod, Int.toNat_natCast]
    exact ⟨⟨Int.le_trans (Int.neg_nonpos_of_nonneg (Int.le_of_lt hM)) hn0, hn31⟩, rfl⟩
  · have hn31 : (2 : Int) ^ 31 ≤ n := hc ▸ Int.ofNat_le.2 (Nat.le_of_not_lt hs)
    have e := Int.add_mul_emod_self_right ((n : Int) - 2 ^ 32) 1 (2 ^ 32)
    rw [Int.one_mul, Int.sub_add_cancel] at e
    rw [ite_eq_right hs, ← e, hmod, Int.toNat_natCast]
    rw [h32] at hn32 ⊢
    generalize (2 : Int) ^ 31 = M at hn31 hn32 hM ⊢
    clear e hmod hn0 hc2 hc h32 h hs
    exact ⟨⟨by omega, by omega⟩, rfl⟩

/-- `v` represents `i` at `s`: a small `Int` (`IntSmall`) tagged with its payload
(`intPayload`), every other one an MPZ object of the heap. As for `NatRep`, an MPZ object holds
no number with a tagged form: Lean's big integers are normalized. -/
def IntRep (s : State) (i : Int) (v : Value) : Prop :=
  (IntSmall i ∧ v = .tagged (intPayload i)) ∨
  (¬ IntSmall i ∧ ∃ a o, v = .heap a ∧ s.heap a = some o ∧ o.payload = .mpz i)

/-- A value represents at most one `Int` at a given state. -/
theorem IntRep.unique {s : State} {i i' : Int} {v : Value} (h : IntRep s i v)
    (h' : IntRep s i' v) : i = i' := by
  rcases h with ⟨small, rfl⟩ | ⟨_, a, o, rfl, ho, hp⟩ <;>
    rcases h' with ⟨small', h'⟩ | ⟨_, a', o', h', ho', hp'⟩
  · injection h' with payload
    have := congrArg intOfPayload payload
    rwa [intOfPayload_intPayload small, intOfPayload_intPayload small'] at this
  · cases h'
  · cases h'
  · cases h'
    rw [ho] at ho'
    cases ho'
    have := hp.symm.trans hp'
    injection this

/-- The result of `Int.ofNat` (`lean_nat_to_int`, lean.h:1977-1987) on an argument `v` that
represents `n` (`NatRep`), which the function consumes: `v` itself with the state kept when `n` is
below `2^31` (the tagged `Nat` is the tagged `Int`, `return a`) or at least `2^63` (the MPZ object
of the `Nat` is that of the `Int`, `return a`), otherwise, for a tagged `n` above `INT_MAX`, one
fresh MPZ object holding `n` (`lean_big_size_t_to_int`). -/
def IntOfNatResult (s : State) (n : Nat) (v : Value) (s' : State) (r : Value) : Prop :=
  ((n < 2 ^ 31 ∨ bound ≤ n) ∧ s' = s ∧ r = v) ∨
  (2 ^ 31 ≤ n ∧ n < bound ∧ s' = (s.allocate (HeapObject.initialMPZ n)).1 ∧
    r = (s.allocate (HeapObject.initialMPZ n)).2)

/-- The result of `Int.ofNat` from a valid state represents `(n : Int)`, grows the state, keeps
the invariant and the locals. -/
theorem IntOfNatResult.frame {s s' : State} {n : Nat} {v r : Value} (hs : Inv s)
    (ha : NatRep s n v) (h : IntOfNatResult s n v s' r) :
    IntRep s' n r ∧ Grow s s' ∧ Inv s' ∧ ∀ x, s'.read x = s.read x := by
  have bound_eq : bound = 2 ^ 63 := rfl
  rcases h with ⟨range, rfl, rfl⟩ | ⟨low, high, rfl, rfl⟩
  · refine ⟨?_, Grow.refl _, hs, fun _ => rfl⟩
    rcases ha with ⟨small, rfl⟩ | ⟨large, a, o, rfl, ho, hp⟩
    · have fits : n < 2 ^ 31 := by omega
      refine .inl ⟨⟨by omega, by omega⟩, ?_⟩
      have payload : intPayload n = n := by unfold intPayload; omega
      rw [payload]
    · exact .inr ⟨fun small => by unfold IntSmall at small; omega, a, o, rfl, ho, hp⟩
  · obtain ⟨hg, hi, hr⟩ := allocate_frame s hs (HeapObject.initialMPZ n)
    refine ⟨.inr ⟨fun small => by unfold IntSmall at small; omega, s.next,
      HeapObject.initialMPZ n, rfl, by simp [State.allocate], rfl⟩, hg, hi, hr⟩

/-- The result of `Int.ofNat` is unique: its state and value are determined by the start state,
`n` and the argument. -/
theorem IntOfNatResult.unique {s s₁ s₂ : State} {n : Nat} {v r₁ r₂ : Value}
    (h₁ : IntOfNatResult s n v s₁ r₁) (h₂ : IntOfNatResult s n v s₂ r₂) : s₁ = s₂ ∧ r₁ = r₂ := by
  have bound_eq : bound = 2 ^ 63 := rfl
  rcases h₁ with ⟨h, rfl, rfl⟩ | ⟨h, h', rfl, rfl⟩ <;>
    rcases h₂ with ⟨k, rfl, rfl⟩ | ⟨k, k', rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · omega
  · omega
  · exact ⟨rfl, rfl⟩

/-- A fresh MPZ object holding the `Int` `i`, with one reference: the object that a big `Int`
result of `lean.h` allocates (`lean_big_int64_to_int`, `lean_int_big_add`, …). It is
`HeapObject.initialMPZ` with an `Int` payload. -/
def intObject (i : Int) : HeapObject := { HeapObject.initialMPZ 0 with payload := .mpz i }

/-- The built result of an `Int`-valued extern whose value is `i`, from the state `s`: the tagged
payload of `i` with the state kept when `i` is small (`IntSmall`, the box of `lean_int64_to_int`),
otherwise one fresh MPZ object holding `i` (`intObject`). It is defined for every `Int`; the steps
of `IntOp` that return an argument itself are `IntOp.Result`. -/
def IntResult (s : State) (i : Int) (s' : State) (r : Value) : Prop :=
  (IntSmall i ∧ s' = s ∧ r = .tagged (intPayload i)) ∨
  (¬ IntSmall i ∧ s' = (s.allocate (intObject i)).1 ∧ r = (s.allocate (intObject i)).2)

/-- An `Int` result from a valid state represents `i`, grows the state, keeps the invariant and
the locals. -/
theorem IntResult.frame {s s' : State} {i : Int} {r : Value} (hs : Inv s)
    (h : IntResult s i s' r) : IntRep s' i r ∧ Grow s s' ∧ Inv s' ∧ ∀ x, s'.read x = s.read x := by
  rcases h with ⟨small, rfl, rfl⟩ | ⟨big, rfl, rfl⟩
  · exact ⟨.inl ⟨small, rfl⟩, Grow.refl _, hs, fun _ => rfl⟩
  · obtain ⟨hg, hi, hr⟩ := allocate_frame s hs (intObject i)
    exact ⟨.inr ⟨big, s.next, intObject i, rfl, by simp [State.allocate], rfl⟩, hg, hi, hr⟩

/-- An `Int` result is unique: its state and value are determined by the start state and `i`. -/
theorem IntResult.unique {s s₁ s₂ : State} {i : Int} {r₁ r₂ : Value}
    (h₁ : IntResult s i s₁ r₁) (h₂ : IntResult s i s₂ r₂) : s₁ = s₂ ∧ r₁ = r₂ := by
  rcases h₁ with ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩ <;> rcases h₂ with ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact absurd h k
  · exact absurd k h
  · exact ⟨rfl, rfl⟩

/-- Every `Int` has a result from every state: the tagged payload of a small one, the fresh
object of every other one. -/
theorem IntResult.exists (s : State) (i : Int) : ∃ s' r, IntResult s i s' r := by
  by_cases small : IntSmall i
  · exact ⟨s, _, .inl ⟨small, rfl, rfl⟩⟩
  · exact ⟨_, _, .inr ⟨small, rfl, rfl⟩⟩

/-- `vs` represent the `Int`s `is` at `s`, one by one (`IntRep`): the arguments of an `Int`
extern. -/
inductive IntReps (s : State) : List Int → List Value → Prop
  | nil : IntReps s [] []
  | cons {i : Int} {v : Value} {is : List Int} {vs : List Value} (head : IntRep s i v)
      (tail : IntReps s is vs) : IntReps s (i :: is) (v :: vs)

/-- Values represent at most one list of `Int`s at a given state. -/
theorem IntReps.unique {s : State} {is is' : List Int} {vs : List Value}
    (h : IntReps s is vs) (h' : IntReps s is' vs) : is = is' := by
  induction h generalizing is' with
  | nil => cases h'; rfl
  | cons head _ ih =>
    cases h' with
    | cons head' tail' => rw [head.unique head', ih tail']

/-! ## The header rows -/

/-- The unboxed scalar of the word `w` of kind `kind`. -/
def _root_.CertiLean.Source.ScalarKind.scalar : (kind : ScalarKind) → kind.Word → Scalar
  | .uint8, w => .uint8 w
  | .uint16, w => .uint16 w
  | .uint32, w => .uint32 w
  | .uint64, w => .uint64 w
  | .usize, w => .usize w

/-- The word of kind `kind` of the unboxed scalar `s`, `none` for a scalar of another kind. -/
def _root_.CertiLean.Source.ScalarKind.word? : (kind : ScalarKind) → Scalar → Option kind.Word
  | .uint8, .uint8 w => some w
  | .uint16, .uint16 w => some w
  | .uint32, .uint32 w => some w
  | .uint64, .uint64 w => some w
  | .usize, .usize w => some w
  | _, _ => none

/-- The natural number of the word `w` of kind `kind` (`UInt8.toNat`, …, `UInt64.toNat`; a
`size_t` word is a `UInt64`). -/
def _root_.CertiLean.Source.ScalarKind.wordToNat : (kind : ScalarKind) → kind.Word → Nat
  | .uint8, w => w.toNat
  | .uint16, w => w.toNat
  | .uint32, w => w.toNat
  | .uint64, w => w.toNat
  | .usize, w => w.toNat

/-- The `toNat` extern of a narrow kind: `UInt8.toNat`, `UInt16.toNat` and `UInt32.toNat`
(`lean_uint8_to_nat`, `lean_uint16_to_nat`, `lean_uint32_to_nat`, whose results are below
`2 ^ 32` and so always tagged), `none` for `uint64` and `usize`, whose large words have an MPZ
result. -/
def _root_.CertiLean.Source.ScalarKind.narrowToNat? : ScalarKind → Option Name
  | .uint8 => some ``UInt8.toNat
  | .uint16 => some ``UInt16.toNat
  | .uint32 => some ``UInt32.toNat
  | .uint64 | .usize => none

/-- The names of `ScalarKind.narrowToNat?`. -/
def narrowToNatNames : List Name := [``UInt8.toNat, ``UInt16.toNat, ``UInt32.toNat]

/-- The narrow kinds and their `toNat` externs. -/
theorem _root_.CertiLean.Source.ScalarKind.narrowToNat?_eq_some {kind : ScalarKind} {name : Name}
    (named : kind.narrowToNat? = some name) :
    (kind = .uint8 ∧ name = ``UInt8.toNat) ∨ (kind = .uint16 ∧ name = ``UInt16.toNat) ∨
      (kind = .uint32 ∧ name = ``UInt32.toNat) := by
  cases kind <;> simp only [ScalarKind.narrowToNat?, Option.some.injEq, reduceCtorEq] at named <;>
    simp [named]

/-- A `toNat` extern of a narrow kind is in `narrowToNatNames`. -/
theorem _root_.CertiLean.Source.ScalarKind.mem_narrowToNatNames {kind : ScalarKind} {name : Name}
    (named : kind.narrowToNat? = some name) : name ∈ narrowToNatNames := by
  rcases ScalarKind.narrowToNat?_eq_some named with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
    simp [narrowToNatNames]

attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesDecEq CertiLean.EmitC.Utf8.Name.bytesBEq in
/-- Two narrow kinds with the same `toNat` extern are the same kind. -/
theorem _root_.CertiLean.Source.ScalarKind.narrowToNat?_inj {kind kind' : ScalarKind}
    {name : Name} (named : kind.narrowToNat? = some name)
    (named' : kind'.narrowToNat? = some name) : kind = kind' := by
  rcases ScalarKind.narrowToNat?_eq_some named with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases ScalarKind.narrowToNat?_eq_some named' with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
    first | rfl | exact absurd h (by decide)

/-- A scalar with a word of kind `kind` is the unboxed scalar of that word. -/
theorem _root_.CertiLean.Source.ScalarKind.scalar_of_word? {kind : ScalarKind} {s : Scalar}
    {w : kind.Word} (word : kind.word? s = some w) : s = kind.scalar w := by
  cases kind <;> cases s <;>
    simp only [ScalarKind.word?, reduceCtorEq, Option.some.injEq] at word <;> subst word <;> rfl

attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesDecEq CertiLean.EmitC.Utf8.Name.bytesBEq in
/-- The narrow `toNat` externs are externs of `externNames`, their own canonical names, and
have no header row. -/
theorem narrowToNatNames_facts :
    ∀ name ∈ narrowToNatNames, name ∈ externNames ∧ canonical name = name ∧ name ∉ rowNames := by
  decide +kernel

/-- The `ofNat` extern of a kind: `UInt8.ofNat`, `UInt16.ofNat`, `UInt32.ofNat`, `UInt64.ofNat`
and `USize.ofNat` (`lean_uint8_of_nat`, `lean_uint16_of_nat`, `lean_uint32_of_nat`,
`lean_uint64_of_nat`, `lean_usize_of_nat`) for `signed = false`; `Int8.ofNat`, `Int16.ofNat`,
`Int32.ofNat`, `Int64.ofNat` and `ISize.ofNat` (`lean_int8_of_nat`, …, `lean_isize_of_nat`) for
`signed = true`. A signed integer has the representation of the unsigned word of its width (`Int8`
is a `UInt8` in the IR), so both externs of a kind return a word of that kind. -/
def _root_.CertiLean.Source.ScalarKind.ofNatName : ScalarKind → (signed : Bool := false) → Name
  | .uint8, false => ``UInt8.ofNat
  | .uint16, false => ``UInt16.ofNat
  | .uint32, false => ``UInt32.ofNat
  | .uint64, false => ``UInt64.ofNat
  | .usize, false => ``USize.ofNat
  | .uint8, true => ``Int8.ofNat
  | .uint16, true => ``Int16.ofNat
  | .uint32, true => ``Int32.ofNat
  | .uint64, true => ``Int64.ofNat
  | .usize, true => ``ISize.ofNat

/-- The word of kind `kind` of the natural number `n`: `n` modulo `2 ^ 8`, `2 ^ 16`, `2 ^ 32` or
`2 ^ 64` (`UInt8.ofNat n`, …, `UInt64.ofNat n`; a `size_t` word is a `UInt64`, so the `usize`
word is `UInt64.ofNat n`, the 64-bit `USize.ofNat n`). -/
def _root_.CertiLean.Source.ScalarKind.ofNatWord : (kind : ScalarKind) → Nat → kind.Word
  | .uint8, n => UInt8.ofNat n
  | .uint16, n => UInt16.ofNat n
  | .uint32, n => UInt32.ofNat n
  | .uint64, n => UInt64.ofNat n
  | .usize, n => UInt64.ofNat n

/-- The names of `ScalarKind.ofNatName`: the five unsigned ones, then the five signed ones. -/
def ofNatNames : List Name :=
  [``UInt8.ofNat, ``UInt16.ofNat, ``UInt32.ofNat, ``UInt64.ofNat, ``USize.ofNat,
    ``Int8.ofNat, ``Int16.ofNat, ``Int32.ofNat, ``Int64.ofNat, ``ISize.ofNat]

/-- The `ofNat` extern of a kind is in `ofNatNames`. -/
theorem _root_.CertiLean.Source.ScalarKind.ofNatName_mem {kind : ScalarKind} {signed : Bool}
    {name : Name} (named : kind.ofNatName signed = name) : name ∈ ofNatNames := by
  subst named
  cases kind <;> cases signed <;> simp [ScalarKind.ofNatName, ofNatNames]

/-- Two kinds and signednesses with the same `ofNat` extern are the same kind and signedness. -/
theorem _root_.CertiLean.Source.ScalarKind.ofNatName_inj {kind kind' : ScalarKind}
    {signed signed' : Bool} (same : kind.ofNatName signed = kind'.ofNatName signed') :
    kind = kind' ∧ signed = signed' := by
  cases kind <;> cases kind' <;> cases signed <;> cases signed' <;>
    first | exact ⟨rfl, rfl⟩ | exact absurd same (by decide)

attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesDecEq CertiLean.EmitC.Utf8.Name.bytesBEq in
/-- The `ofNat` externs are externs of `externNames`, their own canonical names, have no header
row and are no narrow `toNat` extern. -/
theorem ofNatNames_facts :
    ∀ name ∈ ofNatNames, name ∈ externNames ∧ canonical name = name ∧ name ∉ rowNames ∧
      name ∉ narrowToNatNames := by
  decide +kernel

/-- The `ofInt` extern of a kind: `Int8.ofInt`, `Int16.ofInt`, `Int32.ofInt`, `Int64.ofInt` and
`ISize.ofInt` (`lean_int8_of_int`, `lean_int16_of_int`, `lean_int32_of_int`, `lean_int64_of_int`,
`lean_isize_of_int`, lean.h:2500, 2641, 2781, 2921, 3063). As for `ScalarKind.ofNatName`, a signed
integer has the representation of the unsigned word of its width, so the extern returns a word of
that kind. -/
def _root_.CertiLean.Source.ScalarKind.ofIntName : ScalarKind → Name
  | .uint8 => ``Int8.ofInt
  | .uint16 => ``Int16.ofInt
  | .uint32 => ``Int32.ofInt
  | .uint64 => ``Int64.ofInt
  | .usize => ``ISize.ofInt

/-- The word of kind `kind` of the integer `i`: `i` modulo `2 ^ 8`, `2 ^ 16`, `2 ^ 32` or `2 ^ 64`
(the bits of `Int8.ofInt i`, …, `ISize.ofInt i` on the 64-bit runtime), the word of the natural
number `i mod 2 ^ 64` (`ScalarKind.ofNatWord`). -/
def _root_.CertiLean.Source.ScalarKind.ofIntWord (kind : ScalarKind) (i : Int) : kind.Word :=
  kind.ofNatWord (i % 2 ^ 64).toNat

/-- The names of `ScalarKind.ofIntName`. -/
def ofIntNames : List Name :=
  [``Int8.ofInt, ``Int16.ofInt, ``Int32.ofInt, ``Int64.ofInt, ``ISize.ofInt]

/-- The `ofInt` extern of a kind is in `ofIntNames`. -/
theorem _root_.CertiLean.Source.ScalarKind.ofIntName_mem {kind : ScalarKind} {name : Name}
    (named : kind.ofIntName = name) : name ∈ ofIntNames := by
  subst named
  cases kind <;> simp [ScalarKind.ofIntName, ofIntNames]

/-- Two kinds with the same `ofInt` extern are the same kind. -/
theorem _root_.CertiLean.Source.ScalarKind.ofIntName_inj {kind kind' : ScalarKind}
    (same : kind.ofIntName = kind'.ofIntName) : kind = kind' := by
  cases kind <;> cases kind' <;> first | rfl | exact absurd same (by decide)

attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesDecEq CertiLean.EmitC.Utf8.Name.bytesBEq in
/-- The `ofInt` externs are externs of `externNames`, their own canonical names, have no header
row and are no narrow `toNat` extern and no `ofNat` extern. -/
theorem ofIntNames_facts :
    ∀ name ∈ ofIntNames, name ∈ externNames ∧ canonical name = name ∧ name ∉ rowNames ∧
      name ∉ narrowToNatNames ∧ name ∉ ofNatNames := by
  decide +kernel

/-- The `ofBitVec` extern of a kind: `UInt8.ofBitVec`, `UInt16.ofBitVec`, `UInt32.ofBitVec`,
`UInt64.ofBitVec` and `USize.ofBitVec`, the constructors of the unsigned words
(`lean_uint8_of_nat_mk`, `lean_uint16_of_nat_mk`, `lean_uint32_of_nat_mk`,
`lean_uint64_of_nat_mk`, `lean_usize_of_nat_mk`, lean.h:2254, 2292, 2329, 2367, 2445). The IR
passes the bit vector as its `Nat`, and the C function is

    static inline uintN_t lean_uintN_of_nat_mk(lean_obj_arg a) {
      uintN_t r = lean_uintN_of_nat(a); lean_dec(a); return r;
    }

the conversion of the unsigned `ofNat` extern of the kind (`ScalarKind.ofNatName`) followed by
`lean_dec` of the owned argument, which does nothing on a tagged `Nat`. On a `Nat` at or above
`2 ^ 63` (only for `UInt64.ofBitVec` and `USize.ofBitVec`, whose bit vectors reach it), an MPZ
object, `lean_uintN_of_big_nat` and `lean_dec_ref` run. -/
def _root_.CertiLean.Source.ScalarKind.ofBitVecName : ScalarKind → Name
  | .uint8 => ``UInt8.ofBitVec
  | .uint16 => ``UInt16.ofBitVec
  | .uint32 => ``UInt32.ofBitVec
  | .uint64 => ``UInt64.ofBitVec
  | .usize => ``USize.ofBitVec

/-- The names of `ScalarKind.ofBitVecName`. -/
def ofBitVecNames : List Name :=
  [``UInt8.ofBitVec, ``UInt16.ofBitVec, ``UInt32.ofBitVec, ``UInt64.ofBitVec, ``USize.ofBitVec]

/-- The `ofBitVec` extern of a kind is in `ofBitVecNames`. -/
theorem _root_.CertiLean.Source.ScalarKind.ofBitVecName_mem {kind : ScalarKind} {name : Name}
    (named : kind.ofBitVecName = name) : name ∈ ofBitVecNames := by
  subst named
  cases kind <;> simp [ScalarKind.ofBitVecName, ofBitVecNames]

/-- Two kinds with the same `ofBitVec` extern are the same kind. -/
theorem _root_.CertiLean.Source.ScalarKind.ofBitVecName_inj {kind kind' : ScalarKind}
    (same : kind.ofBitVecName = kind'.ofBitVecName) : kind = kind' := by
  cases kind <;> cases kind' <;> first | rfl | exact absurd same (by decide)

attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesDecEq CertiLean.EmitC.Utf8.Name.bytesBEq in
/-- The `ofBitVec` externs are externs of `externNames`, their own canonical names, have no
header row and are no narrow `toNat` extern, no `ofNat` extern and no `ofInt` extern. -/
theorem ofBitVecNames_facts :
    ∀ name ∈ ofBitVecNames, name ∈ externNames ∧ canonical name = name ∧ name ∉ rowNames ∧
      name ∉ narrowToNatNames ∧ name ∉ ofNatNames ∧ name ∉ ofIntNames := by
  decide +kernel

/-- The unboxed scalar of the word `w` of the row kind `kind`: that of a machine word
(`ScalarKind.scalar`), or the `Float` or `Float32` of the bits `w`. -/
def _root_.CertiLean.Source.RowKind.scalar : (kind : RowKind) → kind.Word → Scalar
  | .word kind, w => kind.scalar w
  | .float, w => .floatBits w
  | .float32, w => .float32Bits w

/-- The word of the row kind `kind` of the unboxed scalar `s`, `none` for a scalar of another
kind. -/
def _root_.CertiLean.Source.RowKind.word? : (kind : RowKind) → Scalar → Option kind.Word
  | .word kind, s => kind.word? s
  | .float, .floatBits w => some w
  | .float32, .float32Bits w => some w
  | _, _ => none

/-- The words of the kinds `kinds` of the arguments `arguments`: one unboxed scalar of each kind,
in order (`RowKind.word?`); `none` for every other list of arguments. -/
def _root_.CertiLean.Source.RowKind.words? :
    (kinds : List RowKind) → List Value → Option (RowKind.Words kinds)
  | [], [] => some ()
  | kind :: kinds, .scalar s :: arguments =>
    (kind.word? s).bind fun w => (RowKind.words? kinds arguments).map fun ws => (w, ws)
  | _, _ => none

/-- The call of the header row `row` on `arguments`: its kernel function `row.eval` on the words
of the arguments (`RowKind.words?`), as an unboxed scalar of the result kind. -/
def _root_.CertiLean.Source.Row.call (row : Row) (arguments : List Value) : Option Value :=
  (RowKind.words? row.arguments arguments).bind fun ws =>
    (row.eval ws).map fun w => .scalar (row.result.scalar w)

/-- The call of the extern `name` on `arguments` by its header row (`rowOf?`, `Row.call`); `none`
for a name without a row. -/
def rowCall? (name : Name) (arguments : List Value) : Option Value :=
  (rowOf? name).bind (·.call arguments)

/-- A name with a row call is in `rowNames`. -/
theorem rowCall?_mem {name : Name} {arguments : List Value} {r : Value}
    (h : rowCall? name arguments = some r) : name ∈ rowNames := by
  obtain ⟨_, found, -⟩ := Option.bind_eq_some_iff.1 h
  exact rowOf?_mem found

/-- A row call is the kernel function of the row of the name on the words of the arguments, as an
unboxed scalar of the result kind. -/
theorem rowCall?_eq_some {name : Name} {arguments : List Value} {r : Value}
    (h : rowCall? name arguments = some r) :
    ∃ row words w, rowOf? name = some row ∧
      RowKind.words? row.arguments arguments = some words ∧ row.eval words = some w ∧
        r = .scalar (row.result.scalar w) := by
  obtain ⟨row, found, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨words, decoded, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨w, evaluated, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨row, words, w, found, decoded, evaluated, rfl⟩

/-! ## The `Int` arithmetic externs -/

/-- The `Int` arithmetic externs of the source model, one table: `Int.neg` and the binary
`Int.add`, `Int.sub`, `Int.mul`, `Int.tdiv`, `Int.tmod`, `Int.ediv` and `Int.emod` (`lean_int_neg`,
`lean_int_add`, …, `lean_int_emod`), each with its name (`IntOp.name`) and its meaning on the
`Int`s of its arguments (`IntOp.eval`). -/
inductive IntOp
  | neg
  | add
  | sub
  | mul
  | tdiv
  | tmod
  | ediv
  | emod
  deriving DecidableEq

namespace IntOp

/-- Every operation of the table. -/
def all : List IntOp := [.neg, .add, .sub, .mul, .tdiv, .tmod, .ediv, .emod]

/-- Every operation is in `all`. -/
theorem mem_all (op : IntOp) : op ∈ all := by
  cases op <;> decide

/-- The extern of the operation. -/
def name : IntOp → Name
  | .neg => ``Int.neg
  | .add => ``Int.add
  | .sub => ``Int.sub
  | .mul => ``Int.mul
  | .tdiv => ``Int.tdiv
  | .tmod => ``Int.tmod
  | .ediv => ``Int.ediv
  | .emod => ``Int.emod

/-- The meaning of the operation on the `Int`s of its arguments: `-a` on one, the Lean `a + b`,
`a - b`, `a * b`, `a.tdiv b`, `a.tmod b`, `a / b` and `a % b` on two; `none` on another number of
arguments. -/
def eval : IntOp → List Int → Option Int
  | .neg, [a] => some (-a)
  | .add, [a, b] => some (a + b)
  | .sub, [a, b] => some (a - b)
  | .mul, [a, b] => some (a * b)
  | .tdiv, [a, b] => some (a.tdiv b)
  | .tmod, [a, b] => some (a.tmod b)
  | .ediv, [a, b] => some (a / b)
  | .emod, [a, b] => some (a % b)
  | _, _ => none

/-- The externs of the table. -/
def names : List Name := all.map name

/-- The extern of every operation is in `names`. -/
theorem mem_names (op : IntOp) : op.name ∈ names :=
  List.mem_map_of_mem (mem_all op)

/-- Two operations with the same extern are the same operation. -/
theorem name_inj {op op' : IntOp} (same : op.name = op'.name) : op = op' := by
  cases op <;> cases op' <;> first | rfl | exact absurd same (by decide)

/-- A name outside `names` is the extern of no operation. -/
theorem name_ne {op : IntOp} {f : Name} (outside : f ∉ names) : f ≠ op.name :=
  fun same => outside (same ▸ mem_names op)

end IntOp

attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesDecEq CertiLean.EmitC.Utf8.Name.bytesBEq in
/-- The `Int` arithmetic externs are externs of `externNames`, their own canonical names, have no
header row and are no narrow `toNat` extern, no `ofNat`, no `ofInt` and no `ofBitVec` extern. -/
theorem intOpNames_facts :
    ∀ name ∈ IntOp.names, name ∈ externNames ∧ canonical name = name ∧ name ∉ rowNames ∧
      name ∉ narrowToNatNames ∧ name ∉ ofNatNames ∧ name ∉ ofIntNames ∧ name ∉ ofBitVecNames := by
  decide +kernel

/-- The facts of `intOpNames_facts` for the extern of the operation `op`. -/
theorem IntOp.facts (op : IntOp) :
    op.name ∈ externNames ∧ canonical op.name = op.name ∧ op.name ∉ rowNames ∧
      op.name ∉ narrowToNatNames ∧ op.name ∉ ofNatNames ∧ op.name ∉ ofIntNames ∧
        op.name ∉ ofBitVecNames :=
  intOpNames_facts _ (IntOp.mem_names op)

/-- The address of the argument that the step of `op` on the values `vs` returns itself: the
remainders `Int.tmod` and `Int.emod` on a heap object and the tagged zero, on which
`lean_int_big_mod` and `lean_int_big_emod` run `lean_inc(a1); return a1;` (object.cpp of
Lean 4.37.0); `none` for every other operation and argument list. A heap argument of an `Int`
extern is a big `Int` (`IntRep`), and the tagged zero is the `Int` `0`. -/
def IntOp.retained? : IntOp → List Value → Option Address
  | .tmod, [.heap a, .tagged 0] | .emod, [.heap a, .tagged 0] => some a
  | _, _ => none

/-- A retained step is a remainder of a heap object by the tagged zero. -/
theorem IntOp.retained?_some {op : IntOp} {vs : List Value} {a : Address}
    (h : op.retained? vs = some a) : (op = .tmod ∨ op = .emod) ∧ vs = [.heap a, .tagged 0] := by
  unfold IntOp.retained? at h
  split at h <;> first | (cases h; simp) | cases h

/-- The retained argument represents the value of the step: on the arguments of `retained?` the
divisor is `0`, and the remainder by `0` is the dividend. -/
theorem IntOp.rep_of_retained? {op : IntOp} {s : State} {is : List Int} {vs : List Value}
    {a : Address} {i : Int} (h : op.retained? vs = some a) (reps : IntReps s is vs)
    (eval : op.eval is = some i) : IntRep s i (.heap a) := by
  obtain ⟨named, rfl⟩ := IntOp.retained?_some h
  cases reps with
  | cons head tail =>
    cases tail with
    | cons zero rest =>
      cases rest
      obtain rfl : _ = (0 : Int) := zero.unique (.inl ⟨by decide, rfl⟩)
      rcases named with rfl | rfl <;>
        · obtain rfl := Option.some.inj eval
          simpa [Int.tmod_zero, Int.emod_zero] using head

/-- The result of the step of `op` on the arguments `vs` whose value is `i`, from the state `s`:
the argument `.heap a` itself with one more reference when `op.retained? vs = some a` (the model's
step of `lean_inc`, `Increment` by one, nothing allocated), otherwise the built result
`IntResult s i s' r`. -/
def IntOp.Result (op : IntOp) (vs : List Value) (s : State) (i : Int) (s' : State) (r : Value) :
    Prop :=
  match op.retained? vs with
  | some a => r = .heap a ∧ Increment (.heap a) 1 true false s s'
  | none => IntResult s i s' r

/-- **The frame of an `Int` step.** From a valid state, on arguments that represent `is` with the
value `i`, the result represents `i`, the state grows (a built result) or is the increment of the
result (a retained argument), and the invariant and the locals are kept. -/
theorem IntOp.Result.frame {op : IntOp} {vs : List Value} {s s' : State} {is : List Int} {i : Int}
    {r : Value} (hs : Inv s) (reps : IntReps s is vs) (eval : op.eval is = some i)
    (h : op.Result vs s i s' r) :
    IntRep s' i r ∧ (Grow s s' ∨ Increment r 1 true false s s') ∧ Inv s' ∧
      ∀ x, s'.read x = s.read x := by
  unfold IntOp.Result at h
  split at h
  · rename_i a retained
    obtain ⟨rfl, step⟩ := h
    have rep := IntOp.rep_of_retained? retained reps eval
    cases step with
    | heap lookup =>
      rcases rep with ⟨-, bad⟩ | ⟨big, a', o, same, found, payload⟩
      · cases bad
      · cases same
        obtain rfl := Option.some.inj (lookup.symm.trans found)
        exact ⟨.inr ⟨big, a, _, rfl, Heap.insert_self _ _ _, payload⟩, .inr (.heap lookup),
          State.replaceObject_heapBelowNext _ _ _ _ hs lookup, fun _ => rfl⟩
  · obtain ⟨rep, grow, inv, locals⟩ := h.frame hs
    exact ⟨rep, .inl grow, inv, locals⟩

/-- The result of an `Int` step is unique: its state and value are determined by the operation,
the arguments, the start state and `i`. -/
theorem IntOp.Result.unique {op : IntOp} {vs : List Value} {s s₁ s₂ : State} {i : Int}
    {r₁ r₂ : Value} (h₁ : op.Result vs s i s₁ r₁) (h₂ : op.Result vs s i s₂ r₂) :
    s₁ = s₂ ∧ r₁ = r₂ := by
  unfold IntOp.Result at h₁ h₂
  split at h₁
  · rename_i a retained
    rw [retained] at h₂
    obtain ⟨rfl, step₁⟩ := h₁
    obtain ⟨rfl, step₂⟩ := h₂
    cases step₁ with
    | heap found₁ =>
      cases step₂ with
      | heap found₂ =>
        obtain rfl := Option.some.inj (found₁.symm.trans found₂)
        exact ⟨rfl, rfl⟩
  · rename_i built
    rw [built] at h₂
    exact h₁.unique h₂

/-- Every `Int` step on represented arguments with a value has a result: the increment of the
retained argument, which is present, or the built result. -/
theorem IntOp.Result.exists (s : State) {op : IntOp} {is : List Int} {vs : List Value} {i : Int}
    (reps : IntReps s is vs) (eval : op.eval is = some i) : ∃ s' r, op.Result vs s i s' r := by
  unfold IntOp.Result
  split
  · rename_i a retained
    rcases IntOp.rep_of_retained? retained reps eval with ⟨-, bad⟩ | ⟨-, a', o, same, found, -⟩
    · cases bad
    · cases same
      exact ⟨_, _, rfl, .heap found⟩
  · exact IntResult.exists s i

/-- The retained argument of `Nat.mod` on `va` and `vb`: a heap dividend by the tagged zero, which
`lean_nat_mod` returns itself with one more reference (`x % 0 = x`). -/
def natModRetained? : Value → Value → Option Address
  | .heap a, .tagged 0 => some a
  | _, _ => none

/-- The result of the step of `Nat.mod` on `va` and `vb` whose value is `n`, from the state `s`:
the argument `.heap a` itself with one more reference when `natModRetained? va vb = some a`,
otherwise the literal evaluation of `n` (the tagged `Nat` or one fresh MPZ object). -/
def NatModResult (va vb : Value) (s : State) (n : Nat) (s' : State) (r : Value) : Prop :=
  match natModRetained? va vb with
  | some a => r = .heap a ∧ Increment (.heap a) 1 true false s s'
  | none => LiteralEvaluation RuntimeLimits.lean64 (.nat n) s s' r

/-- **The frame of a `Nat.mod` step.** From a valid state the state grows (a built result) or is
the increment of the result (the retained argument), and the invariant and the locals are kept. -/
theorem NatModResult.frame {va vb : Value} {s s' : State} {n : Nat} {r : Value} (hs : Inv s)
    (h : NatModResult va vb s n s' r) :
    (Grow s s' ∨ Increment r 1 true false s s') ∧ Inv s' ∧ ∀ x, s'.read x = s.read x := by
  unfold NatModResult at h
  split at h
  · obtain ⟨rfl, step⟩ := h
    cases step with
    | heap lookup =>
      exact ⟨.inr (.heap lookup), State.replaceObject_heapBelowNext _ _ _ _ hs lookup,
        fun _ => rfl⟩
  · exact (natLiteral_frame hs h).2.imp_left .inl

/-- The result of a `Nat.mod` step is unique: its state and value are determined by the
arguments, the start state and `n`. -/
theorem NatModResult.unique {va vb : Value} {s s₁ s₂ : State} {n : Nat} {r₁ r₂ : Value}
    (h₁ : NatModResult va vb s n s₁ r₁) (h₂ : NatModResult va vb s n s₂ r₂) :
    s₁ = s₂ ∧ r₁ = r₂ := by
  unfold NatModResult at h₁ h₂
  split at h₁
  · rename_i a retained
    rw [retained] at h₂
    obtain ⟨rfl, step₁⟩ := h₁
    obtain ⟨rfl, step₂⟩ := h₂
    cases step₁ with
    | heap found₁ =>
      cases step₂ with
      | heap found₂ =>
        obtain rfl := Option.some.inj (found₁.symm.trans found₂)
        exact ⟨rfl, rfl⟩
  · rename_i built
    rw [built] at h₂
    exact h₁.deterministic h₂

/-- The state after `lean_nat_abs` has taken and dropped its own reference to the argument `va` of
`Int.natAbs` on `i`, before the result is built. On a nonnegative heap argument `lean_nat_abs`
runs `lean_inc` (`Increment` by one) and `lean_big_int_to_nat` drops the argument
(`DecrementNonfinal`): the count comes back when it has room for the increment, and a count at
the bound of `RefCount.increment` stays stuck. On a negative argument `lean_int_neg` builds the
object that `lean_big_int_to_nat` consumes, and `lean_inc` skips a tagged argument, so the state
stays. -/
def NatAbsKept (i : Int) (va : Value) (s kept : State) : Prop :=
  match va with
  | .heap a =>
    if 0 ≤ i then
      ∃ s₁, Increment (.heap a) 1 true false s s₁ ∧
        DecrementNonfinal (.heap a) true false none s₁ kept
    else kept = s
  | _ => kept = s

/-- **The frame of the reference of `lean_nat_abs`.** From a valid state the state stays, or goes
through one increment and one non-final decrement of the argument, and the invariant and the
locals are kept. -/
theorem NatAbsKept.frame {i : Int} {va : Value} {s kept : State} (hs : Inv s)
    (h : NatAbsKept i va s kept) :
    (kept = s ∨ ∃ s₁, Increment va 1 true false s s₁ ∧
      DecrementNonfinal va true false none s₁ kept) ∧
      Inv kept ∧ ∀ x, kept.read x = s.read x := by
  unfold NatAbsKept at h
  split at h
  · split at h
    · obtain ⟨s₁, increment, drop⟩ := h
      refine ⟨.inr ⟨s₁, increment, drop⟩, ?_⟩
      cases increment with
      | heap lookup =>
        cases drop with
        | heap lookup₁ _ =>
          exact ⟨State.replaceObject_heapBelowNext _ _ _ _
            (State.replaceObject_heapBelowNext _ _ _ _ hs lookup) lookup₁, fun _ => rfl⟩
    · subst h
      exact ⟨.inl rfl, hs, fun _ => rfl⟩
  · subst h
    exact ⟨.inl rfl, hs, fun _ => rfl⟩

/-- The state after the reference of `lean_nat_abs` is determined by the integer, the argument and
the start state. -/
theorem NatAbsKept.unique {i : Int} {va : Value} {s kept₁ kept₂ : State}
    (h₁ : NatAbsKept i va s kept₁) (h₂ : NatAbsKept i va s kept₂) : kept₁ = kept₂ := by
  cases va with
  | heap a =>
    by_cases nonnegative : 0 ≤ i
    · simp only [NatAbsKept, nonnegative, ↓reduceIte] at h₁ h₂
      obtain ⟨_, increment₁, drop₁⟩ := h₁
      obtain ⟨_, increment₂, drop₂⟩ := h₂
      cases increment₁ with
      | heap found₁ =>
        cases increment₂ with
        | heap found₂ =>
          obtain rfl := Option.some.inj (found₁.symm.trans found₂)
          cases drop₁ with
          | heap lookup₁ decrement₁ =>
            cases drop₂ with
            | heap lookup₂ decrement₂ =>
              obtain rfl := Option.some.inj (lookup₁.symm.trans lookup₂)
              obtain rfl := Option.some.inj (decrement₁.symm.trans decrement₂)
              rfl
    · simp only [NatAbsKept, nonnegative, ↓reduceIte] at h₁ h₂
      exact h₁.trans h₂.symm
  | _ =>
    simp only [NatAbsKept] at h₁ h₂
    exact h₁.trans h₂.symm

/-- The reference of `lean_nat_abs` keeps the locals: it changes at most one count. -/
theorem NatAbsKept.read_eq {i : Int} {va : Value} {s kept : State} (h : NatAbsKept i va s kept)
    (x : FVarId) : kept.read x = s.read x := by
  cases va with
  | heap a =>
    by_cases nonnegative : 0 ≤ i
    · simp only [NatAbsKept, nonnegative, ↓reduceIte] at h
      obtain ⟨_, increment, drop⟩ := h
      cases increment with
      | heap =>
        cases drop with
        | heap => rfl
    · simp only [NatAbsKept, nonnegative, ↓reduceIte] at h
      rw [h]
  | _ =>
    simp only [NatAbsKept] at h
    rw [h]

/-! ## The modeled externs -/

/-- The tag that `lean_obj_tag` reads from a constructor value of `s`, which `lean_obj_tag_nat`
boxes (`lean.h:768-770`, the step of `getObjTagNat`, `Prim.objTagNat`): the payload of a tagged
scalar below `2 ^ 32`, the header tag of a heap object whose payload is a constructor, and `none`
on every other value (a tagged scalar at or above `2 ^ 32`, whose payload the `unsigned` result of
`lean_obj_tag` truncates; a closure, array, string or MPZ object; an unboxed scalar). -/
def objectTag? (s : State) : Value → Option Nat
  | .tagged payload => if payload < UInt32.size then some payload else none
  | .heap address =>
      (s.heap address).bind fun object =>
        match object.payload with
        | .constructor .. => some object.header.tag
        | _ => none
  | .scalar _ => none

/-- The externs of `Source.primNames`, each defined by its kernel function: the `Nat` externs,
the `Int` comparisons and `Int.ofNat` on represented arguments, the `Int` arithmetic externs of
`IntOp` on represented arguments (`intArith`, one constructor over the table, `IntOp.Result`:
the retained argument of a remainder by zero with one more reference; otherwise the state kept
when the result `op.eval` of the `Int`s of the arguments is small and its tagged payload, else one
fresh MPZ object of it, `IntResult`; the arguments are borrowed, as `lean_int_add`, …, take
them), `USize.toNat` on a word `n` with
`n.toNat < bound` (`usizeToNat`: the state kept and the tagged `Nat` `n.toNat`, the small branch
of `lean_usize_to_nat`; a larger word, whose result is an MPZ object, has no step, so a claim over
source runs says nothing about `USize.toNat` at or above `2 ^ 63`), `UInt64.toNat` on a word `n`
with `n.toNat < bound` (`uint64ToNat`: likewise, the small branch of `lean_uint64_to_nat`; no step
at or above `2 ^ 63`), `UInt8.toNat`, `UInt16.toNat`
and `UInt32.toNat` on every word (`uintToNat`, one constructor over the kinds of
`ScalarKind.narrowToNat?`: the state kept and the tagged `Nat` of the word; its premises are
`named` and `word`, with no additional small-Nat-bound premise, since the word is below
`2 ^ 32 < bound`), `UInt8.ofNat`, `UInt16.ofNat`, `UInt32.ofNat`, `UInt64.ofNat`,
`USize.ofNat`, `Int8.ofNat`, `Int16.ofNat`, `Int32.ofNat`, `Int64.ofNat` and `ISize.ofNat` on a
tagged `n` with `n < bound` (`uintOfNat`, one constructor over the kinds and signednesses of
`ScalarKind.ofNatName`: the state kept and the unboxed word `kind.ofNatWord n`, `n` modulo the
width, the small branch of `lean_uint8_of_nat`, …, `lean_usize_of_nat` and of `lean_int8_of_nat`,
…, `lean_isize_of_nat`, whose signed result has the bits of that word; an `n` at or above
`2 ^ 63` is an MPZ object, whose branch calls `lean_uint8_of_big_nat`, …, or
`lean_int8_of_big_int`, …, and has no step, so a claim over source runs says nothing about such a
call), `Int8.ofInt`, `Int16.ofInt`, `Int32.ofInt`, `Int64.ofInt` and `ISize.ofInt` on a small `Int`
`i` tagged with its payload (`intOfInt`, one constructor over the kinds of `ScalarKind.ofIntName`:
the state kept and the unboxed word `kind.ofIntWord i`, `i` modulo the width, the small branch of
`lean_int8_of_int`, …, `lean_isize_of_int` through `lean_scalar_to_int64`; an `Int` outside
`IntSmall` is an MPZ object, whose branch calls `lean_int8_of_big_int`, …, and has no step),
`UInt8.ofBitVec`, `UInt16.ofBitVec`, `UInt32.ofBitVec`, `UInt64.ofBitVec` and `USize.ofBitVec` on
a tagged `n` with `n < bound` (`uintOfBitVec`, one constructor over the kinds of
`ScalarKind.ofBitVecName`: the state kept and the word `kind.ofNatWord n` of `uintOfNat`, the
small branch of `lean_uint8_of_nat_mk`, …, `lean_usize_of_nat_mk`, whose `lean_dec` of the tagged
argument does nothing; an `n` at or above `2 ^ 63`, an MPZ object of a `UInt64.ofBitVec` or
`USize.ofBitVec` call, takes `lean_uintN_of_big_nat` and `lean_dec_ref` and has no step),
`getObjTagNat` on an erased type argument and a constructor value `v` (`objTagNat`, the extern of
`T.ctorIdx._impl`, the code that Lean 4.37 compiles for `T.ctorIdx` of a type with several
constructors; it has no kernel function, and its step is the C function: the state kept and the
tagged `Nat` of the tag `objectTag? s v` that `lean_box(lean_obj_tag(o))` of `lean_obj_tag_nat`
returns, lean.h:768-770, where `v` is a tagged scalar below `2 ^ 32` or a heap constructor; on any
other value, a closure, array or MPZ object or a larger scalar, the extern has no step, so a claim
over source runs says nothing about such a call), every
extern
with a header row
on the words of its arguments (`row`, `rowCall?`), and every other constant whose C name is the
C name of one of the first (`cAlias`: `Source.canonical name = f`, from `Source.externTable`)
as the call of that extern, since EmitC emits both as the call of one C function, and `Nat.div`
on represented arguments (`natDiv`: the literal evaluation of `a / b`, as `Nat.add`; `a / 0 = 0`,
and `lean_nat_div` builds every result it returns), `Nat.land`, `Nat.lor` and `Nat.xor` on
represented arguments (`natLand`, `natLor`, `natXor`: the literal evaluation of `a &&& b`,
`a ||| b` and `a ^^^ b`, as `Nat.div`; `lean_nat_land`, `lean_nat_lor` and `lean_nat_lxor` build
every result they return), `Nat.shiftRight` on represented arguments whose shift is below
`2 ^ 32` or whose result is `0` (`natShiftRight`: the literal evaluation of `a >>> b`, as
`Nat.div`; on the other pairs `lean_nat_big_shiftr` returns the tagged `0`, which is not the
Lean result, so they have no step), and `Nat.mod` on represented
arguments (`natMod`: `NatModResult`, the retained dividend of a remainder by the tagged zero with
one more reference, otherwise the literal evaluation of `a % b`), and `Int.natAbs` on a
represented argument (`intNatAbs`: the literal evaluation of `i.natAbs` after `NatAbsKept`;
`lean_nat_abs` borrows its argument, and on a nonnegative heap one its increment and the drop of
`lean_big_int_to_nat` give the count back, or leave it stuck at the bound). -/
inductive Prim : Name → List Value → State → State → Value → Prop
  | natAdd {s s' : State} {a b : Nat} {va vb r : Value} (ha : NatRep s a va) (hb : NatRep s b vb)
      (hr : LiteralEvaluation RuntimeLimits.lean64 (.nat (a + b)) s s' r) :
      Prim ``Nat.add [va, vb] s s' r
  | natSub {s s' : State} {a b : Nat} {va vb r : Value} (ha : NatRep s a va) (hb : NatRep s b vb)
      (hr : LiteralEvaluation RuntimeLimits.lean64 (.nat (a - b)) s s' r) :
      Prim ``Nat.sub [va, vb] s s' r
  | natMul {s s' : State} {a b : Nat} {va vb r : Value} (ha : NatRep s a va) (hb : NatRep s b vb)
      (hr : LiteralEvaluation RuntimeLimits.lean64 (.nat (a * b)) s s' r) :
      Prim ``Nat.mul [va, vb] s s' r
  | natDecEq {s : State} {a b : Nat} {va vb : Value} (ha : NatRep s a va) (hb : NatRep s b vb) :
      Prim ``Nat.decEq [va, vb] s s (boolVal (decide (a = b)))
  | natDecLt {s : State} {a b : Nat} {va vb : Value} (ha : NatRep s a va) (hb : NatRep s b vb) :
      Prim ``Nat.decLt [va, vb] s s (boolVal (decide (a < b)))
  | natDecLe {s : State} {a b : Nat} {va vb : Value} (ha : NatRep s a va) (hb : NatRep s b vb) :
      Prim ``Nat.decLe [va, vb] s s (boolVal (decide (a ≤ b)))
  | intDecEq {s : State} {a b : Int} {va vb : Value} (ha : IntRep s a va) (hb : IntRep s b vb) :
      Prim ``Int.decEq [va, vb] s s (boolVal (decide (a = b)))
  | intDecLt {s : State} {a b : Int} {va vb : Value} (ha : IntRep s a va) (hb : IntRep s b vb) :
      Prim ``Int.decLt [va, vb] s s (boolVal (decide (a < b)))
  | intDecLe {s : State} {a b : Int} {va vb : Value} (ha : IntRep s a va) (hb : IntRep s b vb) :
      Prim ``Int.decLe [va, vb] s s (boolVal (decide (a ≤ b)))
  | intOfNat {s s' : State} {n : Nat} {va r : Value} (ha : NatRep s n va)
      (hr : IntOfNatResult s n va s' r) : Prim ``Int.ofNat [va] s s' r
  | intArith {s s' : State} {op : IntOp} {is : List Int} {vs : List Value} {i : Int} {r : Value}
      (reps : IntReps s is vs) (eval : op.eval is = some i)
      (hr : op.Result vs s i s' r) : Prim op.name vs s s' r
  | usizeToNat {s : State} {n : UInt64} (small : n.toNat < bound) :
      Prim ``USize.toNat [.scalar (.usize n)] s s (.tagged n.toNat)
  | uint64ToNat {s : State} {n : UInt64} (small : n.toNat < bound) :
      Prim ``UInt64.toNat [.scalar (.uint64 n)] s s (.tagged n.toNat)
  | uintToNat {s : State} {kind : ScalarKind} {name : Name} {scalar : Scalar} {w : kind.Word}
      (named : kind.narrowToNat? = some name) (word : kind.word? scalar = some w) :
      Prim name [.scalar scalar] s s (.tagged (kind.wordToNat w))
  | uintOfNat {s : State} {kind : ScalarKind} {name : Name} {n : Nat} {signed : Bool}
      (named : kind.ofNatName signed = name) (small : n < bound) :
      Prim name [.tagged n] s s (.scalar (kind.scalar (kind.ofNatWord n)))
  | intOfInt {s : State} {kind : ScalarKind} {name : Name} {i : Int}
      (named : kind.ofIntName = name) (small : IntSmall i) :
      Prim name [.tagged (intPayload i)] s s (.scalar (kind.scalar (kind.ofIntWord i)))
  | uintOfBitVec {s : State} {kind : ScalarKind} {name : Name} {n : Nat}
      (named : kind.ofBitVecName = name) (small : n < bound) :
      Prim name [.tagged n] s s (.scalar (kind.scalar (kind.ofNatWord n)))
  | objTagNat {s : State} {erased v : Value} {t : Nat} (tag : objectTag? s v = some t) :
      Prim ``getObjTagNat [erased, v] s s (.tagged t)
  | row {s : State} {name : Name} {arguments : List Value} {r : Value}
      (h : rowCall? name arguments = some r) : Prim name arguments s s r
  | cAlias {s s' : State} {name f : Name} {arguments : List Value} {r : Value}
      (named : canonical name = f) (ne : name ≠ f) (h : Prim f arguments s s' r) :
      Prim name arguments s s' r
  | natDiv {s s' : State} {a b : Nat} {va vb r : Value} (ha : NatRep s a va) (hb : NatRep s b vb)
      (hr : LiteralEvaluation RuntimeLimits.lean64 (.nat (a / b)) s s' r) :
      Prim ``Nat.div [va, vb] s s' r
  | natLand {s s' : State} {a b : Nat} {va vb r : Value} (ha : NatRep s a va) (hb : NatRep s b vb)
      (hr : LiteralEvaluation RuntimeLimits.lean64 (.nat (a &&& b)) s s' r) :
      Prim ``Nat.land [va, vb] s s' r
  | natLor {s s' : State} {a b : Nat} {va vb r : Value} (ha : NatRep s a va) (hb : NatRep s b vb)
      (hr : LiteralEvaluation RuntimeLimits.lean64 (.nat (a ||| b)) s s' r) :
      Prim ``Nat.lor [va, vb] s s' r
  | natXor {s s' : State} {a b : Nat} {va vb r : Value} (ha : NatRep s a va) (hb : NatRep s b vb)
      (hr : LiteralEvaluation RuntimeLimits.lean64 (.nat (a ^^^ b)) s s' r) :
      Prim ``Nat.xor [va, vb] s s' r
  | natShiftRight {s s' : State} {a b : Nat} {va vb r : Value} (ha : NatRep s a va)
      (hb : NatRep s b vb) (guard : b < 2 ^ 32 ∨ a >>> b = 0)
      (hr : LiteralEvaluation RuntimeLimits.lean64 (.nat (a >>> b)) s s' r) :
      Prim ``Nat.shiftRight [va, vb] s s' r
  | natMod {s s' : State} {a b : Nat} {va vb r : Value} (ha : NatRep s a va) (hb : NatRep s b vb)
      (hr : NatModResult va vb s (a % b) s' r) :
      Prim ``Nat.mod [va, vb] s s' r
  | intNatAbs {s kept s' : State} {i : Int} {va r : Value} (ha : IntRep s i va)
      (hk : NatAbsKept i va s kept)
      (hr : LiteralEvaluation RuntimeLimits.lean64 (.nat i.natAbs) kept s' r) :
      Prim ``Int.natAbs [va] s s' r

/-- The literal semantics, the boxing relations, the modeled externs (`Prim`) and the reference
effects of the 64-bit little-endian runtime. A `dec` steps by `ReferenceDecrement`, the effect that
`LCNF.EmitC` selects: nothing when persistent, nothing on a tagged value when checked, otherwise the
release worklist of `lean_dec_ref` and `lean_dec_ref_cold` (`lean.h:741-750`) on a generic heap
object, and `lean_dec_ref_known` on a constructor of known layout. A `del` steps by
`DeleteObject`, the free of one cell. The partial applications, closure applications, `reset` and
`reuse` are empty. The closed models answer `call` by the closed relation of a program over these
externs (`withCall`, `Primitives.closeCalls`). -/
def prims : Primitives where
  byteOrder := .little
  literal := LiteralEvaluation RuntimeLimits.lean64
  call := Prim
  partialApply _ _ _ _ _ := False
  applyClosure _ _ _ _ _ := False
  reset _ _ _ _ _ := False
  reuse _ _ _ _ _ _ _ := False
  box := BoxEvaluation .little
  unbox := UnboxEvaluation .little
  decrement := ReferenceDecrement
  delete := DeleteObject

/-- The calls of `prims` are the modeled externs. -/
theorem prims_call : prims.call = Prim := rfl

/-- The source model of a claim about a function with a `cases` on an object that has a default arm:
at `small = true` a `cases` reads only tags below `2 ^ 32` (`Primitives.smallTags`), the tags that
`lean_obj_tag` returns unchanged. At `small = false` it is `prims`, the model of every other
claim (`primsAt_false`). -/
abbrev primsAt (small : Bool) : Primitives := prims.withSmallTags small

/-- Without the bound the model is `prims`. -/
theorem primsAt_false : primsAt false = prims := rfl

/-- The decrement and delete steps of `prims` are the concrete reference effects. -/
theorem prims_decrementRefinement : DecrementRefinement prims where
  decrement step := step
  delete step := step

/-- **A persistent `dec` executes at the source models of certify.** At
`Runtime.model (prims.withPartialApply globals)` a `dec` with the persistent flag keeps the state,
whatever its count, check flag and object count, so every run of its continuation is a run of the
`dec` with the same result. -/
theorem exec_dec_persistent (globals : GlobalInfo) {joins : JoinEnv} {state : State}
    {x : FVarId} {value : Value} (hread : state.read x = some value) (count : Nat) (check : Bool)
    (objects : Option Nat) {next : Code .impure}
    {result : ExecResult (Runtime.model (prims.withPartialApply globals))}
    (hnext : Exec (Runtime.model (prims.withPartialApply globals)) joins state next result) :
    Exec (Runtime.model (prims.withPartialApply globals)) joins state
      (.dec x count check true objects next) result :=
  .decrement hread (ReferenceDecrement.persistent _ _ _ _ _) hnext

/-- **A `dec` that frees nothing executes at the source models of certify.** At
`Runtime.model (prims.withPartialApply globals)` a nonpersistent `dec x 1` with no object count
(`lean_dec` when checked, `lean_dec_ref` otherwise) of a heap object whose count stays live
(`RefCount.decrementNonfinal`: a count of at least two goes down by one, `uncounted` and `stuck`
stay) replaces the count of the object and frees nothing, so every run of its continuation from
that state is a run of the `dec` with the same result. -/
theorem exec_dec_nonfinal (globals : GlobalInfo) {joins : JoinEnv} {state : State}
    {x : FVarId} {address : Address} {object : HeapObject} {references : RefCount}
    (hread : state.read x = some (.heap address)) (hlookup : state.heap address = some object)
    (hdecrement : object.header.references.decrementNonfinal = some references) (check : Bool)
    {next : Code .impure} {result : ExecResult (Runtime.model (prims.withPartialApply globals))}
    (hnext :
      Exec (Runtime.model (prims.withPartialApply globals)) joins
        (state.replaceObject address (object.withReferences references)) next result) :
    Exec (Runtime.model (prims.withPartialApply globals)) joins state
      (.dec x 1 check false none next) result :=
  .decrement hread (ReferenceDecrement.nonfinal hlookup hdecrement) hnext

/-- **Code without `dec` and `del` has the same runs as with empty reference effects.** At the
model of any primitives `p` and at the model of `p` with empty decrement and delete relations, code
without `dec` and `del` under join points without them has the same runs, with the same results;
at the claims of certify `p` is `prims.withPartialApply globals`. -/
theorem exec_model_iff_of_releaseFree (p : Primitives) {joins : JoinEnv} {state : State}
    {code : Code .impure} (hcode : releaseFree code = true) (hjoins : JoinsReleaseFree joins)
    {result : ExecResult (Runtime.model p)} :
    Exec (Runtime.model
        { p with decrement := fun _ _ _ _ _ _ _ => False, delete := fun _ _ _ => False })
        joins state code result.withReferenceEffects ↔
      Exec (Runtime.model p) joins state code result :=
  exec_withReferenceEffects_iff (rt := Runtime.model p) (decrement := fun _ _ _ _ _ _ _ => False)
    (delete := fun _ _ _ => False) hcode hjoins

/-- The runtime model of the top half. -/
abbrev rt : RuntimeModel := Runtime.model prims

/-- The frame laws of `Runtime.model`. -/
def frame : Frame rt where
  enter := enter
  leave := leave
  Inv := Inv
  Grow := Grow
  grow_refl := Grow.refl
  grow_trans := Grow.trans
  grow_enter _ := ⟨Nat.le_refl _, fun _ _ h => h⟩
  inv_enter _ h := h
  grow_write s x v := Grow.write s x v
  inv_write _ _ _ h := h
  grow_leave _ _ := ⟨Nat.le_refl _, fun _ _ h => h⟩
  inv_leave _ _ h := h
  read_leave _ _ _ := rfl

/-- Reading the local just written, through the model with any call relation. -/
theorem withCall_read_write_same (R : CallRel rt) (s : State) (x : FVarId) (v : Value) :
    (withCall rt R).read (s.write x v) x = some v := read_write_same s x v

/-- Reading a different local, through the model with any call relation. -/
theorem withCall_read_write_other (R : CallRel rt) (s : State) (x y : FVarId) (v : Value)
    (h : y.name ≠ x.name) : (withCall rt R).read (s.write x v) y = s.read y :=
  Runtime.State.read_write_of_name_ne s x y v h

/-- A `Nat` literal: its value represents `n`, the heap grows, the locals stay. -/
theorem natLiteral_contract {s : State} (hs : Inv s) (n : Nat) :
    ∃ s' v, prims.literal (.nat n) s s' v ∧ NatRep s' n v ∧ Grow s s' ∧ Inv s' ∧
      ∀ x, s'.read x = s.read x := by
  obtain ⟨s', v, h⟩ := natLiteral_exists s n
  exact ⟨s', v, h, natLiteral_frame hs h⟩

/-- The primitive call relation of the top half. -/
def prim : CallRel rt := Prim

/-- Every primitive is in `primNames`. -/
theorem Prim.mem_primNames {f : Name} {vs : List Value} {s s' : State} {r : Value}
    (h : Prim f vs s s' r) : f ∈ primNames := by
  cases h with
  | row h => exact List.mem_append_right _ (List.mem_cons_of_mem _ (rowCall?_mem h))
  | objTagNat _ => exact List.mem_append_right _ List.mem_cons_self
  | cAlias named ne _ =>
      exact List.mem_append_left _ ((eq_or_mem_of_canonical named).resolve_left ne)
  | uintToNat named =>
      exact List.mem_append_left _
        (narrowToNatNames_facts _ (ScalarKind.mem_narrowToNatNames named)).1
  | uintOfNat named =>
      exact List.mem_append_left _ (ofNatNames_facts _ (ScalarKind.ofNatName_mem named)).1
  | intOfInt named =>
      exact List.mem_append_left _ (ofIntNames_facts _ (ScalarKind.ofIntName_mem named)).1
  | uintOfBitVec named =>
      exact List.mem_append_left _ (ofBitVecNames_facts _ (ScalarKind.ofBitVecName_mem named)).1
  | intArith => exact List.mem_append_left _ (IntOp.facts ‹IntOp›).1
  | _ => exact List.mem_append_left _ (by mem_by_index)

/-- A name with a row call is its own canonical name. -/
theorem canonical_of_rowCall? {name : Name} {vs : List Value} {r : Value}
    (call : rowCall? name vs = some r) : canonical name = name :=
  canonical_of_not_mem fun mem => not_mem_rowNames_of_mem_externNames _ mem (rowCall?_mem call)

/-- **A step of a constant with the C function of the extern `f` is a step of `f`.** When
`canonical name = f` and `name ≠ f`, every primitive step of `name` is the step of `f` on the
same arguments with the same final state and result (the converse is `Prim.cAlias`). -/
theorem Prim.of_canonical {name f : Name} {vs : List Value} {s s' : State} {r : Value}
    (h : Prim name vs s s' r) (named : canonical name = f) (ne : name ≠ f) :
    Prim f vs s s' r := by
  cases h with
  | cAlias named' _ h => exact (named'.symm.trans named) ▸ h
  | row call => exact absurd ((canonical_of_rowCall? call).symm.trans named) ne
  | uintToNat kindNamed =>
      exact absurd ((narrowToNatNames_facts _
        (ScalarKind.mem_narrowToNatNames kindNamed)).2.1.symm.trans named) ne
  | uintOfNat kindNamed =>
      exact absurd ((ofNatNames_facts _
        (ScalarKind.ofNatName_mem kindNamed)).2.1.symm.trans named) ne
  | intOfInt kindNamed =>
      exact absurd ((ofIntNames_facts _
        (ScalarKind.ofIntName_mem kindNamed)).2.1.symm.trans named) ne
  | uintOfBitVec kindNamed =>
      exact absurd ((ofBitVecNames_facts _
        (ScalarKind.ofBitVecName_mem kindNamed)).2.1.symm.trans named) ne
  | intArith => exact absurd ((IntOp.facts ‹IntOp›).2.1.symm.trans named) ne
  | _ =>
      -- the step's name is its own canonical name: by its position among the heads of
      -- `externTable` when it is one, otherwise by deciding `canonical`
      subst named
      first
        | exact absurd (canonical_of_mem_heads (by mem_by_index)).symm ne
        | exact absurd (by decide +kernel) ne

/-- Every primitive step of `name` is a step of its canonical name (`Source.canonical`). -/
theorem Prim.toCanonical {name : Name} {vs : List Value} {s s' : State} {r : Value}
    (h : Prim name vs s s' r) : Prim (canonical name) vs s s' r := by
  by_cases same : name = canonical name
  · exact same ▸ h
  · exact h.of_canonical rfl same

/-- A name outside `Source.primNames` has no primitive call. -/
theorem Prim.not_of_not_mem {f : Name} (h : f ∉ primNames) {vs : List Value} {s s' : State}
    {r : Value} : ¬ Prim f vs s s' r :=
  fun call => h call.mem_primNames

/-- A lookup that sends every name of `primNames` to `none` sends the name of every primitive call
to `none`. -/
theorem Prim.eq_none {α : Type} {lookup : Name → Option α}
    (unmapped : primNames.all (fun name => (lookup name).isNone) = true) {f : Name}
    {vs : List Value} {s s' : State} {r : Value} (h : Prim f vs s s' r) : lookup f = none :=
  Option.isNone_iff_eq_none.1 (List.all_eq_true.1 unmapped f h.mem_primNames)

/-- Every primitive step from a valid state grows the heap, or, for a retained `Int` or `Nat`
remainder (`IntOp.retained?`, `natModRetained?`), increments its result by one, or, for
`Int.natAbs` on a nonnegative heap argument (`NatAbsKept`), increments that argument by one,
drops it once without releasing it and then grows the heap; and it keeps the invariant and the
locals. -/
theorem Prim.frame {f : Name} {vs : List Value} {s s' : State} {r : Value} (hs : Inv s)
    (h : Prim f vs s s' r) :
    (Grow s s' ∨ Increment r 1 true false s s' ∨
      ∃ v s₁ s₂, Increment v 1 true false s s₁ ∧ DecrementNonfinal v true false none s₁ s₂ ∧
        Grow s₂ s') ∧ Inv s' ∧ ∀ x, s'.read x = s.read x := by
  induction h with
  | natAdd _ _ hr | natSub _ _ hr | natMul _ _ hr =>
    exact (natLiteral_frame hs hr).2.imp_left .inl
  | intOfNat ha hr => exact (hr.frame hs ha).2.imp_left .inl
  | intArith reps eval hr => exact (hr.frame hs reps eval).2.imp_left (Or.imp_right .inl)
  | cAlias _ _ _ ih => exact ih hs
  | natDiv _ _ hr | natLand _ _ hr | natLor _ _ hr | natXor _ _ hr | natShiftRight _ _ _ hr =>
    exact (natLiteral_frame hs hr).2.imp_left .inl
  | natMod _ _ hr => exact (hr.frame hs).imp_left (Or.imp_right .inl)
  | intNatAbs _ hk hr =>
    obtain ⟨kept, keptInv, keptRead⟩ := hk.frame hs
    obtain ⟨-, grow, inv, read⟩ := natLiteral_frame keptInv hr
    refine ⟨?_, inv, fun x => (read x).trans (keptRead x)⟩
    rcases kept with rfl | ⟨_, increment, drop⟩
    · exact .inl grow
    · exact .inr (.inr ⟨_, _, _, increment, drop, grow⟩)
  | _ => exact ⟨.inl (Grow.refl _), hs, fun _ => rfl⟩

/-- A primitive step of an extern with a header row (`rowNames`) keeps the state and returns the
row call of its arguments: every other constructor names another function. -/
theorem Prim.row_inv {f : Name} (hrow : f ∈ rowNames) {vs : List Value} {s s' : State}
    {r : Value} (h : Prim f vs s s' r) : s' = s ∧ rowCall? f vs = some r := by
  cases h with
  | row call => exact ⟨rfl, call⟩
  | objTagNat _ => exact absurd hrow (by decide +kernel)
  | cAlias named ne _ =>
      exact absurd ((canonical_of_not_mem fun mem =>
        not_mem_rowNames_of_mem_externNames _ mem hrow).symm.trans named) ne
  | uintToNat named =>
      exact absurd hrow (narrowToNatNames_facts _ (ScalarKind.mem_narrowToNatNames named)).2.2
  | uintOfNat named =>
      exact absurd hrow (ofNatNames_facts _ (ScalarKind.ofNatName_mem named)).2.2.1
  | intOfInt named =>
      exact absurd hrow (ofIntNames_facts _ (ScalarKind.ofIntName_mem named)).2.2.1
  | uintOfBitVec named =>
      exact absurd hrow (ofBitVecNames_facts _ (ScalarKind.ofBitVecName_mem named)).2.2.1
  | intArith => exact absurd hrow (IntOp.facts ‹IntOp›).2.2.1
  | _ => exact absurd hrow (not_mem_rowNames_of_mem_externNames _ (by mem_by_index))

/-- A primitive step of a name with a row call keeps the state and returns that call's
result. -/
theorem Prim.of_rowCall? {f : Name} {vs : List Value} {s s' : State} {r r' : Value}
    (h : Prim f vs s s' r) (call : rowCall? f vs = some r') : s' = s ∧ r = r' := by
  obtain ⟨same, actual⟩ := h.row_inv (rowCall?_mem call)
  exact ⟨same, Option.some.inj (actual.symm.trans call)⟩

attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesDecEq CertiLean.EmitC.Utf8.Name.bytesBEq in
/-- **A primitive step of a wide `toNat` extern is its literal step.** A primitive step of
`USize.toNat` (with the scalar constructor `.usize`) or of `UInt64.toNat` (with `.uint64`) is on one
word `n` with `n.toNat < bound` under that constructor, keeps the state and returns the tagged
`Nat` `n.toNat`: every other constructor names another function. -/
theorem Prim.wideToNat_inv {f : Name} {mk : UInt64 → Scalar}
    (wide : f = ``USize.toNat ∧ mk = Scalar.usize ∨ f = ``UInt64.toNat ∧ mk = Scalar.uint64)
    {vs : List Value} {s s' : State} {r : Value} (h : Prim f vs s s' r) :
    ∃ n : UInt64, n.toNat < bound ∧ vs = [.scalar (mk n)] ∧ s' = s ∧ r = .tagged n.toNat := by
  cases h with
  | usizeToNat small =>
    rcases wide with ⟨-, rfl⟩ | ⟨named, -⟩
    · exact ⟨_, small, rfl, rfl, rfl⟩
    · exact absurd named (by decide)
  | uint64ToNat small =>
    rcases wide with ⟨named, -⟩ | ⟨-, rfl⟩
    · exact absurd named (by decide)
    · exact ⟨_, small, rfl, rfl, rfl⟩
  | row call =>
    rcases wide with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact absurd (rowCall?_mem call) (by decide +kernel)
  | cAlias named ne _ =>
    rcases wide with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> (subst named; exact absurd (by decide +kernel) ne)
  | uintToNat named =>
    rcases wide with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
      exact absurd (ScalarKind.mem_narrowToNatNames named) (by decide +kernel)
  | uintOfNat named =>
    rcases wide with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
      exact absurd (ScalarKind.ofNatName_mem named) (by decide +kernel)
  | intOfInt named =>
    rcases wide with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
      exact absurd (ScalarKind.ofIntName_mem named) (by decide +kernel)
  | uintOfBitVec named =>
    rcases wide with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
      exact absurd (ScalarKind.ofBitVecName_mem named) (by decide +kernel)
  | intArith =>
    rcases wide with ⟨named, -⟩ | ⟨named, -⟩ <;>
      exact absurd named.symm (IntOp.name_ne (by decide +kernel))
  | _ => rcases wide with ⟨named, -⟩ | ⟨named, -⟩ <;> exact absurd named (by decide)

/-- A primitive step of `USize.toNat` is the step `usizeToNat`: on one word `n` with
`n.toNat < bound`, it keeps the state and returns the tagged `Nat` `n.toNat`. -/
theorem Prim.usizeToNat_inv {vs : List Value} {s s' : State} {r : Value}
    (h : Prim ``USize.toNat vs s s' r) :
    ∃ n : UInt64, n.toNat < bound ∧ vs = [.scalar (.usize n)] ∧ s' = s ∧ r = .tagged n.toNat :=
  Prim.wideToNat_inv (.inl ⟨rfl, rfl⟩) h

/-- **A primitive step of `UInt64.toNat` is the step `uint64ToNat`.** Every primitive step of
`UInt64.toNat` is on one unboxed `uint64` word `n` with `n.toNat < bound`, keeps the state and
returns `.tagged n.toNat`: the other constructors name another function (`row`, `uintToNat`: no
header row and no narrow conversion has the name `UInt64.toNat`; `cAlias`: the name is its own
canonical name). -/
theorem Prim.uint64ToNat_inv {vs : List Value} {s s' : State} {r : Value}
    (h : Prim ``UInt64.toNat vs s s' r) :
    ∃ n : UInt64, n.toNat < bound ∧ vs = [.scalar (.uint64 n)] ∧ s' = s ∧ r = .tagged n.toNat :=
  Prim.wideToNat_inv (.inr ⟨rfl, rfl⟩) h

attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesDecEq CertiLean.EmitC.Utf8.Name.bytesBEq in
/-- **A primitive step of a narrow `toNat` extern is the step `uintToNat`.** For a kind `kind`
with the `toNat` extern `name` (`ScalarKind.narrowToNat?`: `UInt8.toNat`, `UInt16.toNat`,
`UInt32.toNat`), every primitive step of `name` is on one unboxed scalar with a word `w` of that
kind (`ScalarKind.word?`); it keeps the state and returns the tagged `Nat` `kind.wordToNat w`.
The premises are `named` and the step `h`; there is no additional small-Nat-bound premise on the
word. -/
theorem Prim.uintToNat_inv {kind : ScalarKind} {name : Name}
    (named : kind.narrowToNat? = some name) {vs : List Value} {s s' : State} {r : Value}
    (h : Prim name vs s s' r) :
    ∃ (scalar : Scalar) (w : kind.Word), vs = [.scalar scalar] ∧ kind.word? scalar = some w ∧
      s' = s ∧ r = .tagged (kind.wordToNat w) := by
  have facts := narrowToNatNames_facts _ (ScalarKind.mem_narrowToNatNames named)
  cases h with
  | uintToNat named' word =>
    obtain ⟨rfl⟩ := ScalarKind.narrowToNat?_inj named' named
    exact ⟨_, _, rfl, word, rfl, rfl⟩
  | row call => exact absurd (rowCall?_mem call) facts.2.2
  | cAlias canonicalNamed ne _ => exact absurd (facts.2.1.symm.trans canonicalNamed) ne
  | uintOfNat ofNamed =>
    exact absurd (ScalarKind.mem_narrowToNatNames named)
      (ofNatNames_facts _ (ScalarKind.ofNatName_mem ofNamed)).2.2.2
  | intOfInt ofNamed =>
    exact absurd (ScalarKind.mem_narrowToNatNames named)
      (ofIntNames_facts _ (ScalarKind.ofIntName_mem ofNamed)).2.2.2.1
  | uintOfBitVec ofNamed =>
    exact absurd (ScalarKind.mem_narrowToNatNames named)
      (ofBitVecNames_facts _ (ScalarKind.ofBitVecName_mem ofNamed)).2.2.2.1
  | intArith =>
    exact absurd (ScalarKind.mem_narrowToNatNames named) (IntOp.facts ‹IntOp›).2.2.2.1
  | _ => exact absurd (ScalarKind.mem_narrowToNatNames named) (by decide +kernel)

/-- **A primitive step of an `ofNat` extern is the step `uintOfNat`.** For a kind `kind` and a
signedness `signed` with the `ofNat` extern `name` (`ScalarKind.ofNatName`: `UInt8.ofNat`, …,
`USize.ofNat`, `Int8.ofNat`, …, `ISize.ofNat`), every
primitive step of `name` is on one tagged `Nat` `n` with `n < bound`; it keeps the state and
returns the unboxed word `kind.ofNatWord n` (`n` modulo the width of the kind). -/
theorem Prim.uintOfNat_inv {kind : ScalarKind} {signed : Bool} {name : Name}
    (named : kind.ofNatName signed = name) {vs : List Value} {s s' : State} {r : Value}
    (h : Prim name vs s s' r) :
    ∃ n : Nat, n < bound ∧ vs = [.tagged n] ∧ s' = s ∧
      r = .scalar (kind.scalar (kind.ofNatWord n)) := by
  have facts := ofNatNames_facts _ (ScalarKind.ofNatName_mem named)
  cases h with
  | uintOfNat named' small =>
    obtain ⟨rfl, rfl⟩ := ScalarKind.ofNatName_inj (named'.trans named.symm)
    exact ⟨_, small, rfl, rfl, rfl⟩
  | row call => exact absurd (rowCall?_mem call) facts.2.2.1
  | cAlias canonicalNamed ne _ => exact absurd (facts.2.1.symm.trans canonicalNamed) ne
  | uintToNat narrowNamed =>
    exact absurd (ScalarKind.mem_narrowToNatNames narrowNamed) facts.2.2.2
  | intOfInt intNamed =>
    exact absurd (ScalarKind.ofNatName_mem named)
      (ofIntNames_facts _ (ScalarKind.ofIntName_mem intNamed)).2.2.2.2
  | uintOfBitVec bitVecNamed =>
    exact absurd (ScalarKind.ofNatName_mem named)
      (ofBitVecNames_facts _ (ScalarKind.ofBitVecName_mem bitVecNamed)).2.2.2.2.1
  | intArith => exact absurd (ScalarKind.ofNatName_mem named) (IntOp.facts ‹IntOp›).2.2.2.2.1
  | _ => exact absurd (ScalarKind.ofNatName_mem named) (by decide +kernel)

/-- **A primitive step of an `ofInt` extern is the step `intOfInt`.** For a kind `kind` with the
`ofInt` extern `name` (`ScalarKind.ofIntName`: `Int8.ofInt`, …, `ISize.ofInt`), every primitive
step of `name` is on one small `Int` `i` (`IntSmall`) tagged with its payload (`intPayload`); it
keeps the state and returns the unboxed word `kind.ofIntWord i` (`i` modulo the width of the
kind). -/
theorem Prim.intOfInt_inv {kind : ScalarKind} {name : Name}
    (named : kind.ofIntName = name) {vs : List Value} {s s' : State} {r : Value}
    (h : Prim name vs s s' r) :
    ∃ i : Int, IntSmall i ∧ vs = [.tagged (intPayload i)] ∧ s' = s ∧
      r = .scalar (kind.scalar (kind.ofIntWord i)) := by
  have facts := ofIntNames_facts _ (ScalarKind.ofIntName_mem named)
  cases h with
  | intOfInt named' small =>
    obtain rfl := ScalarKind.ofIntName_inj (named'.trans named.symm)
    exact ⟨_, small, rfl, rfl, rfl⟩
  | row call => exact absurd (rowCall?_mem call) facts.2.2.1
  | cAlias canonicalNamed ne _ => exact absurd (facts.2.1.symm.trans canonicalNamed) ne
  | uintToNat narrowNamed =>
    exact absurd (ScalarKind.mem_narrowToNatNames narrowNamed) facts.2.2.2.1
  | uintOfNat ofNamed => exact absurd (ScalarKind.ofNatName_mem ofNamed) facts.2.2.2.2
  | uintOfBitVec bitVecNamed =>
    exact absurd (ScalarKind.ofIntName_mem named)
      (ofBitVecNames_facts _ (ScalarKind.ofBitVecName_mem bitVecNamed)).2.2.2.2.2
  | intArith => exact absurd (ScalarKind.ofIntName_mem named) (IntOp.facts ‹IntOp›).2.2.2.2.2.1
  | _ => exact absurd (ScalarKind.ofIntName_mem named) (by decide +kernel)

/-- The step `intOfInt` on a tagged payload `p < 2 ^ 32`: the payload of the small `Int`
`intOfPayload p` (`intPayload_intOfPayload`), whose word is `kind.ofIntWord (intOfPayload p)`. -/
theorem Prim.intOfInt_tagged {s : State} {kind : ScalarKind} {name : Name} {p : Nat}
    (named : kind.ofIntName = name) (small : p < 2 ^ 32) :
    Prim name [.tagged p] s s (.scalar (kind.scalar (kind.ofIntWord (intOfPayload p)))) := by
  obtain ⟨small, payload⟩ := intPayload_intOfPayload small
  have step := Prim.intOfInt (s := s) named small
  rwa [payload] at step

/-- **A primitive step of an `ofBitVec` extern is the step `uintOfBitVec`.** For a kind `kind`
with the `ofBitVec` extern `name` (`ScalarKind.ofBitVecName`: `UInt8.ofBitVec`, …,
`USize.ofBitVec`), every primitive step of `name` is on one tagged `Nat` `n` with `n < bound`; it
keeps the state and returns the unboxed word `kind.ofNatWord n`, the result of the step
`uintOfNat` of the unsigned `ofNat` extern of the kind. -/
theorem Prim.uintOfBitVec_inv {kind : ScalarKind} {name : Name}
    (named : kind.ofBitVecName = name) {vs : List Value} {s s' : State} {r : Value}
    (h : Prim name vs s s' r) :
    ∃ n : Nat, n < bound ∧ vs = [.tagged n] ∧ s' = s ∧
      r = .scalar (kind.scalar (kind.ofNatWord n)) := by
  have facts := ofBitVecNames_facts _ (ScalarKind.ofBitVecName_mem named)
  cases h with
  | uintOfBitVec named' small =>
    obtain rfl := ScalarKind.ofBitVecName_inj (named'.trans named.symm)
    exact ⟨_, small, rfl, rfl, rfl⟩
  | row call => exact absurd (rowCall?_mem call) facts.2.2.1
  | cAlias canonicalNamed ne _ => exact absurd (facts.2.1.symm.trans canonicalNamed) ne
  | uintToNat narrowNamed =>
    exact absurd (ScalarKind.mem_narrowToNatNames narrowNamed) facts.2.2.2.1
  | uintOfNat ofNamed => exact absurd (ScalarKind.ofNatName_mem ofNamed) facts.2.2.2.2.1
  | intOfInt intNamed => exact absurd (ScalarKind.ofIntName_mem intNamed) facts.2.2.2.2.2
  | intArith =>
    exact absurd (ScalarKind.ofBitVecName_mem named) (IntOp.facts ‹IntOp›).2.2.2.2.2.2
  | _ => exact absurd (ScalarKind.ofBitVecName_mem named) (by decide +kernel)

/-- **A primitive step of an `Int` arithmetic extern is the step `intArith`.** For every operation
`op` of `IntOp`, every primitive step of `op.name` is on values that represent `Int`s `is`
(`IntReps`) on which `op.eval` is some `i`, and its state and value are the `IntOp.Result` of
`i`: the other constructors name another function (`intOpNames_facts`). -/
theorem Prim.intArith_inv {op : IntOp} {vs : List Value} {s s' : State} {r : Value}
    (h : Prim op.name vs s s' r) :
    ∃ is i, IntReps s is vs ∧ op.eval is = some i ∧ op.Result vs s i s' r := by
  have facts := op.facts
  generalize hg : op.name = g at h
  cases h with
  | intArith reps eval hr =>
    obtain rfl := IntOp.name_inj hg
    exact ⟨_, _, reps, eval, hr⟩
  | row call => subst hg; exact absurd (rowCall?_mem call) facts.2.2.1
  | cAlias named ne _ => subst hg; exact absurd (facts.2.1.symm.trans named) ne
  | uintToNat named =>
    subst hg; exact absurd (ScalarKind.mem_narrowToNatNames named) facts.2.2.2.1
  | uintOfNat named => subst hg; exact absurd (ScalarKind.ofNatName_mem named) facts.2.2.2.2.1
  | intOfInt named => subst hg; exact absurd (ScalarKind.ofIntName_mem named) facts.2.2.2.2.2.1
  | uintOfBitVec named =>
    subst hg; exact absurd (ScalarKind.ofBitVecName_mem named) facts.2.2.2.2.2.2
  | _ => exact absurd hg.symm (IntOp.name_ne (by decide +kernel))

/-- A `getObjTagNat` step reads the second argument, ignores the first and keeps the state. -/
theorem Prim.objTagNat_inv {arguments : List Value} {state finalState : State} {result : Value}
    (step : Prim ``getObjTagNat arguments state finalState result) :
    ∃ erased value tag, arguments = [erased, value] ∧ finalState = state ∧
      objectTag? state value = some tag ∧ result = .tagged tag := by
  have notExtern : ``getObjTagNat ∉ externNames := by decide +kernel
  generalize named : ``getObjTagNat = name at step
  cases step with
  | objTagNat read => exact ⟨_, _, _, rfl, rfl, read, rfl⟩
  | row call => subst named; exact absurd (rowCall?_mem call) (by decide +kernel)
  | cAlias canon different _ =>
    subst named; exact absurd ((eq_or_mem_of_canonical canon).resolve_left different) notExtern
  | uintToNat kind =>
    subst named; exact absurd (narrowToNatNames_facts _ (ScalarKind.mem_narrowToNatNames kind)).1 notExtern
  | uintOfNat kind =>
    subst named; exact absurd (ofNatNames_facts _ (ScalarKind.ofNatName_mem kind)).1 notExtern
  | intOfInt kind =>
    subst named; exact absurd (ofIntNames_facts _ (ScalarKind.ofIntName_mem kind)).1 notExtern
  | uintOfBitVec kind =>
    subst named; exact absurd (ofBitVecNames_facts _ (ScalarKind.ofBitVecName_mem kind)).1 notExtern
  | intArith => exact absurd named (IntOp.name_ne (by decide +kernel))
  | _ => exact absurd named (by decide)

/-- The externs are deterministic: two calls of one extern on the same arguments from the same
state end in the same state with the same result. -/
theorem Prim.det : CallRel.Det prim := by
  intro f vs s s₁ r₁ s₂ r₂ h₁ h₂
  have h₂' : Prim f vs s s₂ r₂ := h₂
  generalize hg : f = g at h₂
  induction h₁ generalizing g s₂ r₂ with
  | cAlias named ne _ ih =>
    apply ih <;> first | exact h₂'.of_canonical named ne | rfl
  | row call =>
    obtain ⟨rfl, rfl⟩ := h₂'.of_rowCall? call
    exact ⟨rfl, rfl⟩
  | objTagNat read =>
    obtain ⟨_, _, _, same, rfl, otherRead, rfl⟩ := h₂'.objTagNat_inv
    cases same
    exact ⟨rfl, congrArg Value.tagged (Option.some.inj (read.symm.trans otherRead))⟩
  | natAdd ha hb hr | natSub ha hb hr | natMul ha hb hr =>
    cases h₂ <;> first
      | exact absurd hg (by decide)
      | exact absurd hg (IntOp.name_ne (by decide +kernel))
      | (rename_i ha' hb' hr'
         obtain rfl := ha.unique ha'
         obtain rfl := hb.unique hb'
         exact hr.deterministic hr')
      | (rename_i call
         subst hg
         exact absurd (rowCall?_mem call) (by decide +kernel))
      | (rename_i named ne _
         subst hg named
         exact absurd (by decide +kernel) ne)
      | (subst hg
         exact absurd (ScalarKind.mem_narrowToNatNames ‹ScalarKind.narrowToNat? _ = some _›)
           (by decide +kernel))
      | (subst hg
         exact absurd (ScalarKind.ofNatName_mem ‹ScalarKind.ofNatName _ _ = _›) (by decide +kernel))
      | (subst hg
         exact absurd (ScalarKind.ofIntName_mem ‹ScalarKind.ofIntName _ = _›) (by decide +kernel))
      | (subst hg
         exact absurd (ScalarKind.ofBitVecName_mem ‹ScalarKind.ofBitVecName _ = _›)
           (by decide +kernel))
  | natDecEq ha hb | natDecLt ha hb | natDecLe ha hb | intDecEq ha hb | intDecLt ha hb
  | intDecLe ha hb =>
    cases h₂ <;> first
      | exact absurd hg (by decide)
      | exact absurd hg (IntOp.name_ne (by decide +kernel))
      | (rename_i ha' hb'
         obtain rfl := ha.unique ha'
         obtain rfl := hb.unique hb'
         exact ⟨rfl, rfl⟩)
      | (rename_i call
         subst hg
         exact absurd (rowCall?_mem call) (by decide +kernel))
      | (rename_i named ne _
         subst hg named
         exact absurd (by decide +kernel) ne)
      | (subst hg
         exact absurd (ScalarKind.mem_narrowToNatNames ‹ScalarKind.narrowToNat? _ = some _›)
           (by decide +kernel))
      | (subst hg
         exact absurd (ScalarKind.ofNatName_mem ‹ScalarKind.ofNatName _ _ = _›) (by decide +kernel))
      | (subst hg
         exact absurd (ScalarKind.ofIntName_mem ‹ScalarKind.ofIntName _ = _›) (by decide +kernel))
      | (subst hg
         exact absurd (ScalarKind.ofBitVecName_mem ‹ScalarKind.ofBitVecName _ = _›)
           (by decide +kernel))
  | intOfNat ha hr =>
    cases h₂ <;> first
      | exact absurd hg (by decide)
      | exact absurd hg (IntOp.name_ne (by decide +kernel))
      | (rename_i ha' hr'
         obtain rfl := ha.unique ha'
         exact hr.unique hr')
      | (rename_i call
         subst hg
         exact absurd (rowCall?_mem call) (by decide +kernel))
      | (rename_i named ne _
         subst hg named
         exact absurd (by decide +kernel) ne)
      | (subst hg
         exact absurd (ScalarKind.mem_narrowToNatNames ‹ScalarKind.narrowToNat? _ = some _›)
           (by decide +kernel))
      | (subst hg
         exact absurd (ScalarKind.ofNatName_mem ‹ScalarKind.ofNatName _ _ = _›) (by decide +kernel))
      | (subst hg
         exact absurd (ScalarKind.ofIntName_mem ‹ScalarKind.ofIntName _ = _›) (by decide +kernel))
      | (subst hg
         exact absurd (ScalarKind.ofBitVecName_mem ‹ScalarKind.ofBitVecName _ = _›)
           (by decide +kernel))
  | usizeToNat | uint64ToNat =>
    cases h₂ <;> first
      | exact absurd hg (by decide)
      | exact absurd hg (IntOp.name_ne (by decide +kernel))
      | exact ⟨rfl, rfl⟩
      | (rename_i call
         subst hg
         exact absurd (rowCall?_mem call) (by decide +kernel))
      | (rename_i named ne _
         subst hg named
         exact absurd (by decide +kernel) ne)
      | (subst hg
         exact absurd (ScalarKind.mem_narrowToNatNames ‹ScalarKind.narrowToNat? _ = some _›)
           (by decide +kernel))
      | (subst hg
         exact absurd (ScalarKind.ofNatName_mem ‹ScalarKind.ofNatName _ _ = _›) (by decide +kernel))
      | (subst hg
         exact absurd (ScalarKind.ofIntName_mem ‹ScalarKind.ofIntName _ = _›) (by decide +kernel))
      | (subst hg
         exact absurd (ScalarKind.ofBitVecName_mem ‹ScalarKind.ofBitVecName _ = _›)
           (by decide +kernel))
  | uintToNat named word =>
    obtain ⟨_, _, same, word', rfl, rfl⟩ := Prim.uintToNat_inv named h₂'
    obtain rfl := Value.scalar.inj (List.cons.inj same).1
    obtain rfl := Option.some.inj (word.symm.trans word')
    exact ⟨rfl, rfl⟩
  | uintOfNat named _ =>
    obtain ⟨_, _, same, rfl, rfl⟩ := Prim.uintOfNat_inv named h₂'
    obtain rfl := Value.tagged.inj (List.cons.inj same).1
    exact ⟨rfl, rfl⟩
  | intOfInt named small =>
    obtain ⟨_, small', same, rfl, rfl⟩ := Prim.intOfInt_inv named h₂'
    obtain rfl := (intOfPayload_intPayload small).symm.trans
      ((congrArg intOfPayload (Value.tagged.inj (List.cons.inj same).1)).trans
        (intOfPayload_intPayload small'))
    exact ⟨rfl, rfl⟩
  | uintOfBitVec named _ =>
    obtain ⟨_, _, same, rfl, rfl⟩ := Prim.uintOfBitVec_inv named h₂'
    obtain rfl := Value.tagged.inj (List.cons.inj same).1
    exact ⟨rfl, rfl⟩
  | intArith reps eval hr =>
    obtain ⟨_, _, reps', eval', hr'⟩ := Prim.intArith_inv h₂'
    obtain rfl := reps.unique reps'
    obtain rfl := Option.some.inj (eval.symm.trans eval')
    exact hr.unique hr'
  | natDiv ha hb hr | natLand ha hb hr | natLor ha hb hr | natXor ha hb hr
    | natShiftRight ha hb _ hr =>
    cases h₂ <;> first
      | exact absurd hg (by decide)
      | exact absurd hg (IntOp.name_ne (by decide +kernel))
      | (rename_i ha' hb' hr'
         obtain rfl := ha.unique ha'
         obtain rfl := hb.unique hb'
         exact hr.deterministic hr')
      | (rename_i ha' hb' _ hr'
         obtain rfl := ha.unique ha'
         obtain rfl := hb.unique hb'
         exact hr.deterministic hr')
      | (rename_i call
         subst hg
         exact absurd (rowCall?_mem call) (by decide +kernel))
      | (rename_i named ne _
         subst hg named
         exact absurd (by decide +kernel) ne)
      | (subst hg
         exact absurd (ScalarKind.mem_narrowToNatNames ‹ScalarKind.narrowToNat? _ = some _›)
           (by decide +kernel))
      | (subst hg
         exact absurd (ScalarKind.ofNatName_mem ‹ScalarKind.ofNatName _ _ = _›) (by decide +kernel))
      | (subst hg
         exact absurd (ScalarKind.ofIntName_mem ‹ScalarKind.ofIntName _ = _›) (by decide +kernel))
      | (subst hg
         exact absurd (ScalarKind.ofBitVecName_mem ‹ScalarKind.ofBitVecName _ = _›)
           (by decide +kernel))
  | natMod ha hb hr =>
    cases h₂ <;> first
      | exact absurd hg (by decide)
      | exact absurd hg (IntOp.name_ne (by decide +kernel))
      | (rename_i ha' hb' hr'
         obtain rfl := ha.unique ha'
         obtain rfl := hb.unique hb'
         exact hr.unique hr')
      | (rename_i call
         subst hg
         exact absurd (rowCall?_mem call) (by decide +kernel))
      | (rename_i named ne _
         subst hg named
         exact absurd (by decide +kernel) ne)
      | (subst hg
         exact absurd (ScalarKind.mem_narrowToNatNames ‹ScalarKind.narrowToNat? _ = some _›)
           (by decide +kernel))
      | (subst hg
         exact absurd (ScalarKind.ofNatName_mem ‹ScalarKind.ofNatName _ _ = _›) (by decide +kernel))
      | (subst hg
         exact absurd (ScalarKind.ofIntName_mem ‹ScalarKind.ofIntName _ = _›) (by decide +kernel))
      | (subst hg
         exact absurd (ScalarKind.ofBitVecName_mem ‹ScalarKind.ofBitVecName _ = _›)
           (by decide +kernel))
  | intNatAbs ha hk hr =>
    cases h₂ <;> first
      | exact absurd hg (by decide)
      | exact absurd hg (IntOp.name_ne (by decide +kernel))
      | (rename_i ha' hk' hr'
         obtain rfl := ha.unique ha'
         obtain rfl := hk.unique hk'
         exact hr.deterministic hr')
      | (rename_i call
         subst hg
         exact absurd (rowCall?_mem call) (by decide +kernel))
      | (rename_i named ne _
         subst hg named
         exact absurd (by decide +kernel) ne)
      | (subst hg
         exact absurd (ScalarKind.mem_narrowToNatNames ‹ScalarKind.narrowToNat? _ = some _›)
           (by decide +kernel))
      | (subst hg
         exact absurd (ScalarKind.ofNatName_mem ‹ScalarKind.ofNatName _ _ = _›) (by decide +kernel))
      | (subst hg
         exact absurd (ScalarKind.ofIntName_mem ‹ScalarKind.ofIntName _ = _›) (by decide +kernel))
      | (subst hg
         exact absurd (ScalarKind.ofBitVecName_mem ‹ScalarKind.ofBitVecName _ = _›)
           (by decide +kernel))

/-- Literal evaluation of the 64-bit runtime is deterministic. -/
theorem literal_det : LiteralDet rt := fun _ _ _ _ _ _ h₁ h₂ =>
  LiteralEvaluation.deterministic h₁ h₂

/-- The closed relation of a program accepted by the guard is deterministic on the concrete
model: two closed calls of `f` on `vs` from `s` end in the same state with the same result. -/
theorem _root_.CertiLean.Source.Program.det {P : Program} (hP : Guard.check P = true)
    {f : Name} {vs : List Value} {s s₁ s₂ : State} {r₁ r₂ : Value}
    (h₁ : closedCall P.decls prim enter leave f vs s s₁ r₁)
    (h₂ : closedCall P.decls prim enter leave f vs s s₂ r₂) : s₁ = s₂ ∧ r₁ = r₂ :=
  Program.closedCall_det hP Prim.det (fun _ _ _ _ _ h => Prim.mem_primNames h) literal_det
    _ _ _ _ _ _ _ h₁ h₂

/-- The common form of a `Nat`-valued contract. -/
theorem natResult_contract {f : Name} {vs : List Value} {s : State} (hs : Inv s) (n : Nat)
    (hp : ∀ s' r, LiteralEvaluation RuntimeLimits.lean64 (.nat n) s s' r → Prim f vs s s' r) :
    ∃ r s', prim f vs s s' r ∧ NatRep s' n r ∧ Grow s s' ∧ Inv s' ∧
      ∀ x, s'.read x = s.read x := by
  obtain ⟨s', v, h⟩ := natLiteral_exists s n
  exact ⟨v, s', hp _ _ h, natLiteral_frame hs h⟩

/-- `Nat.add` on represented arguments returns a representation of the sum. -/
theorem natAdd_contract {s : State} (hs : Inv s) {a b : Nat} {va vb : Value}
    (ha : NatRep s a va) (hb : NatRep s b vb) :
    ∃ r s', prim ``Nat.add [va, vb] s s' r ∧ NatRep s' (a + b) r ∧ Grow s s' ∧ Inv s' ∧
      ∀ x, s'.read x = s.read x :=
  natResult_contract hs _ fun _ _ h => .natAdd ha hb h

/-- `Nat.sub` on represented arguments returns a representation of the truncated difference. -/
theorem natSub_contract {s : State} (hs : Inv s) {a b : Nat} {va vb : Value}
    (ha : NatRep s a va) (hb : NatRep s b vb) :
    ∃ r s', prim ``Nat.sub [va, vb] s s' r ∧ NatRep s' (a - b) r ∧ Grow s s' ∧ Inv s' ∧
      ∀ x, s'.read x = s.read x :=
  natResult_contract hs _ fun _ _ h => .natSub ha hb h

/-- `Nat.mul` on represented arguments returns a representation of the product. -/
theorem natMul_contract {s : State} (hs : Inv s) {a b : Nat} {va vb : Value}
    (ha : NatRep s a va) (hb : NatRep s b vb) :
    ∃ r s', prim ``Nat.mul [va, vb] s s' r ∧ NatRep s' (a * b) r ∧ Grow s s' ∧ Inv s' ∧
      ∀ x, s'.read x = s.read x :=
  natResult_contract hs _ fun _ _ h => .natMul ha hb h

/-- **The `Int` arithmetic contract.** For every operation `op` of `IntOp`, on values that
represent `Int`s `is` on which `op.eval` is `i`, from a valid state, the extern `op.name` returns
a representation of `i`, grows the heap or increments the retained result (`IntOp.Result.frame`)
and keeps the invariant and the locals. -/
theorem intArith_contract {s : State} (hs : Inv s) {op : IntOp} {is : List Int} {i : Int}
    {vs : List Value} (reps : IntReps s is vs) (eval : op.eval is = some i) :
    ∃ r s', prim op.name vs s s' r ∧ IntRep s' i r ∧ (Grow s s' ∨ Increment r 1 true false s s') ∧
      Inv s' ∧ ∀ x, s'.read x = s.read x := by
  obtain ⟨s', r, hr⟩ := IntOp.Result.exists s reps eval
  exact ⟨r, s', .intArith reps eval hr, hr.frame hs reps eval⟩

/-- `Nat.decEq` on represented arguments returns `boolVal (decide (a = b))` and keeps the state. -/
theorem natDecEq_contract {s : State} {a b : Nat} {va vb : Value}
    (ha : NatRep s a va) (hb : NatRep s b vb) :
    prim ``Nat.decEq [va, vb] s s (boolVal (decide (a = b))) := .natDecEq ha hb

/-- `Nat.decLt` on represented arguments returns `boolVal (decide (a < b))` and keeps the state. -/
theorem natDecLt_contract {s : State} {a b : Nat} {va vb : Value}
    (ha : NatRep s a va) (hb : NatRep s b vb) :
    prim ``Nat.decLt [va, vb] s s (boolVal (decide (a < b))) := .natDecLt ha hb

/-- `Nat.decLe` on represented arguments returns `boolVal (decide (a ≤ b))` and keeps the state. -/
theorem natDecLe_contract {s : State} {a b : Nat} {va vb : Value}
    (ha : NatRep s a va) (hb : NatRep s b vb) :
    prim ``Nat.decLe [va, vb] s s (boolVal (decide (a ≤ b))) := .natDecLe ha hb

/-! ## Pinned certificates -/

/-- The root ABI of the emitted main: `lean_box(0)` for `()`, `boolVal` for the result. -/
def abi : RootABI rt where
  unit := .tagged 0
  bool := boolVal
  bool_inj _ _ h := boolVal_inj h

/-- The specification of a function `Nat → Nat` on represented `Nat`s. -/
def natSpec (f : Nat → Nat) : Spec rt where
  A := Nat
  B := Nat
  meaning := f
  args s n vs := ∃ v, vs = [v] ∧ NatRep s n v
  res s b r := NatRep s b r

/-- The specification of a function `Nat → Bool` on represented `Nat`s, with the result as
`boolVal`. -/
def natBoolSpec (f : Nat → Bool) : Spec rt where
  A := Nat
  B := Bool
  meaning := f
  args s n vs := ∃ v, vs = [v] ∧ NatRep s n v
  res _ b r := r = boolVal b

/-- The specification of a root's `_redArg` for `decide p`: the erased argument, the Boolean
`decide p` as `boolVal`. -/
def redArgSpec (p : Prop) [Decidable p] : Spec rt where
  A := Unit
  B := Bool
  meaning _ := decide p
  args _ _ vs := vs = [Value.erased]
  res _ b r := r = boolVal b

/-- The specification of a function `f : A → UInt32` whose argument `a` is passed as the values
`enc a` from a state `s` with `holds s a` (by default every state), with an unboxed `UInt32`
result. `holds` states what the caller's heap must contain for `enc a` to represent `a`. -/
def uint32Spec {A : Type} (enc : A → List Value) (f : A → UInt32)
    (holds : State → A → Prop := fun _ _ => True) : Spec rt where
  A := A
  B := UInt32
  meaning := f
  args s a vs := vs = enc a ∧ holds s a
  res _ b r := r = .scalar (.uint32 b)

/-- `uint32Spec enc f holds` for every name. -/
def uint32Specs {A : Type} (enc : A → List Value) (f : A → UInt32)
    (holds : State → A → Prop := fun _ _ => True) : Specs frame where
  spec _ := uint32Spec enc f holds
  res_grow _ _ _ _ _ _ h := h

/-- `Step` for `uint32Specs enc f holds` from the body alone: if, for every argument `a`, state
`s` with `holds s a` and `Inv s`, and call relation `R`, binding the parameters of `d` to `enc a`
in a fresh frame of `s` gives a state `s₀` from which the body returns `f a` in `withCall rt R`
with growth and the invariant, then `d` meets its specification under every program, primitive
set and rank. -/
theorem uint32_step {A : Type} {enc : A → List Value} {f : A → UInt32}
    {holds : State → A → Prop} {P : List (Decl .impure)}
    {rank : Key (uint32Specs enc f holds) → Key (uint32Specs enc f holds) → Prop}
    {d : Decl .impure} {body : Code .impure} (hval : d.value = .code body)
    (hbody : ∀ (a : A) (s : State), holds s a → Inv s → ∀ R : CallRel rt, ∃ s₀,
      bindParams rt d.params.toList (enc a) (enter s) = some s₀ ∧
      ∃ r s₁, Exec (withCall rt R) .empty s₀ body (.returned r s₁) ∧
        r = .scalar (.uint32 (f a)) ∧ Grow s₀ s₁ ∧ Inv s₁) :
    Step (uint32Specs enc f holds) P prim rank d := by
  intro body' hval' a vs s hargs hinv R _ _
  rw [hval] at hval'
  cases hval'
  obtain ⟨rfl, hholds⟩ := hargs
  exact hbody a s hholds hinv R

/-- A program of the one declaration `d`, whose body meets `uint32Spec enc f holds` with the
empty rank (it calls no declaration): from the state that binds the parameters of `d` to `enc a`
in a fresh frame of a valid state `s` with `holds s a`, the body runs in the closed model of
`[d]` and returns `f a`. -/
theorem uint32_source {A : Type} (enc : A → List Value) (f : A → UInt32)
    {holds : State → A → Prop} {d : Decl .impure} {body : Code .impure}
    (hval : d.value = .code body)
    (hstep : Step (uint32Specs enc f holds) [d] prim (fun _ _ => False) d) (a : A)
    {s s₀ : State} (hs : Inv s) (hholds : holds s a)
    (hentry : bindParams rt d.params.toList (enc a) (enter s) = some s₀) :
    ∃ r s₁, Exec (Runtime.model { prims with call := closedCall [d] prim enter leave }) .empty
      s₀ body (.returned r s₁) ∧ r = .scalar (.uint32 (f a)) := by
  obtain ⟨s₀', hb, r, s₁, he, hres⟩ :=
    adequacy_body (uint32Specs enc f holds) [d] prim (fun _ _ => False)
      ⟨fun a => ⟨a, fun _ h => h.elim⟩⟩
      (by intro d' hd'; simp only [List.mem_singleton] at hd'; subst hd'; exact ⟨_, hval⟩)
      (by intro d' hd'; simp only [List.mem_singleton] at hd'; subst hd'; exact hstep)
      d (List.mem_singleton_self d) body hval a (enc a) s ⟨rfl, hholds⟩ hs
  obtain rfl : s₀ = s₀' := Option.some.inj (hentry.symm.trans hb)
  exact ⟨r, s₁, he, hres⟩

/-- A top-half certificate for `p` on the concrete model: the frame, the primitives and the ABI
are `frame`, `prim` and `abi`; the recorded program `P` and its root are parameters. -/
structure Certificate (P : Program) (root : Decl .impure) (p : Prop) [Decidable p] where
  check : Check frame prim abi P root p

/-- The root of a certified program, called with `lean_box(0)` from the empty state, has a closed
run that returns `boolVal (decide p)`.

This is a statement about the recorded impure LCNF `P` in the source semantics, with the externs
read as `prim`. The equational agreement of that run with `decide p` comes from the
certificate's `Step` proofs; the guard contributes only structural well-formedness and fragment
membership. Nothing here is about the emitted C. -/
theorem Certificate.topHalf {P : Program} {root : Decl .impure} {p : Prop} [Decidable p]
    (C : Certificate P root p) :
    ∃ r s', closedCall P.decls prim enter leave root.name [.tagged 0] State.empty s' r ∧
      r = boolVal (decide p) :=
  C.check.root_returns State.empty inv_empty

/-- One observed closed run of the root of a certificate, from a valid state, that returned
`boolVal true` proves `p`. The root's other runs agree with the observed one by `Program.det`. -/
theorem Certificate.sound {P : Program} {root : Decl .impure} {p : Prop} [Decidable p]
    (C : Certificate P root p) (s : State) (hs : Inv s)
    (obs : ∃ s', closedCall P.decls prim enter leave root.name [.tagged 0] s s' (boolVal true)) :
    p := by
  obtain ⟨r, s', hcall, hr⟩ := C.check.root_returns s hs
  obtain ⟨s'', hobs⟩ := obs
  have h := (Program.det C.check.guard hcall hobs).2
  rw [hr] at h
  exact of_decide_eq_true (abi.bool_inj _ _ h)

end CertiLean.Source.Model
