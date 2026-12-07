/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Expr
import CertiLean.Memory.Store

/-!
# Assignment: our `assign` is CompCert4Lean's `assign_loc`

For every composite environment `env` of ours and `ce` of CompCert4Lean that agree
(`Composites.Agree env ce`), so in particular for every checked program `p` with
`Composites.Agree p.composites ce`, and for all agreeing memories (`Memory.Agrees memory m`):
if our `Memory.assign env t memory b o bf v` gives `memory'`, then CompCert4Lean's
`Clight.assign_loc ce (type t) m` at the translated block, offset, designator and value holds for
some `m'` that agrees with `memory'` (`assign`). The three cases are a store by value
(`Mem.storev`), a copy of bytes (`Mem.loadbytes` and `Mem.storebytes`, with the alignment and
overlap conditions, which are ours through `zOfInt`), and a bitfield (`store_bitfield`, whose
inserted word is ours by `bitfield_insert`). The direction is forward only: where our assignment
fails, nothing is claimed.

Function entry and the freeing of the locals are in `CertiLean.Assign.Entry`.
-/

namespace CertiLean.Assign

open LeanCodegen.CompCert.V318 LeanCodegen.CompCert.V318.Concrete
open CompCert4Lean.Cfrontend CompCert4Lean.Lib CompCert4Lean.Lib.Maps
open CompCert4Lean.Common.Memory
open CompCert4Lean.Foundation.Numbers.Rocq.Coq (Z zOfInt intOfZ intOfZ_zOfInt zOfInt_intOfZ)
open CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt (Z.of_nat Z.le Z.lt Z.gt Z.add Z.sub
  Z.divide)
open CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.Zpower (two_p two_power_nat)
open Translate (ident type int32)
open Values (val)

/-- For every position `p ≥ 0` and width `w ≥ 0` with `p + w ≤ 32`, every carrier size and all
carrier and inserted words `c` and `x`, `Int.bitfield_insert` at the first bit of the field
(the position, as x86-64 is little-endian) of the words of `c` and `x` is the word of our
`Memory.insertBitfield p w c x`. -/
theorem bitfield_insert (s : Clight.IntSize) {p w : Int} (hp : 0 ≤ p) (hw : 0 ≤ w)
    (hpw : p + w ≤ 32) (c x : UInt32) :
    Integers.Int.bitfield_insert (Cop.first_bit (Translate.intsize s) (zOfInt p) (zOfInt w))
        (zOfInt w) (int32 c) (int32 x) = int32 (Memory.insertBitfield p w c x) := by
  obtain ⟨n, rfl⟩ : ∃ n : Nat, w = (n : Int) := ⟨w.toNat, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k : Nat, p = (k : Int) := ⟨p.toNat, by omega⟩
  have hk : (BitVec.ofNat 32 k).toNat = k := by
    rw [BitVec.toNat_ofNat]
    omega
  have shl : ∀ a : BitVec 32, Words.word (FixedWidth.shiftLeft a k) =
      Integers.WordCore.shl (Words.word a) (Integers.WordCore.repr 32 (Z.of_nat k)) := by
    intro a
    have e := Words.word_shl a (BitVec.ofNat 32 k)
    rw [hk, Words.word_ofNat] at e
    exact e
  have mask : Z.sub (two_p (zOfInt (n : Int))) (zOfInt 1) =
      Z.of_nat (2 ^ n - 1) := by
    show Z.sub (two_power_nat n) (zOfInt 1) = _
    rw [Words.zOfInt_pow, Words.zOfInt_sub]
    show zOfInt _ = zOfInt ((2 ^ n - 1 : Nat) : Int)
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [Int.natCast_sub this]
    simp
  unfold Memory.insertBitfield
  simp only [Int.toNat_natCast]
  show Integers.WordCore.bitfield_insert (bits := 32) (zOfInt (k : Int)) (zOfInt (n : Int))
      (Words.word c.toBitVec) (Words.word x.toBitVec) = Words.word _
  unfold Integers.WordCore.bitfield_insert
  rw [Words.word_or, Words.word_and, Words.word_not, shl, shl, Words.word_zero_ext,
    Words.word_ofNat, ← mask]
  rfl

/-- Our alignment test of a block copy of `n` bytes at offset `x` (no bytes, or `x` a multiple of
`a`) gives CompCert4Lean's (`a` divides `x` when `n > 0`). -/
private theorem divides {n a x : Int} (h : n ≤ 0 ∨ x % a = 0) :
    Z.gt (zOfInt n) (zOfInt 0) → Z.divide (zOfInt a) (zOfInt x) := fun hg =>
  h.elim (fun hn => absurd ((Words.lt_iff (a := 0)).mp hg) (by omega)) fun hx =>
    ⟨zOfInt (x / a), by
      show zOfInt x = zOfInt (intOfZ (zOfInt a) * intOfZ (zOfInt (x / a)))
      rw [intOfZ_zOfInt, intOfZ_zOfInt, Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hx)]⟩

variable {env : CompositeEnvironment} {ce : Ctypes.composite_env} {memory memory' : Memory.State}
  {m : Mem.mem}

/-- **Assignment agrees.** For all agreeing composite environments and memories, and every type
`t`, block `b`, offset `o`, designator `bf` and value `v` (so for all programs): if our
`Memory.assign env t memory b o bf v` gives `memory'`, then `Clight.assign_loc ce (type t) m`
at `ident b`, the word of `o`, the translated designator and `val v` gives some `m'` that agrees
with `memory'`. -/
theorem assign (hc : Composites.Agree env ce) (h : CertiLean.Memory.Agrees memory m)
    {t : Clight.CType} {b : Block} {o : Offset} {bf : Bitfield} {v : Value}
    (ha : Memory.assign env t memory b o bf v memory') :
    ∃ m', Clight.assign_loc ce (type t) m (ident b) (Integers.Ptrofs.repr (Z.of_nat o.toNat))
      (Composites.bitfield bf) (val v) m' ∧ CertiLean.Memory.Agrees memory' m' := by
  unfold Memory.assign Memory.assignLocation at ha
  cases bf with
  | full =>
    have hm := Composites.access_mode t
    cases k : accessMode t with
    | byValue c =>
      rw [k] at ha hm
      obtain ⟨m', hs, a⟩ := CertiLean.Memory.storev h ha
      exact ⟨m', .assign_loc_value _ _ _ hm hs, a⟩
    | byCopy =>
      rw [k] at ha hm
      cases v with
      | pointer sb so =>
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Memory.copyAligned,
          Memory.sameOrDisjoint, Int.ofNat_eq_natCast] at ha
        split at ha
        next hcond =>
          split at ha
          next cells hl =>
            obtain ⟨hal, hsep⟩ := hcond
            obtain ⟨m', hs, a⟩ := CertiLean.Memory.storebytes h ha
            have hlb := CertiLean.Memory.loadbytes h sb (so.toNat : Int) (sizeOf env t)
            rw [hl] at hlb
            refine ⟨m', .assign_loc_copy _ _ (cells.map Memory.memval) _ hm ?_ ?_ ?_ ?_ ?_, a⟩
            · rw [Composites.sizeof hc, Composites.alignof_blockcopy hc, Cast.unsigned_offset]
              exact divides (hal.imp_right And.left)
            · rw [Composites.sizeof hc, Composites.alignof_blockcopy hc, Cast.unsigned_offset]
              exact divides (hal.imp_right And.right)
            · rw [Composites.sizeof hc, Cast.unsigned_offset, Cast.unsigned_offset]
              rcases hsep with hb | he | hl | hr
              · exact .inl fun e => hb (Values.ident_injective e)
              · exact .inr (.inl (congrArg zOfInt he))
              · refine .inr (.inr (.inl ?_))
                show Z.le (Z.add _ _) _
                rw [Words.zOfInt_add]
                exact Words.le_iff.mpr hl
              · refine .inr (.inr (.inr ?_))
                show Z.le (Z.add _ _) _
                rw [Words.zOfInt_add]
                exact Words.le_iff.mpr hr
            · rw [Composites.sizeof hc, Cast.unsigned_offset]
              exact hlb
            · rw [Cast.unsigned_offset]
              exact hs
          next => cases ha
        next => cases ha
      | _ => cases ha
    | byReference => rw [k] at ha; cases ha
    | byNothing => rw [k] at ha; cases ha
  | bits size sg pos width =>
    cases t <;> cases v <;> simp only [reduceCtorEq] at ha
    rename_i vs vg a inserted
    split at ha
    next hcond =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨hr, rfl⟩, rfl⟩ := hcond
      split at ha
      next carrier hl =>
        obtain ⟨hp, hw, hcw, hsg⟩ := Expr.bitfield_conditions sg hr
        have hr' := hr
        simp only [Memory.bitfieldRangeValid, decide_eq_true_eq] at hr'
        have hpw : pos + width ≤ 32 := by
          cases vs <;> simp only [Memory.bitfieldCarrierWidth] at hr' <;> omega
        obtain ⟨m', hs, a'⟩ := CertiLean.Memory.storev h ha
        have hl' := CertiLean.Memory.loadv h hl
        rw [Expr.chunk_for_carrier] at hl' hs
        have hs' : Mem.storev (Cop.chunk_for_carrier (Translate.intsize vs)) m
            (val (.pointer b o)) (.Vint (Integers.Int.bitfield_insert
              (Cop.first_bit (Translate.intsize vs) (zOfInt pos) (zOfInt width)) (zOfInt width)
              (int32 carrier) (int32 inserted))) = some m' := by
          rw [bitfield_insert vs hr'.1 (Int.le_of_lt hr'.2.1) hpw carrier inserted]
          exact hs
        exact ⟨m', .assign_loc_bitfield _ _ _ _ _ _ _
          (.store_bitfield_intro _ _ _ _ _ _ _ _ _ _ _ hp hw hcw hsg hl' hs'), a'⟩
      next => cases ha
    next => cases ha

end CertiLean.Assign
