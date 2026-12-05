(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The shift amount of a UIntN shift by UIntN.ofNat b, for the checked replacements of Lean's
   UInt64.ofBitVec_shiftRight, UInt32.ofBitVec_shiftRight and UInt32.ofBitVec_shiftLeft (Init/Data/UInt/Bitwise.lean
   :663, :661, :566, the same text at Lean 4.35 and 4.36), loaded once ("@alone" group $shift in lists.sh, after
   RootNat.v) before the first of them.  UIntN.shiftLeft and UIntN.shiftRight
   shift by (b mod N).toBitVec, whose value is, by definition (UIntN.mod, BitVec.umod, BitVec.ofNat),
   (b % 2 ^ N) % (N % 2 ^ N); Lean's proofs (by simp [Nat.mod_eq_of_lt hb]) compute N % 2 ^ N, so the import of
   check_sound's closure would compute 2 ^ 32 or 2 ^ 64 in the import's unary Nat.  One lemma
   for every width w: (b % 2 ^ w) % (w % 2 ^ w) = b for b < w, by RootNat.mod_small three times with w < 2 ^ w
   (Nat.pow_gt_lin_r in Rocq's nat) and b < w; 2 ^ w stays a power and is never computed. *)
From Stdlib Require Import Arith Lia.
Module ShiftAmount.
Lemma mod_width (b w : Nat) : (nat_of_Nat b < nat_of_Nat w)%nat ->
  RootNat.nMod (RootNat.nMod b (RootNat.nPow (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) w))
    (RootNat.nMod w (RootNat.nPow (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) w)) = b.
Proof.
  intros h.
  assert (hw : (nat_of_Nat w < nat_of_Nat (RootNat.nPow (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) w))%nat).
  { rewrite RootNat.of_pow, RootNat.ofnat_nat. cbn [nat_of_Nat]. apply Nat.pow_gt_lin_r. lia. }
  assert (hb : (nat_of_Nat b < nat_of_Nat (RootNat.nPow (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) w))%nat) by lia.
  rewrite (RootNat.mod_small w (RootNat.nPow (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) w) hw).
  rewrite (RootNat.mod_small b (RootNat.nPow (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) w) hb).
  exact (RootNat.mod_small b w h).
Qed.
End ShiftAmount.
