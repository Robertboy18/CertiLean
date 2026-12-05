(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement of Lean's UInt64.ofNat_uInt16ToNat (Init/Data/UInt/Lemmas.lean, Lean 4.35):
   UInt64.ofNat n.toNat = n.toUInt64 for every n : UInt16.  A theorem of check_sound's
   closure whose import times out at 30 s over CertBox.S002.  Lean's proof is UInt64.toNat.inj
   (by simp), whose simp proof uses UInt16.toNat_mod_uInt64Size, stated with the literal UInt64.size, so the kernel
   compares 2 ^ 64 with that literal (as UInt64.ofNat_uInt32ToNat, UInt64OfNatUInt32ToNat.v).
   This proof applies UInt64.toNat.inj and rewrites both sides with the closure's lemmas UInt64.toNat_ofNat' and
   UInt16.toNat_toUInt64; the remaining n.toNat % 2 ^ 64 is n.toNat by RootNat.mod_small, with n.toNat < 2 ^ 16 (the
   bound of the Fin of n's BitVec 16) and 2 ^ 16 <= 2 ^ 64 (Nat.pow_le_mono_r in Rocq's nat).  The powers stay powers:
   no closed equation is rewritten and no power is computed.  No premise is added. *)
From Stdlib Require Import Arith Lia.
Module UInt64OfNatUInt16ToNatM.
Local Abbreviation N n := (@OfNat_ofNat_inst1 Nat n (@instOfNatNat n)).
Abbreviation to_eq := RootEq.to_eq.
(* n.toNat < 2 ^ 64 in Rocq's nat, from the bound of n's Fin (2 ^ 16) *)
Lemma lt_size (n : UInt16) : (nat_of_Nat (UInt16_toNat n) < nat_of_Nat (RootNat.nPow (N 2%Nat) (N 64%Nat)))%nat.
Proof.
  assert (h : LT_lt_inst1 Nat instLTNat (UInt16_toNat n) (RootNat.nPow (N 2%Nat) (N 16%Nat)))
    by exact (LeanImport.Lean.isLt _ (BitVec_toFin _ (UInt16_toBitVec n))).
  apply RootNat.of_le in h.
  repeat first [ rewrite RootNat.ofnat_nat in h | rewrite RootNat.of_add in h | rewrite RootNat.of_pow in h
               | progress cbn [nat_of_Nat] in h ].
  rewrite RootNat.of_pow, !RootNat.ofnat_nat. cbn [nat_of_Nat].
  assert (h2 : (Nat.pow 2 16 <= Nat.pow 2 64)%nat) by (apply Nat.pow_le_mono_r; lia).
  lia.
Qed.
Definition UInt64OfNatUInt16ToNat_checked :
  (forall (v_n : UInt16), (@LeanImport.Lean.eq UInt64 (@UInt64_ofNat (@UInt16_toNat v_n)) (@UInt16_toUInt64 v_n))).
Proof.
  intros n.
  (* UInt64_toNat_inj names two Lean theorems: UInt64.toNat.inj, an implication, and UInt64.toNat_inj, an Iff; a
     split import binds it to the later one once they are in different files. refine, not apply, with either
     binding: with the Iff binding, an apply of the name goes through and the kernel rejects the proof at
     Qed ("Pattern-matching expression on an object of inductive type Iff has invalid information") *)
  first [ refine (UInt64_toNat_inj _ _ _) | refine (Iff_mp _ _ (UInt64_toNat_inj _ _) _) ].
  rewrite (to_eq _ _ _ (UInt64_toNat_ofNat' (UInt16_toNat n))).
  rewrite (to_eq _ _ _ (UInt16_toNat_toUInt64 n)).
  rewrite (RootNat.mod_small _ _ (lt_size n)).
  exact (LeanImport.Lean.eq_refl _).
Qed.
End UInt64OfNatUInt16ToNatM.
Register UInt64OfNatUInt16ToNatM.UInt64OfNatUInt16ToNat_checked as lean.UInt64_ofNat_uInt16ToNat.checked.
