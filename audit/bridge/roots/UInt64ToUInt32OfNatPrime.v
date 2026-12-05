(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement of Lean's UInt64.toUInt32_ofNat' (Init/Data/UInt/Lemmas.lean, Lean 4.35):
   (UInt64.ofNat n).toUInt32 = UInt32.ofNat n for every n : Nat.  It is a theorem of
   check_sound's closure whose import times out at 30 s over CertBox.S002.  Lean's proof is
   UInt32.toNat.inj (by simp), whose simp proof decides 2 ^ 32 ∣ 2 ^ 64 by evaluating 2 ^ 64 % 2 ^ 32 = 0
   (Nat.dvd_eq_true_of_mod_eq_zero with eagerReduce), which the import does not finish in 30 s.  This proof
   applies UInt32.toNat.inj and rewrites both sides with the closure's lemmas UInt64.toNat_toUInt32,
   UInt64.toNat_ofNat' and UInt32.toNat_ofNat' to n % 2 ^ 64 % 2 ^ 32 and n % 2 ^ 32, equal by Lean's
   Nat.mod_mod_of_dvd with 2 ^ 32 ∣ 2 ^ 64 from Nat.pow_dvd_pow at 32 <= 64: the powers stay powers, no closed
   equation is rewritten and no power is computed.  No premise is added. *)
From Stdlib Require Import Arith Lia.
Module UInt64ToUInt32OfNatPrimeM.
Local Abbreviation N n := (@OfNat_ofNat_inst1 Nat n (@instOfNatNat n)).
Abbreviation to_eq := RootEq.to_eq.
Lemma le_32_64 : LE_le_inst1 Nat instLENat (N 32%Nat) (N 64%Nat).
Proof. apply RootNat.to_le. rewrite !RootNat.ofnat_nat. cbn [nat_of_Nat]. lia. Qed.
Definition UInt64ToUInt32OfNatPrime_checked :
  (forall (v_n : Nat), (@LeanImport.Lean.eq UInt32 (@UInt64_toUInt32 (@UInt64_ofNat v_n)) (@UInt32_ofNat v_n))).
Proof.
  intros n.
  (* UInt32_toNat_inj names two Lean theorems: UInt32.toNat.inj, an implication, and UInt32.toNat_inj, an Iff; a
     split import binds it to the later one once they are in different files. refine, not apply, works with either
     binding: with the Iff binding, apply of the name goes through and the kernel rejects the proof at
     Qed ("Pattern-matching expression on an object of inductive type Iff has invalid information") *)
  first [ refine (UInt32_toNat_inj _ _ _) | refine (Iff_mp _ _ (UInt32_toNat_inj _ _) _) ].
  rewrite (to_eq _ _ _ (UInt64_toNat_toUInt32 (UInt64_ofNat n))).
  rewrite (to_eq _ _ _ (UInt64_toNat_ofNat' n)).
  rewrite (to_eq _ _ _ (UInt32_toNat_ofNat' n)).
  rewrite (to_eq _ _ _ (Nat_mod_mod_of_dvd (RootNat.nPow (N 2%Nat) (N 32%Nat)) (RootNat.nPow (N 2%Nat) (N 64%Nat)) n
    (Nat_pow_dvd_pow (N 32%Nat) (N 64%Nat) (N 2%Nat) le_32_64))).
  exact (LeanImport.Lean.eq_refl _).
Qed.
End UInt64ToUInt32OfNatPrimeM.
Register UInt64ToUInt32OfNatPrimeM.UInt64ToUInt32OfNatPrime_checked as lean.UInt64_toUInt32_ofNat'.checked.
