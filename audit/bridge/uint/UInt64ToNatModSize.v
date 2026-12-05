(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement for Lean's UInt64.toNat_mod_size (Init/Data/UInt/Lemmas.lean): n.toNat % UInt64.size =
   n.toNat for every n : UInt64.  Lean's proof is Nat.mod_eq_of_lt n.toNat_lt, which passes the bound
   n.toNat < 2 ^ 64 where n.toNat < UInt64.size is expected; the import's unary Nat compares the power with
   UInt64.size's literal only by computing it: the import of its closure stops on this theorem with "Timed out (Lean Line Timeout)".  This proof is
   Lean's with the bound rewritten: 2 ^ 64 is 64 doublings of 1 (UIntBounds.v, which run.sh loads first), which the
   kernel compares with UInt64.size's chain of doublings.  No premise is added. *)
Lemma UInt64_toNat_mod_size_bound (v : Nat)
  (h : Nat_le (Nat_succ v) (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
       (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64)))) :
  Nat_le (Nat_succ v) UInt64_size.
Proof.
  change (Nat_le (Nat_succ v) (Nat_pow 2 64)) in h.
  rewrite !UIntBounds.pow2_succ' in h.
  exact h.
Qed.

Definition UInt64_toNat_mod_size_checked :
  forall n : UInt64,
    LeanImport.Lean.eq (HMod_hMod_inst7 Nat Nat Nat (instHMod_inst1 Nat Nat_instMod) (UInt64_toNat n) UInt64_size)
      (UInt64_toNat n) :=
  fun n => Nat_mod_eq_of_lt (UInt64_toNat n) UInt64_size (UInt64_toNat_mod_size_bound _ (UInt64_toNat_lt_checked n)).
Register UInt64_toNat_mod_size_checked as lean.UInt64_toNat_mod_size.checked.
