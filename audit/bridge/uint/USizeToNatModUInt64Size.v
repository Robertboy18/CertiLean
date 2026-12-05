(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement for Lean's USize.toNat_mod_uInt64Size (Init/Data/UInt/Lemmas.lean): n.toNat % UInt64.size
   = n.toNat for every n : USize.  Lean's proof is Nat.mod_eq_of_lt n.toNat_lt, which passes USize.toNat_lt's bound
   n.toNat < 2 ^ 64 where n.toNat < UInt64.size is expected: the import of its closure stops on this theorem with "Timed out (Lean Line Timeout)".  This proof is Lean's with the
   bound rewritten to 64 doublings of 1 (UIntBounds.v, which run.sh loads first), as in UInt64ToNatModSize.v.  No
   premise is added. *)
Lemma USize_toNat_mod_uInt64Size_bound (v : Nat)
  (h : Nat_le (Nat_succ v) (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
       (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64)))) :
  Nat_le (Nat_succ v) UInt64_size.
Proof.
  change (Nat_le (Nat_succ v) (Nat_pow 2 64)) in h.
  rewrite !UIntBounds.pow2_succ' in h.
  exact h.
Qed.

Definition USize_toNat_mod_uInt64Size_checked :
  forall n : USize,
    LeanImport.Lean.eq (HMod_hMod_inst7 Nat Nat Nat (instHMod_inst1 Nat Nat_instMod) (USize_toNat n) UInt64_size)
      (USize_toNat n) :=
  fun n => Nat_mod_eq_of_lt (USize_toNat n) UInt64_size (USize_toNat_mod_uInt64Size_bound _ (USize_toNat_lt n)).
Register USize_toNat_mod_uInt64Size_checked as lean.USize_toNat_mod_uInt64Size.checked.
