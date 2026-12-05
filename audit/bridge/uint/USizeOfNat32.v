(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement for Lean's USize.ofNat32._proof_1, the proof of
   n < USize.size from n < 4294967296 in USize.ofNat32 (UIntBounds.v and
   USizeLeSize.v, which run.sh loads first). *)
Lemma USize_ofNat32_bound (n : Nat)
  (h : Nat_le (Nat_succ n) (UIntBounds.iterD 32 (Nat_succ Nat_zero))) : Nat_le (Nat_succ n) USize_size.
Proof.
  pose proof USize_le_size_checked as le.
  change (Nat_le (Nat_pow 2 (UIntBounds.Nat_of_nat' 32)) USize_size) in le.
  rewrite (UIntBounds.pow2_iterD 32) in le.
  exact (UIntBounds.le_trans' _ _ _ h le).
Qed.

Definition USize_ofNat32__proof_1_checked :
  forall n : Nat,
    LT_lt_inst1 Nat instLTNat n
      (OfNat_ofNat_inst1 Nat (UIntBounds.iterD 32 (Nat_succ Nat_zero)) (instOfNatNat (UIntBounds.iterD 32 (Nat_succ Nat_zero)))) ->
    LT_lt_inst1 Nat instLTNat n USize_size :=
  fun n h => USize_ofNat32_bound n h.
Register USize_ofNat32__proof_1_checked as lean.USize_ofNat32__proof_1.checked.
