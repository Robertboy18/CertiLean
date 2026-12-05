(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement for Lean's UInt64.toNat_lt_size
   (a.toNat < UInt64.size).  Lean's proof is the bound [_ < 2 ^ 64] of the
   BitVec 64 of [a]; this one proves the same bound at [UInt64.size] by
   rewriting 2 ^ 64 to 64 doublings of 1 (UIntBounds.v, which run.sh loads
   first). *)
Lemma UInt64_toNat_lt_size_bound (v : Nat)
  (h : Nat_le (Nat_succ v) (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
       (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64)))) :
  Nat_le (Nat_succ v) UInt64_size.
Proof.
  change (Nat_le (Nat_succ v) (Nat_pow 2 64)) in h.
  rewrite !UIntBounds.pow2_succ' in h.
  exact h.
Qed.

Definition UInt64_toNat_lt_size_checked (a : UInt64) :
  LT_lt_inst1 Nat instLTNat (UInt64_toNat a) UInt64_size :=
  UInt64_toNat_lt_size_bound _ (LeanImport.Lean.isLt _ (BitVec_toFin _ (UInt64_toBitVec a))).
Register UInt64_toNat_lt_size_checked as lean.UInt64_toNat_lt_size.checked.
