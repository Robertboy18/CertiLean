(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement for Lean's UInt32.toNat_lt_size
   (a.toNat < UInt32.size).  Lean's proof is the bound [_ < 2 ^ 32] of the
   BitVec 32 of [a]; this one proves the same bound at [UInt32.size] by
   rewriting 2 ^ 32 to 32 doublings of 1 (UIntBounds.v, which run.sh loads
   first). *)
Lemma UInt32_toNat_lt_size_bound (v : Nat)
  (h : Nat_le (Nat_succ v) (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
       (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32)))) :
  Nat_le (Nat_succ v) UInt32_size.
Proof.
  change (Nat_le (Nat_succ v) (Nat_pow 2 32)) in h.
  rewrite !UIntBounds.pow2_succ' in h.
  exact h.
Qed.

Definition UInt32_toNat_lt_size_checked (a : UInt32) :
  LT_lt_inst1 Nat instLTNat (UInt32_toNat a) UInt32_size :=
  UInt32_toNat_lt_size_bound _ (LeanImport.Lean.isLt _ (BitVec_toFin _ (UInt32_toBitVec a))).
Register UInt32_toNat_lt_size_checked as lean.UInt32_toNat_lt_size.checked.
