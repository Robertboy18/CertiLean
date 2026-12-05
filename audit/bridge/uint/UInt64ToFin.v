(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement for Lean's UInt64.toFin (UIntBounds.v, which run.sh
   loads first). *)
Lemma UInt64_toFin_bound (v : Nat)
  (h : Nat_le (Nat_succ v) (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
       (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64)))) :
  Nat_le (Nat_succ v) UInt64_size.
Proof.
  change (Nat_le (Nat_succ v) (Nat_pow 2 64)) in h.
  rewrite !UIntBounds.pow2_succ' in h.
  exact h.
Qed.

Definition UInt64_toFin_checked (x : UInt64) : Fin UInt64_size :=
  Fin_mk UInt64_size (LeanImport.Lean.val _ (BitVec_toFin _ (UInt64_toBitVec x)))
    (UInt64_toFin_bound _ (LeanImport.Lean.isLt _ (BitVec_toFin _ (UInt64_toBitVec x)))).
Register UInt64_toFin_checked as lean.UInt64_toFin.checked.
