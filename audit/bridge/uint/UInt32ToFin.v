(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement for Lean's UInt32.toFin (UIntBounds.v, which run.sh
   loads first).  Lean's body returns the [Fin (2 ^ 32)] of the BitVec 32 as a
   [Fin UInt32.size]; this one is its eta-expansion with the bound proved by
   rewriting 2 ^ 32 to 32 doublings of 1. *)
Lemma UInt32_toFin_bound (v : Nat)
  (h : Nat_le (Nat_succ v) (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
       (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32)))) :
  Nat_le (Nat_succ v) UInt32_size.
Proof.
  change (Nat_le (Nat_succ v) (Nat_pow 2 32)) in h.
  rewrite !UIntBounds.pow2_succ' in h.
  exact h.
Qed.

Definition UInt32_toFin_checked (x : UInt32) : Fin UInt32_size :=
  Fin_mk UInt32_size (LeanImport.Lean.val _ (BitVec_toFin _ (UInt32_toBitVec x)))
    (UInt32_toFin_bound _ (LeanImport.Lean.isLt _ (BitVec_toFin _ (UInt32_toBitVec x)))).
Register UInt32_toFin_checked as lean.UInt32_toFin.checked.
