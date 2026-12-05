(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement for Lean's UInt64.ofNatLT (UIntBounds.v, which
   run.sh loads first).  Lean's body passes [h : n < UInt64.size] (UInt64.size
   = 18446744073709551616) to BitVec.ofNatLT where [n < 2 ^ 64] is expected;
   this one proves [n < 2 ^ 64] from [h] by rewriting 2 ^ 64 to 64 doublings of
   1 and differs from Lean's body only in that SProp argument. *)
Lemma UInt64_ofNatLT_bound (n : Nat) (h : LT_lt_inst1 Nat instLTNat n UInt64_size) :
  LT_lt_inst1 Nat instLTNat n
    (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
       (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64))).
Proof.
  change (Nat_le (Nat_succ n) (Nat_pow 2 64)).
  rewrite !UIntBounds.pow2_succ'.
  exact h.
Qed.

Definition UInt64_ofNatLT_checked (n : Nat) (h : LT_lt_inst1 Nat instLTNat n UInt64_size) : UInt64 :=
  UInt64_ofBitVec (BitVec_ofNatLT (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64)) n (UInt64_ofNatLT_bound n h)).
Register UInt64_ofNatLT_checked as lean.UInt64_ofNatLT.checked.
