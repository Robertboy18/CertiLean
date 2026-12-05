(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement for Lean's UInt32.toUInt64._proof_1, the bound
   2 ^ 32 < 2 ^ 64 of UInt32.toUInt64, which Lean proves by decide (that is,
   by evaluating Nat.decLt on the two powers).  This one rewrites both powers
   to doublings of 1 (UIntBounds.v, which run.sh loads first) and compares
   32 with 33 doublings, then 33 with 64. *)
Lemma UInt32_toUInt64_lt_iterD_succ (k : nat) :
  Nat_le (Nat_succ (UIntBounds.iterD k (Nat_succ Nat_zero)))
    (UIntBounds.iterD (Datatypes.S k) (Nat_succ Nat_zero)).
Proof.
  induction k as [|k IH]; cbn [UIntBounds.iterD].
  - cbn. constructor.
  - exact (UIntBounds.lt_double_0 _ _ IH).
Qed.

Lemma UInt32_toUInt64_bound :
  Nat_le (Nat_succ (Nat_pow 2 (UIntBounds.Nat_of_nat' 32))) (Nat_pow 2 (UIntBounds.Nat_of_nat' 64)).
Proof.
  rewrite (UIntBounds.pow2_iterD 32), (UIntBounds.pow2_iterD 64).
  exact (UIntBounds.le_trans' _ _ _ (UInt32_toUInt64_lt_iterD_succ 32)
    (UIntBounds.le_iterD_add (Nat_succ Nat_zero) 31 33)).
Qed.

Definition UInt32_toUInt64__proof_1_checked :
  LT_lt_inst1 Nat instLTNat
    (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
       (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32)))
    (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
       (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64))) :=
  UInt32_toUInt64_bound.
Register UInt32_toUInt64__proof_1_checked as lean.UInt32_toUInt64__proof_1.checked.
