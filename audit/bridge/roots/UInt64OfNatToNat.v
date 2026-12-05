(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement (patch 0009) for Lean's UInt64.ofNat_toNat:
   UInt64.ofNat x.toNat = x.  The import times out on Lean's proof (by simp),
   which converts [2 ^ 64] and [18446744073709551616].
   This proof applies UInt64.toNat.inj; the toNat of [UInt64.ofNat x.toNat] is
   [x.toNat % 2 ^ 64] by definition, and RootNat.mod_small removes the
   [% 2 ^ 64] with the bound of the BitVec 64 of x; [2 ^ 64] stays a power
   and is never computed. *)
Definition UInt64OfNatToNat_checked :
  forall (v_x : UInt64), @LeanImport.Lean.eq UInt64 (@UInt64_ofNat (@UInt64_toNat v_x)) v_x.
Proof.
  intros x. apply UInt64_toNat_inj.
  change (LeanImport.Lean.eq
    (RootNat.nMod (UInt64_toNat x)
       (RootNat.nPow (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64))))
    (UInt64_toNat x)).
  rewrite RootNat.mod_small.
  - exact (LeanImport.Lean.eq_refl _).
  - pose proof (LeanImport.Lean.isLt _ (BitVec_toFin _ (UInt64_toBitVec x))) as h.
    change (LT_lt_inst1 Nat instLTNat (UInt64_toNat x)
      (RootNat.nPow (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64)))) in h.
    apply RootNat.of_le in h. exact h.
Qed.
Register UInt64OfNatToNat_checked as lean.UInt64_ofNat_toNat.checked.
