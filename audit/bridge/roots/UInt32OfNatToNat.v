(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement (patch 0009) for Lean's UInt32.ofNat_toNat:
   UInt32.ofNat x.toNat = x.  The import times out on Lean's proof (by simp),
   which converts [2 ^ 32] and [4294967296].  This proof
   applies UInt32.toNat.inj; the toNat of [UInt32.ofNat x.toNat] is
   [x.toNat % 2 ^ 32] by definition, and RootU32.mod_two32 removes the
   [% 2 ^ 32] with the bound of the BitVec 32 of x (as UInt32ToNatLt.v). *)
Definition UInt32OfNatToNat_checked :
  forall (v_x : UInt32), @LeanImport.Lean.eq UInt32 (@UInt32_ofNat (@UInt32_toNat v_x)) v_x.
Proof.
  intros x. apply UInt32_toNat_inj.
  change (LeanImport.Lean.eq (RootNat.nMod (UInt32_toNat x) RootU32.two32) (UInt32_toNat x)).
  rewrite RootU32.mod_two32.
  - exact (LeanImport.Lean.eq_refl _).
  - pose proof (LeanImport.Lean.isLt _ (BitVec_toFin _ (UInt32_toBitVec x))) as h.
    change (LT_lt_inst1 Nat instLTNat (UInt32_toNat x) RootU32.two32) in h.
    apply RootNat.of_le in h. rewrite RootU32.of_two32 in h. exact h.
Qed.
Register UInt32OfNatToNat_checked as lean.UInt32_ofNat_toNat.checked.
