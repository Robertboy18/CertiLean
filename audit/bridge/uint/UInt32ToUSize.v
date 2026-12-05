(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement for Lean's UInt32.toUSize, the definition
   [fun a => USize.ofNat32 a.toBitVec.toNat (UInt32.toUSize._proof_1 a)].
   Its proof argument has the type [a.toBitVec.toNat < 2 ^ 32] where
   USize.ofNat32 expects [_ < 4294967296], and the import converts the two
   through the unary Nat.pow (it times out at 30 s).  This definition is the
   same term with another proof of the bound: [BitVec.isLt] with 2 ^ 32
   rewritten to 32 doublings of 1 (UIntBounds.v, which run.sh loads first)
   and compared with UInt32.size, the literal's chain of doublings.  The bound is an SProp, so the plugin
   finds type and body convertible. *)
Lemma UInt32_toUSize_bound (v : Nat)
  (h : Nat_le (Nat_succ v) (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
       (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32)))) :
  Nat_le (Nat_succ v) UInt32_size.
Proof.
  change (Nat_le (Nat_succ v) (Nat_pow 2 32)) in h.
  rewrite !UIntBounds.pow2_succ' in h.
  exact h.
Qed.
(* [UInt32.size] unfolds to the literal 4294967296 that [USize.ofNat32] names *)
Definition UInt32_toUSize_checked (a : UInt32) : USize :=
  USize_ofNat32 (BitVec_toNat _ (UInt32_toBitVec a))
    (UInt32_toUSize_bound _ (LeanImport.Lean.isLt _ (BitVec_toFin _ (UInt32_toBitVec a)))).
Register UInt32_toUSize_checked as lean.UInt32_toUSize.checked.
