(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* Checked replacement (patch 0009) of Lean's UInt32.toNat_lt, whose import
   times out at 30 s: Lean's body takes the bound of [n.toFin : Fin
   UInt32.size], of type [_ < 4294967296], at the type [_ < 2 ^ 32]; Rocq
   computes the unary [Nat.pow] against a chain of 32 doublings.  As
   ../uint/UInt64ToNatLt.v does for UInt64.toNat_lt, this body takes the
   bound of the BitVec 32 of [n] itself, whose type is [_ < 2 ^ 32]. *)
Definition UInt32_toNat_lt_checked (n : UInt32) :
  LT_lt_inst1 Nat instLTNat (UInt32_toNat n)
    (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
       (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32))).
Proof. exact (LeanImport.Lean.isLt _ (BitVec_toFin _ (UInt32_toBitVec n))). Qed.
Register UInt32_toNat_lt_checked as lean.UInt32_toNat_lt.checked.
