(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement for Lean's UInt64.toNat_lt: the bound of the
   BitVec 64 of [n] itself, whose type is [_ < 2 ^ 64], where Lean's body
   takes the bound of [n.toFin : Fin UInt64.size]. *)
Definition UInt64_toNat_lt_checked (n : UInt64) :
  LT_lt_inst1 Nat instLTNat (UInt64_toNat n)
    (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
       (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64))) :=
  LeanImport.Lean.isLt _ (BitVec_toFin _ (UInt64_toBitVec n)).
Register UInt64_toNat_lt_checked as lean.UInt64_toNat_lt.checked.
