(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement for Lean's UInt64.toNat_ofNatLT (Init/Data/UInt/Lemmas.lean): (UInt64.ofNatLT n h).toNat
   = n for every n and h : n < UInt64.size.  Lean's proof is BitVec.toNat_ofNatLT 64 n h, which passes h where
   n < 2 ^ 64 is expected: the import of its closure stops on
   this theorem with "Timed out (Lean Line Timeout)".  This proof is Lean's with h turned into the bound n < 2 ^ 64
   by UInt64_ofNatLT_bound of UInt64OfNatLT.v, the replacement of UInt64.ofNatLT, which this theorem's statement
   names, so split.py loads that file first.  No premise is added. *)
Definition UInt64_toNat_ofNatLT_checked :
  forall (n : Nat) (h : LT_lt_inst1 Nat instLTNat n UInt64_size),
    LeanImport.Lean.eq (UInt64_toNat (UInt64_ofNatLT_checked n h)) n :=
  fun n h => BitVec_toNat_ofNatLT (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64)) n (UInt64_ofNatLT_bound n h).
Register UInt64_toNat_ofNatLT_checked as lean.UInt64_toNat_ofNatLT.checked.
