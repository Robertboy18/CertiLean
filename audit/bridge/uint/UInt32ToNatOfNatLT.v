(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement for Lean's UInt32.toNat_ofNatLT (Init/Data/UInt/Lemmas.lean): (UInt32.ofNatLT n h).toNat
   = n for every n and h : n < UInt32.size.  Lean's proof is BitVec.toNat_ofNatLT 32 n h, which passes h where
   n < 2 ^ 32 is expected; the import compares UInt32.size's literal with the power only by computing it: the import
   of its closure stops on this theorem with "Stack
   overflow.".  This proof is Lean's with h turned into the bound n < 2 ^ 32 by UIntBounds.UInt32_ofNatLT_bound
   (UIntBounds.v, which run.sh loads first; the bound of UInt32.ofNatLT's own replacement).  No premise is added. *)
Definition UInt32_toNat_ofNatLT_checked :
  forall (n : Nat) (h : LT_lt_inst1 Nat instLTNat n UInt32_size),
    LeanImport.Lean.eq (UInt32_toNat (UInt32_ofNatLT_checked n h)) n :=
  fun n h => BitVec_toNat_ofNatLT (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32)) n (UInt32_ofNatLT_bound n h).
Register UInt32_toNat_ofNatLT_checked as lean.UInt32_toNat_ofNatLT.checked.
