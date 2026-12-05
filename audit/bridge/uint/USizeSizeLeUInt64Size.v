(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement for Lean's USize.size_le_uint64Size (Init/Data/UInt/Basic.lean): USize.size <=
   UInt64.size.  Lean's proof cases on USize.size_eq and decides each literal bound: the import of its closure stops on it with "Stack overflow.".  This proof is USize.size_le
   (USize.size <= 2 ^ 64, whose own replacement is USizeSizeLe.v) with 2 ^ 64 rewritten to 64 doublings of 1
   (UIntBounds.v, which run.sh loads first), which the kernel compares with UInt64.size's chain of doublings.  No
   premise is added. *)
Lemma USize_size_le_uint64Size_bound
  (h : Nat_le USize_size (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
       (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64)))) :
  Nat_le USize_size UInt64_size.
Proof.
  change (Nat_le USize_size (Nat_pow 2 64)) in h.
  rewrite !UIntBounds.pow2_succ' in h.
  exact h.
Qed.

Definition USize_size_le_uint64Size_checked : LE_le_inst1 Nat instLENat USize_size UInt64_size :=
  USize_size_le_uint64Size_bound USize_size_le_checked.
Register USize_size_le_uint64Size_checked as lean.USize_size_le_uint64Size.checked.
