(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement for Lean's USize.size_dvd_uInt64Size (Init/Data/UInt/Lemmas.lean): USize.size divides
   UInt64.size.  Lean's proof cases on USize.size_eq and decides each literal divisibility: the import of its closure
   stops on it with "Stack overflow.".  This proof is
   Nat.pow_dvd_pow at System.Platform.numBits <= 64 (2 ^ numBits divides 2 ^ 64; numBits is 32 or 64 by
   System.Platform.numBits_eq, and 32 <= 64 is UIntBounds.le_iterD_add), with 2 ^ 64 rewritten to 64 doublings of 1
   (UIntBounds.v, which run.sh loads first), which the kernel compares with UInt64.size's chain of doublings.  No
   premise is added. *)
Lemma USize_size_dvd_uInt64Size_of_numBits (k : nat)
  (le : Nat_le (UIntBounds.Nat_of_nat' k) (UIntBounds.Nat_of_nat' 64))
  (e : LeanImport.Lean.eq System_Platform_numBits (UIntBounds.Nat_of_nat' k)) :
  Nat_le System_Platform_numBits (UIntBounds.Nat_of_nat' 64).
Proof.
  refine (match e in LeanImport.Lean.eq _ y return
            (Nat_le y (UIntBounds.Nat_of_nat' 64) -> Nat_le System_Platform_numBits (UIntBounds.Nat_of_nat' 64))
          with LeanImport.Lean.eq_refl _ => fun p => p end le).
Qed.

Lemma USize_size_dvd_uInt64Size_le32 : Nat_le (UIntBounds.Nat_of_nat' 32) (UIntBounds.Nat_of_nat' 64).
Proof.
  first
    [ exact (UIntBounds.le_iterD_add (Nat_succ Nat_zero) 1 5)
    | (cbn [UIntBounds.Nat_of_nat']; repeat constructor) ].
Qed.

Lemma USize_size_dvd_uInt64Size_le :
  LE_le_inst1 Nat instLENat System_Platform_numBits (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64)).
Proof.
  exact (match System_Platform_numBits_eq with
         | Or_inl _ _ e => USize_size_dvd_uInt64Size_of_numBits 32 USize_size_dvd_uInt64Size_le32 e
         | Or_inr _ _ e => USize_size_dvd_uInt64Size_of_numBits 64 (Nat_le_refl _) e
         end).
Qed.

Lemma USize_size_dvd_uInt64Size_pow (a : Nat)
  (h : Dvd_dvd_inst1 Nat Nat_instDvd a
         (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
            (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64)))) :
  Dvd_dvd_inst1 Nat Nat_instDvd a UInt64_size.
Proof.
  change (Dvd_dvd_inst1 Nat Nat_instDvd a (Nat_pow 2 64)) in h.
  rewrite !UIntBounds.pow2_succ' in h.
  exact h.
Qed.

Definition USize_size_dvd_uInt64Size_checked : Dvd_dvd_inst1 Nat Nat_instDvd USize_size UInt64_size :=
  USize_size_dvd_uInt64Size_pow USize_size
    (Nat_pow_dvd_pow System_Platform_numBits (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64))
       (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) USize_size_dvd_uInt64Size_le).
Register USize_size_dvd_uInt64Size_checked as lean.USize_size_dvd_uInt64Size.checked.
