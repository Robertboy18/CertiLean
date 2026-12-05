(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement for Lean's UInt32.size_dvd_usizeSize (Init/Data/UInt/Lemmas.lean): UInt32.size divides
   USize.size.  Lean's proof cases on USize.size_eq and decides each literal divisibility: the import of its closure
   stops on it with "Stack overflow.".  This proof is
   Nat.pow_dvd_pow at 32 <= System.Platform.numBits (2 ^ 32 divides 2 ^ numBits; numBits is 32 or 64 by
   System.Platform.numBits_eq, and 32 <= 64 is UIntBounds.le_iterD_add), with 2 ^ 32 rewritten to 32 doublings of 1
   (UIntBounds.v, which run.sh loads first), which the kernel compares with UInt32.size's chain of doublings.  No
   premise is added. *)
Lemma UInt32_size_dvd_usizeSize_of_numBits (k : nat)
  (le : Nat_le (UIntBounds.Nat_of_nat' 32) (UIntBounds.Nat_of_nat' k))
  (e : LeanImport.Lean.eq System_Platform_numBits (UIntBounds.Nat_of_nat' k)) :
  Nat_le (UIntBounds.Nat_of_nat' 32) System_Platform_numBits.
Proof.
  refine (match e in LeanImport.Lean.eq _ y return
            (Nat_le (UIntBounds.Nat_of_nat' 32) y -> Nat_le (UIntBounds.Nat_of_nat' 32) System_Platform_numBits)
          with LeanImport.Lean.eq_refl _ => fun p => p end le).
Qed.

Lemma UInt32_size_dvd_usizeSize_le64 : Nat_le (UIntBounds.Nat_of_nat' 32) (UIntBounds.Nat_of_nat' 64).
Proof.
  first
    [ exact (UIntBounds.le_iterD_add (Nat_succ Nat_zero) 1 5)
    | (cbn [UIntBounds.Nat_of_nat']; repeat constructor) ].
Qed.

Lemma UInt32_size_dvd_usizeSize_le :
  LE_le_inst1 Nat instLENat (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32)) System_Platform_numBits.
Proof.
  exact (match System_Platform_numBits_eq with
         | Or_inl _ _ e => UInt32_size_dvd_usizeSize_of_numBits 32 (Nat_le_refl _) e
         | Or_inr _ _ e => UInt32_size_dvd_usizeSize_of_numBits 64 UInt32_size_dvd_usizeSize_le64 e
         end).
Qed.

Lemma UInt32_size_dvd_usizeSize_pow (b : Nat)
  (h : Dvd_dvd_inst1 Nat Nat_instDvd
         (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
            (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32))) b) :
  Dvd_dvd_inst1 Nat Nat_instDvd UInt32_size b.
Proof.
  change (Dvd_dvd_inst1 Nat Nat_instDvd (Nat_pow 2 32) b) in h.
  rewrite !UIntBounds.pow2_succ' in h.
  exact h.
Qed.

Definition UInt32_size_dvd_usizeSize_checked : Dvd_dvd_inst1 Nat Nat_instDvd UInt32_size USize_size :=
  UInt32_size_dvd_usizeSize_pow USize_size
    (Nat_pow_dvd_pow (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32)) System_Platform_numBits
       (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) UInt32_size_dvd_usizeSize_le).
Register UInt32_size_dvd_usizeSize_checked as lean.UInt32_size_dvd_usizeSize.checked.
