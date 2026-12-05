(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement for Lean's USize.size_le (UIntBounds.v, which run.sh
   loads first). *)
Lemma USize_size_le_of_numBits (k : nat) (le : Nat_le (UIntBounds.iterD k (Nat_succ Nat_zero)) (UIntBounds.iterD 64 (Nat_succ Nat_zero)))
  (e : LeanImport.Lean.eq System_Platform_numBits (UIntBounds.Nat_of_nat' k)) :
  Nat_le USize_size (Nat_pow 2 (UIntBounds.Nat_of_nat' 64)).
Proof.
  refine (match e in LeanImport.Lean.eq _ y return
            (Nat_le (Nat_pow 2 y) (Nat_pow 2 (UIntBounds.Nat_of_nat' 64)) ->
             Nat_le (Nat_pow 2 System_Platform_numBits) (Nat_pow 2 (UIntBounds.Nat_of_nat' 64)))
          with LeanImport.Lean.eq_refl _ => fun p => p end _).
  rewrite (UIntBounds.pow2_iterD k), (UIntBounds.pow2_iterD 64). exact le.
Qed.

Definition USize_size_le_checked :
  LE_le_inst1 Nat instLENat USize_size
    (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
       (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64))) :=
  match System_Platform_numBits_eq with
  | Or_inl _ _ e => USize_size_le_of_numBits 32 (UIntBounds.le_iterD_add _ 32 32) e
  | Or_inr _ _ e => USize_size_le_of_numBits 64 (Nat_le_refl _) e
  end.
Register USize_size_le_checked as lean.USize_size_le.checked.
