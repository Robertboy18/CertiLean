(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement for Lean's USize.le_size (UIntBounds.v, which run.sh
   loads first). *)
Lemma USize_le_size_of_numBits (k : nat) (le : Nat_le (UIntBounds.iterD 32 (Nat_succ Nat_zero)) (UIntBounds.iterD k (Nat_succ Nat_zero)))
  (e : LeanImport.Lean.eq System_Platform_numBits (UIntBounds.Nat_of_nat' k)) :
  Nat_le (Nat_pow 2 (UIntBounds.Nat_of_nat' 32)) USize_size.
Proof.
  refine (match e in LeanImport.Lean.eq _ y return
            (Nat_le (Nat_pow 2 (UIntBounds.Nat_of_nat' 32)) (Nat_pow 2 y) ->
             Nat_le (Nat_pow 2 (UIntBounds.Nat_of_nat' 32)) (Nat_pow 2 System_Platform_numBits))
          with LeanImport.Lean.eq_refl _ => fun p => p end _).
  rewrite (UIntBounds.pow2_iterD k), (UIntBounds.pow2_iterD 32). exact le.
Qed.

Definition USize_le_size_checked :
  LE_le_inst1 Nat instLENat
    (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
       (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32)))
    USize_size :=
  match System_Platform_numBits_eq with
  | Or_inl _ _ e => USize_le_size_of_numBits 32 (Nat_le_refl _) e
  | Or_inr _ _ e => USize_le_size_of_numBits 64 (UIntBounds.le_iterD_add _ 32 32) e
  end.
Register USize_le_size_checked as lean.USize_le_size.checked.
