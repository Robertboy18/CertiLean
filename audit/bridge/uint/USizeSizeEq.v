(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement for Lean's USize.size_eq (UIntBounds.v, which run.sh
   loads first). *)
Local Abbreviation L32 := (UIntBounds.iterD 32 (Nat_succ Nat_zero)).
Local Abbreviation L64 := (UIntBounds.iterD 64 (Nat_succ Nat_zero)).

Lemma USize_size_of_numBits (k : nat)
  (e : LeanImport.Lean.eq System_Platform_numBits (UIntBounds.Nat_of_nat' k)) :
  LeanImport.Lean.eq USize_size (OfNat_ofNat_inst1 Nat (UIntBounds.iterD k (Nat_succ Nat_zero))
    (instOfNatNat (UIntBounds.iterD k (Nat_succ Nat_zero)))).
Proof.
  refine (match e in LeanImport.Lean.eq _ y return
            (LeanImport.Lean.eq (Nat_pow 2 y) (UIntBounds.iterD k (Nat_succ Nat_zero)) ->
             LeanImport.Lean.eq (Nat_pow 2 System_Platform_numBits) (UIntBounds.iterD k (Nat_succ Nat_zero)))
          with LeanImport.Lean.eq_refl _ => fun p => p end _).
  rewrite (UIntBounds.pow2_iterD k). exact (LeanImport.Lean.eq_refl _).
Qed.

Definition USize_size_eq_checked :
  Or (LeanImport.Lean.eq USize_size (OfNat_ofNat_inst1 Nat L32 (instOfNatNat L32)))
     (LeanImport.Lean.eq USize_size (OfNat_ofNat_inst1 Nat L64 (instOfNatNat L64))) :=
  match System_Platform_numBits_eq with
  | Or_inl _ _ e => Or_inl _ _ (USize_size_of_numBits 32 e)
  | Or_inr _ _ e => Or_inr _ _ (USize_size_of_numBits 64 e)
  end.
Register USize_size_eq_checked as lean.USize_size_eq.checked.
