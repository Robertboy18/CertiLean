(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement for Lean's UInt64.ofNat_uInt32ToNat (Init/Data/UInt/Lemmas.lean, the same text at
   Lean 4.35 and 4.36): UInt64.ofNat n.toNat = n.toUInt64 for every n : UInt32.  Lean's proof is
   UInt64.toNat.inj (by simp), whose simp proof rewrites (UInt64.ofNat n.toNat).toNat to n.toNat % 2 ^ 64 and then
   uses UInt32.toNat_mod_uInt64Size, stated with the literal UInt64.size; the kernel then has to compare 2 ^ 64 with
   that literal, which the import's unary Nat does not do in time: the import of check_sound's closure stops on this theorem with "Timed out (Lean Line
   Timeout)".  This proof is the same chain with the modulus kept as 2 ^ 64: n.toNat < 2 ^ 32 is the bound of the Fin
   of n's BitVec 32 (as in UInt32ToNatModUInt64Size.v), and 2 ^ 32 < 2 ^ 64 is UInt32.toUInt64's bound, checked in
   UInt32ToUInt64.v without computing a power.  No premise is added. *)
Definition UInt64_ofNat_uInt32ToNat_toNat (n : UInt32) :
  LeanImport.Lean.eq (UInt64_toNat (UInt64_ofNat (UInt32_toNat n))) (UInt64_toNat (UInt32_toUInt64 n)) :=
  (Eq_trans Nat (UInt64_toNat (UInt64_ofNat (UInt32_toNat n))) (UInt32_toNat n) (UInt64_toNat (UInt32_toUInt64 n))
       (Eq_trans Nat (UInt64_toNat (UInt64_ofNat (UInt32_toNat n)))
          (HMod_hMod_inst7 Nat Nat Nat (instHMod_inst1 Nat Nat_instMod) (UInt32_toNat n)
             (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
                (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64))))
          (UInt32_toNat n) (UInt64_toNat_ofNat' (UInt32_toNat n))
          (Nat_mod_eq_of_lt (UInt32_toNat n)
             (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
                (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64)))
             (Nat_lt_trans (UInt32_toNat n)
                (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
                   (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32)))
                (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
                   (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64)))
                (LeanImport.Lean.isLt _ (BitVec_toFin _ (UInt32_toBitVec n))) UInt32_toUInt64__proof_1_checked)))
       (Eq_symm Nat (UInt64_toNat (UInt32_toUInt64 n)) (UInt32_toNat n) (UInt32_toNat_toUInt64 n))).

(* UInt64_toNat_inj names two Lean theorems: UInt64.toNat.inj, an implication, and UInt64.toNat_inj, an Iff.  A
   split import binds the name to the later of the two once they are in different files, and the Load then fails with "Illegal application (Non-functional
   construction)" on the Iff.  So the toNat equation is a definition of its own and the checked term applies it with
   either binding, as UInt64OfNatAdd.v does. *)
Definition UInt64_ofNat_uInt32ToNat_checked :
  forall n : UInt32, LeanImport.Lean.eq (UInt64_ofNat (UInt32_toNat n)) (UInt32_toUInt64 n).
Proof.
  intros n.
  first
    [ exact (UInt64_toNat_inj _ _ (UInt64_ofNat_uInt32ToNat_toNat n))
    | exact (Iff_mp _ _ (UInt64_toNat_inj _ _) (UInt64_ofNat_uInt32ToNat_toNat n)) ].
Qed.
Register UInt64_ofNat_uInt32ToNat_checked as lean.UInt64_ofNat_uInt32ToNat.checked.
