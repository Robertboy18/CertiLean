(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement for Lean's UInt32.ofNat_uInt8ToNat (Init/Data/UInt/Lemmas.lean, the same text at
   Lean 4.35 and 4.36): UInt32.ofNat n.toNat = n.toUInt32 for every n : UInt8.  Lean's proof is UInt32.toNat.inj
   (by simp), whose simp proof rewrites (UInt32.ofNat n.toNat).toNat to n.toNat % 2 ^ 32 and then uses
   UInt8.toNat_mod_uInt32Size, stated with the literal UInt32.size; the kernel then has to compare 2 ^ 32 with that
   literal, which the import's unary Nat does not do: the import of check_sound's closure stops on this
   theorem with "Stack overflow."  This proof is UInt64OfNatUInt32ToNat.v's chain with UInt8, UInt32 and 32 for
   UInt32, UInt64 and 64, the modulus kept as 2 ^ 32: n.toNat < 2 ^ 8 is the bound of the Fin of n's BitVec 8, and
   2 ^ 8 < 2 ^ 32 is UInt32_ofNat_uInt8ToNat_bound below, which rewrites both powers to doublings of 1
   (UIntBounds.v, which run.sh loads first) and compares 8 with 9 doublings, then 9 with 32, as UInt32ToUInt64.v
   does for 2 ^ 32 < 2 ^ 64, without computing a power.  No premise is added. *)
Lemma UInt32_ofNat_uInt8ToNat_lt_iterD_succ (k : nat) :
  Nat_le (Nat_succ (UIntBounds.iterD k (Nat_succ Nat_zero)))
    (UIntBounds.iterD (Datatypes.S k) (Nat_succ Nat_zero)).
Proof.
  induction k as [|k IH]; cbn [UIntBounds.iterD].
  - cbn. constructor.
  - exact (UIntBounds.lt_double_0 _ _ IH).
Qed.

Lemma UInt32_ofNat_uInt8ToNat_bound_le :
  Nat_le (Nat_succ (Nat_pow 2 (UIntBounds.Nat_of_nat' 8))) (Nat_pow 2 (UIntBounds.Nat_of_nat' 32)).
Proof.
  rewrite (UIntBounds.pow2_iterD 8), (UIntBounds.pow2_iterD 32).
  exact (UIntBounds.le_trans' _ _ _ (UInt32_ofNat_uInt8ToNat_lt_iterD_succ 8)
    (UIntBounds.le_iterD_add (Nat_succ Nat_zero) 23 9)).
Qed.

Definition UInt32_ofNat_uInt8ToNat_bound :
  LT_lt_inst1 Nat instLTNat
    (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
       (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 8 (instOfNatNat 8)))
    (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
       (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32))) :=
  UInt32_ofNat_uInt8ToNat_bound_le.

Definition UInt32_ofNat_uInt8ToNat_toNat (n : UInt8) :
  LeanImport.Lean.eq (UInt32_toNat (UInt32_ofNat (UInt8_toNat n))) (UInt32_toNat (UInt8_toUInt32 n)) :=
  (Eq_trans Nat (UInt32_toNat (UInt32_ofNat (UInt8_toNat n))) (UInt8_toNat n) (UInt32_toNat (UInt8_toUInt32 n))
       (Eq_trans Nat (UInt32_toNat (UInt32_ofNat (UInt8_toNat n)))
          (HMod_hMod_inst7 Nat Nat Nat (instHMod_inst1 Nat Nat_instMod) (UInt8_toNat n)
             (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
                (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32))))
          (UInt8_toNat n) (UInt32_toNat_ofNat' (UInt8_toNat n))
          (Nat_mod_eq_of_lt (UInt8_toNat n)
             (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
                (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32)))
             (Nat_lt_trans (UInt8_toNat n)
                (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
                   (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 8 (instOfNatNat 8)))
                (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
                   (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32)))
                (LeanImport.Lean.isLt _ (BitVec_toFin _ (UInt8_toBitVec n))) UInt32_ofNat_uInt8ToNat_bound)))
       (Eq_symm Nat (UInt32_toNat (UInt8_toUInt32 n)) (UInt8_toNat n) (UInt8_toNat_toUInt32 n))).

(* UInt32_toNat_inj names two Lean theorems: UInt32.toNat.inj, an implication, and UInt32.toNat_inj, an Iff.  A
   split import binds the name to the later of the two once they are in different files, and the Load then fails with "Illegal application (Non-functional construction)" on the Iff.  So the toNat equation is a definition
   of its own and the checked term applies it with either binding, as UInt64OfNatAdd.v does. *)
Definition UInt32_ofNat_uInt8ToNat_checked :
  forall n : UInt8, LeanImport.Lean.eq (UInt32_ofNat (UInt8_toNat n)) (UInt8_toUInt32 n).
Proof.
  intros n.
  first
    [ exact (UInt32_toNat_inj _ _ (UInt32_ofNat_uInt8ToNat_toNat n))
    | exact (Iff_mp _ _ (UInt32_toNat_inj _ _) (UInt32_ofNat_uInt8ToNat_toNat n)) ].
Qed.
Register UInt32_ofNat_uInt8ToNat_checked as lean.UInt32_ofNat_uInt8ToNat.checked.
