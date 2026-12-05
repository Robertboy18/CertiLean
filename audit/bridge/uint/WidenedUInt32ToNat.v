(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement for LeanCodegen.CompCert.V318.Concrete.Runtime.Clight1Literal.widenedUInt32_toNat
   (LeanCodegen/Simulation/Concrete/Inline.lean): (widenedUInt32 value).toNat = value.toNat for every
   value : UInt32.  Lean's proof rewrites with widenedUInt32_eq_ofNat and then applies UInt64.toNat_ofNat_of_lt' to
   value.toNat < 2 ^ 32 (UInt32.toNat_lt_size), changed to < 2 ^ 64 by omega and to < UInt64.size by `change`; the
   kernel then has to compare 2 ^ 32 and 2 ^ 64 with the literals UInt32.size and UInt64.size, which the import's
   unary Nat does not do: the import of check_sound's closure stops on this
   theorem with "Stack overflow."  This proof is the same chain without the literals: value.toNat < 2 ^ 32 is the
   bound of the Fin of value's BitVec 32; 2 ^ 32 < 2 ^ 64 is WidenedUInt32ToNat_bound32 below, which rewrites both
   powers to doublings of 1 (UIntBounds.v, which run.sh loads first) and compares 32 with 33 doublings, then 33 with
   64, as UInt32ToUInt64.v does, without computing a power; WidenedUInt32ToNat_size turns n < 2 ^ 64 into
   n < UInt64.size by unfolding 2 ^ 64 to 64 doublings, as UInt64ToNatOfNatOfLtPrime.v does in the other
   direction.  No premise is added. *)
Lemma WidenedUInt32ToNat_lt_iterD_succ (k : nat) :
  Nat_le (Nat_succ (UIntBounds.iterD k (Nat_succ Nat_zero)))
    (UIntBounds.iterD (Datatypes.S k) (Nat_succ Nat_zero)).
Proof.
  induction k as [|k IH]; cbn [UIntBounds.iterD].
  - cbn. constructor.
  - exact (UIntBounds.lt_double_0 _ _ IH).
Qed.

Lemma WidenedUInt32ToNat_bound_le :
  Nat_le (Nat_succ (Nat_pow 2 (UIntBounds.Nat_of_nat' 32))) (Nat_pow 2 (UIntBounds.Nat_of_nat' 64)).
Proof.
  rewrite (UIntBounds.pow2_iterD 32), (UIntBounds.pow2_iterD 64).
  exact (UIntBounds.le_trans' _ _ _ (WidenedUInt32ToNat_lt_iterD_succ 32)
    (UIntBounds.le_iterD_add (Nat_succ Nat_zero) 31 33)).
Qed.

Definition WidenedUInt32ToNat_bound32 :
  LT_lt_inst1 Nat instLTNat
    (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
       (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32)))
    (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
       (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64))) :=
  WidenedUInt32ToNat_bound_le.

Lemma WidenedUInt32ToNat_size (n : Nat)
  (h : LT_lt_inst1 Nat instLTNat n
         (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
            (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64)))) :
  LT_lt_inst1 Nat instLTNat n UInt64_size.
Proof.
  change (Nat_le (Nat_succ n) (Nat_pow 2 64)) in h.
  rewrite !UIntBounds.pow2_succ' in h.
  exact h.
Qed.

Definition WidenedUInt32ToNat_checked :
  forall value : UInt32,
    LeanImport.Lean.eq (UInt64_toNat (LeanCodegen_CompCert_V318_Concrete_Runtime_Clight1Literal_widenedUInt32 value))
      (UInt32_toNat value) :=
  fun value => Eq_trans Nat
    (UInt64_toNat (LeanCodegen_CompCert_V318_Concrete_Runtime_Clight1Literal_widenedUInt32 value))
    (UInt64_toNat (UInt64_ofNat (UInt32_toNat value)))
    (UInt32_toNat value)
    (congrArg UInt64 Nat (LeanCodegen_CompCert_V318_Concrete_Runtime_Clight1Literal_widenedUInt32 value)
       (UInt64_ofNat (UInt32_toNat value)) UInt64_toNat
       (LeanCodegen_CompCert_V318_Concrete_Runtime_Clight1Literal_widenedUInt32_eq_ofNat value))
    (UInt64_toNat_ofNat_of_lt'_checked (UInt32_toNat value)
       (WidenedUInt32ToNat_size (UInt32_toNat value)
          (Nat_lt_trans (UInt32_toNat value)
             (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
                (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32)))
             (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
                (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64)))
             (LeanImport.Lean.isLt _ (BitVec_toFin _ (UInt32_toBitVec value))) WidenedUInt32ToNat_bound32))).
Register WidenedUInt32ToNat_checked as lean.LeanCodegen_CompCert_V318_Concrete_Runtime_Clight1Literal_widenedUInt32_toNat.checked.
