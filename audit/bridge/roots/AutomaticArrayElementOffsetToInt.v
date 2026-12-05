(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement (patch 0009) for
   LeanCodegen.CompCert.V318.Concrete.automaticArrayElementOffset_toInt: for a
   by-value element type and index < 2 ^ 31, the concrete offset of the element
   converts back to sizeOf * index.  The import times out on Lean's proof,
   whose last step decides 8 * 2 ^ 31 < 2 ^ 64 in Int (unary arithmetic on
   2 ^ 64).  This proof follows Lean's proof (Offset.zero_add,
   Offset.intOfNat_toNat_ofInt, Int.mul_nonneg, sizeOf_positive_of_accessMode,
   sizeOf_le_eight_of_accessMode, Int.mul_le_mul_of_nonneg_right, all imported
   and checked theorems of the closure) up to the bound 8 * index < 2 ^ 64,
   which it reads as a Nat bound (the Int power 2 ^ 64 of Nat.cast 2 is
   convertible to Nat.cast (2 ^ 64), as in Lean's proof for 2 ^ 31; Int.ofNat_lt)
   and closes with lia (RootNat.v), expanding 2 ^ 31 and 2 ^ 64 to products of
   twos. *)
Module AutomaticArrayElementOffsetToIntM.
Import RootNat.
Abbreviation iLt := (LT_lt_inst1 Int Int_instLTInt).
Abbreviation iCast := (Nat_cast_inst1 Int instNatCastInt).
(* 8 * index < 2 ^ 64 in Int from index < 2 ^ 31 in Nat *)
Lemma bound (index : Nat) :
  LT_lt_inst1 Nat instLTNat index (nPow (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 31 (instOfNatNat 31))) ->
  iLt (HMul_hMul_inst7 Int Int Int (instHMul_inst1 Int Int_instMul) (OfNat_ofNat_inst1 Int 8 (instOfNat 8)) (Int_ofNat index))
    (HPow_hPow_inst7 Int Nat Int (instHPow_inst3 Int Nat (instPowNat_inst1 Int Int_instNatPow))
       (OfNat_ofNat_inst1 Int 2 (instOfNat 2)) (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64))).
Proof.
  intros fit.
  change (iLt (iCast (nMul (OfNat_ofNat_inst1 Nat 8 (instOfNatNat 8)) index))
              (iCast (nPow (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64))))).
  apply (Iff_mpr _ _ (Int_ofNat_lt _ _)).
  apply of_le in fit.
  apply to_le.
  repeat first [ rewrite ofnat_nat in * | rewrite of_mul in * | rewrite of_pow in *
               | progress cbn [nat_of_Nat] in * ].
  repeat rewrite Nat.pow_succ_r' in *. rewrite ?Nat.pow_0_r in *.
  lia.
Qed.
End AutomaticArrayElementOffsetToIntM.
Definition AutomaticArrayElementOffsetToInt_checked :
  forall (v_environment : LeanCodegen_CompCert_V318_Concrete_CompositeEnvironment), forall (v_elementType : LeanCodegen_CompCert_V318_Clight_CType), forall (v_chunk : LeanCodegen_CompCert_V318_Clight_MemoryChunk), @LeanImport.Lean.eq LeanCodegen_CompCert_V318_Concrete_AccessMode (@LeanCodegen_CompCert_V318_Concrete_accessMode v_elementType) (@LeanCodegen_CompCert_V318_Concrete_AccessMode_byValue v_chunk) -> forall (v_index : Nat), @LT_lt_inst1 Nat instLTNat v_index (@HPow_hPow_inst7 Nat Nat Nat (@instHPow_inst3 Nat Nat (@instPowNat_inst1 Nat instNatPowNat)) (@OfNat_ofNat_inst1 Nat 2 (@instOfNatNat 2)) (@OfNat_ofNat_inst1 Nat 31 (@instOfNatNat 31))) -> @LeanImport.Lean.eq Int (@Int_ofNat (@UInt64_toNat (@LeanCodegen_CompCert_V318_Concrete_Offset_add LeanCodegen_CompCert_V318_Concrete_Offset_zero (@LeanCodegen_CompCert_V318_Concrete_Offset_ofInt (@HMul_hMul_inst7 Int Int Int (@instHMul_inst1 Int Int_instMul) (@LeanCodegen_CompCert_V318_Concrete_sizeOf v_environment v_elementType) (@Int_ofNat v_index)))))) (@HMul_hMul_inst7 Int Int Int (@instHMul_inst1 Int Int_instMul) (@LeanCodegen_CompCert_V318_Concrete_sizeOf v_environment v_elementType) (@Int_ofNat v_index)).
Proof.
  intros env et chunk acc index fit.
  refine (@Eq_mpr_inst1 _ _
    (@congrArg LeanCodegen_CompCert_V318_Concrete_Offset SProp _ _
       (fun a => @LeanImport.Lean.eq Int (Int_ofNat (UInt64_toNat a))
          (HMul_hMul_inst7 Int Int Int (instHMul_inst1 Int Int_instMul)
             (LeanCodegen_CompCert_V318_Concrete_sizeOf env et) (Int_ofNat index)))
       (LeanCodegen_CompCert_V318_Concrete_Offset_zero_add _)) _).
  refine (LeanCodegen_CompCert_V318_Concrete_Offset_intOfNat_toNat_ofInt _ _ _).
  - exact (Int_mul_nonneg _ _
      (Int_le_of_lt _ _ (LeanCodegen_CompCert_V318_Concrete_sizeOf_positive_of_accessMode env et chunk acc))
      (Int_natCast_nonneg index)).
  - refine (Trans_trans_inst7 Int Int Int (LE_le_inst1 Int Int_instLEInt) (LT_lt_inst1 Int Int_instLTInt)
      (fun x y => LT_lt_inst1 Int Int_instLTInt x y) Int_instTransLeLt _
      (HMul_hMul_inst7 Int Int Int (instHMul_inst1 Int Int_instMul) (OfNat_ofNat_inst1 Int 8 (instOfNat 8)) (Int_ofNat index))
      _
      (Int_mul_le_mul_of_nonneg_right _ _ _
         (LeanCodegen_CompCert_V318_Concrete_sizeOf_le_eight_of_accessMode env et chunk acc)
         (Int_natCast_nonneg index))
      (AutomaticArrayElementOffsetToIntM.bound index fit)).
Qed.
Register AutomaticArrayElementOffsetToInt_checked as lean.LeanCodegen_CompCert_V318_Concrete_automaticArrayElementOffset_toInt.checked.
