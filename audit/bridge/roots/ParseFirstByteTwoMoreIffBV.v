(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* Checked replacement (patch 0009) of
   _private.Init.Data.String.Decode.0.ByteArray.utf8DecodeChar?.parseFirstByte_eq_twoMore_iff_toBitVec
   (Init/Data/String/Decode.lean), whose import times out at 30 s: Lean's
   parseFirstByte_eq_twoMore_iff ([b &&& 240 = 224]), RootDec.and_iff (the same as BitVecs) and Lean's
   [helper 4 4 b.toBitVec 14#4], whose statement has [allOnes 4 ++ 0#4] and [14#4 ++ 0#4] where the
   goal has [240#8] and [224#8] (eM and eP, on the toNat values, as ParseFirstByteDoneIff.v). *)
Module ParseFirstByteTwoMoreIffBVM.
Import RootDec.
Abbreviation APP := (@HAppend_hAppend_inst7 (BitVec (OfNat_ofNat_inst1 Nat 4 (instOfNatNat 4))) (BitVec (OfNat_ofNat_inst1 Nat 4 (instOfNatNat 4))) BV8 (BitVec_instHAppendHAddNat (OfNat_ofNat_inst1 Nat 4 (instOfNatNat 4)) (OfNat_ofNat_inst1 Nat 4 (instOfNatNat 4)))).
Lemma eM : @LeanImport.Lean.eq BV8 (APP (BitVec_allOnes (OfNat_ofNat_inst1 Nat 4 (instOfNatNat 4))) (BitVec_ofNat (OfNat_ofNat_inst1 Nat 4 (instOfNatNat 4)) N0)) (BitVec_ofNat N8 240).
Proof. apply of_eq. apply (lit8 _ _ 240); exact (LeanImport.Lean.eq_refl _). Qed.
Lemma eP : @LeanImport.Lean.eq BV8 (APP (BitVec_ofNat (OfNat_ofNat_inst1 Nat 4 (instOfNatNat 4)) (OfNat_ofNat_inst1 Nat 14 (instOfNatNat 14))) (BitVec_ofNat (OfNat_ofNat_inst1 Nat 4 (instOfNatNat 4)) N0)) (BitVec_ofNat N8 224).
Proof. apply of_eq. apply (lit8 _ _ 224); exact (LeanImport.Lean.eq_refl _). Qed.
Lemma helper8 (b : UInt8) :
  Iff (@LeanImport.Lean.eq BV8 (BAND8 (UInt8_toBitVec b) (BitVec_ofNat N8 240)) (BitVec_ofNat N8 224))
      (@LeanImport.Lean.eq (BitVec (OfNat_ofNat_inst1 Nat 4 (instOfNatNat 4))) (BitVec_extractLsb' N8 (OfNat_ofNat_inst1 Nat 4 (instOfNatNat 4)) (OfNat_ofNat_inst1 Nat 4 (instOfNatNat 4)) (UInt8_toBitVec b)) (BitVec_ofNat (OfNat_ofNat_inst1 Nat 4 (instOfNatNat 4)) (OfNat_ofNat_inst1 Nat 14 (instOfNatNat 14)))).
Proof.
  pose proof (_private_Init_Data_String_Decode0_ByteArray_utf8DecodeChar__q_helper (OfNat_ofNat_inst1 Nat 4 (instOfNatNat 4)) (OfNat_ofNat_inst1 Nat 4 (instOfNatNat 4)) (UInt8_toBitVec b) (BitVec_ofNat (OfNat_ofNat_inst1 Nat 4 (instOfNatNat 4)) (OfNat_ofNat_inst1 Nat 14 (instOfNatNat 14)))) as H.
  pose proof (tr _ (fun z => Iff (@LeanImport.Lean.eq BV8 (BAND8 (UInt8_toBitVec b) z) (APP (BitVec_ofNat (OfNat_ofNat_inst1 Nat 4 (instOfNatNat 4)) (OfNat_ofNat_inst1 Nat 14 (instOfNatNat 14))) (BitVec_ofNat (OfNat_ofNat_inst1 Nat 4 (instOfNatNat 4)) N0)))
     (@LeanImport.Lean.eq (BitVec (OfNat_ofNat_inst1 Nat 4 (instOfNatNat 4))) (BitVec_extractLsb' N8 (OfNat_ofNat_inst1 Nat 4 (instOfNatNat 4)) (OfNat_ofNat_inst1 Nat 4 (instOfNatNat 4)) (UInt8_toBitVec b)) (BitVec_ofNat (OfNat_ofNat_inst1 Nat 4 (instOfNatNat 4)) (OfNat_ofNat_inst1 Nat 14 (instOfNatNat 14))))) _ _ eM H) as H1.
  exact (tr _ (fun z => Iff (@LeanImport.Lean.eq BV8 (BAND8 (UInt8_toBitVec b) (BitVec_ofNat N8 240)) z)
     (@LeanImport.Lean.eq (BitVec (OfNat_ofNat_inst1 Nat 4 (instOfNatNat 4))) (BitVec_extractLsb' N8 (OfNat_ofNat_inst1 Nat 4 (instOfNatNat 4)) (OfNat_ofNat_inst1 Nat 4 (instOfNatNat 4)) (UInt8_toBitVec b)) (BitVec_ofNat (OfNat_ofNat_inst1 Nat 4 (instOfNatNat 4)) (OfNat_ofNat_inst1 Nat 14 (instOfNatNat 14))))) _ _ eP H1).
Qed.
End ParseFirstByteTwoMoreIffBVM.
Definition ParseFirstByteTwoMoreIffBV_checked : (forall (v_b : UInt8), (@Iff (@LeanImport.Lean.eq ByteArray_utf8DecodeChar__q_FirstByte (@ByteArray_utf8DecodeChar__q_parseFirstByte v_b) ByteArray_utf8DecodeChar__q_FirstByte_twoMore) (@LeanImport.Lean.eq (@BitVec (@OfNat_ofNat_inst1 Nat 4%Nat (@instOfNatNat 4%Nat))) (@BitVec_extractLsb' (@OfNat_ofNat_inst1 Nat 8%Nat (@instOfNatNat 8%Nat)) (@OfNat_ofNat_inst1 Nat 4%Nat (@instOfNatNat 4%Nat)) (@OfNat_ofNat_inst1 Nat 4%Nat (@instOfNatNat 4%Nat)) (@UInt8_toBitVec v_b)) (@BitVec_ofNat (@OfNat_ofNat_inst1 Nat 4%Nat (@instOfNatNat 4%Nat)) (@OfNat_ofNat_inst1 Nat 14%Nat (@instOfNatNat 14%Nat)))))).
Proof.
  intros b.
  destruct (ParseFirstByteTwoMoreIff_checked b) as [f1 g1].
  destruct (RootDec.and_iff b 240 224) as [f2 g2].
  destruct (ParseFirstByteTwoMoreIffBVM.helper8 b) as [f3 g3].
  exact (Iff_intro _ _ (fun h => f3 (f2 (f1 h))) (fun h => g1 (g2 (g3 h)))).
Qed.
Register ParseFirstByteTwoMoreIffBV_checked as lean._private_Init_Data_String_Decode0_ByteArray_utf8DecodeChar__q_parseFirstByte_eq_twoMore_iff_toBitVec.checked.
