(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* Checked replacement (patch 0009) of
   _private.Init.Data.String.Decode.0.ByteArray.utf8DecodeChar?.parseFirstByte_eq_oneMore_iff_toBitVec
   (Init/Data/String/Decode.lean), whose import times out at 30 s: Lean's
   parseFirstByte_eq_oneMore_iff ([b &&& 224 = 192]), RootDec.and_iff (the same as BitVecs) and Lean's
   [helper 3 5 b.toBitVec 6#3], whose statement has [allOnes 3 ++ 0#5] and [6#3 ++ 0#5] where the
   goal has [224#8] and [192#8] (eM and eP, on the toNat values, as ParseFirstByteDoneIff.v). *)
Module ParseFirstByteOneMoreIffBVM.
Import RootDec.
Abbreviation APP := (@HAppend_hAppend_inst7 (BitVec (OfNat_ofNat_inst1 Nat 3 (instOfNatNat 3))) (BitVec (OfNat_ofNat_inst1 Nat 5 (instOfNatNat 5))) BV8 (BitVec_instHAppendHAddNat (OfNat_ofNat_inst1 Nat 3 (instOfNatNat 3)) (OfNat_ofNat_inst1 Nat 5 (instOfNatNat 5)))).
Lemma eM : @LeanImport.Lean.eq BV8 (APP (BitVec_allOnes (OfNat_ofNat_inst1 Nat 3 (instOfNatNat 3))) (BitVec_ofNat (OfNat_ofNat_inst1 Nat 5 (instOfNatNat 5)) N0)) (BitVec_ofNat N8 224).
Proof. apply of_eq. apply (lit8 _ _ 224); exact (LeanImport.Lean.eq_refl _). Qed.
Lemma eP : @LeanImport.Lean.eq BV8 (APP (BitVec_ofNat (OfNat_ofNat_inst1 Nat 3 (instOfNatNat 3)) (OfNat_ofNat_inst1 Nat 6 (instOfNatNat 6))) (BitVec_ofNat (OfNat_ofNat_inst1 Nat 5 (instOfNatNat 5)) N0)) (BitVec_ofNat N8 192).
Proof. apply of_eq. apply (lit8 _ _ 192); exact (LeanImport.Lean.eq_refl _). Qed.
Lemma helper8 (b : UInt8) :
  Iff (@LeanImport.Lean.eq BV8 (BAND8 (UInt8_toBitVec b) (BitVec_ofNat N8 224)) (BitVec_ofNat N8 192))
      (@LeanImport.Lean.eq (BitVec (OfNat_ofNat_inst1 Nat 3 (instOfNatNat 3))) (BitVec_extractLsb' N8 (OfNat_ofNat_inst1 Nat 5 (instOfNatNat 5)) (OfNat_ofNat_inst1 Nat 3 (instOfNatNat 3)) (UInt8_toBitVec b)) (BitVec_ofNat (OfNat_ofNat_inst1 Nat 3 (instOfNatNat 3)) (OfNat_ofNat_inst1 Nat 6 (instOfNatNat 6)))).
Proof.
  pose proof (_private_Init_Data_String_Decode0_ByteArray_utf8DecodeChar__q_helper (OfNat_ofNat_inst1 Nat 3 (instOfNatNat 3)) (OfNat_ofNat_inst1 Nat 5 (instOfNatNat 5)) (UInt8_toBitVec b) (BitVec_ofNat (OfNat_ofNat_inst1 Nat 3 (instOfNatNat 3)) (OfNat_ofNat_inst1 Nat 6 (instOfNatNat 6)))) as H.
  pose proof (tr _ (fun z => Iff (@LeanImport.Lean.eq BV8 (BAND8 (UInt8_toBitVec b) z) (APP (BitVec_ofNat (OfNat_ofNat_inst1 Nat 3 (instOfNatNat 3)) (OfNat_ofNat_inst1 Nat 6 (instOfNatNat 6))) (BitVec_ofNat (OfNat_ofNat_inst1 Nat 5 (instOfNatNat 5)) N0)))
     (@LeanImport.Lean.eq (BitVec (OfNat_ofNat_inst1 Nat 3 (instOfNatNat 3))) (BitVec_extractLsb' N8 (OfNat_ofNat_inst1 Nat 5 (instOfNatNat 5)) (OfNat_ofNat_inst1 Nat 3 (instOfNatNat 3)) (UInt8_toBitVec b)) (BitVec_ofNat (OfNat_ofNat_inst1 Nat 3 (instOfNatNat 3)) (OfNat_ofNat_inst1 Nat 6 (instOfNatNat 6))))) _ _ eM H) as H1.
  exact (tr _ (fun z => Iff (@LeanImport.Lean.eq BV8 (BAND8 (UInt8_toBitVec b) (BitVec_ofNat N8 224)) z)
     (@LeanImport.Lean.eq (BitVec (OfNat_ofNat_inst1 Nat 3 (instOfNatNat 3))) (BitVec_extractLsb' N8 (OfNat_ofNat_inst1 Nat 5 (instOfNatNat 5)) (OfNat_ofNat_inst1 Nat 3 (instOfNatNat 3)) (UInt8_toBitVec b)) (BitVec_ofNat (OfNat_ofNat_inst1 Nat 3 (instOfNatNat 3)) (OfNat_ofNat_inst1 Nat 6 (instOfNatNat 6))))) _ _ eP H1).
Qed.
End ParseFirstByteOneMoreIffBVM.
Definition ParseFirstByteOneMoreIffBV_checked : (forall (v_b : UInt8), (@Iff (@LeanImport.Lean.eq ByteArray_utf8DecodeChar__q_FirstByte (@ByteArray_utf8DecodeChar__q_parseFirstByte v_b) ByteArray_utf8DecodeChar__q_FirstByte_oneMore) (@LeanImport.Lean.eq (@BitVec (@OfNat_ofNat_inst1 Nat 3%Nat (@instOfNatNat 3%Nat))) (@BitVec_extractLsb' (@OfNat_ofNat_inst1 Nat 8%Nat (@instOfNatNat 8%Nat)) (@OfNat_ofNat_inst1 Nat 5%Nat (@instOfNatNat 5%Nat)) (@OfNat_ofNat_inst1 Nat 3%Nat (@instOfNatNat 3%Nat)) (@UInt8_toBitVec v_b)) (@BitVec_ofNat (@OfNat_ofNat_inst1 Nat 3%Nat (@instOfNatNat 3%Nat)) (@OfNat_ofNat_inst1 Nat 6%Nat (@instOfNatNat 6%Nat)))))).
Proof.
  intros b.
  destruct (ParseFirstByteOneMoreIff_checked b) as [f1 g1].
  destruct (RootDec.and_iff b 224 192) as [f2 g2].
  destruct (ParseFirstByteOneMoreIffBVM.helper8 b) as [f3 g3].
  exact (Iff_intro _ _ (fun h => f3 (f2 (f1 h))) (fun h => g1 (g2 (g3 h)))).
Qed.
Register ParseFirstByteOneMoreIffBV_checked as lean._private_Init_Data_String_Decode0_ByteArray_utf8DecodeChar__q_parseFirstByte_eq_oneMore_iff_toBitVec.checked.
