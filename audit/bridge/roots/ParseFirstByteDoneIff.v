(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* Checked replacement (patch 0009) of
   _private.Init.Data.String.Decode.0.ByteArray.utf8DecodeChar?.parseFirstByte_eq_done_iff_toBitVec
   (Init/Data/String/Decode.lean), whose import times out at 30 s.  Lean's
   proof rewrites [parseFirstByte b = .done] to [b.toBitVec &&& 128#8 = 0#8]
   (parseFirstByte_eq_done_iff, UInt8.toBitVec_inj, UInt8.toBitVec_and,
   UInt8.toBitVec_ofNat) and closes it with [helper 1 7 b.toBitVec 0#1],
   whose statement has [allOnes 1 ++ 0#7] and [0#1 ++ 0#7] where the goal has
   [128#8] and [0#8].  Lean's kernel takes these as convertible; Rocq's
   conversion of the two [BitVec] values does not finish in 20 s, although
   their [toNat]s are convertible to [128] and [0] in about a second (Nat.lor
   of the literals reduces).  This proof states the two equations [e128] and
   [e0] with BitVec.eq_of_toNat_eq and moves [helper]'s statement along
   them ([tr]).
   It names only constants that the export lists before the theorem. *)
Module ParseFirstByteDoneIffM.
Local Abbreviation N8 := (OfNat_ofNat_inst1 Nat 8 (instOfNatNat 8)).
Local Abbreviation N7 := (OfNat_ofNat_inst1 Nat 7 (instOfNatNat 7)).
Local Abbreviation N1 := (OfNat_ofNat_inst1 Nat 1 (instOfNatNat 1)).
Local Abbreviation N0 := (OfNat_ofNat_inst1 Nat 0 (instOfNatNat 0)).
Local Abbreviation N128 := (OfNat_ofNat_inst1 Nat 128 (instOfNatNat 128)).
Local Abbreviation APP := (@HAppend_hAppend_inst7 (BitVec N1) (BitVec N7) (BitVec N8) (BitVec_instHAppendHAddNat N1 N7)).
Local Abbreviation AND8 := (@HAnd_hAnd_inst7 (BitVec N8) (BitVec N8) (BitVec N8)
  (instHAndOfAndOp_inst1 (BitVec N8) (BitVec_instAndOp N8))).
Local Abbreviation U8AND := (@HAnd_hAnd_inst7 UInt8 UInt8 UInt8 (instHAndOfAndOp_inst1 UInt8 instAndOpUInt8)).
Local Abbreviation U128 := (OfNat_ofNat_inst1 UInt8 128 (UInt8_instOfNat 128)).
Local Abbreviation U0 := (OfNat_ofNat_inst1 UInt8 0 (UInt8_instOfNat 0)).
Abbreviation tr := RootEq.tr.
Abbreviation sym := RootEq.sym.
(* [a = b] of two [BitVec 8] from [a.toNat = n] and [b.toNat = n] *)
Lemma of_toNat (a b : BitVec N8) (n : Nat) :
  @LeanImport.Lean.eq Nat (BitVec_toNat N8 a) n -> @LeanImport.Lean.eq Nat (BitVec_toNat N8 b) n ->
  @LeanImport.Lean.eq (BitVec N8) a b.
Proof.
  intros ha hb.
  exact (BitVec_eq_of_toNat_eq N8 a b
    (tr Nat (fun z => @LeanImport.Lean.eq Nat (BitVec_toNat N8 a) z) n (BitVec_toNat N8 b) (sym Nat _ _ hb) ha)).
Qed.
Lemma app128 : @LeanImport.Lean.eq Nat (BitVec_toNat N8 (APP (BitVec_allOnes N1) (BitVec_ofNat N7 N0))) N128.
Proof. exact (LeanImport.Lean.eq_refl _). Qed.
Lemma of128 : @LeanImport.Lean.eq Nat (BitVec_toNat N8 (BitVec_ofNat N8 N128)) N128.
Proof. exact (LeanImport.Lean.eq_refl _). Qed.
Lemma app0 : @LeanImport.Lean.eq Nat (BitVec_toNat N8 (APP (BitVec_ofNat N1 N0) (BitVec_ofNat N7 N0))) N0.
Proof. exact (LeanImport.Lean.eq_refl _). Qed.
Lemma of0 : @LeanImport.Lean.eq Nat (BitVec_toNat N8 (BitVec_ofNat N8 N0)) N0.
Proof. exact (LeanImport.Lean.eq_refl _). Qed.
Lemma e128 : @LeanImport.Lean.eq (BitVec N8) (APP (BitVec_allOnes N1) (BitVec_ofNat N7 N0)) (BitVec_ofNat N8 N128).
Proof. exact (of_toNat _ _ N128 app128 of128). Qed.
Lemma e0 : @LeanImport.Lean.eq (BitVec N8) (APP (BitVec_ofNat N1 N0) (BitVec_ofNat N7 N0)) (BitVec_ofNat N8 N0).
Proof. exact (of_toNat _ _ N0 app0 of0). Qed.
(* [b &&& 128 = 0] as an equation of the [toBitVec]s *)
Lemma and_iff (b : UInt8) :
  Iff (@LeanImport.Lean.eq UInt8 (U8AND b U128) U0)
      (@LeanImport.Lean.eq (BitVec N8) (AND8 (UInt8_toBitVec b) (BitVec_ofNat N8 N128)) (BitVec_ofNat N8 N0)).
Proof.
  pose proof (UInt8_toBitVec_inj (U8AND b U128) U0) as H.
  pose proof (tr _ (fun z => Iff (@LeanImport.Lean.eq (BitVec N8) z (UInt8_toBitVec U0))
     (@LeanImport.Lean.eq UInt8 (U8AND b U128) U0)) _ _ (UInt8_toBitVec_and b U128) H) as H1.
  pose proof (tr _ (fun z => Iff (@LeanImport.Lean.eq (BitVec N8) (AND8 (UInt8_toBitVec b) z) (UInt8_toBitVec U0))
     (@LeanImport.Lean.eq UInt8 (U8AND b U128) U0)) _ _ (UInt8_toBitVec_ofNat N128) H1) as H2.
  pose proof (tr _ (fun z => Iff (@LeanImport.Lean.eq (BitVec N8) (AND8 (UInt8_toBitVec b) (BitVec_ofNat N8 N128)) z)
     (@LeanImport.Lean.eq UInt8 (U8AND b U128) U0)) _ _ (UInt8_toBitVec_ofNat N0) H2) as H3.
  destruct H3 as [f g]. exact (Iff_intro _ _ g f).
Qed.
(* [helper 1 7] with [128#8] and [0#8] *)
Lemma helper8 (b : UInt8) :
  Iff (@LeanImport.Lean.eq (BitVec N8) (AND8 (UInt8_toBitVec b) (BitVec_ofNat N8 N128)) (BitVec_ofNat N8 N0))
      (@LeanImport.Lean.eq (BitVec N1) (BitVec_extractLsb' N8 N7 N1 (UInt8_toBitVec b)) (BitVec_ofNat N1 N0)).
Proof.
  pose proof (_private_Init_Data_String_Decode0_ByteArray_utf8DecodeChar__q_helper N1 N7 (UInt8_toBitVec b) (BitVec_ofNat N1 N0)) as H.
  pose proof (tr _ (fun z => Iff (@LeanImport.Lean.eq (BitVec N8) (AND8 (UInt8_toBitVec b) z) (APP (BitVec_ofNat N1 N0) (BitVec_ofNat N7 N0)))
     (@LeanImport.Lean.eq (BitVec N1) (BitVec_extractLsb' N8 N7 N1 (UInt8_toBitVec b)) (BitVec_ofNat N1 N0))) _ _ e128 H) as H1.
  exact (tr _ (fun z => Iff (@LeanImport.Lean.eq (BitVec N8) (AND8 (UInt8_toBitVec b) (BitVec_ofNat N8 N128)) z)
     (@LeanImport.Lean.eq (BitVec N1) (BitVec_extractLsb' N8 N7 N1 (UInt8_toBitVec b)) (BitVec_ofNat N1 N0))) _ _ e0 H1).
Qed.
End ParseFirstByteDoneIffM.
Definition ParseFirstByteDoneIff_checked : forall (v_b : UInt8), @Iff (@LeanImport.Lean.eq ByteArray_utf8DecodeChar__q_FirstByte (@ByteArray_utf8DecodeChar__q_parseFirstByte v_b) ByteArray_utf8DecodeChar__q_FirstByte_done) (@LeanImport.Lean.eq (@BitVec (@OfNat_ofNat_inst1 Nat 1 (@instOfNatNat 1))) (@BitVec_extractLsb' (@OfNat_ofNat_inst1 Nat 8 (@instOfNatNat 8)) (@OfNat_ofNat_inst1 Nat 7 (@instOfNatNat 7)) (@OfNat_ofNat_inst1 Nat 1 (@instOfNatNat 1)) (@UInt8_toBitVec v_b)) (@BitVec_ofNat (@OfNat_ofNat_inst1 Nat 1 (@instOfNatNat 1)) (@OfNat_ofNat_inst1 Nat 0 (@instOfNatNat 0)))).
Proof.
  intros b.
  destruct (_private_Init_Data_String_Decode0_ByteArray_utf8DecodeChar__q_parseFirstByte_eq_done_iff b) as [f1 g1].
  destruct (ParseFirstByteDoneIffM.and_iff b) as [f2 g2].
  destruct (ParseFirstByteDoneIffM.helper8 b) as [f3 g3].
  exact (Iff_intro _ _ (fun h => f3 (f2 (f1 h))) (fun h => g1 (g2 (g3 h)))).
Qed.
Register ParseFirstByteDoneIff_checked as lean._private_Init_Data_String_Decode0_ByteArray_utf8DecodeChar__q_parseFirstByte_eq_done_iff_toBitVec.checked.
