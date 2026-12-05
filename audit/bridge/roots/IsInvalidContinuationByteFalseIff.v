(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* Checked replacement (patch 0009) of
   _private.Init.Data.String.Decode.0.ByteArray.utf8DecodeChar?.isInvalidContinuationByte_eq_false_iff_toBitVec
   (Init/Data/String/Decode.lean), whose import times out at 30 s.  As in
   ParseFirstByteDoneIff.v: Lean's proof rewrites
   [isInvalidContinuationByte b = false] to [b.toBitVec &&& 192#8 = 128#8]
   and closes it with [helper 2 6 b.toBitVec 2#2], whose statement has
   [allOnes 2 ++ 0#6] and [2#2 ++ 0#6] where the goal has [192#8] and
   [128#8]; Rocq's conversion of these [BitVec] values does not finish,
   although their [toNat]s are convertible to [192] and [128] at once.  This
   proof takes the same steps: [icb_false] unfolds [isInvalidContinuationByte]
   (a [!=] of UInt8) by cases on the decision, [and_iff] moves to the
   [toBitVec]s with UInt8.toBitVec_inj, UInt8.toBitVec_and and
   UInt8.toBitVec_ofNat, and [helper8] is [helper]'s statement moved along
   the two equations [e192] and [e128], which BitVec.eq_of_toNat_eq proves
   from the [toNat]s.  Lean's own proof names a universe instance of its
   [_simp_1_2] that the import declares only for that proof, so it is not
   reused.  It names only constants that the export lists before the
   theorem. *)
Module IsInvalidContinuationByteFalseIffM.
Local Abbreviation N8 := (OfNat_ofNat_inst1 Nat 8 (instOfNatNat 8)).
Local Abbreviation N6 := (OfNat_ofNat_inst1 Nat 6 (instOfNatNat 6)).
Local Abbreviation N2 := (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)).
Local Abbreviation N0 := (OfNat_ofNat_inst1 Nat 0 (instOfNatNat 0)).
Local Abbreviation N128 := (OfNat_ofNat_inst1 Nat 128 (instOfNatNat 128)).
Local Abbreviation N192 := (OfNat_ofNat_inst1 Nat 192 (instOfNatNat 192)).
Local Abbreviation APP := (@HAppend_hAppend_inst7 (BitVec N2) (BitVec N6) (BitVec N8) (BitVec_instHAppendHAddNat N2 N6)).
Local Abbreviation U8AND := (@HAnd_hAnd_inst7 UInt8 UInt8 UInt8 (instHAndOfAndOp_inst1 UInt8 instAndOpUInt8)).
Local Abbreviation U192 := (OfNat_ofNat_inst1 UInt8 192 (UInt8_instOfNat 192)).
Local Abbreviation U128 := (OfNat_ofNat_inst1 UInt8 128 (UInt8_instOfNat 128)).
Local Abbreviation AND8 := (@HAnd_hAnd_inst7 (BitVec N8) (BitVec N8) (BitVec N8)
  (instHAndOfAndOp_inst1 (BitVec N8) (BitVec_instAndOp N8))).
Abbreviation tr := RootEq.tr.
Abbreviation sym := RootEq.sym.
Lemma of_toNat (a b : BitVec N8) (n : Nat) :
  @LeanImport.Lean.eq Nat (BitVec_toNat N8 a) n -> @LeanImport.Lean.eq Nat (BitVec_toNat N8 b) n ->
  @LeanImport.Lean.eq (BitVec N8) a b.
Proof.
  intros ha hb.
  exact (BitVec_eq_of_toNat_eq N8 a b
    (tr Nat (fun z => @LeanImport.Lean.eq Nat (BitVec_toNat N8 a) z) n (BitVec_toNat N8 b) (sym Nat _ _ hb) ha)).
Qed.
Lemma app192 : @LeanImport.Lean.eq Nat (BitVec_toNat N8 (APP (BitVec_allOnes N2) (BitVec_ofNat N6 N0))) N192.
Proof. exact (LeanImport.Lean.eq_refl _). Qed.
Lemma of192 : @LeanImport.Lean.eq Nat (BitVec_toNat N8 (BitVec_ofNat N8 N192)) N192.
Proof. exact (LeanImport.Lean.eq_refl _). Qed.
Lemma app128 : @LeanImport.Lean.eq Nat (BitVec_toNat N8 (APP (BitVec_ofNat N2 N2) (BitVec_ofNat N6 N0))) N128.
Proof. exact (LeanImport.Lean.eq_refl _). Qed.
Lemma of128 : @LeanImport.Lean.eq Nat (BitVec_toNat N8 (BitVec_ofNat N8 N128)) N128.
Proof. exact (LeanImport.Lean.eq_refl _). Qed.
Lemma e192 : @LeanImport.Lean.eq (BitVec N8) (APP (BitVec_allOnes N2) (BitVec_ofNat N6 N0)) (BitVec_ofNat N8 N192).
Proof. exact (of_toNat _ _ N192 app192 of192). Qed.
Lemma e128 : @LeanImport.Lean.eq (BitVec N8) (APP (BitVec_ofNat N2 N2) (BitVec_ofNat N6 N0)) (BitVec_ofNat N8 N128).
Proof. exact (of_toNat _ _ N128 app128 of128). Qed.
(* [helper 2 6] with [192#8] and [128#8] *)
Lemma helper8 (b : UInt8) :
  Iff (@LeanImport.Lean.eq (BitVec N8) (AND8 (UInt8_toBitVec b) (BitVec_ofNat N8 N192)) (BitVec_ofNat N8 N128))
      (@LeanImport.Lean.eq (BitVec N2) (BitVec_extractLsb' N8 N6 N2 (UInt8_toBitVec b)) (BitVec_ofNat N2 N2)).
Proof.
  pose proof (_private_Init_Data_String_Decode0_ByteArray_utf8DecodeChar__q_helper N2 N6 (UInt8_toBitVec b) (BitVec_ofNat N2 N2)) as H.
  pose proof (tr _ (fun z => Iff (@LeanImport.Lean.eq (BitVec N8) (AND8 (UInt8_toBitVec b) z) (APP (BitVec_ofNat N2 N2) (BitVec_ofNat N6 N0)))
     (@LeanImport.Lean.eq (BitVec N2) (BitVec_extractLsb' N8 N6 N2 (UInt8_toBitVec b)) (BitVec_ofNat N2 N2))) _ _ e192 H) as H1.
  exact (tr _ (fun z => Iff (@LeanImport.Lean.eq (BitVec N8) (AND8 (UInt8_toBitVec b) (BitVec_ofNat N8 N192)) z)
     (@LeanImport.Lean.eq (BitVec N2) (BitVec_extractLsb' N8 N6 N2 (UInt8_toBitVec b)) (BitVec_ofNat N2 N2))) _ _ e128 H1).
Qed.
(* [isInvalidContinuationByte b = false] is [b &&& 192 = 128] *)
Lemma icb_false (b : UInt8) :
  Iff (@LeanImport.Lean.eq Bool (ByteArray_utf8DecodeChar__q_isInvalidContinuationByte b) Bool_false)
      (@LeanImport.Lean.eq UInt8 (U8AND b U192) U128).
Proof.
  change (Iff (@LeanImport.Lean.eq Bool (Bool_not (Decidable_decide (@LeanImport.Lean.eq UInt8 (U8AND b U192) U128)
      (instDecidableEqUInt8 (U8AND b U192) U128))) Bool_false) (@LeanImport.Lean.eq UInt8 (U8AND b U192) U128)).
  destruct (instDecidableEqUInt8 (U8AND b U192) U128) as [d r].
  destruct d; cbn in r |- *.
  - (* decide = false: [!false = false] is [true = false] *)
    refine (Iff_intro _ _ (fun e => _) (fun h => match r h return _ with end)).
    exact (match e in LeanImport.Lean.eq _ z
             return (match z with Bool_true => True | Bool_false => @LeanImport.Lean.eq UInt8 (U8AND b U192) U128 end)
           with LeanImport.Lean.eq_refl _ => True_intro end).
  - exact (Iff_intro _ _ (fun _ => r) (fun _ => LeanImport.Lean.eq_refl Bool_false)).
Qed.
(* [b &&& 192 = 128] as an equation of the [toBitVec]s *)
Lemma and_iff (b : UInt8) :
  Iff (@LeanImport.Lean.eq UInt8 (U8AND b U192) U128)
      (@LeanImport.Lean.eq (BitVec N8) (AND8 (UInt8_toBitVec b) (BitVec_ofNat N8 N192)) (BitVec_ofNat N8 N128)).
Proof.
  pose proof (UInt8_toBitVec_inj (U8AND b U192) U128) as H.
  pose proof (tr _ (fun z => Iff (@LeanImport.Lean.eq (BitVec N8) z (UInt8_toBitVec U128))
     (@LeanImport.Lean.eq UInt8 (U8AND b U192) U128)) _ _ (UInt8_toBitVec_and b U192) H) as H1.
  pose proof (tr _ (fun z => Iff (@LeanImport.Lean.eq (BitVec N8) (AND8 (UInt8_toBitVec b) z) (UInt8_toBitVec U128))
     (@LeanImport.Lean.eq UInt8 (U8AND b U192) U128)) _ _ (UInt8_toBitVec_ofNat N192) H1) as H2.
  pose proof (tr _ (fun z => Iff (@LeanImport.Lean.eq (BitVec N8) (AND8 (UInt8_toBitVec b) (BitVec_ofNat N8 N192)) z)
     (@LeanImport.Lean.eq UInt8 (U8AND b U192) U128)) _ _ (UInt8_toBitVec_ofNat N128) H2) as H3.
  destruct H3 as [f g]. exact (Iff_intro _ _ g f).
Qed.
End IsInvalidContinuationByteFalseIffM.
Definition IsInvalidContinuationByteFalseIff_checked :
  forall (v_b : UInt8), @Iff (@LeanImport.Lean.eq Bool (@ByteArray_utf8DecodeChar__q_isInvalidContinuationByte v_b) Bool_false) (@LeanImport.Lean.eq (@BitVec (@OfNat_ofNat_inst1 Nat 2 (@instOfNatNat 2))) (@BitVec_extractLsb' (@OfNat_ofNat_inst1 Nat 8 (@instOfNatNat 8)) (@OfNat_ofNat_inst1 Nat 6 (@instOfNatNat 6)) (@OfNat_ofNat_inst1 Nat 2 (@instOfNatNat 2)) (@UInt8_toBitVec v_b)) (@BitVec_ofNat (@OfNat_ofNat_inst1 Nat 2 (@instOfNatNat 2)) (@OfNat_ofNat_inst1 Nat 2 (@instOfNatNat 2)))).
Proof.
  intros b.
  destruct (IsInvalidContinuationByteFalseIffM.icb_false b) as [f1 g1].
  destruct (IsInvalidContinuationByteFalseIffM.and_iff b) as [f2 g2].
  destruct (IsInvalidContinuationByteFalseIffM.helper8 b) as [f3 g3].
  exact (Iff_intro _ _ (fun h => f3 (f2 (f1 h))) (fun h => g1 (g2 (g3 h)))).
Qed.
Register IsInvalidContinuationByteFalseIff_checked as lean._private_Init_Data_String_Decode0_ByteArray_utf8DecodeChar__q_isInvalidContinuationByte_eq_false_iff_toBitVec.checked.
