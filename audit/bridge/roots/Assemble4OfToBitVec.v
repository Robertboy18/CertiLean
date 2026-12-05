(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement (patch 0009) for Lean's
   _private.Init.Data.String.Decode.0.ByteArray.utf8DecodeChar?.assemble₄_eq_some_of_toBitVec
   (Init/Data/String/Decode.lean): if x, y and z are valid continuation bytes and the char c has
   65536 <= c.val and the bits of w x y z (hc), then assemble₄ w x y z = some c.  The import times
   out on Lean's proof, whose simp_all and omega steps compute with literals of 5000 or more
   (written as chains of doublings).  This proof takes Lean's steps: helper₆
   with toBitVec_val_assemble₄ leaves (assemble₄ w x y z).isSome = true; c.val is
   r = assemble₄Unchecked w x y z by UInt32.eq_of_toBitVec_eq, hc and toBitVec_assemble₄Unchecked;
   in assemble₄ the byte test is false by hx, hy and hz, r < 65536 is false by hc₀, and
   1114111 < r is false by c.valid and _proof_1_8 (Assemble4EqSomeOfToBitVec.v).  The UInt32
   comparisons are read as Nat bounds with RootU32.mod_two32 and closed by lia (RootNat.v). *)
Module Assemble4OfToBitVecM.
Abbreviation to_eq := RootEq.to_eq.
Abbreviation of_eq := RootEq.of_eq.
(* the [else] branch of a [dite] whose condition is false *)
Lemma dite_false (A : Type) (c : SProp) (d : Decidable c) (t : c -> A) (e : Not c -> A) (h : Not c) :
  dite A c d t e = e h.
Proof.
  destruct d as [b r]. destruct b;
    [ reflexivity | cut Logic.False; [ intros [] | exact (match h r return Logic.False with end) ] ].
Qed.
End Assemble4OfToBitVecM.
Definition Assemble4OfToBitVec_checked :
  (forall (v_w : UInt8), (forall (v_x : UInt8), (forall (v_y : UInt8), (forall (v_z : UInt8), (forall (v_hx : (@LeanImport.Lean.eq Bool (@ByteArray_utf8DecodeChar__q_isInvalidContinuationByte v_x) Bool_false)), (forall (v_hy : (@LeanImport.Lean.eq Bool (@ByteArray_utf8DecodeChar__q_isInvalidContinuationByte v_y) Bool_false)), (forall (v_hz : (@LeanImport.Lean.eq Bool (@ByteArray_utf8DecodeChar__q_isInvalidContinuationByte v_z) Bool_false)), (forall (v_c : Char), (forall (v_hc_UU2080_ : (@LE_le_inst1 UInt32 instLEUInt32 (@OfNat_ofNat_inst1 UInt32 RootNat.L65536 (@UInt32_instOfNat RootNat.L65536)) (@Char_val v_c))), (forall (v_hc : (@LeanImport.Lean.eq (@BitVec (@OfNat_ofNat_inst1 Nat 32%Nat (@instOfNatNat 32%Nat))) (@UInt32_toBitVec (@Char_val v_c)) (@BitVec_setWidth (@HAdd_hAdd_inst7 Nat Nat Nat (@instHAdd_inst1 Nat instAddNat) (@HAdd_hAdd_inst7 Nat Nat Nat (@instHAdd_inst1 Nat instAddNat) (@HAdd_hAdd_inst7 Nat Nat Nat (@instHAdd_inst1 Nat instAddNat) (@OfNat_ofNat_inst1 Nat 3%Nat (@instOfNatNat 3%Nat)) (@OfNat_ofNat_inst1 Nat 6%Nat (@instOfNatNat 6%Nat))) (@OfNat_ofNat_inst1 Nat 6%Nat (@instOfNatNat 6%Nat))) (@OfNat_ofNat_inst1 Nat 6%Nat (@instOfNatNat 6%Nat))) (@OfNat_ofNat_inst1 Nat 32%Nat (@instOfNatNat 32%Nat)) (@HAppend_hAppend_inst7 (@BitVec (@HAdd_hAdd_inst7 Nat Nat Nat (@instHAdd_inst1 Nat instAddNat) (@HAdd_hAdd_inst7 Nat Nat Nat (@instHAdd_inst1 Nat instAddNat) (@OfNat_ofNat_inst1 Nat 3%Nat (@instOfNatNat 3%Nat)) (@OfNat_ofNat_inst1 Nat 6%Nat (@instOfNatNat 6%Nat))) (@OfNat_ofNat_inst1 Nat 6%Nat (@instOfNatNat 6%Nat)))) (@BitVec (@OfNat_ofNat_inst1 Nat 6%Nat (@instOfNatNat 6%Nat))) (@BitVec (@HAdd_hAdd_inst7 Nat Nat Nat (@instHAdd_inst1 Nat instAddNat) (@HAdd_hAdd_inst7 Nat Nat Nat (@instHAdd_inst1 Nat instAddNat) (@HAdd_hAdd_inst7 Nat Nat Nat (@instHAdd_inst1 Nat instAddNat) (@OfNat_ofNat_inst1 Nat 3%Nat (@instOfNatNat 3%Nat)) (@OfNat_ofNat_inst1 Nat 6%Nat (@instOfNatNat 6%Nat))) (@OfNat_ofNat_inst1 Nat 6%Nat (@instOfNatNat 6%Nat))) (@OfNat_ofNat_inst1 Nat 6%Nat (@instOfNatNat 6%Nat)))) (@BitVec_instHAppendHAddNat (@HAdd_hAdd_inst7 Nat Nat Nat (@instHAdd_inst1 Nat instAddNat) (@HAdd_hAdd_inst7 Nat Nat Nat (@instHAdd_inst1 Nat instAddNat) (@OfNat_ofNat_inst1 Nat 3%Nat (@instOfNatNat 3%Nat)) (@OfNat_ofNat_inst1 Nat 6%Nat (@instOfNatNat 6%Nat))) (@OfNat_ofNat_inst1 Nat 6%Nat (@instOfNatNat 6%Nat))) (@OfNat_ofNat_inst1 Nat 6%Nat (@instOfNatNat 6%Nat))) (@HAppend_hAppend_inst7 (@BitVec (@HAdd_hAdd_inst7 Nat Nat Nat (@instHAdd_inst1 Nat instAddNat) (@OfNat_ofNat_inst1 Nat 3%Nat (@instOfNatNat 3%Nat)) (@OfNat_ofNat_inst1 Nat 6%Nat (@instOfNatNat 6%Nat)))) (@BitVec (@OfNat_ofNat_inst1 Nat 6%Nat (@instOfNatNat 6%Nat))) (@BitVec (@HAdd_hAdd_inst7 Nat Nat Nat (@instHAdd_inst1 Nat instAddNat) (@HAdd_hAdd_inst7 Nat Nat Nat (@instHAdd_inst1 Nat instAddNat) (@OfNat_ofNat_inst1 Nat 3%Nat (@instOfNatNat 3%Nat)) (@OfNat_ofNat_inst1 Nat 6%Nat (@instOfNatNat 6%Nat))) (@OfNat_ofNat_inst1 Nat 6%Nat (@instOfNatNat 6%Nat)))) (@BitVec_instHAppendHAddNat (@HAdd_hAdd_inst7 Nat Nat Nat (@instHAdd_inst1 Nat instAddNat) (@OfNat_ofNat_inst1 Nat 3%Nat (@instOfNatNat 3%Nat)) (@OfNat_ofNat_inst1 Nat 6%Nat (@instOfNatNat 6%Nat))) (@OfNat_ofNat_inst1 Nat 6%Nat (@instOfNatNat 6%Nat))) (@HAppend_hAppend_inst7 (@BitVec (@OfNat_ofNat_inst1 Nat 3%Nat (@instOfNatNat 3%Nat))) (@BitVec (@OfNat_ofNat_inst1 Nat 6%Nat (@instOfNatNat 6%Nat))) (@BitVec (@HAdd_hAdd_inst7 Nat Nat Nat (@instHAdd_inst1 Nat instAddNat) (@OfNat_ofNat_inst1 Nat 3%Nat (@instOfNatNat 3%Nat)) (@OfNat_ofNat_inst1 Nat 6%Nat (@instOfNatNat 6%Nat)))) (@BitVec_instHAppendHAddNat (@OfNat_ofNat_inst1 Nat 3%Nat (@instOfNatNat 3%Nat)) (@OfNat_ofNat_inst1 Nat 6%Nat (@instOfNatNat 6%Nat))) (@BitVec_setWidth (@OfNat_ofNat_inst1 Nat 8%Nat (@instOfNatNat 8%Nat)) (@OfNat_ofNat_inst1 Nat 3%Nat (@instOfNatNat 3%Nat)) (@UInt8_toBitVec v_w)) (@BitVec_setWidth (@OfNat_ofNat_inst1 Nat 8%Nat (@instOfNatNat 8%Nat)) (@OfNat_ofNat_inst1 Nat 6%Nat (@instOfNatNat 6%Nat)) (@UInt8_toBitVec v_x))) (@BitVec_setWidth (@OfNat_ofNat_inst1 Nat 8%Nat (@instOfNatNat 8%Nat)) (@OfNat_ofNat_inst1 Nat 6%Nat (@instOfNatNat 6%Nat)) (@UInt8_toBitVec v_y))) (@BitVec_setWidth (@OfNat_ofNat_inst1 Nat 8%Nat (@instOfNatNat 8%Nat)) (@OfNat_ofNat_inst1 Nat 6%Nat (@instOfNatNat 6%Nat)) (@UInt8_toBitVec v_z)))))), (@LeanImport.Lean.eq (@Option_inst1 Char) (@ByteArray_utf8DecodeChar__q_assemble_UU2084_ v_w v_x v_y v_z) (@Option_some_inst1 Char v_c)))))))))))).
Proof.
  intros w x y z hx hy hz c hc0 hc.
  assert (ec : Char_val c = ByteArray_utf8DecodeChar__q_assemble_UU2084_Unchecked w x y z).
  { apply Assemble4OfToBitVecM.to_eq. apply UInt32_eq_of_toBitVec_eq. apply Assemble4OfToBitVecM.of_eq.
    exact (Logic.eq_trans (Assemble4OfToBitVecM.to_eq _ _ _ hc)
      (Logic.eq_sym (Assemble4OfToBitVecM.to_eq _ _ _ (ToBitVecAssemble4Unchecked_checked w x y z)))). }
  assert (n1 : Not (LT_lt_inst1 UInt32 instLTUInt32 (ByteArray_utf8DecodeChar__q_assemble_UU2084_Unchecked w x y z)
    (OfNat_ofNat_inst1 UInt32 RootNat.L65536 (UInt32_instOfNat RootNat.L65536)))).
  { intros H.
    change (LT_lt_inst1 Nat instLTNat (UInt32_toNat (ByteArray_utf8DecodeChar__q_assemble_UU2084_Unchecked w x y z))
      (RootNat.nMod (OfNat_ofNat_inst1 Nat RootNat.L65536 (instOfNatNat RootNat.L65536)) RootU32.two32)) in H.
    change (LE_le_inst1 Nat instLENat
      (RootNat.nMod (OfNat_ofNat_inst1 Nat RootNat.L65536 (instOfNatNat RootNat.L65536)) RootU32.two32)
      (UInt32_toNat (Char_val c))) in hc0.
    rewrite RootU32.mod_two32 in H by RootU32.lit_bound.
    rewrite RootU32.mod_two32 in hc0 by RootU32.lit_bound.
    rewrite ec in hc0.
    RootNat.absurd. }
  assert (n2 : Not (LT_lt_inst1 UInt32 instLTUInt32
    (OfNat_ofNat_inst1 UInt32 RootNat.L1114111 (UInt32_instOfNat RootNat.L1114111)) (ByteArray_utf8DecodeChar__q_assemble_UU2084_Unchecked w x y z))).
  { intros H.
    change (LT_lt_inst1 Nat instLTNat
      (RootNat.nMod (OfNat_ofNat_inst1 Nat RootNat.L1114111 (instOfNatNat RootNat.L1114111)) RootU32.two32)
      (UInt32_toNat (ByteArray_utf8DecodeChar__q_assemble_UU2084_Unchecked w x y z))) in H.
    rewrite RootU32.mod_two32 in H by RootU32.lit_bound.
    pose proof (Char_valid c) as hv. rewrite ec in hv.
    exact (Assemble4EqSomeOfToBitVec_checked w x y z (And_intro _ _ H hv)). }
  refine (_private_Init_Data_String_Decode0_ByteArray_utf8DecodeChar__q_helper_UU2086_ c (ByteArray_utf8DecodeChar__q_assemble_UU2084_ w x y z) _ hc
    (_private_Init_Data_String_Decode0_ByteArray_utf8DecodeChar__q_toBitVec_val_assemble_UU2084_ w x y z) _).
  apply Assemble4OfToBitVecM.of_eq.
  cbv beta zeta delta [ByteArray_utf8DecodeChar__q_assemble_UU2084_].
  rewrite (Assemble4OfToBitVecM.to_eq _ _ _ hx), (Assemble4OfToBitVecM.to_eq _ _ _ hy),
    (Assemble4OfToBitVecM.to_eq _ _ _ hz).
  rewrite RootNat.ite_false by reflexivity.
  rewrite (Assemble4OfToBitVecM.dite_false _ _ _ _ _ n1). cbv beta.
  rewrite (Assemble4OfToBitVecM.dite_false _ _ _ _ _ n2).
  reflexivity.
Qed.
Register Assemble4OfToBitVec_checked as lean._private_Init_Data_String_Decode0_ByteArray_utf8DecodeChar__q_assemble_UU2084__eq_some_of_toBitVec.checked.
