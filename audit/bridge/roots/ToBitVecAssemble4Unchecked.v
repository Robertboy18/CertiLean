(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement (patch 0009) for Lean's
   ByteArray.utf8DecodeChar?.toBitVec_assemble₄Unchecked (Init/Data/String/Decode.lean):
   the UInt32 [assemble₄Unchecked] is the BitVec concatenation of the payload bits
   [w.toBitVec.setWidth 3 ++ x.toBitVec.setWidth 6 ++ y.toBitVec.setWidth 6 ++ z.toBitVec.setWidth 6], widened to 32 bits.  The import times out on Lean's proof (rw with
   UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, helper₃ and BitVec.setWidth_append_append_append_eq_shiftLeft_setWidth_or), whose
   conversions reduce each shift amount [(k : UInt32).toBitVec % 32] through [k % 2 ^ 32] on the
   unary Nat.  This proof takes the same steps, but first proves
   [((k : UInt32).toBitVec % 32).toNat = k] (lemma [shl]) with RootU32.lit, RootU32.mod_two32
   and RootNat.mod_small (lia, no unary [2 ^ 32]). *)
Module ToBitVecAssemble4UncheckedM.
Import RootNat.
Abbreviation to_eq := RootEq.to_eq.
Abbreviation of_eq := RootEq.of_eq.
Abbreviation N32 := (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32)).
Abbreviation BV32 := (BitVec N32).
Abbreviation BMOD := (HMod_hMod_inst7 BV32 BV32 BV32 (instHMod_inst1 BV32 (BitVec_instMod N32))).
Abbreviation B32 := (OfNat_ofNat_inst1 BV32 32 (BitVec_instOfNat N32 32)).
Abbreviation BSHL := (HShiftLeft_hShiftLeft_inst7 BV32 Nat BV32 (BitVec_instHShiftLeftNat N32)).
Abbreviation shl32 := (HShiftLeft_hShiftLeft_inst7 UInt32 UInt32 UInt32 (instHShiftLeftOfShiftLeft_inst1 UInt32 instShiftLeftUInt32)).
Abbreviation AND8 := (HAnd_hAnd_inst7 UInt8 UInt8 UInt8 (instHAndOfAndOp_inst1 UInt8 instAndOpUInt8)).
(* [a <<< k] for a literal [k < 32]: the shift amount [((k : UInt32).toBitVec % 32).toNat] is [k] *)
Lemma shl (a : UInt32) (k : Nat) : (nat_of_Nat k < 32)%nat ->
  UInt32_toBitVec (shl32 a (OfNat_ofNat_inst1 UInt32 k (UInt32_instOfNat k))) = BSHL (UInt32_toBitVec a) k.
Proof.
  intros hk.
  change (BSHL (UInt32_toBitVec a) (nMod (UInt32_toNat (OfNat_ofNat_inst1 UInt32 k (UInt32_instOfNat k)))
    (nMod 32 RootU32.two32)) = BSHL (UInt32_toBitVec a) k).
  rewrite (RootU32.lit k) by (RootU32.pow_lia).
  rewrite (RootU32.mod_two32 32) by RootU32.lit_bound.
  rewrite (mod_small k 32) by (cbn [nat_of_Nat]; lia).
  reflexivity.
Qed.
Lemma lt3 : LT_lt_inst1 Nat instLTNat (OfNat_ofNat_inst1 Nat 3 (instOfNatNat 3)) (OfNat_ofNat_inst1 Nat 8 (instOfNatNat 8)).
Proof. apply to_le. norm. lia. Qed.
Lemma lt6 : LT_lt_inst1 Nat instLTNat (OfNat_ofNat_inst1 Nat 6 (instOfNatNat 6)) (OfNat_ofNat_inst1 Nat 8 (instOfNatNat 8)).
Proof. apply to_le. norm. lia. Qed.
End ToBitVecAssemble4UncheckedM.
Definition ToBitVecAssemble4Unchecked_checked :
  forall (v_w v_x v_y v_z : UInt8),
  @LeanImport.Lean.eq (BitVec (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32)))
    (UInt32_toBitVec (ByteArray_utf8DecodeChar__q_assemble_UU2084_Unchecked v_w v_x v_y v_z))
    (BitVec_setWidth (HAdd_hAdd_inst7 Nat Nat Nat (instHAdd_inst1 Nat instAddNat) (HAdd_hAdd_inst7 Nat Nat Nat (instHAdd_inst1 Nat instAddNat) (HAdd_hAdd_inst7 Nat Nat Nat (instHAdd_inst1 Nat instAddNat) (OfNat_ofNat_inst1 Nat 3 (instOfNatNat 3)) (OfNat_ofNat_inst1 Nat 6 (instOfNatNat 6))) (OfNat_ofNat_inst1 Nat 6 (instOfNatNat 6))) (OfNat_ofNat_inst1 Nat 6 (instOfNatNat 6))) (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32))
      (HAppend_hAppend_inst7 (BitVec (HAdd_hAdd_inst7 Nat Nat Nat (instHAdd_inst1 Nat instAddNat) (HAdd_hAdd_inst7 Nat Nat Nat (instHAdd_inst1 Nat instAddNat) (OfNat_ofNat_inst1 Nat 3 (instOfNatNat 3)) (OfNat_ofNat_inst1 Nat 6 (instOfNatNat 6))) (OfNat_ofNat_inst1 Nat 6 (instOfNatNat 6)))) (BitVec (OfNat_ofNat_inst1 Nat 6 (instOfNatNat 6))) (BitVec (HAdd_hAdd_inst7 Nat Nat Nat (instHAdd_inst1 Nat instAddNat) (HAdd_hAdd_inst7 Nat Nat Nat (instHAdd_inst1 Nat instAddNat) (HAdd_hAdd_inst7 Nat Nat Nat (instHAdd_inst1 Nat instAddNat) (OfNat_ofNat_inst1 Nat 3 (instOfNatNat 3)) (OfNat_ofNat_inst1 Nat 6 (instOfNatNat 6))) (OfNat_ofNat_inst1 Nat 6 (instOfNatNat 6))) (OfNat_ofNat_inst1 Nat 6 (instOfNatNat 6)))) (BitVec_instHAppendHAddNat (HAdd_hAdd_inst7 Nat Nat Nat (instHAdd_inst1 Nat instAddNat) (HAdd_hAdd_inst7 Nat Nat Nat (instHAdd_inst1 Nat instAddNat) (OfNat_ofNat_inst1 Nat 3 (instOfNatNat 3)) (OfNat_ofNat_inst1 Nat 6 (instOfNatNat 6))) (OfNat_ofNat_inst1 Nat 6 (instOfNatNat 6))) (OfNat_ofNat_inst1 Nat 6 (instOfNatNat 6))) (HAppend_hAppend_inst7 (BitVec (HAdd_hAdd_inst7 Nat Nat Nat (instHAdd_inst1 Nat instAddNat) (OfNat_ofNat_inst1 Nat 3 (instOfNatNat 3)) (OfNat_ofNat_inst1 Nat 6 (instOfNatNat 6)))) (BitVec (OfNat_ofNat_inst1 Nat 6 (instOfNatNat 6))) (BitVec (HAdd_hAdd_inst7 Nat Nat Nat (instHAdd_inst1 Nat instAddNat) (HAdd_hAdd_inst7 Nat Nat Nat (instHAdd_inst1 Nat instAddNat) (OfNat_ofNat_inst1 Nat 3 (instOfNatNat 3)) (OfNat_ofNat_inst1 Nat 6 (instOfNatNat 6))) (OfNat_ofNat_inst1 Nat 6 (instOfNatNat 6)))) (BitVec_instHAppendHAddNat (HAdd_hAdd_inst7 Nat Nat Nat (instHAdd_inst1 Nat instAddNat) (OfNat_ofNat_inst1 Nat 3 (instOfNatNat 3)) (OfNat_ofNat_inst1 Nat 6 (instOfNatNat 6))) (OfNat_ofNat_inst1 Nat 6 (instOfNatNat 6))) (HAppend_hAppend_inst7 (BitVec (OfNat_ofNat_inst1 Nat 3 (instOfNatNat 3))) (BitVec (OfNat_ofNat_inst1 Nat 6 (instOfNatNat 6))) (BitVec (HAdd_hAdd_inst7 Nat Nat Nat (instHAdd_inst1 Nat instAddNat) (OfNat_ofNat_inst1 Nat 3 (instOfNatNat 3)) (OfNat_ofNat_inst1 Nat 6 (instOfNatNat 6)))) (BitVec_instHAppendHAddNat (OfNat_ofNat_inst1 Nat 3 (instOfNatNat 3)) (OfNat_ofNat_inst1 Nat 6 (instOfNatNat 6))) (BitVec_setWidth (OfNat_ofNat_inst1 Nat 8 (instOfNatNat 8)) (OfNat_ofNat_inst1 Nat 3 (instOfNatNat 3)) (UInt8_toBitVec v_w)) (BitVec_setWidth (OfNat_ofNat_inst1 Nat 8 (instOfNatNat 8)) (OfNat_ofNat_inst1 Nat 6 (instOfNatNat 6)) (UInt8_toBitVec v_x))) (BitVec_setWidth (OfNat_ofNat_inst1 Nat 8 (instOfNatNat 8)) (OfNat_ofNat_inst1 Nat 6 (instOfNatNat 6)) (UInt8_toBitVec v_y))) (BitVec_setWidth (OfNat_ofNat_inst1 Nat 8 (instOfNatNat 8)) (OfNat_ofNat_inst1 Nat 6 (instOfNatNat 6)) (UInt8_toBitVec v_z)))).
Proof.
  intros w x y z. apply ToBitVecAssemble4UncheckedM.of_eq.
  cbv beta zeta delta [ByteArray_utf8DecodeChar__q_assemble_UU2084_Unchecked].
  repeat rewrite (ToBitVecAssemble4UncheckedM.to_eq _ _ _ (UInt32_toBitVec_or _ _)).
  rewrite (ToBitVecAssemble4UncheckedM.shl _ 6) by (cbn [nat_of_Nat]; lia).
  rewrite (ToBitVecAssemble4UncheckedM.shl _ 12) by (cbn [nat_of_Nat]; lia).
  rewrite (ToBitVecAssemble4UncheckedM.shl _ 18) by (cbn [nat_of_Nat]; lia).
  rewrite (ToBitVecAssemble4UncheckedM.to_eq _ _ _ (Helper3_checked w _ ToBitVecAssemble4UncheckedM.lt3 : LeanImport.Lean.eq (UInt32_toBitVec (UInt8_toUInt32 (ToBitVecAssemble4UncheckedM.AND8 w (OfNat_ofNat_inst1 UInt8 7 (UInt8_instOfNat 7))))) _)).
  rewrite (ToBitVecAssemble4UncheckedM.to_eq _ _ _ (Helper3_checked x _ ToBitVecAssemble4UncheckedM.lt6 : LeanImport.Lean.eq (UInt32_toBitVec (UInt8_toUInt32 (ToBitVecAssemble4UncheckedM.AND8 x (OfNat_ofNat_inst1 UInt8 63 (UInt8_instOfNat 63))))) _)).
  rewrite (ToBitVecAssemble4UncheckedM.to_eq _ _ _ (Helper3_checked y _ ToBitVecAssemble4UncheckedM.lt6 : LeanImport.Lean.eq (UInt32_toBitVec (UInt8_toUInt32 (ToBitVecAssemble4UncheckedM.AND8 y (OfNat_ofNat_inst1 UInt8 63 (UInt8_instOfNat 63))))) _)).
  rewrite (ToBitVecAssemble4UncheckedM.to_eq _ _ _ (Helper3_checked z _ ToBitVecAssemble4UncheckedM.lt6 : LeanImport.Lean.eq (UInt32_toBitVec (UInt8_toUInt32 (ToBitVecAssemble4UncheckedM.AND8 z (OfNat_ofNat_inst1 UInt8 63 (UInt8_instOfNat 63))))) _)).
  symmetry. apply ToBitVecAssemble4UncheckedM.to_eq.
  exact (BitVec_setWidth_append_append_append_eq_shiftLeft_setWidth_or _ _ _ _ _ _ _ _ _).
Qed.
Register ToBitVecAssemble4Unchecked_checked as lean._private_Init_Data_String_Decode0_ByteArray_utf8DecodeChar__q_toBitVec_assemble_UU2084_Unchecked.checked.
