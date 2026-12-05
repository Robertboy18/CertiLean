(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement (patch 0009) for Lean's
   ByteArray.utf8DecodeChar?.assemble₃._proof_7: if the three-byte code point
   v = ((w &&& 15).toUInt32 <<< 12) ||| ((x &&& 63).toUInt32 <<< 6) |||
   (y &&& 63).toUInt32 (assemble₃Unchecked) is not in 55296 <= v <= 57343
   (UInt32 comparisons), then v.isValidChar.  The import times out on Lean's
   proof (literals of 5000 or more, written as chains of doublings).  This proof bounds v.toNat by 2 ^ 20 < 1114112: by
   UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32 and
   Nat.shiftLeft_eq, v.toNat = a * 2 ^ 12 ||| b * 2 ^ 6 ||| c for UInt8
   values a, b, c < 2 ^ 8 (the bound of their BitVec 8), and
   Nat.or_lt_two_pow bounds that.  It reads the hypothesis as Nat bounds of
   v.toNat (RootU32.v) and splits on v.toNat < 55296 in nat; lia closes
   the bounds (RootNat.v). *)
Module Assemble3Proof7M.
Import RootNat.
Abbreviation to_eq := (RootEq.to_eq Nat).
Abbreviation two := (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)).
Abbreviation nOr := (HOr_hOr_inst7 Nat Nat Nat (instHOrOfOrOp_inst1 Nat Nat_instOrOp)).
Abbreviation shl32 := (HShiftLeft_hShiftLeft_inst7 UInt32 UInt32 UInt32 (instHShiftLeftOfShiftLeft_inst1 UInt32 instShiftLeftUInt32)).
Lemma u8 (b : UInt8) : LT_lt_inst1 Nat instLTNat (UInt8_toNat b) (nPow two (OfNat_ofNat_inst1 Nat 8 (instOfNatNat 8))).
Proof. exact (LeanImport.Lean.isLt _ (BitVec_toFin _ (UInt8_toBitVec b))). Qed.
(* [pnorm]: like RootNat.norm, but expands [Nat.pow 2 n] to a product of
   twos (as RootU32.pow_lia) instead of computing it in unary. *)
Ltac pnorm := repeat first [ rewrite ofnat_nat | rewrite of_add | rewrite of_mul | rewrite of_pow
                           | rewrite of_double | progress cbn [nat_of_Nat] ];
  repeat rewrite Nat.pow_succ_r'; rewrite ?Nat.pow_0_r.
Ltac pnorm_in H := apply of_le in H;
  repeat first [ rewrite ofnat_nat in H | rewrite of_add in H | rewrite of_mul in H | rewrite of_pow in H
               | rewrite of_double in H | progress cbn [nat_of_Nat] in H ];
  repeat rewrite Nat.pow_succ_r' in H; rewrite ?Nat.pow_0_r in H.
(* (b.toUInt32 <<< k).toNat = b.toNat * 2 ^ k for a literal k <= 24 *)
Ltac shl_tac b :=
  rewrite (to_eq _ _ (UInt32_toNat_shiftLeft_checked _ _)), (to_eq _ _ (UInt8_toNat_toUInt32 _));
  rewrite RootU32.lit by RootU32.lit_bound;
  rewrite (mod_small _ (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32))) by (pnorm; lia);
  rewrite (to_eq _ _ (Nat_shiftLeft_eq _ _));
  apply mod_small; pose proof (u8 b) as hb; pnorm_in hb; pnorm; lia.
Lemma shl12 (b : UInt8) :
  UInt32_toNat (shl32 (UInt8_toUInt32 b) (OfNat_ofNat_inst1 UInt32 12 (UInt32_instOfNat 12)))
  = nMul (UInt8_toNat b) (nPow two 12).
Proof. shl_tac b. Qed.
Lemma shl6 (b : UInt8) :
  UInt32_toNat (shl32 (UInt8_toUInt32 b) (OfNat_ofNat_inst1 UInt32 6 (UInt32_instOfNat 6)))
  = nMul (UInt8_toNat b) (nPow two 6).
Proof. shl_tac b. Qed.
Lemma fin (a b c : Nat) : LT_lt_inst1 Nat instLTNat a (nPow two (OfNat_ofNat_inst1 Nat 8 (instOfNatNat 8))) -> LT_lt_inst1 Nat instLTNat b (nPow two (OfNat_ofNat_inst1 Nat 8 (instOfNatNat 8))) -> LT_lt_inst1 Nat instLTNat c (nPow two (OfNat_ofNat_inst1 Nat 8 (instOfNatNat 8))) ->
  LT_lt_inst1 Nat instLTNat (nOr (nOr (nMul a (nPow two (OfNat_ofNat_inst1 Nat 12 (instOfNatNat 12)))) (nMul b (nPow two (OfNat_ofNat_inst1 Nat 6 (instOfNatNat 6))))) c) (OfNat_ofNat_inst1 Nat RootNat.L1114112 (instOfNatNat RootNat.L1114112)).
Proof.
  intros ha hb hc. cut (LT_lt_inst1 Nat instLTNat (nOr (nOr (nMul a (nPow two (OfNat_ofNat_inst1 Nat 12 (instOfNatNat 12)))) (nMul b (nPow two (OfNat_ofNat_inst1 Nat 6 (instOfNatNat 6))))) c) (nPow two (OfNat_ofNat_inst1 Nat 20 (instOfNatNat 20)))).
  - intros h. pnorm_in h. apply to_le. pnorm. lia.
  - apply Nat_or_lt_two_pow; [ apply Nat_or_lt_two_pow; [ pnorm_in ha | pnorm_in hb ] | pnorm_in hc ];
      apply to_le; pnorm; lia.
Qed.
Lemma bound (w x y : UInt8) :
  LT_lt_inst1 Nat instLTNat (UInt32_toNat (ByteArray_utf8DecodeChar__q_assemble_UU2083_Unchecked w x y)) (OfNat_ofNat_inst1 Nat RootNat.L1114112 (instOfNatNat RootNat.L1114112)).
Proof.
  cbv beta zeta delta [ByteArray_utf8DecodeChar__q_assemble_UU2083_Unchecked].
  repeat rewrite (to_eq _ _ (UInt32_toNat_or _ _)).
  rewrite shl12, shl6, (to_eq _ _ (UInt8_toNat_toUInt32 _)).
  apply fin; apply u8.
Qed.
End Assemble3Proof7M.
Definition Assemble3Proof7_checked :
  forall (v_w : UInt8), forall (v_x : UInt8), forall (v_y : UInt8), @Not (@And (@LE_le_inst1 UInt32 instLEUInt32 (@OfNat_ofNat_inst1 UInt32 RootNat.L55296 (@UInt32_instOfNat RootNat.L55296)) (@ByteArray_utf8DecodeChar__q_assemble_UU2083_Unchecked v_w v_x v_y)) (@LE_le_inst1 UInt32 instLEUInt32 (@ByteArray_utf8DecodeChar__q_assemble_UU2083_Unchecked v_w v_x v_y) (@OfNat_ofNat_inst1 UInt32 RootNat.L57343 (@UInt32_instOfNat RootNat.L57343)))) -> @UInt32_isValidChar (@ByteArray_utf8DecodeChar__q_assemble_UU2083_Unchecked v_w v_x v_y).
Proof.
  intros w x y H.
  pose proof (Assemble3Proof7M.bound w x y) as hv.
  revert H hv. generalize (ByteArray_utf8DecodeChar__q_assemble_UU2083_Unchecked w x y) as v. intros v H hv.
  change (Not (And
    (LE_le_inst1 Nat instLENat
       (RootNat.nMod (OfNat_ofNat_inst1 Nat RootNat.L55296 (instOfNatNat RootNat.L55296)) RootU32.two32)
       (UInt32_toNat v))
    (LE_le_inst1 Nat instLENat (UInt32_toNat v)
       (RootNat.nMod (OfNat_ofNat_inst1 Nat RootNat.L57343 (instOfNatNat RootNat.L57343)) RootU32.two32)))) in H.
  rewrite RootU32.mod_two32 in H by RootU32.lit_bound.
  rewrite RootU32.mod_two32 in H by RootU32.lit_bound.
  unfold UInt32_isValidChar, Nat_isValidChar.
  pose proof hv as hn. Assemble3Proof7M.pnorm_in hn.
  destruct (Nat.lt_ge_cases (nat_of_Nat (UInt32_toNat v)) (nat_of_Nat RootNat.L55296)) as [h1|h1];
    repeat first [ rewrite RootNat.of_double in h1 | progress cbn [nat_of_Nat] in h1 ].
  - apply Or_inl. apply RootNat.to_le. Assemble3Proof7M.pnorm. lia.
  - destruct (Nat.le_gt_cases (nat_of_Nat (UInt32_toNat v)) (nat_of_Nat RootNat.L57343)) as [h2|h2];
      repeat first [ rewrite RootNat.of_double in h2 | progress cbn [nat_of_Nat] in h2 ].
    + assert (hA : LE_le_inst1 Nat instLENat (OfNat_ofNat_inst1 Nat RootNat.L55296 (instOfNatNat RootNat.L55296))
                     (UInt32_toNat v)) by (apply RootNat.to_le; Assemble3Proof7M.pnorm; lia).
      assert (hB : LE_le_inst1 Nat instLENat (UInt32_toNat v)
                     (OfNat_ofNat_inst1 Nat RootNat.L57343 (instOfNatNat RootNat.L57343)))
        by (apply RootNat.to_le; Assemble3Proof7M.pnorm; lia).
      exact (match H (And_intro _ _ hA hB) with end).
    + apply Or_inr. apply And_intro; apply RootNat.to_le; Assemble3Proof7M.pnorm; lia.
Qed.
Register Assemble3Proof7_checked as lean.ByteArray_utf8DecodeChar__q_assemble_UU2083___proof_7.checked.
