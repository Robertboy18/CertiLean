(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement (patch 0009) for Lean's
   ByteArray.utf8DecodeChar?.assemble₂._proof_3: the two-byte code point
   v = ((w &&& 31).toUInt32 <<< 6) ||| (x &&& 63).toUInt32 (assemble₂Unchecked)
   satisfies v.toNat < 55296 or 57343 < v.toNat < 1114112.  The import times
   out on Lean's proof (literals of 5000 or more, written as chains of
   doublings).  This proof takes the left disjunct: by
   UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32 and
   Nat.shiftLeft_eq, v.toNat = b * 2 ^ 6 ||| c for UInt8 values b, c < 2 ^ 8
   (the bound of their BitVec 8), and Nat.or_lt_two_pow bounds that by
   2 ^ 14 < 55296; lia closes the bounds in nat (RootNat.v, RootU32.v). *)
Module Assemble2Proof3M.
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
Lemma shl6 (b : UInt8) :
  UInt32_toNat (shl32 (UInt8_toUInt32 b) (OfNat_ofNat_inst1 UInt32 6 (UInt32_instOfNat 6)))
  = nMul (UInt8_toNat b) (nPow two 6).
Proof. shl_tac b. Qed.
Lemma fin (a b : Nat) : LT_lt_inst1 Nat instLTNat a (nPow two (OfNat_ofNat_inst1 Nat 8 (instOfNatNat 8))) -> LT_lt_inst1 Nat instLTNat b (nPow two (OfNat_ofNat_inst1 Nat 8 (instOfNatNat 8))) ->
  LT_lt_inst1 Nat instLTNat (nOr (nMul a (nPow two (OfNat_ofNat_inst1 Nat 6 (instOfNatNat 6)))) b) (OfNat_ofNat_inst1 Nat RootNat.L55296 (instOfNatNat RootNat.L55296)).
Proof.
  intros ha hb. cut (LT_lt_inst1 Nat instLTNat (nOr (nMul a (nPow two (OfNat_ofNat_inst1 Nat 6 (instOfNatNat 6)))) b) (nPow two (OfNat_ofNat_inst1 Nat 14 (instOfNatNat 14)))).
  - intros h. pnorm_in h. apply to_le. pnorm. lia.
  - apply Nat_or_lt_two_pow; [ pnorm_in ha | pnorm_in hb ]; apply to_le; pnorm; lia.
Qed.
End Assemble2Proof3M.
Definition Assemble2Proof3_checked :
  forall (v_w : UInt8), forall (v_x : UInt8), @Or (@LT_lt_inst1 Nat instLTNat (@UInt32_toNat (@ByteArray_utf8DecodeChar__q_assemble_UU2082_Unchecked v_w v_x)) (@OfNat_ofNat_inst1 Nat RootNat.L55296 (@instOfNatNat RootNat.L55296))) (@And (@LT_lt_inst1 Nat instLTNat (@OfNat_ofNat_inst1 Nat RootNat.L57343 (@instOfNatNat RootNat.L57343)) (@UInt32_toNat (@ByteArray_utf8DecodeChar__q_assemble_UU2082_Unchecked v_w v_x))) (@LT_lt_inst1 Nat instLTNat (@UInt32_toNat (@ByteArray_utf8DecodeChar__q_assemble_UU2082_Unchecked v_w v_x)) (@OfNat_ofNat_inst1 Nat RootNat.L1114112 (@instOfNatNat RootNat.L1114112)))).
Proof.
  intros w x. apply Or_inl.
  cbv beta zeta delta [ByteArray_utf8DecodeChar__q_assemble_UU2082_Unchecked].
  rewrite (Assemble2Proof3M.to_eq _ _ (UInt32_toNat_or _ _)).
  rewrite Assemble2Proof3M.shl6, (Assemble2Proof3M.to_eq _ _ (UInt8_toNat_toUInt32 _)).
  apply Assemble2Proof3M.fin; apply Assemble2Proof3M.u8.
Qed.
Register Assemble2Proof3_checked as lean.ByteArray_utf8DecodeChar__q_assemble_UU2082___proof_3.checked.
