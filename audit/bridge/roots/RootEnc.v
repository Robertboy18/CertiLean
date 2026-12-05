(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* Lemmas for the checked replacements (patch 0009) of nine theorems of Lean's
   Init/Data/String/Decode.lean, loaded once (split.py
   "@alone") before the first of them, after RootNat.v (and no other Root file).  Every row's proof import
   stopped at the first of these, the UTF-8 encoder lemma
   String.toBitVec_getElem_utf8EncodeChar_zero_of_utf8Size_eq_two, with a Line Timeout: Lean's
   proofs (simpa with String.utf8EncodeChar_eq_cons_cons* and helper₄, or with helper and
   UInt8.toBitVec_and) leave Rocq's conversion to identify literal bit vectors such as [31#8] and
   [(allOnes 5).setWidth 8], or [192#8] and [6#3 ++ 0#5], and to reduce the UInt32 shift amount
   [(k : UInt32).toBitVec % 32] through [2 ^ 32] on the unary Nat.

   [byte] is the one lemma of the nine encoder facts: the bits of the byte
   [(x >>> k).toUInt8 &&& m ||| p] of String.utf8EncodeChar, for any shift [k] (given as [shr] or
   [shr_zero]) and any literals [m] and [p], are [((x.toBitVec >>> k).setWidth 8 &&& m#8) ||| p#8];
   each encoder fact is [byte] at its byte, with [m] and [p] rewritten by [m31] .. [p240] (proved
   on the toNat values, [lit8]) into the form of Lean's helper₄, which then closes it.  The two
   decoder facts (parseFirstByte_eq_oneMore/twoMore_iff_toBitVec) use RootDec.v instead.
   The lemmas name only constants in the closure of Lean's proof of each of the nine, so the
   export lists them before the first of the nine, whichever it is. *)
Module RootEnc.
Import RootNat.
(* RootU32.v's [two32], [mod_two32], [lit] and tactics, copied so that RootEnc.v needs only RootNat.v
   (RootU32.v also names instLTUInt32, which is not in the closure of the nine) *)
Abbreviation two32 := (nPow (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32))).
Lemma of_two32 : nat_of_Nat two32 = Nat.pow 2 32.
Proof. rewrite of_pow. reflexivity. Qed.
Ltac pow_lia :=
  rewrite ?of_two32, ?of_pow; cbn [nat_of_Nat]; repeat rewrite Nat.pow_succ_r'; rewrite ?Nat.pow_0_r; lia.
Lemma mod_two32 a : (nat_of_Nat a < Nat.pow 2 32)%nat -> nMod a two32 = a.
Proof. intros h. apply mod_small. rewrite of_two32. exact h. Qed.
Ltac norm_lit :=
  rewrite ?of_two32;
  repeat first [ rewrite ofnat_nat | rewrite of_add | rewrite of_double | progress cbn [nat_of_Nat] ].
(* the side condition of [mod_two32], [lit] and [lt_of] for a literal *)
Ltac lit_bound := norm_lit; pow_lia.
Lemma lit (k : Nat) : (nat_of_Nat k < Nat.pow 2 32)%nat ->
  UInt32_toNat (OfNat_ofNat_inst1 UInt32 k (UInt32_instOfNat k)) = k.
Proof. intros h. change (nMod k two32 = k). exact (mod_two32 k h). Qed.
Abbreviation to_eq := RootEq.to_eq.
Abbreviation of_eq := RootEq.of_eq.
Abbreviation tr := RootEq.tr.
Abbreviation sym := RootEq.sym.
Abbreviation N0 := (OfNat_ofNat_inst1 Nat 0 (instOfNatNat 0)).
Abbreviation N1 := (OfNat_ofNat_inst1 Nat 1 (instOfNatNat 1)).
Abbreviation N2 := (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)).
Abbreviation N3 := (OfNat_ofNat_inst1 Nat 3 (instOfNatNat 3)).
Abbreviation N4 := (OfNat_ofNat_inst1 Nat 4 (instOfNatNat 4)).
Abbreviation N5 := (OfNat_ofNat_inst1 Nat 5 (instOfNatNat 5)).
Abbreviation N6 := (OfNat_ofNat_inst1 Nat 6 (instOfNatNat 6)).
Abbreviation N8 := (OfNat_ofNat_inst1 Nat 8 (instOfNatNat 8)).
Abbreviation N32 := (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32)).
Abbreviation BV8 := (BitVec N8).
Abbreviation BV32 := (BitVec N32).
Abbreviation AND8 := (HAnd_hAnd_inst7 UInt8 UInt8 UInt8 (instHAndOfAndOp_inst1 UInt8 instAndOpUInt8)).
Abbreviation OR8 := (HOr_hOr_inst7 UInt8 UInt8 UInt8 (instHOrOfOrOp_inst1 UInt8 instOrOpUInt8)).
Abbreviation BAND8 := (HAnd_hAnd_inst7 BV8 BV8 BV8 (instHAndOfAndOp_inst1 BV8 (BitVec_instAndOp N8))).
Abbreviation BOR8 := (HOr_hOr_inst7 BV8 BV8 BV8 (instHOrOfOrOp_inst1 BV8 (BitVec_instOrOp N8))).
Abbreviation shr32 := (HShiftRight_hShiftRight_inst7 UInt32 UInt32 UInt32 (instHShiftRightOfShiftRight_inst1 UInt32 instShiftRightUInt32)).
Abbreviation BSHR := (HShiftRight_hShiftRight_inst7 BV32 Nat BV32 (BitVec_instHShiftRightNat N32)).
Abbreviation LU8 := (List_inst1 UInt8).
Abbreviation CONS := (List_cons_inst1 UInt8).
Abbreviation GET := (@GetElem_getElem_inst7 (List_inst1 UInt8) Nat UInt8
  (fun (v_as : List_inst1 UInt8) => (fun (v_i : Nat) => LT_lt_inst1 Nat instLTNat v_i (List_length_inst1 UInt8 v_as)))
  (List_instGetElemNatLtLength_inst1 UInt8)).
(* two [BitVec 8] with the same toNat literal *)
Lemma lit8 (a b : BV8) (n : Nat) :
  @LeanImport.Lean.eq Nat (BitVec_toNat N8 a) n -> @LeanImport.Lean.eq Nat (BitVec_toNat N8 b) n -> a = b.
Proof.
  intros ha hb. apply to_eq.
  exact (BitVec_eq_of_toNat_eq N8 a b
    (tr Nat (fun z => @LeanImport.Lean.eq Nat (BitVec_toNat N8 a) z) n (BitVec_toNat N8 b) (sym Nat _ _ hb) ha)).
Qed.
(* the masks and prefixes of the encoder, in the form of helper₄ *)
Lemma m31 : BitVec_ofNat N8 31 = BitVec_setWidth N5 N8 (BitVec_allOnes N5).
Proof. apply (lit8 _ _ 31); exact (LeanImport.Lean.eq_refl _). Qed.
Lemma m63 : BitVec_ofNat N8 63 = BitVec_setWidth N6 N8 (BitVec_allOnes N6).
Proof. apply (lit8 _ _ 63); exact (LeanImport.Lean.eq_refl _). Qed.
Lemma m15 : BitVec_ofNat N8 15 = BitVec_setWidth N4 N8 (BitVec_allOnes N4).
Proof. apply (lit8 _ _ 15); exact (LeanImport.Lean.eq_refl _). Qed.
Lemma m7 : BitVec_ofNat N8 7 = BitVec_setWidth N3 N8 (BitVec_allOnes N3).
Proof. apply (lit8 _ _ 7); exact (LeanImport.Lean.eq_refl _). Qed.
Lemma p192 : BitVec_ofNat N8 192 =
  HAppend_hAppend_inst7 (BitVec N3) (BitVec N5) BV8 (BitVec_instHAppendHAddNat N3 N5) (BitVec_ofNat N3 N6) (BitVec_ofNat N5 N0).
Proof. apply (lit8 _ _ 192); exact (LeanImport.Lean.eq_refl _). Qed.
Lemma p128 : BitVec_ofNat N8 128 =
  HAppend_hAppend_inst7 (BitVec N2) (BitVec N6) BV8 (BitVec_instHAppendHAddNat N2 N6) (BitVec_ofNat N2 N2) (BitVec_ofNat N6 N0).
Proof. apply (lit8 _ _ 128); exact (LeanImport.Lean.eq_refl _). Qed.
Lemma p224 : BitVec_ofNat N8 224 =
  HAppend_hAppend_inst7 (BitVec N4) (BitVec N4) BV8 (BitVec_instHAppendHAddNat N4 N4) (BitVec_ofNat N4 (OfNat_ofNat_inst1 Nat 14 (instOfNatNat 14))) (BitVec_ofNat N4 N0).
Proof. apply (lit8 _ _ 224); exact (LeanImport.Lean.eq_refl _). Qed.
Lemma p240 : BitVec_ofNat N8 240 =
  HAppend_hAppend_inst7 (BitVec N5) (BitVec N3) BV8 (BitVec_instHAppendHAddNat N5 N3) (BitVec_ofNat N5 (OfNat_ofNat_inst1 Nat 30 (instOfNatNat 30))) (BitVec_ofNat N3 N0).
Proof. apply (lit8 _ _ 240); exact (LeanImport.Lean.eq_refl _). Qed.
(* [a >>> k] for a literal [k < 32]: the shift amount [((k : UInt32).toBitVec % 32).toNat] is [k]
   (as ToBitVecAssemble2Unchecked.v's [shl]) *)
Lemma shr (a : UInt32) (k : Nat) : (nat_of_Nat k < 32)%nat ->
  UInt32_toBitVec (shr32 a (OfNat_ofNat_inst1 UInt32 k (UInt32_instOfNat k))) = BSHR (UInt32_toBitVec a) k.
Proof.
  intros hk.
  change (BSHR (UInt32_toBitVec a) (nMod (UInt32_toNat (OfNat_ofNat_inst1 UInt32 k (UInt32_instOfNat k)))
    (nMod 32 two32)) = BSHR (UInt32_toBitVec a) k).
  rewrite (lit k) by (pow_lia).
  rewrite (mod_two32 32) by lit_bound.
  rewrite (mod_small k 32) by (cbn [nat_of_Nat]; lia).
  reflexivity.
Qed.
Lemma shr_zero (y : BV32) : y = BSHR y 0.
Proof. apply to_eq. apply (BitVec_eq_of_toNat_eq N32). exact (LeanImport.Lean.eq_refl _). Qed.
(* [y.toUInt8.toBitVec = y.toBitVec.setWidth 8], on the toNat values (Lean's UInt32.toNat_toUInt8 and
   BitVec.toNat_setWidth, both in the closure of each of the nine; UInt32.toBitVec_toUInt8 is not in
   the closure of the three whose byte has no shift) *)
Lemma toUInt8_bv (y : UInt32) :
  UInt8_toBitVec (UInt32_toUInt8 y) = BitVec_setWidth N32 N8 (UInt32_toBitVec y).
Proof.
  apply to_eq. apply (BitVec_eq_of_toNat_eq N8).
  exact (tr Nat (fun z => @LeanImport.Lean.eq Nat (UInt8_toNat (UInt32_toUInt8 y)) z) _ _
    (sym _ _ _ (BitVec_toNat_setWidth N32 N8 (UInt32_toBitVec y))) (UInt32_toNat_toUInt8 y)).
Qed.
(* the general lemma: the bits of the byte [(y).toUInt8 &&& m ||| p] where [y.toBitVec = x.toBitVec >>> k] *)
Lemma byte (x y : UInt32) (k m p : Nat) :
  UInt32_toBitVec y = BSHR (UInt32_toBitVec x) k ->
  UInt8_toBitVec (OR8 (AND8 (UInt32_toUInt8 y) (OfNat_ofNat_inst1 UInt8 m (UInt8_instOfNat m)))
    (OfNat_ofNat_inst1 UInt8 p (UInt8_instOfNat p)))
  = BOR8 (BAND8 (BitVec_setWidth N32 N8 (BSHR (UInt32_toBitVec x) k)) (BitVec_ofNat N8 m)) (BitVec_ofNat N8 p).
Proof.
  intros hy.
  refine (Logic.eq_trans (to_eq _ _ _ (UInt8_toBitVec_or _ _)) _).
  refine (Logic.f_equal2 BOR8 _ (to_eq _ _ _ (UInt8_toBitVec_ofNat p))).
  refine (Logic.eq_trans (to_eq _ _ _ (UInt8_toBitVec_and _ _)) _).
  refine (Logic.f_equal2 BAND8 _ (to_eq _ _ _ (UInt8_toBitVec_ofNat m))).
  refine (Logic.eq_trans (toUInt8_bv y) _).
  exact (Logic.f_equal (BitVec_setWidth N32 N8) hy).
Qed.
(* [l[i]] after [l = l'] (the bound proofs are irrelevant) and the elements of a literal list *)
Lemma get_list0 (l l' : LU8) (i : Nat) (e : @LeanImport.Lean.eq LU8 l l') :
  forall (p : LT_lt_inst1 Nat instLTNat i (List_length_inst1 UInt8 l))
         (p' : LT_lt_inst1 Nat instLTNat i (List_length_inst1 UInt8 l')), GET l i p = GET l' i p'.
Proof.
  exact (match e in LeanImport.Lean.eq _ z return
    forall (p : LT_lt_inst1 Nat instLTNat i (List_length_inst1 UInt8 l))
           (p' : LT_lt_inst1 Nat instLTNat i (List_length_inst1 UInt8 z)), GET l i p = GET z i p'
    with LeanImport.Lean.eq_refl _ => fun p p' => Logic.eq_refl end).
Qed.
Lemma get_list (l l' : LU8) (i : Nat) (e : @LeanImport.Lean.eq LU8 l l')
  (p : LT_lt_inst1 Nat instLTNat i (List_length_inst1 UInt8 l)) :
  GET l i p = GET l' i (tr LU8 (fun z => LT_lt_inst1 Nat instLTNat i (List_length_inst1 UInt8 z)) l l' e p).
Proof. exact (get_list0 l l' i e p _). Qed.
Lemma get0 (a : UInt8) (l : LU8) (p : LT_lt_inst1 Nat instLTNat N0 (List_length_inst1 UInt8 (CONS a l))) :
  GET (CONS a l) N0 p = a.
Proof. reflexivity. Qed.
Lemma get1 (a b : UInt8) (l : LU8) (p : LT_lt_inst1 Nat instLTNat N1 (List_length_inst1 UInt8 (CONS a (CONS b l)))) :
  GET (CONS a (CONS b l)) N1 p = b.
Proof. reflexivity. Qed.
Lemma get2 (a b d : UInt8) (l : LU8) (p : LT_lt_inst1 Nat instLTNat N2 (List_length_inst1 UInt8 (CONS a (CONS b (CONS d l))))) :
  GET (CONS a (CONS b (CONS d l))) N2 p = d.
Proof. reflexivity. Qed.
Lemma get3 (a b d f : UInt8) (l : LU8)
  (p : LT_lt_inst1 Nat instLTNat N3 (List_length_inst1 UInt8 (CONS a (CONS b (CONS d (CONS f l)))))) :
  GET (CONS a (CONS b (CONS d (CONS f l)))) N3 p = f.
Proof. reflexivity. Qed.
End RootEnc.
