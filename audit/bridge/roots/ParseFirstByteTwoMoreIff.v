(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* Checked replacement (patch 0009) of
   _private.Init.Data.String.Decode.0.ByteArray.utf8DecodeChar?.parseFirstByte_eq_twoMore_iff
   (Init/Data/String/Decode.lean), whose import times out at 30 s.
   Lean's proof is [fun_cases parseFirstByte with simp_all] after a [calc] whose steps
   [b &&& m = b &&& (m' &&& m)] are [rfl] and whose last step is [decide]: the import's kernel
   computes [Nat.land] on the unary literals inside these conversions.  This proof cases on
   parseFirstByte.fun_cases_unfolding as Lean does; it states each closed fact
   [m' &&& m = m] through [toNat] (a Nat literal on one side, as ParseFirstByteDoneIff.v does)
   and turns [b &&& m' = v'] into [b &&& m = v' &&& m] with UInt8.and_assoc, so no
   conversion compares two UInt8 values.  It names only constants that the export lists before
   the theorem. *)
Module ParseFirstByteTwoMoreIffM.
Abbreviation N8 := (OfNat_ofNat_inst1 Nat 8 (instOfNatNat 8)).
Abbreviation AND := (@HAnd_hAnd_inst7 UInt8 UInt8 UInt8 (instHAndOfAndOp_inst1 UInt8 instAndOpUInt8)).
Abbreviation U0 := (OfNat_ofNat_inst1 UInt8 0 (UInt8_instOfNat 0)).
Abbreviation N0 := (OfNat_ofNat_inst1 Nat 0 (instOfNatNat 0)).
Abbreviation U128 := (OfNat_ofNat_inst1 UInt8 128 (UInt8_instOfNat 128)).
Abbreviation N128 := (OfNat_ofNat_inst1 Nat 128 (instOfNatNat 128)).
Abbreviation U192 := (OfNat_ofNat_inst1 UInt8 192 (UInt8_instOfNat 192)).
Abbreviation N192 := (OfNat_ofNat_inst1 Nat 192 (instOfNatNat 192)).
Abbreviation U224 := (OfNat_ofNat_inst1 UInt8 224 (UInt8_instOfNat 224)).
Abbreviation N224 := (OfNat_ofNat_inst1 Nat 224 (instOfNatNat 224)).
Abbreviation U240 := (OfNat_ofNat_inst1 UInt8 240 (UInt8_instOfNat 240)).
Abbreviation N240 := (OfNat_ofNat_inst1 Nat 240 (instOfNatNat 240)).
Abbreviation U248 := (OfNat_ofNat_inst1 UInt8 248 (UInt8_instOfNat 248)).
Abbreviation N248 := (OfNat_ofNat_inst1 Nat 248 (instOfNatNat 248)).
Abbreviation tr := RootEq.tr.
Abbreviation sym := RootEq.sym.
Abbreviation trans := RootEq.trans.
(* [x = y] of two [UInt8] from [x.toBitVec.toNat = n] and [y.toBitVec.toNat = n] (UInt8.toNat is exported after this theorem) *)
Lemma of_toNat (x y : UInt8) (n : Nat) :
  @LeanImport.Lean.eq Nat (BitVec_toNat N8 (UInt8_toBitVec x)) n -> @LeanImport.Lean.eq Nat (BitVec_toNat N8 (UInt8_toBitVec y)) n ->
  @LeanImport.Lean.eq UInt8 x y.
Proof.
  intros hx hy.
  exact (UInt8_eq_of_toBitVec_eq x y (BitVec_eq_of_toNat_eq N8 (UInt8_toBitVec x) (UInt8_toBitVec y)
    (trans Nat _ n _ hx (sym Nat _ _ hy)))).
Qed.
(* two Nat literals differ *)
Fixpoint neN (a b : Nat) : SProp :=
  match a, b with
  | Nat_zero, Nat_zero => False
  | Nat_succ a', Nat_succ b' => neN a' b'
  | _, _ => True
  end.
Fixpoint neN_irrefl (n : Nat) : neN n n -> False :=
  match n return neN n n -> False with
  | Nat_zero => fun h => h
  | Nat_succ k => neN_irrefl k
  end.
(* [x <> y] of two [UInt8] from [x.toBitVec.toNat = n], [y.toBitVec.toNat = m] and [neN n m] *)
Lemma ne_of_toNat (x y : UInt8) (n m : Nat) (hx : @LeanImport.Lean.eq Nat (BitVec_toNat N8 (UInt8_toBitVec x)) n)
  (hy : @LeanImport.Lean.eq Nat (BitVec_toNat N8 (UInt8_toBitVec y)) m) (hnm : neN n m) (e : @LeanImport.Lean.eq UInt8 x y) : False.
Proof.
  pose proof (tr UInt8 (fun z => @LeanImport.Lean.eq Nat (BitVec_toNat N8 (UInt8_toBitVec z)) m) y x (sym UInt8 x y e) hy) as hx'.
  pose proof (trans Nat _ _ _ (sym Nat _ _ hx) hx') as enm.
  exact (neN_irrefl n (tr Nat (fun z => neN n z) m n (sym Nat n m enm) hnm)).
Qed.
(* [b &&& m = v &&& m] from [b &&& m' = v] and [m' &&& m = m] *)
Lemma sub (b m' m v : UInt8) (hm : @LeanImport.Lean.eq UInt8 (AND m' m) m)
  (h : @LeanImport.Lean.eq UInt8 (AND b m') v) : @LeanImport.Lean.eq UInt8 (AND b m) (AND v m).
Proof.
  pose proof (tr UInt8 (fun z => @LeanImport.Lean.eq UInt8 (AND b z) (AND b m)) m (AND m' m) (sym UInt8 _ _ hm)
    (LeanImport.Lean.eq_refl (AND b m))) as e1.
  pose proof (UInt8_and_assoc b m' m) as e2.
  pose proof (tr UInt8 (fun z => @LeanImport.Lean.eq UInt8 (AND (AND b m') m) (AND z m)) (AND b m') v h
    (LeanImport.Lean.eq_refl (AND (AND b m') m))) as e3.
  exact (trans UInt8 _ _ _ (sym UInt8 _ _ e1) (trans UInt8 _ _ _ (sym UInt8 _ _ e2) e3)).
Qed.
Lemma m240_128 : @LeanImport.Lean.eq UInt8 (AND U240 U128) U128.
Proof. exact (of_toNat (AND U240 U128) U128 N128 (LeanImport.Lean.eq_refl _) (LeanImport.Lean.eq_refl _)). Qed.
Lemma v224_128 (e : @LeanImport.Lean.eq UInt8 (AND U224 U128) U0) : False.
Proof. exact (ne_of_toNat (AND U224 U128) U0 N128 N0 (LeanImport.Lean.eq_refl _) (LeanImport.Lean.eq_refl _) True_intro e). Qed.
Lemma m240_224 : @LeanImport.Lean.eq UInt8 (AND U240 U224) U224.
Proof. exact (of_toNat (AND U240 U224) U224 N224 (LeanImport.Lean.eq_refl _) (LeanImport.Lean.eq_refl _)). Qed.
Lemma v224_224 (e : @LeanImport.Lean.eq UInt8 (AND U224 U224) U192) : False.
Proof. exact (ne_of_toNat (AND U224 U224) U192 N224 N192 (LeanImport.Lean.eq_refl _) (LeanImport.Lean.eq_refl _) True_intro e). Qed.
(* [(x == y) = true] and [x = y] for [UInt8] *)
Lemma of_beq (x y : UInt8) (h : @LeanImport.Lean.eq Bool (@BEq_beq_inst1 UInt8 (instBEqOfDecidableEq_inst1 UInt8 instDecidableEqUInt8) x y) Bool_true) :
  @LeanImport.Lean.eq UInt8 x y.
Proof. exact (of_decide_eq_true (@LeanImport.Lean.eq UInt8 x y) (instDecidableEqUInt8 x y) h). Qed.
Lemma to_beq (x y : UInt8) (h : @LeanImport.Lean.eq UInt8 x y) :
  @LeanImport.Lean.eq Bool (@BEq_beq_inst1 UInt8 (instBEqOfDecidableEq_inst1 UInt8 instDecidableEqUInt8) x y) Bool_true.
Proof. exact (decide_eq_true (@LeanImport.Lean.eq UInt8 x y) (instDecidableEqUInt8 x y) h). Qed.
Abbreviation STMT b := (Iff (@LeanImport.Lean.eq ByteArray_utf8DecodeChar__q_FirstByte (ByteArray_utf8DecodeChar__q_parseFirstByte b) ByteArray_utf8DecodeChar__q_FirstByte_twoMore)
  (@LeanImport.Lean.eq UInt8 (AND b U240) U224)).
End ParseFirstByteTwoMoreIffM.
Definition ParseFirstByteTwoMoreIff_checked : forall (v_b : UInt8), ParseFirstByteTwoMoreIffM.STMT v_b.
Proof.
  intros b.
  refine (ByteArray_utf8DecodeChar__q_parseFirstByte_fun_cases_unfolding b
    (fun r => Iff (@LeanImport.Lean.eq ByteArray_utf8DecodeChar__q_FirstByte r ByteArray_utf8DecodeChar__q_FirstByte_twoMore) (@LeanImport.Lean.eq UInt8 (ParseFirstByteTwoMoreIffM.AND b ParseFirstByteTwoMoreIffM.U240) ParseFirstByteTwoMoreIffM.U224))
    _ _ _ _ _).
  - (* done *)
    intros h0.
    exact (Iff_intro _ _ (fun e => match ParseFirstByteTwoMoreIffM.tr _ (fun z => match z with ByteArray_utf8DecodeChar__q_FirstByte_twoMore => False | _ => True end) ByteArray_utf8DecodeChar__q_FirstByte_done ByteArray_utf8DecodeChar__q_FirstByte_twoMore e True_intro with end)
      (fun h => match ParseFirstByteTwoMoreIffM.v224_128 (ParseFirstByteTwoMoreIffM.trans UInt8 _ _ _ (ParseFirstByteTwoMoreIffM.sym UInt8 _ _ (ParseFirstByteTwoMoreIffM.sub b ParseFirstByteTwoMoreIffM.U240 ParseFirstByteTwoMoreIffM.U128 ParseFirstByteTwoMoreIffM.U224 ParseFirstByteTwoMoreIffM.m240_128 h)) (ParseFirstByteTwoMoreIffM.of_beq _ _ h0)) with end)).
  - (* oneMore *)
    intros n0 h1.
    exact (Iff_intro _ _ (fun e => match ParseFirstByteTwoMoreIffM.tr _ (fun z => match z with ByteArray_utf8DecodeChar__q_FirstByte_twoMore => False | _ => True end) ByteArray_utf8DecodeChar__q_FirstByte_oneMore ByteArray_utf8DecodeChar__q_FirstByte_twoMore e True_intro with end)
      (fun h => match ParseFirstByteTwoMoreIffM.v224_224 (ParseFirstByteTwoMoreIffM.trans UInt8 _ _ _ (ParseFirstByteTwoMoreIffM.sym UInt8 _ _ (ParseFirstByteTwoMoreIffM.sub b ParseFirstByteTwoMoreIffM.U240 ParseFirstByteTwoMoreIffM.U224 ParseFirstByteTwoMoreIffM.U224 ParseFirstByteTwoMoreIffM.m240_224 h)) (ParseFirstByteTwoMoreIffM.of_beq _ _ h1)) with end)).
  - (* twoMore *)
    intros n0 n1 h2.
    exact (Iff_intro _ _ (fun _ => ParseFirstByteTwoMoreIffM.of_beq _ _ h2) (fun _ => LeanImport.Lean.eq_refl _)).
  - (* threeMore *)
    intros n0 n1 n2 h3.
    exact (Iff_intro _ _ (fun e => match ParseFirstByteTwoMoreIffM.tr _ (fun z => match z with ByteArray_utf8DecodeChar__q_FirstByte_twoMore => False | _ => True end) ByteArray_utf8DecodeChar__q_FirstByte_threeMore ByteArray_utf8DecodeChar__q_FirstByte_twoMore e True_intro with end)
      (fun h => match n2 (ParseFirstByteTwoMoreIffM.to_beq _ _ h) with end)).
  - (* invalid *)
    intros n0 n1 n2 n3.
    exact (Iff_intro _ _ (fun e => match ParseFirstByteTwoMoreIffM.tr _ (fun z => match z with ByteArray_utf8DecodeChar__q_FirstByte_twoMore => False | _ => True end) ByteArray_utf8DecodeChar__q_FirstByte_invalid ByteArray_utf8DecodeChar__q_FirstByte_twoMore e True_intro with end)
      (fun h => match n2 (ParseFirstByteTwoMoreIffM.to_beq _ _ h) with end)).
Qed.
Register ParseFirstByteTwoMoreIff_checked as lean._private_Init_Data_String_Decode0_ByteArray_utf8DecodeChar__q_parseFirstByte_eq_twoMore_iff.checked.
