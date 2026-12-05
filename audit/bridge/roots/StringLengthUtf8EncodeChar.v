(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement (patch 0009) for Lean's String.length_utf8EncodeChar
   (Init/Data/String/Decode.lean): (String.utf8EncodeChar c).length = c.utf8Size,
   for every c : Char.  The import overflows the stack on Lean's proof (simp
   with utf8EncodeChar_eq_utf8EncodeCharFast and three case splits; in the
   closure of EndToEnd.EmptyByte.execution).  This proof splits the
   three Nat decisions of String.utf8EncodeChar (c.val.toNat <= 127, 2047,
   65535) and the three UInt32 decisions of Char.utf8Size, reads each as a nat
   bound on c.val.toBitVec.toNat, closes the four consistent cases by
   computation and the twelve others with lia (RootUtf8.v and RootNat.v, loaded
   before the first replacement of the group). *)
Module LenAux.
Lemma len_ite (c : SProp) (d : Decidable c) (l1 l2 : List_inst1 UInt8) (n : Nat) :
  (Decidable_decide c d = Bool_true -> LeanImport.Lean.eq (List_length_inst1 UInt8 l1) n) ->
  (Decidable_decide c d = Bool_false -> LeanImport.Lean.eq (List_length_inst1 UInt8 l2) n) ->
  LeanImport.Lean.eq (List_length_inst1 UInt8 (ite (List_inst1 UInt8) c d l1 l2)) n.
Proof. destruct d as [b r]. destruct b; intros h1 h2; [ exact (h2 Logic.eq_refl) | exact (h1 Logic.eq_refl) ]. Qed.
Lemma eq_ite_r (m : Nat) (c : SProp) (d : Decidable c) (t e : Nat) :
  (Decidable_decide c d = Bool_true -> LeanImport.Lean.eq m t) ->
  (Decidable_decide c d = Bool_false -> LeanImport.Lean.eq m e) ->
  LeanImport.Lean.eq m (ite Nat c d t e).
Proof. destruct d as [b r]. destruct b; intros h1 h2; [ exact (h2 Logic.eq_refl) | exact (h1 Logic.eq_refl) ]. Qed.
Lemma ndec_true127 v : Decidable_decide _ (Nat_decLe (UInt32_toNat v) (OfNat_ofNat_inst1 Nat 127 (instOfNatNat 127))) = Bool_true ->
  (nat_of_Nat (RootUtf8.toN v) <= 127%nat)%nat.
Proof. intros E. exact (RootNat.ble_true _ _ E). Qed.
Lemma ndec_false127 v : Decidable_decide _ (Nat_decLe (UInt32_toNat v) (OfNat_ofNat_inst1 Nat 127 (instOfNatNat 127))) = Bool_false ->
  (127%nat < nat_of_Nat (RootUtf8.toN v))%nat.
Proof. intros E. exact (RootUtf8.ble_false _ _ E). Qed.
Lemma ndec_true2047 v : Decidable_decide _ (Nat_decLe (UInt32_toNat v) (OfNat_ofNat_inst1 Nat 2047 (instOfNatNat 2047))) = Bool_true ->
  (nat_of_Nat (RootUtf8.toN v) <= 2047%nat)%nat.
Proof. intros E. exact (RootNat.ble_true _ _ E). Qed.
Lemma ndec_false2047 v : Decidable_decide _ (Nat_decLe (UInt32_toNat v) (OfNat_ofNat_inst1 Nat 2047 (instOfNatNat 2047))) = Bool_false ->
  (2047%nat < nat_of_Nat (RootUtf8.toN v))%nat.
Proof. intros E. exact (RootUtf8.ble_false _ _ E). Qed.
Lemma ndec_true65535 v : Decidable_decide _ (Nat_decLe (UInt32_toNat v) (OfNat_ofNat_inst1 Nat RootUtf8.L65535 (instOfNatNat RootUtf8.L65535))) = Bool_true ->
  (nat_of_Nat (RootUtf8.toN v) <= nat_of_Nat RootUtf8.L65535)%nat.
Proof. intros E. exact (RootNat.ble_true _ _ E). Qed.
Lemma ndec_false65535 v : Decidable_decide _ (Nat_decLe (UInt32_toNat v) (OfNat_ofNat_inst1 Nat RootUtf8.L65535 (instOfNatNat RootUtf8.L65535))) = Bool_false ->
  (nat_of_Nat RootUtf8.L65535 < nat_of_Nat (RootUtf8.toN v))%nat.
Proof. intros E. exact (RootUtf8.ble_false _ _ E). Qed.
Ltac nfacts := repeat match goal with
  | E : Decidable_decide _ (Nat_decLe _ (OfNat_ofNat_inst1 Nat 127 _)) = Bool_true |- _ => apply ndec_true127 in E; RootNat.norm_in E
  | E : Decidable_decide _ (Nat_decLe _ (OfNat_ofNat_inst1 Nat 2047 _)) = Bool_true |- _ => apply ndec_true2047 in E; RootNat.norm_in E
  | E : Decidable_decide _ (Nat_decLe _ _) = Bool_true |- _ => apply ndec_true65535 in E; RootNat.norm_in E
  | E : Decidable_decide _ (Nat_decLe _ (OfNat_ofNat_inst1 Nat 127 _)) = Bool_false |- _ => apply ndec_false127 in E; RootNat.norm_in E
  | E : Decidable_decide _ (Nat_decLe _ (OfNat_ofNat_inst1 Nat 2047 _)) = Bool_false |- _ => apply ndec_false2047 in E; RootNat.norm_in E
  | E : Decidable_decide _ (Nat_decLe _ _) = Bool_false |- _ => apply ndec_false65535 in E; RootNat.norm_in E
  end.
Ltac leaf := first [ constructor | cut Logic.False; [ intros [] | nfacts; RootUtf8.facts; lia ] ].
End LenAux.
Definition StringLengthUtf8EncodeChar_checked : forall c : Char,
  LeanImport.Lean.eq (List_length_inst1 UInt8 (String_utf8EncodeChar c)) (Char_utf8Size c).
Proof.
  intros c. unfold String_utf8EncodeChar, Char_utf8Size. cbv zeta.
  repeat (apply LenAux.len_ite; intros ?).
  all: repeat (apply LenAux.eq_ite_r; intros ?).
  all: LenAux.leaf.
Qed.
Register StringLengthUtf8EncodeChar_checked as lean.String_length_utf8EncodeChar.checked.
