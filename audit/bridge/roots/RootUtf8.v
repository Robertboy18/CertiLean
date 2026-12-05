(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* Lemmas for the checked replacements (patch 0009) of Lean's
   Char.utf8Size_eq_one_iff, _two_iff, _three_iff and _four_iff
   (Utf8SizeEqOneIff.v to Utf8SizeEqFourIff.v), loaded once before the first of
   them (split.py "@first", after RootNat.v).  Char.utf8Size compares c.val with
   UInt32.ofNatLT 127, 2047 and 65535 (three nested [ite]); the statements compare
   it with the literals [OfNat.ofNat 127] etc. of UInt32, whose value is
   [127 % 2 ^ 32].  [solve_iff] splits the three decisions (step_false,
   step_true), reads each decision and each UInt32 bound as a nat bound on
   [c.val.toBitVec.toNat] (dec_true127 to dec_false65535, le_of to lt_to, with
   lit127 to lit65535 for the literals, by RootNat.mod_small) and closes each
   case with lia or by the distinct results 1 to 4. *)
Module RootUtf8.
Local Abbreviation D := LeanImport.Lean.double.
Abbreviation L65535 := (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D Nat_zero)))))))))))))))))))))))))))))))).
Abbreviation toN v := (BitVec_toNat (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32)) (UInt32_toBitVec v)).
Abbreviation lit n := (OfNat_ofNat_inst1 UInt32 n (UInt32_instOfNat n)).
Abbreviation lean_eq_nat := RootEq.nat_eq.
Lemma ite_true (A : Type) (c : SProp) (d : Decidable c) (t e : A) :
  Decidable_decide c d = Bool_true -> ite A c d t e = t.
Proof. destruct d as [b r]. cbn. intros E. subst b. reflexivity. Qed.
Lemma ble_false x y : Nat_ble x y = Bool_false -> (nat_of_Nat y < nat_of_Nat x)%nat.
Proof.
  revert y; induction x as [|x IH]; intros [|y] E; cbn [nat_of_Nat].
  - discriminate E.
  - discriminate E.
  - lia.
  - specialize (IH y E). lia.
Qed.
Lemma lit_small n : (nat_of_Nat n < nat_of_Nat (RootNat.nPow (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2))
    (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32))))%nat -> toN (lit n) = n.
Proof. intros h. exact (RootNat.mod_small _ _ h). Qed.
Lemma lit127 : toN (lit 127) = 127.
Proof. apply lit_small. RootNat.norm. lia. Qed.
Lemma lit2047 : toN (lit 2047) = 2047.
Proof. apply lit_small. RootNat.norm. lia. Qed.
Lemma lit65535 : toN (lit L65535) = L65535.
Proof. apply lit_small. RootNat.norm. lia. Qed.
Lemma le_of v w : LE_le_inst1 UInt32 instLEUInt32 v w -> (nat_of_Nat (toN v) <= nat_of_Nat (toN w))%nat.
Proof. intros H. exact (RootNat.of_le _ _ H). Qed.
Lemma lt_of v w : LT_lt_inst1 UInt32 instLTUInt32 v w -> (Datatypes.S (nat_of_Nat (toN v)) <= nat_of_Nat (toN w))%nat.
Proof. intros H. exact (RootNat.of_le (Nat_succ _) _ H). Qed.
Lemma le_to v w : (nat_of_Nat (toN v) <= nat_of_Nat (toN w))%nat -> LE_le_inst1 UInt32 instLEUInt32 v w.
Proof. intros h. exact (RootNat.to_le _ _ h). Qed.
Lemma lt_to v w : (Datatypes.S (nat_of_Nat (toN v)) <= nat_of_Nat (toN w))%nat -> LT_lt_inst1 UInt32 instLTUInt32 v w.
Proof. intros h. exact (RootNat.to_le (Nat_succ _) _ h). Qed.
Lemma dec_true127 v p : Decidable_decide _ (UInt32_decLe v (UInt32_ofNatLT_checked (OfNat_ofNat_inst1 Nat 127 (instOfNatNat 127)) p)) = Bool_true ->
  (nat_of_Nat (toN v) <= 127%nat)%nat.
Proof. intros E. exact (RootNat.ble_true _ _ E). Qed.
Lemma dec_false127 v p : Decidable_decide _ (UInt32_decLe v (UInt32_ofNatLT_checked (OfNat_ofNat_inst1 Nat 127 (instOfNatNat 127)) p)) = Bool_false ->
  (127%nat < nat_of_Nat (toN v))%nat.
Proof. intros E. exact (ble_false _ _ E). Qed.
Lemma dec_true2047 v p : Decidable_decide _ (UInt32_decLe v (UInt32_ofNatLT_checked (OfNat_ofNat_inst1 Nat 2047 (instOfNatNat 2047)) p)) = Bool_true ->
  (nat_of_Nat (toN v) <= 2047%nat)%nat.
Proof. intros E. exact (RootNat.ble_true _ _ E). Qed.
Lemma dec_false2047 v p : Decidable_decide _ (UInt32_decLe v (UInt32_ofNatLT_checked (OfNat_ofNat_inst1 Nat 2047 (instOfNatNat 2047)) p)) = Bool_false ->
  (2047%nat < nat_of_Nat (toN v))%nat.
Proof. intros E. exact (ble_false _ _ E). Qed.
Lemma dec_true65535 v p : Decidable_decide _ (UInt32_decLe v (UInt32_ofNatLT_checked (OfNat_ofNat_inst1 Nat L65535 (instOfNatNat L65535)) p)) = Bool_true ->
  (nat_of_Nat (toN v) <= nat_of_Nat L65535)%nat.
Proof. intros E. exact (RootNat.ble_true _ _ E). Qed.
Lemma dec_false65535 v p : Decidable_decide _ (UInt32_decLe v (UInt32_ofNatLT_checked (OfNat_ofNat_inst1 Nat L65535 (instOfNatNat L65535)) p)) = Bool_false ->
  (nat_of_Nat L65535 < nat_of_Nat (toN v))%nat.
Proof. intros E. exact (ble_false _ _ E). Qed.
Lemma step_false (c : SProp) (d : Decidable c) (t e n : Nat) (R : SProp) :
  Decidable_decide c d = Bool_false -> Iff (LeanImport.Lean.eq e n) R -> Iff (LeanImport.Lean.eq (ite Nat c d t e) n) R.
Proof. destruct d as [b r]. cbn. intros E. subst b. exact (fun h => h). Qed.
Lemma step_true (c : SProp) (d : Decidable c) (t e n : Nat) (R : SProp) :
  Decidable_decide c d = Bool_true -> Iff (LeanImport.Lean.eq t n) R -> Iff (LeanImport.Lean.eq (ite Nat c d t e) n) R.
Proof. destruct d as [b r]. cbn. intros E. subst b. exact (fun h => h). Qed.
Ltac split_ite := repeat match goal with
  |- Iff (LeanImport.Lean.eq (ite Nat ?c ?d ?t ?e) _) _ => let E := fresh "E" in
     destruct (Decidable_decide c d) eqn:E;
     [ apply (step_false c d t e _ _ E) | apply (step_true c d t e _ _ E) ] end.
(* [facts] picks the lemma of a decision by its literal (a failed [apply] of
   another literal's lemma costs seconds of unification). *)
Ltac facts := repeat match goal with
  | E : Decidable_decide _ (UInt32_decLe _ (UInt32_ofNatLT_checked (OfNat_ofNat_inst1 Nat 127 _) _)) = Bool_true |- _ =>
      apply dec_true127 in E; RootNat.norm_in E
  | E : Decidable_decide _ (UInt32_decLe _ (UInt32_ofNatLT_checked (OfNat_ofNat_inst1 Nat 2047 _) _)) = Bool_true |- _ =>
      apply dec_true2047 in E; RootNat.norm_in E
  | E : Decidable_decide _ (UInt32_decLe _ _) = Bool_true |- _ => apply dec_true65535 in E; RootNat.norm_in E
  | E : Decidable_decide _ (UInt32_decLe _ (UInt32_ofNatLT_checked (OfNat_ofNat_inst1 Nat 127 _) _)) = Bool_false |- _ =>
      apply dec_false127 in E; RootNat.norm_in E
  | E : Decidable_decide _ (UInt32_decLe _ (UInt32_ofNatLT_checked (OfNat_ofNat_inst1 Nat 2047 _) _)) = Bool_false |- _ =>
      apply dec_false2047 in E; RootNat.norm_in E
  | E : Decidable_decide _ (UInt32_decLe _ _) = Bool_false |- _ => apply dec_false65535 in E; RootNat.norm_in E
  | H : LE_le_inst1 UInt32 instLEUInt32 _ _ |- _ => apply le_of in H; rewrite ?lit127, ?lit2047, ?lit65535 in H; RootNat.norm_in H
  | H : LT_lt_inst1 UInt32 instLTUInt32 _ _ |- _ => apply lt_of in H; rewrite ?lit127, ?lit2047, ?lit65535 in H; RootNat.norm_in H
  | H : And _ _ |- _ => destruct H as [? ?]
  | H : LeanImport.Lean.eq _ _ |- _ => apply lean_eq_nat in H; RootNat.norm_in H
  end.
Ltac goal_bound := first
  [ apply le_to; rewrite ?lit127, ?lit2047, ?lit65535; RootNat.norm; lia
  | apply lt_to; rewrite ?lit127, ?lit2047, ?lit65535; RootNat.norm; lia ].
Ltac close := first
  [ match goal with |- LeanImport.Lean.eq _ _ => constructor end
  | cut Logic.False; [ intros [] | facts; first [ discriminate | lia ] ]
  | facts; first [ goal_bound | (apply And_intro; goal_bound) ] ].
Ltac solve_iff := intros c; unfold Char_utf8Size; cbv zeta; split_ite;
  refine (Iff_intro _ _ _ _); intros H; close.
End RootUtf8.
