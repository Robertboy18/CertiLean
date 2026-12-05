(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* Lemmas for the checked replacements (patch 0011) of the [_sparseCasesOn]
   definitions over [LeanCodegen.EmitC.Surface.CType] in this directory,
   loaded once, before the first of them (split.py, "@first", after
   RootNat.v, whose lemmas these use).  They need Lean's [Nat.hasNotBit],
   [Nat.shiftRight_succ_inside], [Nat.mul_div_right], [Nat.mul_mod_right],
   [Nat.add_mul_div_left], [Nat.one_and_eq_mod_two] and [Nat.le_antisymm].

   A [_sparseCasesOn] definition takes handlers for some constructors and an
   [else] case that receives a proof of [Nat.hasNotBit m t.ctorIdx], where bit
   [k] of the literal [m] is set for the handled constructors [k].  Lean's
   proof of each [Nat.hasNotBit m k] is [Nat.ne_of_beq_eq_false rfl], which
   the kernel checks by computing [1 &&& (m >>> k)] with the import's unary
   Nat (about 3 s at [m = 65536]).  [hasNotBit_bn] proves the same statement
   by induction on the bits of [m], with [m >>> (k + 1) = (m / 2) >>> k] and
   [(2 * x) / 2 = x]; [m] is never unfolded. *)
Module RootBits.
Import RootNat.
Local Abbreviation D := LeanImport.Lean.double.
Abbreviation nDiv := (HDiv_hDiv_inst7 Nat Nat Nat (instHDiv_inst1 Nat Nat_instDiv)).
Abbreviation to_eq := RootEq.to_eq.
(* [k] as a unary [Nat]. *)
Fixpoint un (k : nat) : Nat := match k with O => Nat_zero | Datatypes.S k => Nat_succ (un k) end.
Abbreviation two := (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)).
Abbreviation one := (OfNat_ofNat_inst1 Nat 1 (instOfNatNat 1)).
Lemma D_mul (x : Nat) : D x = nMul two x.
Proof.
  apply to_eq, Nat_le_antisymm; apply to_le;
  rewrite ?of_double, ?of_mul, ?ofnat_nat; cbn [nat_of_Nat]; lia.
Qed.
Lemma two_pos : LT_lt_inst1 Nat instLTNat Nat_zero two.
Proof. apply (to_le (Nat_succ Nat_zero) two). cbn. lia. Qed.
Lemma div_D (x : Nat) : nDiv (D x) two = x.
Proof. rewrite D_mul. exact (to_eq _ _ _ (Nat_mul_div_right x two two_pos)). Qed.
Lemma mod_D (x : Nat) : nMod (D x) two = Nat_zero.
Proof. rewrite D_mul. exact (to_eq _ _ _ (Nat_mul_mod_right two x)). Qed.
Lemma shr_succ (m n : Nat) : Nat_shiftRight m (Nat_succ n) = Nat_shiftRight (nDiv m two) n.
Proof. exact (to_eq _ _ _ (Nat_shiftRight_succ_inside m n)). Qed.
Lemma shr_D (x n : Nat) : Nat_shiftRight (D x) (Nat_succ n) = Nat_shiftRight x n.
Proof. rewrite shr_succ, div_D. reflexivity. Qed.
Lemma shr_zero (n : Nat) : Nat_shiftRight Nat_zero n = Nat_zero.
Proof.
  induction n as [|n IH]. - reflexivity.
  - rewrite shr_succ. change Nat_zero with (D Nat_zero) at 1. rewrite div_D. exact IH.
Qed.
Lemma one_land (n : Nat) : Nat_land one n = nMod n two.
Proof. exact (to_eq _ _ _ (Nat_one_and_eq_mod_two n)). Qed.
(* A literal as the import writes it (doublings from the lowest bit). *)
Fixpoint bn (l : list bool) : Nat :=
  match l with
  | Datatypes.nil => Nat_zero
  | Datatypes.cons Datatypes.false l => D (bn l)
  | Datatypes.cons Datatypes.true l => Nat_succ (D (bn l))
  end.
Fixpoint bit (k : nat) (l : list bool) : bool :=
  match l, k with
  | Datatypes.nil, _ => Datatypes.false
  | Datatypes.cons b _, O => b
  | Datatypes.cons _ l, Datatypes.S k => bit k l
  end.
Lemma div_SD (x : Nat) : nDiv (Nat_succ (D x)) two = x.
Proof.
  assert (h : Nat_succ (D x) = nAdd one (nMul two x)).
  { apply to_eq, Nat_le_antisymm; apply to_le;
    rewrite ?of_double, ?of_add, ?of_mul, ?ofnat_nat; cbn [nat_of_Nat]; rewrite ?of_double; lia. }
  rewrite h, (to_eq _ _ _ (Nat_add_mul_div_left one x two two_pos)).
  assert (h0 : nDiv one two = Nat_zero) by exact (to_eq _ _ _ (LeanImport.Lean.eq_refl _)).
  rewrite h0. apply to_eq, Nat_le_antisymm; apply to_le; rewrite ?of_add; cbn [nat_of_Nat]; lia.
Qed.
Lemma hasNotBit_bn (l : list bool) : forall k, bit k l = Datatypes.false -> Nat_hasNotBit (bn l) (un k).
Proof.
  induction l as [|b l IH]; intros k h.
  - unfold Nat_hasNotBit. intros e. apply to_eq in e. cbn [bn] in e.
    rewrite shr_zero, one_land in e.
    assert (F : Logic.False) by (revert e; cbv; discriminate). destruct F.
  - destruct k as [|k].
    + cbn [bit] in h. subst b. unfold Nat_hasNotBit. intros e. apply to_eq in e. cbn [bn un] in e.
      change (Nat_shiftRight (D (bn l)) Nat_zero) with (D (bn l)) in e.
      rewrite one_land, mod_D in e.
      assert (F : Logic.False) by (revert e; cbv; discriminate). destruct F.
    + cbn [bit] in h. specialize (IH k h). unfold Nat_hasNotBit in *. cbn [un].
      destruct b; cbn [bn]; rewrite shr_succ; [rewrite div_SD | rewrite div_D]; exact IH.
Qed.
End RootBits.
