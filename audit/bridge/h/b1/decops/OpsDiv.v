(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* DecOps.OpsDiv: a generated file (do not edit).

   The Lean Nat operations defined by a fuel loop or over Nat.div (keys: div, modCore, mod, shiftRight), in the form of DecOps.OpsNat
   (<k>_model, <k>_twin, <k>_lit, <k>_litL).  Lean's Nat.div x y and Nat.modCore x y are `if 0 < y then go y _ (x+1) x _
   else ..`, where go recurses structurally on the fuel and steps x to x - y while y <= x (Nat.div_rec_fuel_lemma);
   <k>_go_model is the loop's model for every fuel (induction on the fuel; the y <= x test through ble_model), and
   <k>_model follows.  Nat.mod x y is `match x with 0 => 0 | n+1 => if y <= n+1 then Nat.modCore (n+1) y else n+1`.
   Nat.shiftRight x n recurses on n with x / 2 at each step (div_model).  Lean's x / 0 = 0 and x % 0 = x are Rocq's
   Nat.div_0_r and Nat.mod_0_r, and N's twins agree (N2Nat.inj_div, N2Nat.inj_mod).
   Coverage: all programs (every lemma is universally quantified over its arguments and over lit).
   Every lemma is checked symbolically: no literal is unfolded, no vm_compute/native_compute, no axiom,
   and no lia (its checker step is a vm_compute cast, Stdlib micromega/Lia.v:28): each arithmetic step is a named
   Stdlib lemma. *)
From Stdlib Require Import Arith NArith.
From LeanImport Require Import Lean.
Require Import Bridge.ImportStep.
Require Import DecOps.OpsBase DecOps.OpsNat.

Lemma boolB_true (b : bool) : boolB b = Bool_true -> b = true.
Proof. destruct b; intro H; [ reflexivity | discriminate H ]. Qed.
Lemma boolB_false (b : bool) : boolB b = Bool_false -> b = false.
Proof. destruct b; intro H; [ discriminate H | reflexivity ]. Qed.

(* Lean's dite and ite (Bridge.ImportStep: a Bool_casesOn on the instance's decide field) under any g, from the two
   branches; the branch hypotheses carry the decide field's value. *)
Lemma dite_eq {A B : Type} (g : A -> B) (c : SProp) (d : Decidable c) (t : c -> A) (e : Not c -> A) (v : B) :
  (@Decidable_decide c d = Bool_true -> forall h : c, g (t h) = v) ->
  (@Decidable_decide c d = Bool_false -> forall h : Not c, g (e h) = v) ->
  g (@dite A c d t e) = v.
Proof. destruct d as [b r]. destruct b; intros Ht He; first [ exact (Ht Logic.eq_refl r) | exact (He Logic.eq_refl r) ]. Qed.
Lemma ite_eq {A B : Type} (g : A -> B) (c : SProp) (d : Decidable c) (t e : A) (v : B) :
  (@Decidable_decide c d = Bool_true -> g t = v) -> (@Decidable_decide c d = Bool_false -> g e = v) ->
  g (@ite A c d t e) = v.
Proof. intros Ht He. exact (dite_eq g c d (fun _ => t) (fun _ => e) v (fun Hd _ => Ht Hd) (fun Hd _ => He Hd)). Qed.

(* One step of the loops' models. *)
Lemma div_step (x y : nat) : (0 < y)%nat -> (y <= x)%nat -> Logic.eq (x / y)%nat ((x - y) / y + 1)%nat.
Proof.
  intros H0 H1. assert (Hy0 : (y <> 0)%nat) by (intro E; rewrite E in H0; exact (Nat.lt_irrefl _ H0)).
  rewrite <- (Nat.div_add (x - y) 1 y) by first [ exact Hy0 | exact H0 | apply Nat.le_0_l ].
  f_equal. rewrite Nat.mul_1_l. symmetry. exact (Nat.sub_add y x H1).
Qed.
Lemma mod_step (x y : nat) : (0 < y)%nat -> (y <= x)%nat -> Logic.eq (x mod y)%nat ((x - y) mod y)%nat.
Proof.
  intros H0 H1. assert (Hy0 : (y <> 0)%nat) by (intro E; rewrite E in H0; exact (Nat.lt_irrefl _ H0)).
  rewrite <- (Nat.mod_add (x - y) 1 y) by first [ exact Hy0 | exact H0 | apply Nat.le_0_l ].
  f_equal. rewrite Nat.mul_1_l. symmetry. exact (Nat.sub_add y x H1).
Qed.


(* ---- div: Nat_div x y ---- *)
Goal True. idtac "ENTER div_model". Abort.
Lemma div_go_succ (y : Nat) (hy : Nat_le (Nat_succ Nat_zero) y) (f x : Nat) (hx : Nat_le (Nat_succ x) (Nat_succ f)) :
  @Nat_div_go y hy (Nat_succ f) x hx =
  @dite Nat (Nat_le y x) (Nat_decLe y x)
    (fun h => Nat_add (@Nat_div_go y hy f (Nat_sub x y) (@Nat_div_rec_fuel_lemma x y f hy h hx)) (Nat_succ Nat_zero))
    (fun _ => Nat_zero).
Proof. reflexivity. Qed.
Goal True. idtac "ENTER div_go_model". Abort.
Lemma div_go_model f : forall (y : Nat) (hy : Nat_le (Nat_succ Nat_zero) y) (x : Nat) (hx : Nat_le (Nat_succ x) f),
  nat_of_Nat (@Nat_div_go y hy f x hx) = Nat.div (nat_of_Nat x) (nat_of_Nat y).
Proof.
  induction f as [|f IH]; intros y hy x hx.
  - pose proof (Nat_le_nat_le' (Nat_succ x) Nat_zero hx) as H. cbn [nat_of_Nat] in H. exfalso. exact (Nat.nle_succ_0 _ H).
  - rewrite div_go_succ. apply (dite_eq nat_of_Nat); intros Hd h; cbv beta.
    + assert (E : Nat.leb (nat_of_Nat y) (nat_of_Nat x) = true) by (apply boolB_true; rewrite <- ble_model; exact Hd).
      apply Nat.leb_le in E. pose proof (Nat_le_nat_le' (Nat_succ Nat_zero) y hy) as Hy. cbn [nat_of_Nat] in Hy.
      rewrite add_model, IH, sub_model; cbn [nat_of_Nat]; symmetry; apply div_step; [ exact Hy | exact E ].
    + assert (E : Nat.leb (nat_of_Nat y) (nat_of_Nat x) = false) by (apply boolB_false; rewrite <- ble_model; exact Hd).
      apply Nat.leb_gt in E. cbn [nat_of_Nat]; symmetry; apply Nat.div_small; exact E.
Qed.
Lemma div_eq x y : Nat_div x y = @dite Nat (Nat_le (Nat_succ Nat_zero) y) (Nat_decLt Nat_zero y)
    (fun hy => @Nat_div_go y hy (Nat_succ x) x (@Nat_lt_succ_self x)) (fun _ => Nat_zero).
Proof. reflexivity. Qed.
Lemma div_model x y : nat_of_Nat (Nat_div x y) = Nat.div (nat_of_Nat x) (nat_of_Nat y).
Proof.
  rewrite div_eq. apply (dite_eq nat_of_Nat); intros Hd h; cbv beta.
  - apply div_go_model.
  - assert (E : Nat.ltb (nat_of_Nat Nat_zero) (nat_of_Nat y) = false) by (apply boolB_false; rewrite <- decLt_model; exact Hd).
    cbn [nat_of_Nat] in E. apply Nat.ltb_ge in E. assert (Hy : nat_of_Nat y = 0%nat) by exact (proj1 (Nat.le_0_r _) E). rewrite Hy, Nat.div_0_r; reflexivity.
Qed.
Lemma div_twin a b : N.to_nat (N.div a b) = Nat.div (N.to_nat a) (N.to_nat b).
Proof. apply N2Nat.inj_div. Qed.

(* ---- modCore: Nat_modCore x y ---- *)
Goal True. idtac "ENTER modCore_model". Abort.
Lemma modCore_go_succ (y : Nat) (hy : Nat_le (Nat_succ Nat_zero) y) (f x : Nat) (hx : Nat_le (Nat_succ x) (Nat_succ f)) :
  @Nat_modCore_go y hy (Nat_succ f) x hx =
  @dite Nat (Nat_le y x) (Nat_decLe y x)
    (fun h => (@Nat_modCore_go y hy f (Nat_sub x y) (@Nat_div_rec_fuel_lemma x y f hy h hx)))
    (fun _ => x).
Proof. reflexivity. Qed.
Goal True. idtac "ENTER modCore_go_model". Abort.
Lemma modCore_go_model f : forall (y : Nat) (hy : Nat_le (Nat_succ Nat_zero) y) (x : Nat) (hx : Nat_le (Nat_succ x) f),
  nat_of_Nat (@Nat_modCore_go y hy f x hx) = Nat.modulo (nat_of_Nat x) (nat_of_Nat y).
Proof.
  induction f as [|f IH]; intros y hy x hx.
  - pose proof (Nat_le_nat_le' (Nat_succ x) Nat_zero hx) as H. cbn [nat_of_Nat] in H. exfalso. exact (Nat.nle_succ_0 _ H).
  - rewrite modCore_go_succ. apply (dite_eq nat_of_Nat); intros Hd h; cbv beta.
    + assert (E : Nat.leb (nat_of_Nat y) (nat_of_Nat x) = true) by (apply boolB_true; rewrite <- ble_model; exact Hd).
      apply Nat.leb_le in E. pose proof (Nat_le_nat_le' (Nat_succ Nat_zero) y hy) as Hy. cbn [nat_of_Nat] in Hy.
      rewrite IH, sub_model; symmetry; apply mod_step; [ exact Hy | exact E ].
    + assert (E : Nat.leb (nat_of_Nat y) (nat_of_Nat x) = false) by (apply boolB_false; rewrite <- ble_model; exact Hd).
      apply Nat.leb_gt in E. symmetry; apply Nat.mod_small; exact E.
Qed.
Lemma modCore_eq x y : Nat_modCore x y = @dite Nat (Nat_le (Nat_succ Nat_zero) y) (Nat_decLt Nat_zero y)
    (fun hy => @Nat_modCore_go y hy (Nat_succ x) x (@Nat_lt_succ_self x)) (fun _ => x).
Proof. reflexivity. Qed.
Lemma modCore_model x y : nat_of_Nat (Nat_modCore x y) = Nat.modulo (nat_of_Nat x) (nat_of_Nat y).
Proof.
  rewrite modCore_eq. apply (dite_eq nat_of_Nat); intros Hd h; cbv beta.
  - apply modCore_go_model.
  - assert (E : Nat.ltb (nat_of_Nat Nat_zero) (nat_of_Nat y) = false) by (apply boolB_false; rewrite <- decLt_model; exact Hd).
    cbn [nat_of_Nat] in E. apply Nat.ltb_ge in E. assert (Hy : nat_of_Nat y = 0%nat) by exact (proj1 (Nat.le_0_r _) E). rewrite Hy, Nat.mod_0_r; reflexivity.
Qed.
Lemma modCore_twin a b : N.to_nat (N.modulo a b) = Nat.modulo (N.to_nat a) (N.to_nat b).
Proof. apply N2Nat.inj_mod. Qed.

(* ---- mod: Nat_mod x y ---- *)
Goal True. idtac "ENTER mod_model". Abort.
Lemma mod_z y : Nat_mod Nat_zero y = Nat_zero.
Proof. reflexivity. Qed.
Lemma mod_s n y : Nat_mod (Nat_succ n) y =
  @ite Nat (Nat_le y (Nat_succ n)) (Nat_decLe y (Nat_succ n)) (Nat_modCore (Nat_succ n) y) (Nat_succ n).
Proof. reflexivity. Qed.
Lemma mod_model x y : nat_of_Nat (Nat_mod x y) = Nat.modulo (nat_of_Nat x) (nat_of_Nat y).
Proof.
  destruct x as [|n].
  - rewrite mod_z. cbn [nat_of_Nat]. destruct (nat_of_Nat y) as [|k]; [ reflexivity | symmetry; apply Nat.mod_small; exact (Nat.lt_0_succ _) ].
  - rewrite mod_s. apply (ite_eq nat_of_Nat); intro Hd.
    + apply modCore_model.
    + assert (E : Nat.leb (nat_of_Nat y) (nat_of_Nat (Nat_succ n)) = false) by (apply boolB_false; rewrite <- ble_model; exact Hd).
      apply Nat.leb_gt in E. symmetry. apply Nat.mod_small. exact E.
Qed.
Lemma mod_twin a b : N.to_nat (N.modulo a b) = Nat.modulo (N.to_nat a) (N.to_nat b).
Proof. apply N2Nat.inj_mod. Qed.

(* ---- shiftRight: Nat_shiftRight x y ---- *)
Goal True. idtac "ENTER shiftRight_model". Abort.
Lemma shiftRight_z x : Nat_shiftRight x Nat_zero = x.
Proof. reflexivity. Qed.
Lemma shiftRight_s x y : Nat_shiftRight x (Nat_succ y) = Nat_div (Nat_shiftRight x y) (Nat_succ (Nat_succ Nat_zero)).
Proof. reflexivity. Qed.
Lemma shiftRight_model x y : nat_of_Nat (Nat_shiftRight x y) = Nat.shiftr (nat_of_Nat x) (nat_of_Nat y).
Proof.
  induction y as [|y IH].
  - rewrite shiftRight_z; cbn [nat_of_Nat]; first [ reflexivity | (rewrite ?Nat.add_0_r, ?Nat.sub_0_r, ?Nat.mul_0_r; reflexivity) ].
  - rewrite shiftRight_s; rewrite div_model, IH; cbn [nat_of_Nat]; rewrite <- Nat.div2_div; reflexivity.
Qed.
Lemma shiftRight_twin a b : N.to_nat (N.shiftr a b) = Nat.shiftr (N.to_nat a) (N.to_nat b).
Proof. rewrite N.shiftr_div_pow2, Nat.shiftr_div_pow2, N2Nat.inj_div, N2Nat.inj_pow; reflexivity. Qed.

Section Lit.
Variable lit : N -> Nat.
Hypothesis lit_ok : forall n : N, nat_of_Nat (lit n) = N.to_nat n.
Goal True. idtac "ENTER div_lit". Abort.
Lemma div_lit a b : lit (N.div a b) = Nat_div (lit a) (lit b).
Proof. exact (commute2 lit lit_ok (fun x y => Nat_div x y) N.div Nat.div div_model div_twin a b). Qed.
Lemma div_litL a b : Lean.eq (lit (N.div a b)) (Nat_div (lit a) (lit b)).
Proof. exact (lean_eq_of_eq _ _ (div_lit a b)). Qed.
Goal True. idtac "ENTER modCore_lit". Abort.
Lemma modCore_lit a b : lit (N.modulo a b) = Nat_modCore (lit a) (lit b).
Proof. exact (commute2 lit lit_ok (fun x y => Nat_modCore x y) N.modulo Nat.modulo modCore_model modCore_twin a b). Qed.
Lemma modCore_litL a b : Lean.eq (lit (N.modulo a b)) (Nat_modCore (lit a) (lit b)).
Proof. exact (lean_eq_of_eq _ _ (modCore_lit a b)). Qed.
Goal True. idtac "ENTER mod_lit". Abort.
Lemma mod_lit a b : lit (N.modulo a b) = Nat_mod (lit a) (lit b).
Proof. exact (commute2 lit lit_ok (fun x y => Nat_mod x y) N.modulo Nat.modulo mod_model mod_twin a b). Qed.
Lemma mod_litL a b : Lean.eq (lit (N.modulo a b)) (Nat_mod (lit a) (lit b)).
Proof. exact (lean_eq_of_eq _ _ (mod_lit a b)). Qed.
Goal True. idtac "ENTER shiftRight_lit". Abort.
Lemma shiftRight_lit a b : lit (N.shiftr a b) = Nat_shiftRight (lit a) (lit b).
Proof. exact (commute2 lit lit_ok (fun x y => Nat_shiftRight x y) N.shiftr Nat.shiftr shiftRight_model shiftRight_twin a b). Qed.
Lemma shiftRight_litL a b : Lean.eq (lit (N.shiftr a b)) (Nat_shiftRight (lit a) (lit b)).
Proof. exact (lean_eq_of_eq _ _ (shiftRight_lit a b)). Qed.
End Lit.
