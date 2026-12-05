(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* DecOps.OpsNat: a generated file (do not edit).

   One row per Lean Nat operation that checkAt reaches (keys: succ, pred, add, sub, mul, pow, beq, ble, decEq, decLe, decLt).  Per row:
     <k>_model  the import's operation (Lean.v's unary Nat, Bridge.ImportStep) against its nat model,
                by the operation's own recursion (its defining equations hold by conversion: <k>_z/<k>_s);
     <k>_twin   the binary twin on N (Rocq's N) against the same model (Stdlib's N2Nat lemmas);
     <k>_lit    for every literal decoder lit with lit_ok (a section variable; Lit.v's lit instantiates it), in Rocq's
                equality (the twin relation): lit (twin a b) = op (lit a) (lit b) for a Nat result,
                twinB a b = op (lit a) (lit b) for a Bool result (twinB a b := boolB (twin a b)), and
                Decidable_decide (twinB a b) = Decidable_decide (op (lit a) (lit b)) for a Decidable result
                (twinB a b := decOf (op (lit a) (lit b)) (boolB (twin a b)) _: its decide field is computed on N);
     <k>_litL   the same in the import's Lean.eq (lean_eq_of_eq).
   Coverage: all programs (each lemma is universally quantified over its arguments and over lit).
   Every lemma is checked symbolically: no literal is unfolded, no vm_compute/native_compute, no axiom,
   and no lia (its checker step is a vm_compute cast, Stdlib micromega/Lia.v:28): each arithmetic step is a named
   Stdlib lemma. *)
From Stdlib Require Import Arith NArith.
From Stdlib Require Bool.
From LeanImport Require Import Lean.
Require Import Bridge.ImportStep.
Require Import DecOps.OpsBase.

(* Rocq's bool into the import's Bool. *)
Definition boolB (b : bool) : Bool := if b then Bool_true else Bool_false.


(* ---- succ: Nat_succ x ---- *)
Goal True. idtac "ENTER succ_model". Abort.
Lemma succ_model x : nat_of_Nat (Nat_succ x) = Datatypes.S (nat_of_Nat x).
Proof. reflexivity. Qed.
Lemma succ_twin a : N.to_nat (N.succ a) = Datatypes.S (N.to_nat a).
Proof. apply N2Nat.inj_succ. Qed.

(* ---- pred: Nat_pred x ---- *)
Goal True. idtac "ENTER pred_model". Abort.
Lemma pred_model x : nat_of_Nat (Nat_pred x) = Nat.pred (nat_of_Nat x).
Proof. destruct x; reflexivity. Qed.
Lemma pred_twin a : N.to_nat (N.pred a) = Nat.pred (N.to_nat a).
Proof. apply N2Nat.inj_pred. Qed.

(* ---- add: Nat_add x y ---- *)
Goal True. idtac "ENTER add_model". Abort.
Lemma add_z x : Nat_add x Nat_zero = x.
Proof. reflexivity. Qed.
Lemma add_s x y : Nat_add x (Nat_succ y) = Nat_succ (Nat_add x y).
Proof. reflexivity. Qed.
Lemma add_model x y : nat_of_Nat (Nat_add x y) = Nat.add (nat_of_Nat x) (nat_of_Nat y).
Proof.
  induction y as [|y IH].
  - rewrite add_z; cbn [nat_of_Nat]; first [ reflexivity | (rewrite ?Nat.add_0_r, ?Nat.sub_0_r, ?Nat.mul_0_r; reflexivity) ].
  - rewrite add_s; cbn [nat_of_Nat]; rewrite IH, Nat.add_succ_r; reflexivity.
Qed.
Lemma add_twin a b : N.to_nat (N.add a b) = Nat.add (N.to_nat a) (N.to_nat b).
Proof. apply N2Nat.inj_add. Qed.

(* ---- sub: Nat_sub x y ---- *)
Goal True. idtac "ENTER sub_model". Abort.
Lemma sub_z x : Nat_sub x Nat_zero = x.
Proof. reflexivity. Qed.
Lemma sub_s x y : Nat_sub x (Nat_succ y) = Nat_pred (Nat_sub x y).
Proof. reflexivity. Qed.
Lemma sub_model x y : nat_of_Nat (Nat_sub x y) = Nat.sub (nat_of_Nat x) (nat_of_Nat y).
Proof.
  induction y as [|y IH].
  - rewrite sub_z; cbn [nat_of_Nat]; first [ reflexivity | (rewrite ?Nat.add_0_r, ?Nat.sub_0_r, ?Nat.mul_0_r; reflexivity) ].
  - rewrite sub_s; rewrite pred_model, IH; cbn [nat_of_Nat]; rewrite Nat.sub_succ_r; reflexivity.
Qed.
Lemma sub_twin a b : N.to_nat (N.sub a b) = Nat.sub (N.to_nat a) (N.to_nat b).
Proof. apply N2Nat.inj_sub. Qed.

(* ---- mul: Nat_mul x y ---- *)
Goal True. idtac "ENTER mul_model". Abort.
Lemma mul_z x : Nat_mul x Nat_zero = Nat_zero.
Proof. reflexivity. Qed.
Lemma mul_s x y : Nat_mul x (Nat_succ y) = Nat_add (Nat_mul x y) x.
Proof. reflexivity. Qed.
Lemma mul_model x y : nat_of_Nat (Nat_mul x y) = Nat.mul (nat_of_Nat x) (nat_of_Nat y).
Proof.
  induction y as [|y IH].
  - rewrite mul_z; cbn [nat_of_Nat]; first [ reflexivity | (rewrite ?Nat.add_0_r, ?Nat.sub_0_r, ?Nat.mul_0_r; reflexivity) ].
  - rewrite mul_s; rewrite add_model, IH; cbn [nat_of_Nat]; rewrite Nat.mul_succ_r; reflexivity.
Qed.
Lemma mul_twin a b : N.to_nat (N.mul a b) = Nat.mul (N.to_nat a) (N.to_nat b).
Proof. apply N2Nat.inj_mul. Qed.

(* ---- pow: Nat_pow x y ---- *)
Goal True. idtac "ENTER pow_model". Abort.
Lemma pow_z x : Nat_pow x Nat_zero = Nat_succ Nat_zero.
Proof. reflexivity. Qed.
Lemma pow_s x y : Nat_pow x (Nat_succ y) = Nat_mul (Nat_pow x y) x.
Proof. reflexivity. Qed.
Lemma pow_model x y : nat_of_Nat (Nat_pow x y) = Nat.pow (nat_of_Nat x) (nat_of_Nat y).
Proof.
  induction y as [|y IH].
  - rewrite pow_z; cbn [nat_of_Nat]; first [ reflexivity | (rewrite ?Nat.add_0_r, ?Nat.sub_0_r, ?Nat.mul_0_r; reflexivity) ].
  - rewrite pow_s; rewrite mul_model, IH; cbn [nat_of_Nat]; rewrite Nat.pow_succ_r'; apply Nat.mul_comm.
Qed.
Lemma pow_twin a b : N.to_nat (N.pow a b) = Nat.pow (N.to_nat a) (N.to_nat b).
Proof. apply N2Nat.inj_pow. Qed.

(* ---- beq: Nat_beq x y ---- *)
Goal True. idtac "ENTER beq_model". Abort.
Lemma beq_model x y : Nat_beq x y = boolB (Nat.eqb (nat_of_Nat x) (nat_of_Nat y)).
Proof. revert y; induction x as [|x IH]; intros [|y]; try reflexivity. exact (IH y). Qed.
Lemma eqb_twin a b : N.eqb a b = Nat.eqb (N.to_nat a) (N.to_nat b).
Proof. apply Bool.eq_true_iff_eq. rewrite N.eqb_eq, Nat.eqb_eq. split; intro H; [ subst; reflexivity | exact (N2Nat.inj a b H) ]. Qed.
(* the twin of Nat_beq, Bool-valued (Bool is shared) *)
Definition beqB (a b : N) : Bool := boolB (N.eqb a b).

(* ---- ble: Nat_ble x y ---- *)
Goal True. idtac "ENTER ble_model". Abort.
Lemma ble_model x y : Nat_ble x y = boolB (Nat.leb (nat_of_Nat x) (nat_of_Nat y)).
Proof. revert y; induction x as [|x IH]; intros [|y]; try reflexivity. exact (IH y). Qed.
Lemma leb_twin a b : N.leb a b = Nat.leb (N.to_nat a) (N.to_nat b).
Proof. first [ (apply Bool.eq_true_iff_eq; rewrite N.leb_le, Nat.leb_le, <- Nat.compare_le_iff, <- N2Nat.inj_compare; split; intro H; exact H) | (unfold N.leb; rewrite N2Nat.inj_compare; destruct (Nat.compare_spec (N.to_nat a) (N.to_nat b)) as [H|H|H]; [ rewrite H; symmetry; apply Nat.leb_le, Nat.le_refl | symmetry; apply Nat.leb_le, Nat.lt_le_incl, H | symmetry; apply Nat.leb_gt, H ]) ]. Qed.
(* the twin of Nat_ble, Bool-valued (Bool is shared) *)
Definition bleB (a b : N) : Bool := boolB (N.leb a b).

(* ---- decEq: Nat_decEq x y ---- *)
Goal True. idtac "ENTER decEq_model". Abort.
Lemma decEq_model x y : @Decidable_decide _ (Nat_decEq x y) = boolB (Nat.eqb (nat_of_Nat x) (nat_of_Nat y)).
Proof. exact (beq_model x y). Qed.

(* ---- decLe: Nat_decLe x y ---- *)
Goal True. idtac "ENTER decLe_model". Abort.
Lemma decLe_model x y : @Decidable_decide _ (Nat_decLe x y) = boolB (Nat.leb (nat_of_Nat x) (nat_of_Nat y)).
Proof. exact (ble_model x y). Qed.

(* ---- decLt: Nat_decLt x y ---- *)
Goal True. idtac "ENTER decLt_model". Abort.
Lemma decLt_model x y : @Decidable_decide _ (Nat_decLt x y) = boolB (Nat.ltb (nat_of_Nat x) (nat_of_Nat y)).
Proof. exact (ble_model (Nat_succ x) y). Qed.
Lemma ltb_twin a b : N.ltb a b = Nat.ltb (N.to_nat a) (N.to_nat b).
Proof. first [ (apply Bool.eq_true_iff_eq; rewrite N.ltb_lt, Nat.ltb_lt, <- Nat.compare_lt_iff, <- N2Nat.inj_compare; split; intro H; exact H) | (unfold N.ltb; rewrite N2Nat.inj_compare; destruct (Nat.compare_spec (N.to_nat a) (N.to_nat b)) as [H|H|H]; [ rewrite H; symmetry; apply Nat.ltb_ge, Nat.le_refl | symmetry; apply Nat.ltb_lt, H | symmetry; apply Nat.ltb_ge, Nat.lt_le_incl, H ]) ]. Qed.

Section Lit.
Variable lit : N -> Nat.
Hypothesis lit_ok : forall n : N, nat_of_Nat (lit n) = N.to_nat n.
Goal True. idtac "ENTER succ_lit". Abort.
Lemma succ_lit a : lit (N.succ a) = Nat_succ (lit a).
Proof. exact (commute1 lit lit_ok (fun x => Nat_succ x) N.succ Datatypes.S succ_model succ_twin a). Qed.
Lemma succ_litL a : Lean.eq (lit (N.succ a)) (Nat_succ (lit a)).
Proof. exact (lean_eq_of_eq _ _ (succ_lit a)). Qed.
Goal True. idtac "ENTER pred_lit". Abort.
Lemma pred_lit a : lit (N.pred a) = Nat_pred (lit a).
Proof. exact (commute1 lit lit_ok (fun x => Nat_pred x) N.pred Nat.pred pred_model pred_twin a). Qed.
Lemma pred_litL a : Lean.eq (lit (N.pred a)) (Nat_pred (lit a)).
Proof. exact (lean_eq_of_eq _ _ (pred_lit a)). Qed.
Goal True. idtac "ENTER add_lit". Abort.
Lemma add_lit a b : lit (N.add a b) = Nat_add (lit a) (lit b).
Proof. exact (commute2 lit lit_ok (fun x y => Nat_add x y) N.add Nat.add add_model add_twin a b). Qed.
Lemma add_litL a b : Lean.eq (lit (N.add a b)) (Nat_add (lit a) (lit b)).
Proof. exact (lean_eq_of_eq _ _ (add_lit a b)). Qed.
Goal True. idtac "ENTER sub_lit". Abort.
Lemma sub_lit a b : lit (N.sub a b) = Nat_sub (lit a) (lit b).
Proof. exact (commute2 lit lit_ok (fun x y => Nat_sub x y) N.sub Nat.sub sub_model sub_twin a b). Qed.
Lemma sub_litL a b : Lean.eq (lit (N.sub a b)) (Nat_sub (lit a) (lit b)).
Proof. exact (lean_eq_of_eq _ _ (sub_lit a b)). Qed.
Goal True. idtac "ENTER mul_lit". Abort.
Lemma mul_lit a b : lit (N.mul a b) = Nat_mul (lit a) (lit b).
Proof. exact (commute2 lit lit_ok (fun x y => Nat_mul x y) N.mul Nat.mul mul_model mul_twin a b). Qed.
Lemma mul_litL a b : Lean.eq (lit (N.mul a b)) (Nat_mul (lit a) (lit b)).
Proof. exact (lean_eq_of_eq _ _ (mul_lit a b)). Qed.
Goal True. idtac "ENTER pow_lit". Abort.
Lemma pow_lit a b : lit (N.pow a b) = Nat_pow (lit a) (lit b).
Proof. exact (commute2 lit lit_ok (fun x y => Nat_pow x y) N.pow Nat.pow pow_model pow_twin a b). Qed.
Lemma pow_litL a b : Lean.eq (lit (N.pow a b)) (Nat_pow (lit a) (lit b)).
Proof. exact (lean_eq_of_eq _ _ (pow_lit a b)). Qed.
Goal True. idtac "ENTER beq_lit". Abort.
Lemma beq_lit a b : beqB a b = Nat_beq (lit a) (lit b).
Proof. exact (commute2b lit lit_ok boolB (fun x y => Nat_beq x y) N.eqb Nat.eqb beq_model eqb_twin a b). Qed.
Lemma beq_litL a b : Lean.eq (beqB a b) (Nat_beq (lit a) (lit b)).
Proof. exact (lean_eq_of_eq _ _ (beq_lit a b)). Qed.
Goal True. idtac "ENTER ble_lit". Abort.
Lemma ble_lit a b : bleB a b = Nat_ble (lit a) (lit b).
Proof. exact (commute2b lit lit_ok boolB (fun x y => Nat_ble x y) N.leb Nat.leb ble_model leb_twin a b). Qed.
Lemma ble_litL a b : Lean.eq (bleB a b) (Nat_ble (lit a) (lit b)).
Proof. exact (lean_eq_of_eq _ _ (ble_lit a b)). Qed.
Goal True. idtac "ENTER decEq_lit". Abort.
Lemma decEq_lit0 a b : boolB (N.eqb a b) = @Decidable_decide _ (Nat_decEq (lit a) (lit b)).
Proof. exact (commute2b lit lit_ok boolB (fun x y => @Decidable_decide _ (Nat_decEq x y)) N.eqb Nat.eqb decEq_model eqb_twin a b). Qed.
(* the twin of Nat_decEq: a Decidable instance of the same proposition whose decide field is computed on N *)
Definition decEqB (a b : N) := decOf (Nat_decEq (lit a) (lit b)) (boolB (N.eqb a b)) (decEq_lit0 a b).
Lemma decEq_lit a b : @Decidable_decide _ (decEqB a b) = @Decidable_decide _ (Nat_decEq (lit a) (lit b)).
Proof. exact (decEq_lit0 a b). Qed.
Lemma decEq_litL a b : Lean.eq (@Decidable_decide _ (decEqB a b)) (@Decidable_decide _ (Nat_decEq (lit a) (lit b))).
Proof. exact (lean_eq_of_eq _ _ (decEq_lit a b)). Qed.
Goal True. idtac "ENTER decLe_lit". Abort.
Lemma decLe_lit0 a b : boolB (N.leb a b) = @Decidable_decide _ (Nat_decLe (lit a) (lit b)).
Proof. exact (commute2b lit lit_ok boolB (fun x y => @Decidable_decide _ (Nat_decLe x y)) N.leb Nat.leb decLe_model leb_twin a b). Qed.
(* the twin of Nat_decLe: a Decidable instance of the same proposition whose decide field is computed on N *)
Definition decLeB (a b : N) := decOf (Nat_decLe (lit a) (lit b)) (boolB (N.leb a b)) (decLe_lit0 a b).
Lemma decLe_lit a b : @Decidable_decide _ (decLeB a b) = @Decidable_decide _ (Nat_decLe (lit a) (lit b)).
Proof. exact (decLe_lit0 a b). Qed.
Lemma decLe_litL a b : Lean.eq (@Decidable_decide _ (decLeB a b)) (@Decidable_decide _ (Nat_decLe (lit a) (lit b))).
Proof. exact (lean_eq_of_eq _ _ (decLe_lit a b)). Qed.
Goal True. idtac "ENTER decLt_lit". Abort.
Lemma decLt_lit0 a b : boolB (N.ltb a b) = @Decidable_decide _ (Nat_decLt (lit a) (lit b)).
Proof. exact (commute2b lit lit_ok boolB (fun x y => @Decidable_decide _ (Nat_decLt x y)) N.ltb Nat.ltb decLt_model ltb_twin a b). Qed.
(* the twin of Nat_decLt: a Decidable instance of the same proposition whose decide field is computed on N *)
Definition decLtB (a b : N) := decOf (Nat_decLt (lit a) (lit b)) (boolB (N.ltb a b)) (decLt_lit0 a b).
Lemma decLt_lit a b : @Decidable_decide _ (decLtB a b) = @Decidable_decide _ (Nat_decLt (lit a) (lit b)).
Proof. exact (decLt_lit0 a b). Qed.
Lemma decLt_litL a b : Lean.eq (@Decidable_decide _ (decLtB a b)) (@Decidable_decide _ (Nat_decLt (lit a) (lit b))).
Proof. exact (lean_eq_of_eq _ _ (decLt_lit a b)). Qed.
End Lit.
