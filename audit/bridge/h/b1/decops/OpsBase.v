(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* DecOps.OpsBase: a generated file (do not edit).

   The generic part of the operation layer of h's binary route.  For every literal decoder
   [lit : N -> Nat] into Lean.v's unary Nat that agrees with Rocq's binary N ([lit_ok]: nat_of_Nat (lit n) =
   N.to_nat n), an operation f on Nat and a binary twin g on N that have the same model on nat commute with lit, in
   Rocq's equality (the twin relation R_Nat nB n := lit nB = n):
     commute1   lit (g a) = f (lit a)                     (Nat -> Nat)
     commute2   lit (g a b) = f (lit a) (lit b)           (Nat -> Nat -> Nat)
     commute2b  boolB (g a b) = f (lit a) (lit b)         (Nat -> Nat -> B, any boolB : bool -> B)
   lean_eq_of_eq turns each into the import's Lean.eq (SProp).  decOf rebuilds a Decidable instance with a given
   decide field (its proof field is the original's, moved along the equation).
   Coverage: all programs.  Each lemma holds for every lit, f, g and model with these hypotheses; nothing is computed
   on a literal, so a lemma's check does not depend on the size of a number. *)
From Stdlib Require Import Arith NArith.
From LeanImport Require Import Lean.
Require Import Bridge.ImportStep.

(* nat_of_Nat is injective (Lean.v's Nat2natid). *)
Lemma Nat_inj (x y : Nat) : nat_of_Nat x = nat_of_Nat y -> x = y.
Proof. intro H. rewrite <- (Nat2natid x), <- (Nat2natid y), H. reflexivity. Qed.

(* Rocq's equality gives the import's (Lean.eq, in SProp). *)
Lemma lean_eq_of_eq {A : Type} (x y : A) : x = y -> Lean.eq x y.
Proof. intro H. destruct H. exact (Lean.eq_refl x). Qed.

(* A Decidable instance with the decide field b, for any b equal to d's (the proof field is d's, moved along H:
   Logic.eq eliminates into SProp).  Its decide field is b by conversion. *)
Definition decOf {p : SProp} (d : Decidable p) (b : Bool) (H : b = @Decidable_decide p d) : Decidable p :=
  match d as d0 return Logic.eq b (@Decidable_decide p d0) -> Decidable p with
  | Decidable_intro _ b0 r => fun H0 => Decidable_intro p b (match eq_sym H0 in Logic.eq _ b1 return Bool_Reflects b1 p with Logic.eq_refl => r end)
  end H.

Lemma decOf_decide {p : SProp} (d : Decidable p) (b : Bool) (H : b = @Decidable_decide p d) :
  @Decidable_decide p (decOf d b H) = @Decidable_decide p d.
Proof. exact H. Qed.

Section Lit.
Variable lit : N -> Nat.
Hypothesis lit_ok : forall n : N, nat_of_Nat (lit n) = N.to_nat n.

(* A Nat with the value of n is lit n. *)
Lemma lit_of_model (x : Nat) (n : N) : nat_of_Nat x = N.to_nat n -> lit n = x.
Proof. intro H. apply Nat_inj. rewrite lit_ok, H. reflexivity. Qed.

(* Operations with a Nat result: f and g with one model m commute with lit. *)
Lemma commute1 (f : Nat -> Nat) (g : N -> N) (m : nat -> nat)
  (Hf : forall x, nat_of_Nat (f x) = m (nat_of_Nat x))
  (Hg : forall a, N.to_nat (g a) = m (N.to_nat a)) :
  forall a, lit (g a) = f (lit a).
Proof. intro a. apply lit_of_model. rewrite Hf, lit_ok. symmetry. apply Hg. Qed.

Lemma commute2 (f : Nat -> Nat -> Nat) (g : N -> N -> N) (m : nat -> nat -> nat)
  (Hf : forall x y, nat_of_Nat (f x y) = m (nat_of_Nat x) (nat_of_Nat y))
  (Hg : forall a b, N.to_nat (g a b) = m (N.to_nat a) (N.to_nat b)) :
  forall a b, lit (g a b) = f (lit a) (lit b).
Proof. intros a b. apply lit_of_model. rewrite Hf, !lit_ok. symmetry. apply Hg. Qed.

(* Operations with a Bool result (boolB: Rocq's bool into the import's Bool). *)
Lemma commute2b {B : Type} (boolB : bool -> B) (f : Nat -> Nat -> B) (g : N -> N -> bool) (m : nat -> nat -> bool)
  (Hf : forall x y, f x y = boolB (m (nat_of_Nat x) (nat_of_Nat y)))
  (Hg : forall a b, g a b = m (N.to_nat a) (N.to_nat b)) :
  forall a b, boolB (g a b) = f (lit a) (lit b).
Proof. intros a b. rewrite Hf, !lit_ok, Hg. reflexivity. Qed.
End Lit.
