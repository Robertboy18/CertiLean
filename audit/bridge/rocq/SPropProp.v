(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The composition point of the bridge: under rocq-lean-import a Lean
   proposition is a Rocq SProp, while CompCert's theorems live in Prop.  This
   file checks which directions of transport Rocq's kernel accepts
   (README.md, "SProp and Prop").  It needs no import. *)
From LeanImport Require Lean.

(* 1. Lean equality (SProp) to Rocq equality (Prop): needs Definitional UIP,
   which Lean.v sets globally. *)
Lemma lean_eq_to_eq {A : Type} (a b : A) : Lean.eq a b -> a = b.
Proof. intros h. destruct h. reflexivity. Qed.

(* 2. Rocq equality to Lean equality: Prop eliminates into SProp. *)
Lemma eq_to_lean_eq {A : Type} (a b : A) : a = b -> Lean.eq a b.
Proof. intros h. destruct h. constructor. Qed.

(* 3. A Prop inductive (CompCert-style) eliminates into SProp. *)
Inductive Even : nat -> Prop := even0 : Even 0 | evenSS n : Even n -> Even (S (S n)).
Inductive SEven : nat -> SProp := seven0 : SEven 0 | sevenSS n : SEven n -> SEven (S (S n)).
Lemma even_to_seven n : Even n -> SEven n.
Proof. induction 1; constructor; assumption. Qed.

(* 4. Box: an SProp fact as a Prop. *)
Inductive Box (P : SProp) : Prop := box : P -> Box P.
Lemma seven_box n : SEven n -> Box (SEven n).
Proof. intros h. exact (box _ h). Qed.

(* 5. An SProp inductive with two constructors does not eliminate into Prop
   or Type (it is squashed), so a Lean inductive predicate cannot be turned
   back into a Prop by case analysis. *)
Fail Definition seven_case n (h : SEven n) : n = n :=
  match h with seven0 => eq_refl | sevenSS _ _ => eq_refl end.
Fail Definition seven_bool (h : SEven 0) : bool :=
  match h with seven0 => true | sevenSS _ _ => false end.

(* 6. Without Definitional UIP, 1 fails. *)
Unset Definitional UIP.
Inductive eq2 {A : Type} (a : A) : A -> SProp := refl2 : eq2 a a.
Fail Definition eq2_to_eq {A : Type} (a b : A) (h : eq2 a b) : a = b :=
  match h with refl2 _ => eq_refl end.

Print Assumptions lean_eq_to_eq.
Print Assumptions even_to_seven.
