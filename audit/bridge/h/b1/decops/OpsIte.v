(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* DecOps.OpsIte: a generated file (do not edit).

   The relation lemmas of the import's ite and dite (Lean's Init/Prelude.lean), for EVERY two carriers A AB, every
   relation RA between them, every two conditions cB c with Decidable instances hB h whose decide fields agree (the
   decXB convention: Decidable_decide hB = Decidable_decide h, the form of DecOps.OpsNat.decEq_lit/decLe_lit/
   decLt_lit), and all branches:
     ite_R      related branches give related ite's;
     ite_R_dec  the decoder form (RA xB x := dec xB = x, the twin relation on a TWIN carrier, or the stage-1 map on a
                SHARED container): dec (ite cB hB tB eB) = ite c h (dec tB) (dec eB);
     dite_R, dite_R_dec  the same for dite, with the branches related pointwise (every proof of cB against every
                proof of c, every proof of Not cB against every proof of Not c).
   Coverage: all programs (universally quantified over the carriers, relations, conditions, instances and branches).
   Checked symbolically by case analysis on the two instances (the two mismatched cases contradict the decide
   equation); no literal, no vm_compute/native_compute, no axiom, no lia. *)
From LeanImport Require Import Lean.
Require Import Bridge.ImportStep.

Goal Logic.True. idtac "ENTER ite_R". Abort.
(* Two ite's whose instances decide alike and whose branches are related are related. *)
#[universes(polymorphic)]
Lemma ite_R {A AB : Type} (RA : AB -> A -> Prop) (cB c : SProp) (hB : Decidable cB) (h : Decidable c)
  (tB eB : AB) (t e : A) :
  Logic.eq (@Decidable_decide cB hB) (@Decidable_decide c h) -> RA tB t -> RA eB e ->
  RA (@ite AB cB hB tB eB) (@ite A c h t e).
Proof.
  destruct hB as [bB rB]; destruct h as [b r]; intro E. change (Logic.eq bB b) in E. subst b.
  destruct bB; intros Ht He; first [ exact He | exact Ht ].
Qed.

Goal Logic.True. idtac "ENTER ite_R_dec". Abort.
(* ite_R at RA xB x := dec xB = x. *)
#[universes(polymorphic)]
Lemma ite_R_dec {A AB : Type} (dec : AB -> A) (cB c : SProp) (hB : Decidable cB) (h : Decidable c) (tB eB : AB) :
  Logic.eq (@Decidable_decide cB hB) (@Decidable_decide c h) ->
  Logic.eq (dec (@ite AB cB hB tB eB)) (@ite A c h (dec tB) (dec eB)).
Proof.
  intro E. exact (ite_R (fun xB x => Logic.eq (dec xB) x) cB c hB h tB eB (dec tB) (dec eB) E Logic.eq_refl Logic.eq_refl).
Qed.

Goal Logic.True. idtac "ENTER dite_R". Abort.
(* Two dite's whose instances decide alike and whose branches are related pointwise are related. *)
#[universes(polymorphic)]
Lemma dite_R {A AB : Type} (RA : AB -> A -> Prop) (cB c : SProp) (hB : Decidable cB) (h : Decidable c)
  (tB : cB -> AB) (eB : Not cB -> AB) (t : c -> A) (e : Not c -> A) :
  Logic.eq (@Decidable_decide cB hB) (@Decidable_decide c h) ->
  (forall pB p, RA (tB pB) (t p)) -> (forall nB n, RA (eB nB) (e n)) ->
  RA (@dite AB cB hB tB eB) (@dite A c h t e).
Proof.
  destruct hB as [bB rB]; destruct h as [b r]; intro E. change (Logic.eq bB b) in E. subst b.
  destruct bB; intros Ht He; first [ exact (He rB r) | exact (Ht rB r) ].
Qed.

Goal Logic.True. idtac "ENTER dite_R_dec". Abort.
(* dite_R at RA xB x := dec xB = x. *)
#[universes(polymorphic)]
Lemma dite_R_dec {A AB : Type} (dec : AB -> A) (cB c : SProp) (hB : Decidable cB) (h : Decidable c)
  (tB : cB -> AB) (eB : Not cB -> AB) (t : c -> A) (e : Not c -> A) :
  Logic.eq (@Decidable_decide cB hB) (@Decidable_decide c h) ->
  (forall pB p, Logic.eq (dec (tB pB)) (t p)) -> (forall nB n, Logic.eq (dec (eB nB)) (e n)) ->
  Logic.eq (dec (@dite AB cB hB tB eB)) (@dite A c h t e).
Proof. exact (dite_R (fun xB x => Logic.eq (dec xB) x) cB c hB h tB eB t e). Qed.

Goal Logic.True. idtac "ENTER ite_assumptions". Abort.
Print Assumptions ite_R_dec.
Print Assumptions dite_R_dec.
