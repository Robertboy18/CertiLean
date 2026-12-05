(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(*
  Concrete postorder evaluation without reducing accessibility proofs.

  This file is tested against:

    tag:    v3.18
    commit: 14d616046360a0b2611ebdfc2f98368af402e1f7
    Rocq:   9.2.0
    target: x86_64-linux
*)

Require Import Coqlib Maps Iteration Postorder.

(** CompCert 3.18's [WfIter.iterate_rec] recurses structurally on an [Acc]
    argument; its result does not depend on that argument. *)
Lemma wf_iter_rec_irrelevant:
  forall
    (A B : Type)
    (step : A -> B + A)
    (ord : A -> A -> Prop)
    (step_decr : forall a a', step a = inr _ a' -> ord a' a)
    (a : A)
    (accessible accessible' : Acc ord a),
    WfIter.iterate_rec A B step ord step_decr a accessible =
      WfIter.iterate_rec A B step ord step_decr a accessible'.
Proof.
  intros A B step ord step_decr.
  fix IH 2.
  intros a [successors] [successors'].
  simpl.
  destruct
    (WfIter.step_info A B step ord step_decr a)
    as [[b Hstep] | [next Hstep Hord]].
  - reflexivity.
  - apply IH.
Qed.

Lemma wf_iter_unroll:
  forall
    (A B : Type)
    (step : A -> B + A)
    (ord : A -> A -> Prop)
    (ord_wf : well_founded ord)
    (step_decr : forall a a', step a = inr _ a' -> ord a' a)
    (a : A),
    WfIter.iterate A B step ord ord_wf step_decr a =
      match step a with
      | inl b => b
      | inr a' =>
          WfIter.iterate A B step ord ord_wf step_decr a'
      end.
Proof.
  intros.
  unfold WfIter.iterate at 1.
  destruct (ord_wf a) as [successors].
  simpl.
  destruct
    (WfIter.step_info A B step ord step_decr a)
    as [[b Hstep] | [a' Hstep Hord]].
  - rewrite Hstep.
    reflexivity.
  - rewrite Hstep.
    unfold WfIter.iterate.
    apply wf_iter_rec_irrelevant.
Qed.

Definition postorder_iterate (s : state) : PTree.t positive :=
  WfIter.iterate
    state (PTree.t positive)
    transition lt_state lt_state_wf transition_decreases
    s.

Lemma postorder_iterate_step:
  forall s s',
    transition s = inr _ s' ->
    postorder_iterate s = postorder_iterate s'.
Proof.
  intros s s' Hstep.
  unfold postorder_iterate.
  rewrite wf_iter_unroll.
  rewrite Hstep.
  reflexivity.
Qed.

Lemma postorder_iterate_done:
  forall s result,
    transition s = inl _ result ->
    postorder_iterate s = result.
Proof.
  intros s result Hstep.
  unfold postorder_iterate.
  rewrite wf_iter_unroll.
  rewrite Hstep.
  reflexivity.
Qed.

Definition two_node_graph : graph :=
  PTree.set 2%positive (1%positive :: nil)
    (PTree.set 1%positive nil
      (PTree.empty (list positive))).

Definition two_node_postorder_map : PTree.t positive :=
  PTree.set 2%positive 2%positive
    (PTree.set 1%positive 1%positive
      (PTree.empty positive)).

Definition two_node_state0 : state :=
  {|
    gr := PTree.set 1%positive nil (PTree.empty (list positive));
    wrk := (2%positive, 1%positive :: nil) :: nil;
    map := PTree.empty positive;
    next := 1%positive
  |}.

Definition two_node_state1 : state :=
  {|
    gr := PTree.empty (list positive);
    wrk :=
      (1%positive, nil) ::
      (2%positive, nil) ::
      nil;
    map := PTree.empty positive;
    next := 1%positive
  |}.

Definition two_node_state2 : state :=
  {|
    gr := PTree.empty (list positive);
    wrk := (2%positive, nil) :: nil;
    map :=
      PTree.set 1%positive 1%positive
        (PTree.empty positive);
    next := 2%positive
  |}.

Definition two_node_state3 : state :=
  {|
    gr := PTree.empty (list positive);
    wrk := nil;
    map := two_node_postorder_map;
    next := 3%positive
  |}.

Lemma two_node_init_state_eq:
  init_state two_node_graph 2%positive = two_node_state0.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma two_node_transition0:
  transition two_node_state0 = inr _ two_node_state1.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma two_node_transition1:
  transition two_node_state1 = inr _ two_node_state2.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma two_node_transition2:
  transition two_node_state2 = inr _ two_node_state3.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma two_node_transition3:
  transition two_node_state3 = inl _ two_node_postorder_map.
Proof.
  vm_compute.
  reflexivity.
Qed.

Theorem two_node_postorder_eq:
  postorder two_node_graph 2%positive = two_node_postorder_map.
Proof.
  unfold postorder.
  change
    (postorder_iterate (init_state two_node_graph 2%positive) =
      two_node_postorder_map).
  rewrite two_node_init_state_eq.
  transitivity (postorder_iterate two_node_state1).
  - apply postorder_iterate_step.
    exact two_node_transition0.
  - transitivity (postorder_iterate two_node_state2).
    + apply postorder_iterate_step.
      exact two_node_transition1.
    + transitivity (postorder_iterate two_node_state3).
      * apply postorder_iterate_step.
        exact two_node_transition2.
      * apply postorder_iterate_done.
        exact two_node_transition3.
Qed.
