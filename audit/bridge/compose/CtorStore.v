(* Copyright (c) 2026 Robert Joseph George. All rights reserved.
   SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
   Authors: Robert Joseph George *)

(** * The row of [lean_ctor_set]: its contract meets CompCert's [extcall_properties]

  [ctor_store_ok]: [Transport.ctor_store_sem], the store of [lean_ctor_set]'s body, meets
  CompCert's [extcall_properties] at [lean_ctor_set]'s signature, from
  [LeanRuntimeContracts.ctor_set_sem_ok] at [se0], a symbol environment with no volatile block
  ([ctor_store_set]).  The one copy: FrontendTable.v ([es_store_rows]) and FrontendApproved.v
  ([es_approved_ok]) load it, in compose/run.sh's main tree as [Bridge.CtorStore] and in c5.sh's
  row world (build/frontend/c4, C5_APPROVED=1) as [Frontend.CtorStore].

  Compiled by compose/frontend-approved.sh, before FrontendApproved.v and FrontendTable.v, its
  lemmas in fail mode. *)

From Stdlib Require Import String List Bool.
From compcert Require Import Coqlib Integers Values Memory AST Globalenvs Events Smallstep Behaviors Clight.
From Bridge Require Import LeanRuntimeContracts.
From Frontend Require Transport.

(** The symbol environment of the empty program: no symbol, no volatile block. *)
Definition se0 : Senv.t := @Genv.to_senv unit unit (@Genv.empty_genv unit unit nil).

Lemma se0_vol b : Senv.block_is_volatile se0 b = false.
Proof. reflexivity. Qed.

(** [Transport.ctor_store_sem], in every symbol environment, is the model's
    [LeanRuntimeContracts.ctor_set_sem] at [se0], where no block is volatile. *)
Lemma ctor_store_set se vargs m t v m' :
  Frontend.Transport.ctor_store_sem se vargs m t v m' <-> ctor_set_sem se0 vargs m t v m'.
Proof.
  unfold Frontend.Transport.ctor_store_sem, ctor_set_sem, map_args_sem. split.
  - intros (b & o & i & x & -> & ST & -> & ->).
    exists (Vptr b (Ptrofs.add o (field_offset i)) :: x :: nil). split; [reflexivity|].
    constructor. apply volatile_store_nonvol; [apply se0_vol | exact ST].
  - intros (a & G & S). unfold ctor_set_args in G.
    destruct vargs as [|v1 [|v2 [|x [|y l]]]]; try discriminate G;
      try (destruct v1; discriminate G); try (destruct v1; destruct v2; discriminate G).
    destruct v1 as [| | | | |b o]; try discriminate G. destruct v2 as [|i| | | |]; try discriminate G.
    change (Some (Vptr b (Ptrofs.add o (field_offset i)) :: x :: nil) = Some a) in G.
    injection G as <-. inversion S; subst.
    match goal with V : volatile_store _ _ _ _ _ _ _ _ |- _ => inversion V; subst end.
    + match goal with H : Senv.block_is_volatile _ _ = true |- _ =>
        rewrite se0_vol in H; discriminate H end.
    + do 4 eexists. split; [reflexivity|]. split; [eassumption|]. split; reflexivity.
Qed.

(** [Transport.ctor_store_sem] meets CompCert's [extcall_properties] at [lean_ctor_set]'s
    signature: [LeanRuntimeContracts.ctor_set_sem_ok] at [se0] through [ctor_store_set]
    ([se0] injects into itself at every injection), with the empty trace for receptiveness and
    determinism. *)
Lemma ctor_store_ok : extcall_properties Frontend.Transport.ctor_store_sem sig_ctor_set.
Proof.
  pose proof (ctor_set_sem_ok sig_ctor_set eq_refl) as P.
  assert (SI: forall f, symbols_inject f se0 se0).
  { intros f. unfold symbols_inject. split; [intros id; reflexivity|].
    split; [intros id b1 b2 d _ F; first [discriminate F | vm_compute in F; discriminate F]|].
    split; [intros id b1 _ F; first [discriminate F | vm_compute in F; discriminate F]|].
    intros b1 b2 d _. rewrite !se0_vol. reflexivity. }
  constructor.
  - intros ge vargs m1 t vres m2 H. apply ctor_store_set in H. eapply (ec_well_typed P); eauto.
  - intros ge1 ge2 vargs m1 t vres m2 _ H. exact H.
  - intros ge vargs m1 t vres m2 b H V. apply ctor_store_set in H. eapply (ec_valid_block P); eauto.
  - intros ge vargs m1 t vres m2 b ofs p H V M. apply ctor_store_set in H. eapply (ec_max_perm P); eauto.
  - intros ge vargs m1 t vres m2 b ofs n bytes H V L R. apply ctor_store_set in H.
    eapply (ec_readonly P); eauto.
  - intros ge vargs m1 t vres m2 m1' vargs' H X L. apply ctor_store_set in H.
    exploit (ec_mem_extends P); eauto. intros (vres' & m2' & S & R).
    exists vres', m2'. split; [apply ctor_store_set; exact S | exact R].
  - intros ge1 ge2 vargs m1 t vres m2 f m1' vargs' _ H X L. apply ctor_store_set in H.
    pose proof (SI f) as SIf.
    exploit (ec_mem_inject P); eauto. intros (f' & vres' & m2' & S & R).
    exists f', vres', m2'. split; [apply ctor_store_set; exact S | exact R].
  - intros ge vargs m t vres m' H. apply ctor_store_set in H. eapply (ec_trace_length P); eauto.
  - intros ge vargs m t1 vres1 m1 t2 H M.
    assert (t1 = t2) as <-.
    { destruct H as (b & o & i & x & _ & _ & -> & _). inversion M; reflexivity. }
    exists vres1, m1. exact H.
  - intros ge vargs m t1 vres1 m1 t2 vres2 m2 H1 H2.
    destruct H1 as (b & o & i & x & -> & S1 & -> & ->), H2 as (b' & o' & i' & x' & E & S2 & -> & ->).
    injection E as E1 E2 E3 E4. subst.
    split; [constructor | intros _; split; [reflexivity | congruence]].
Qed.
