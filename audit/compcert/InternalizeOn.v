(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** * D1 at the admitted arguments: [Internalize.internalize] with [ext_meets] restricted

  [Internalize.int_body] takes [ext_meets K ef ge]: every outcome of the external call, at
  every argument, is one [K] allows.  For [lean_alloc_ctor] that holds only at the arguments
  [ctor_spec] accepts (HelperCtor.v's [alloc_ctor_ext_meets_on]; outside them the field has
  no outcome).  Here the premise is [ext_meets_on (A ef) K ef ge], at the arguments [A ef]
  admits, and the price is [calls_admitted]: every call state of a run of [p] at an external
  function [ef] has arguments that [A ef] admits.  [internalize_on] is then the forward
  simulation of [Internalize.internalize], over every program pair, every [A] and every set
  of replaced helpers; the match relation is [Internalize]'s, at the states a run of [p]
  reaches.  [calls_admitted] is a property of the source program's runs, not proved here. *)

From Stdlib Require Import String.
From compcert Require Import Coqlib Maps Errors AST Linking Integers Values Memory Globalenvs.
From compcert Require Import Events Smallstep Ctypes Cop Clight.
Require Import Bridge.Internalize.

(** [ext_meets K ef ge] at the arguments [A] admits: every outcome that [external_call ef]
    allows in [ge] at arguments [vargs] with [A vargs], [K] allows. *)
Definition ext_meets_on (A: list val -> Prop) (K: contract) (ef: external_function) (ge: genv) : Prop :=
  forall vargs m t v m', A vargs -> external_call ef ge vargs m t v m' -> K vargs m t v m'.

(** [Internalize.internalizes] with [ext_meets_on (A ef)] in place of [ext_meets]. *)
Inductive internalizes_on (fe: entry) (A: external_function -> list val -> Prop) (ge tge: genv) :
    fundef -> fundef -> Prop :=
  | ion_same: forall fd, internalizes_on fe A ge tge fd fd
  | ion_body: forall K ef targs tres cc f,
      type_of_function f = Tfunction targs tres cc ->
      ext_meets_on (A ef) K ef ge -> body_meets fe K f tge ->
      internalizes_on fe A ge tge (External ef targs tres cc) (Internal f).

Definition internalized_on (fe: entry) (A: external_function -> list val -> Prop) (p p': program) : Prop :=
  match_program (fun _ => internalizes_on fe A (globalenv p) (globalenv p')) eq p p' /\
  prog_types p' = prog_types p.

(** Every call state at an external function [ef] that a run of [p] reaches has arguments
    [A ef] admits. *)
Definition calls_admitted (fe: entry) (A: external_function -> list val -> Prop) (p: program) : Prop :=
  forall s0 t ef targs tres cc vargs k m, initial_state p s0 ->
  star (stepf fe) (globalenv p) s0 t (Callstate (External ef targs tres cc) vargs k m) -> A ef vargs.

(** [ext_meets] gives [ext_meets_on] at every [A]: [Internalize.internalized] gives
    [internalized_on]. *)
Lemma ext_meets_on_all: forall A K ef ge, ext_meets K ef ge -> ext_meets_on A K ef ge.
Proof. intros A K ef ge EM vargs m t v m' _ X. exact (EM _ _ _ _ _ X). Qed.

Section SIM_ON.

Variable fe: entry.
Hypothesis FE: fe_cenv fe.
Variable A: external_function -> list val -> Prop.
Variables p p': program.
Hypothesis INT: internalized_on fe A p p'.
Hypothesis ADM: calls_admitted fe A p.

Let ge := globalenv p.
Let tge := globalenv p'.

Lemma on_cenv_eq: genv_cenv tge = genv_cenv ge.
Proof.
  (* no [destruct p, p']: that would revert [ADM] into the goal and make every lemma below that
     uses this one take [calls_admitted] (SemK.v uses them at the empty admission) *)
  unfold tge, ge, globalenv; simpl. destruct INT as [_ EQ].
  pose proof (prog_comp_env_eq p) as A1. pose proof (prog_comp_env_eq p') as A2.
  rewrite EQ in A2. congruence.
Qed.

Lemma on_symb_eq: forall s, Genv.find_symbol tge s = Genv.find_symbol ge s.
Proof. exact (Genv.find_symbol_match (proj1 INT)). Qed.

Lemma on_senv_eq: Genv.to_senv tge = Genv.to_senv ge.
Proof.
  apply senv_ext.
  - exact (Genv.senv_match (proj1 INT)).
  - destruct (Genv.globalenvs_match (proj1 INT)) as [NX _ _]. exact NX.
Qed.

Lemma on_ext_pres: forall ef vargs m t v m',
  external_call ef ge vargs m t v m' -> external_call ef tge vargs m t v m'.
Proof. intros. rewrite on_senv_eq. auto. Qed.

Lemma on_eval_pres: forall e le m,
  (forall a v, eval_expr ge e le m a v -> eval_expr tge e le m a v) /\
  (forall a b ofs bf, eval_lvalue ge e le m a b ofs bf -> eval_lvalue tge e le m a b ofs bf).
Proof.
  intros e le m. apply eval_expr_lvalue_ind; intros; try solve [econstructor; eauto].
  - econstructor; eauto. rewrite on_cenv_eq; auto.
  - rewrite <- on_cenv_eq. constructor.
  - rewrite <- on_cenv_eq. constructor.
  - eapply eval_Evar_global; eauto. rewrite on_symb_eq; auto.
  - eapply eval_Efield_struct; eauto; rewrite on_cenv_eq; eauto.
  - eapply eval_Efield_union; eauto; rewrite on_cenv_eq; eauto.
Qed.

Lemma on_expr_pres: forall e le m a v, eval_expr ge e le m a v -> eval_expr tge e le m a v.
Proof. intros. apply (on_eval_pres e le m); auto. Qed.

Lemma on_lvalue_pres: forall e le m a b ofs bf,
  eval_lvalue ge e le m a b ofs bf -> eval_lvalue tge e le m a b ofs bf.
Proof. intros. apply (on_eval_pres e le m); auto. Qed.

Lemma on_exprlist_pres: forall e le m al tyl vl,
  eval_exprlist ge e le m al tyl vl -> eval_exprlist tge e le m al tyl vl.
Proof. induction 1; econstructor; eauto using on_expr_pres. Qed.

Lemma on_assign_pres: forall ty m b ofs bf v m',
  assign_loc ge ty m b ofs bf v m' -> assign_loc tge ty m b ofs bf v m'.
Proof. intros. rewrite on_cenv_eq. auto. Qed.

Lemma on_free_pres: forall m e m',
  Mem.free_list m (blocks_of_env ge e) = Some m' -> Mem.free_list m (blocks_of_env tge e) = Some m'.
Proof. intros. unfold blocks_of_env, block_of_binding in *. rewrite on_cenv_eq. auto. Qed.

Lemma on_entry_pres: forall f vargs m e le m', fe ge f vargs m e le m' -> fe tge f vargs m e le m'.
Proof. apply FE. symmetry. apply on_cenv_eq. Qed.

Lemma on_funct_pres: forall v fd, Genv.find_funct ge v = Some fd ->
  exists fd', Genv.find_funct tge v = Some fd' /\ internalizes_on fe A ge tge fd fd'.
Proof.
  intros. destruct (Genv.find_funct_match (proj1 INT) v H) as (cu & fd' & X & Y & _).
  exists fd'; auto.
Qed.

Lemma on_type_pres: forall fd fd', internalizes_on fe A ge tge fd fd' ->
  type_of_fundef fd' = type_of_fundef fd.
Proof. destruct 1; simpl; auto. Qed.

(** [Internalize.match_states] at [internalizes_on], at the states a run of [p] reaches. *)
Inductive on_match: state -> state -> Prop :=
  | on_match_same: forall s, on_match s s
  | on_match_call: forall fd fd' vargs k m,
      internalizes_on fe A ge tge fd fd' -> is_call_cont k ->
      on_match (Callstate fd vargs k m) (Callstate fd' vargs k m).

Definition reached (s: state) : Prop :=
  exists s0 t, initial_state p s0 /\ star (stepf fe) ge s0 t s.

Definition on_states (s1 s2: state) : Prop := reached s1 /\ on_match s1 s2.

Lemma on_step_same: forall s t s', stepf fe ge s t s' ->
  exists s2, plus (stepf fe) tge s t s2 /\ on_match s' s2.
Proof.
  unfold stepf. intros s t s' H. inv H;
  try solve [eexists; split; [apply plus_one; econstructor;
    eauto using on_expr_pres, on_lvalue_pres, on_exprlist_pres, on_assign_pres, on_free_pres,
      on_entry_pres, on_ext_pres
    | apply on_match_same]].
  destruct (on_funct_pres _ _ H3) as (fd' & X & Y).
  exists (Callstate fd' vargs (Kcall optid f e le k) m); split.
  - apply plus_one. eapply step_call; eauto using on_expr_pres, on_exprlist_pres.
    rewrite (on_type_pres _ _ Y); auto.
  - apply on_match_call; simpl; auto.
Qed.

Lemma on_sim: forall s1 t s1', stepf fe ge s1 t s1' -> forall s2, on_states s1 s2 ->
  exists s2', plus (stepf fe) tge s2 t s2' /\ on_states s1' s2'.
Proof.
  intros s1 t s1' H s2 [(s0 & t0 & I0 & R0) M].
  assert (R1: reached s1') by (exists s0, (t0 ** t); split; [exact I0 | eapply star_right; eauto]).
  destruct M as [s | fd fd' vargs k m IZ CC].
  - destruct (on_step_same _ _ _ H) as (s2' & P & M'). exists s2'; split; [exact P | split; auto].
  - destruct IZ as [fd | K ef targs tres cc f TY EM BM].
    + destruct (on_step_same _ _ _ H) as (s2' & P & M'). exists s2'; split; [exact P | split; auto].
    + pose proof (ADM _ _ _ _ _ _ _ _ _ I0 R0) as AV.
      unfold stepf in H. inv H.
      exists (Returnstate vres k m'); split; [|split; [exact R1 | apply on_match_same]].
      match goal with X: external_call _ _ _ _ _ _ _ |- _ =>
        destruct (star_inv (BM _ _ _ _ _ k (EM _ _ _ _ _ AV X) CC)) as [[EQ _] | P];
        [discriminate | exact P] end.
Qed.

Lemma on_init: forall s1, initial_state p s1 -> exists s2, initial_state p' s2 /\ on_states s1 s2.
Proof.
  intros s1 H. assert (R: reached s1) by (exists s1, E0; split; [exact H | apply star_refl]).
  inv H.
  destruct (Genv.find_funct_ptr_match (proj1 INT) b H2) as (cu & f' & X & Y & _).
  exists (Callstate f' nil Kstop m0); split.
  - econstructor.
    + eapply (Genv.init_mem_match (proj1 INT)); eauto.
    + replace (prog_main p') with (prog_main p).
      * rewrite <- H1. apply on_symb_eq.
      * generalize (match_program_main (proj1 INT)). simpl; auto.
    + eauto.
    + rewrite (on_type_pres _ _ Y); auto.
  - split; [exact R|]. apply on_match_call; simpl; auto.
Qed.

Lemma on_final: forall s1 s2 r, on_states s1 s2 -> final_state s1 r -> final_state s2 r.
Proof. intros s1 s2 r [_ M] F. inv F. inv M. constructor. Qed.

(** [Internalize.internalize] at [internalized_on] and [calls_admitted]. *)
Theorem internalize_on: forward_simulation (sem fe p) (sem fe p').
Proof.
  destruct (Genv.senv_match (proj1 INT)) as (_ & PUB & _).
  apply forward_simulation_plus with (match_states := on_states).
  - exact PUB.
  - exact on_init.
  - exact on_final.
  - exact on_sim.
Qed.

End SIM_ON.
