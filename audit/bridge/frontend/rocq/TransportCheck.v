(* Copyright (c) 2026 Robert Joseph George. All rights reserved.
   SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
   Authors: Robert Joseph George *)

(** T3, the run-transport form at the checker.

    [Transport.run_transport] takes a set of names [S] and four conditions on it.  This file
    discharges them from the checker of [Inject.v]: [side_b p q] (the set reachable from [p]'s
    [main] is closed and contains no definition of [p] only) and [common_reach_b] (the same
    [main], and each name of that set that [q] defines is defined the same way; implied by
    [Inject.common_b], which asks it at every common name).  The result is stated at
    [BackendCertificateSemantics.lean_terminates] too, the form that
    [FrontendEntry.entry_export_terminates] concludes.  [adm_ext_b A p] checks that
    each external function and builtin reachable from [p]'s [main] is in the table [A]
    ([adm_ext_sound]); with it at the empty table, [noext_b p] (no function of that set is
    external and none runs a builtin), [checked_terminates_all] transports every terminating
    run of [p], with no condition on the run; at a table [A] whose externals are rows that
    meet [Transport.row_ok] (L2 and L4), [checked_run_transport_adm] transports
    every terminating run of [p] with its trace, empty when the rows' kinds are silent.
    [chain_terminates] (the entry chain) puts it between [Cenv.cenv_sim] (another composite table) and
    [Skip.check_norm_sim] (temporaries and skips): from [p] to [e] with [p]'s [main]
    ([main_swap]), under one boolean check [chain_b].  [MainCheck] takes [e]'s own
    [main] back by one more check, and [NoExtRn] (at a table) renames the
    globals of a run whose externals are in a table [A] under [Globals.ext_rename_at] at [A],
    and of a run without external calls with no assumption on CompCert's external functions. *)

From compcert Require Import Coqlib Maps AST Ctypes Clight Globalenvs Smallstep.
From compcert Require Events.
From Bridge Require BackendCertificateSemantics ClightEq.
From Frontend Require FrontendCompare Inject Transport Skip Cenv Temps Globals.
Import ListNotations.

Lemma expr_refs_ok : forall (Q : ident -> Prop) a acc,
  (forall x, In x (Inject.expr_refs a acc) -> Q x) ->
  Transport.expr_ok Q a /\ (forall x, In x acc -> Q x).
Proof.
  intros Q; induction a; simpl; intros acc H;
    try (split; [exact I | exact H]); try (apply IHa; exact H).
  all: first [ split; [apply H; left; auto | intros; apply H; right; auto]
             | destruct (IHa1 _ H) as [A1 B1]; destruct (IHa2 _ B1) as [A2 B2]; auto ].
Qed.

Lemma exprs_refs_ok : forall (Q : ident -> Prop) l acc,
  (forall x, In x (Inject.exprs_refs l acc) -> Q x) ->
  Transport.exprs_ok Q l /\ (forall x, In x acc -> Q x).
Proof.
  induction l; simpl; intros acc H; [split; auto |].
  destruct (expr_refs_ok _ _ _ H) as [A B]. destruct (IHl _ B) as [C D]. auto.
Qed.

Ltac peel :=
  repeat match goal with
  | [ H : forall x, In x (Inject.expr_refs _ _) -> _ |- _ ] =>
      let A := fresh "A" in let B := fresh "B" in destruct (expr_refs_ok _ _ _ H) as [A B]; clear H
  | [ H : forall x, In x (Inject.exprs_refs _ _) -> _ |- _ ] =>
      let A := fresh "A" in let B := fresh "B" in destruct (exprs_refs_ok _ _ _ H) as [A B]; clear H
  | [ IH : forall acc, (forall x, In x (Inject.stmt_refs ?s acc) -> _) -> _,
      H : forall x, In x (Inject.stmt_refs ?s _) -> _ |- _ ] =>
      let A := fresh "A" in let B := fresh "B" in destruct (IH _ H) as [A B]; clear H
  | [ IH : forall acc, (forall x, In x (Inject.lstmt_refs ?s acc) -> _) -> _,
      H : forall x, In x (Inject.lstmt_refs ?s _) -> _ |- _ ] =>
      let A := fresh "A" in let B := fresh "B" in destruct (IH _ H) as [A B]; clear H
  end.

Lemma stmt_refs_ok : forall (BOK : external_function -> Prop) (Q : ident -> Prop), (forall ef, BOK ef) ->
  (forall s acc, (forall x, In x (Inject.stmt_refs s acc) -> Q x) ->
     Transport.stmt_ok BOK Q s /\ (forall x, In x acc -> Q x)) /\
  (forall ls acc, (forall x, In x (Inject.lstmt_refs ls acc) -> Q x) ->
     Transport.lstmt_ok BOK Q ls /\ (forall x, In x acc -> Q x)).
Proof.
  intros BOK Q HB; apply Transport.stmt_lstmt_ind; intros;
    try (match goal with [ o : option expr |- _ ] => destruct o end); simpl in *;
    peel; repeat split; auto.
Qed.

(** The builtins that a statement runs ([Sbuiltin]), in order. *)
Fixpoint builtins (s : statement) : list external_function :=
  match s with
  | Sbuiltin _ ef _ _ => [ef]
  | Ssequence s1 s2 | Sloop s1 s2 | Sifthenelse _ s1 s2 => builtins s1 ++ builtins s2
  | Sswitch _ ls => lbuiltins ls
  | Slabel _ s1 => builtins s1
  | _ => []
  end
with lbuiltins (ls : labeled_statements) : list external_function :=
  match ls with
  | LSnil => []
  | LScons _ s ls' => builtins s ++ lbuiltins ls'
  end.

(** [stmt_ok]'s builtin flag matters at the statement's builtins only: if each of them meets
    [BOK'] (true when there is none), [stmt_ok BOK] implies [stmt_ok BOK']. *)
Lemma stmt_ok_builtins : forall (BOK BOK' : external_function -> Prop) (Q : ident -> Prop),
  (forall s, Transport.stmt_ok BOK Q s -> (forall ef, In ef (builtins s) -> BOK' ef) ->
     Transport.stmt_ok BOK' Q s) /\
  (forall ls, Transport.lstmt_ok BOK Q ls -> (forall ef, In ef (lbuiltins ls) -> BOK' ef) ->
     Transport.lstmt_ok BOK' Q ls).
Proof.
  intros BOK BOK' Q; apply Transport.stmt_lstmt_ind; simpl; intros;
    repeat match goal with
           | [ h : _ /\ _ |- _ ] => destruct h
           | [ h : forall ef, ?e = ef \/ False -> BOK' ef |- _ ] => specialize (h e (or_introl eq_refl))
           | [ h : forall ef, In ef (?l1 ++ ?l2) -> BOK' ef |- _ ] =>
               assert (forall ef, In ef l1 -> BOK' ef) by (intros ef I; apply (h ef), in_or_app; left; exact I);
               assert (forall ef, In ef l2 -> BOK' ef) by (intros ef I; apply (h ef), in_or_app; right; exact I);
               clear h
           end;
    repeat split; eauto.
Qed.

(** * A sound boolean equality of definitions

    [FrontendCompare.globdef_b] is sound ([Globals.globdef_b_eq], every pair of definitions),
    so it is an [eqd] for [checked_terminates_all]; c4.sh and c5.sh compute with it.  Its parts
    are ClightEq.v's [dec_b_ok], Temps.v's [list_b_eq], [option_b_eq], [pair_b_eq], [expr_b_eq],
    [stmt_b_eq_both] and [vars_b_eq] and Globals.v's [function_b_eq].  The two lemmas below are
    the halves of [Globals.globdef_b_eq] that no other file states on their own. *)
Section SOUND.
Import FrontendCompare.

Lemma fundef_b_sound f g : fundef_b f g = true -> f = g.
Proof.
  intros H. assert (E : globdef_b (Gfun f) (Gfun g) = true) by exact H.
  apply Globals.globdef_b_eq in E. congruence.
Qed.

Lemma globvar_b_sound v w : globvar_b v w = true -> v = w.
Proof.
  intros H. assert (E : globdef_b (Gvar v) (Gvar w) = true) by exact H.
  apply Globals.globdef_b_eq in E. congruence.
Qed.

End SOUND.

(** * The externals and builtins of a program, and the check that admits a table of them

    [ext_of p id]: the external function that [p] defines at [id], or the builtins that the
    function [p] defines at [id] runs.  [reach_ext p]: those of every name reachable from [p]'s
    [main] (the set of [side_b]).  [adm_ext_b A p] checks that each of them is in the table [A]
    ([external_function_eq]: the same kind, name and signature); [adm_ext_incl]: it holds
    exactly when [reach_ext p] is included in [A], so [reach_ext p] is the least table that [p]
    passes.  [adm_ext_sound]: under it, each external function defined at a reachable name, and
    each builtin run by a function defined there, is in [A].  [noext_b] is the check at the empty
    table (tier 1: no reachable external and no builtin), the premise of [checked_run_transport_all],
    [MainCall] and [NoExtRn.rn_terminates] below. *)
Definition ext_of (p : program) (id : ident) : list external_function :=
  match (prog_defmap p) ! id with
  | Some (Gfun (External ef _ _ _)) => [ef]
  | Some (Gfun (Internal f)) => builtins (fn_body f)
  | _ => []
  end.

Definition reach_ext (p : program) : list external_function :=
  flat_map (fun x => ext_of p (fst x)) (PTree.elements (Inject.reach (prog_main p) (prog_defs p))).

Definition ef_in (A : list external_function) (ef : external_function) : bool :=
  existsb (fun e => if external_function_eq e ef then true else false) A.

Definition adm_ext_b (A : list external_function) (p : program) : bool :=
  forallb (ef_in A) (reach_ext p).

Notation noext_b := (adm_ext_b nil).

(** The builtin check of c5.sh's NOEXT diagnostic, at the empty table. *)
Notation no_builtin_b s := (forallb (ef_in nil) (builtins s)).

Lemma adm_ext_incl A p : adm_ext_b A p = true <-> incl (reach_ext p) A.
Proof.
  unfold adm_ext_b, ef_in; rewrite forallb_forall; split; intros H ef I.
  - destruct (proj1 (existsb_exists _ _) (H ef I)) as (e & IN & EQ). cbv beta in EQ.
    destruct (external_function_eq e ef); [subst; exact IN | discriminate].
  - apply existsb_exists; exists ef; split; [exact (H ef I) |]. cbv beta.
    destruct (external_function_eq ef ef); congruence.
Qed.

Lemma adm_ext_sound A p id : adm_ext_b A p = true ->
  Inject.mem_t (Inject.reach (prog_main p) (prog_defs p)) id = true ->
  (forall ef targs tres cc, (prog_defmap p) ! id = Some (Gfun (External ef targs tres cc)) -> In ef A) /\
  (forall f, (prog_defmap p) ! id = Some (Gfun (Internal f)) -> forall ef, In ef (builtins (fn_body f)) -> In ef A).
Proof.
  intros H Sid. apply Inject.mem_t_true in Sid.
  assert (R : forall ef, In ef (ext_of p id) -> In ef A).
  { intros ef I. apply (proj1 (adm_ext_incl A p) H). unfold reach_ext. apply in_flat_map.
    exists (id, tt). split; [apply PTree.elements_correct; exact Sid | exact I]. }
  unfold ext_of in R. split.
  - intros ef targs tres cc D. rewrite D in R. apply R. left; auto.
  - intros f D. rewrite D in R. exact R.
Qed.

(** The check of the common definitions at the reachable part only: the same [main], and each
    definition of [p] reachable from [p]'s [main] (the set of [side_b]) that [q] defines is
    defined the same way ([eqd]).  The transport reads no other definition of [p]; [common_b]
    implies this check ([common_reach_of_common]), and a [q] may differ from [p] at the
    definitions of [p] that [main] does not reach. *)
Definition common_reach_b (eqd : globdef fundef type -> globdef fundef type -> bool)
    (p q : program) : bool :=
  let m := Inject.reach (prog_main p) (prog_defs p) in
  let qm := PTree_Properties.of_list (prog_defs q) in
  Pos.eqb (prog_main p) (prog_main q) &&
  forallb (fun x => negb (Inject.mem_t m (fst x)) ||
                    match qm ! (fst x) with Some d => eqd (snd x) d | None => true end)
    (prog_defs p).

Lemma common_reach_of_common eqd p q :
  Inject.common_b eqd p q = true -> common_reach_b eqd p q = true.
Proof.
  unfold Inject.common_b, common_reach_b; cbv zeta; intros H; apply andb_prop in H.
  destruct H as [M C]; rewrite M; simpl. rewrite forallb_forall in *. intros x X.
  apply orb_true_iff; right; exact (C x X).
Qed.

Section CHECK.

Variable eqd : globdef fundef type -> globdef fundef type -> bool.
Hypothesis EQD : forall d d', eqd d d' = true -> d = d'.
Variables p q : program.
Hypothesis SIDE : Inject.side_b p q = true.
Hypothesis COMMON : common_reach_b eqd p q = true.

Let m := Inject.reach (prog_main p) (prog_defs p).
Let S := Inject.mem_t m.

Lemma side_closed : Inject.closed (prog_main p) (prog_defs p) (fun i => m ! i = Some tt).
Proof.
  unfold Inject.side_b in SIDE; apply andb_prop in SIDE; destruct SIDE as [C _].
  apply Inject.closed_b_sound; exact C.
Qed.

Lemma check_main : S (prog_main p) = true.
Proof.
  apply Inject.mem_t_true. exact (proj1 side_closed).
Qed.

Lemma check_fun : forall id f, S id = true -> (prog_defmap p) ! id = Some (Gfun (Internal f)) ->
  Transport.fun_ok (fun _ => True) S f.
Proof.
  intros id f Sid D. apply Inject.mem_t_true in Sid.
  assert (R : forall y, In y (Inject.fun_refs f) -> S y = true).
  { intros y Y. apply Inject.mem_t_true. exact (proj2 side_closed id _ y Sid D Y). }
  unfold Transport.fun_ok.
  refine (proj1 (proj1 (stmt_refs_ok (fun _ => True) _ (fun _ => I)) (fn_body f) [] _)).
  intros x X.
  destruct (existsb (Pos.eqb x) (map fst (fn_params f ++ fn_vars f))) eqn:E.
  - right. apply existsb_exists in E; destruct E as (y & Y & EQ).
    apply Pos.eqb_eq in EQ; subst y. exact Y.
  - left. apply R. unfold Inject.fun_refs. apply filter_In; split; auto. rewrite E; auto.
Qed.

Lemma check_var : forall id v x o, S id = true -> (prog_defmap p) ! id = Some (Gvar v) ->
  In (Init_addrof x o) (gvar_init v) -> S x = true.
Proof.
  intros id v x o Sid D I. apply Inject.mem_t_true in Sid. apply Inject.mem_t_true.
  apply (proj2 side_closed id _ x Sid D). simpl. unfold Inject.init_refs.
  apply in_flat_map. exists (Init_addrof x o); simpl; auto.
Qed.

Lemma check_def : forall id g, S id = true -> (prog_defmap p) ! id = Some g ->
  (prog_defmap q) ! id = Some g.
Proof.
  intros id g Sid D.
  unfold common_reach_b in COMMON; cbv zeta in COMMON; apply andb_prop in COMMON.
  destruct COMMON as [_ C].
  apply PTree_Properties.in_of_list in D.
  rewrite forallb_forall in C; specialize (C _ D); simpl in C.
  fold m in C. assert (Sm : Inject.mem_t m id = true) by exact Sid. rewrite Sm in C; simpl in C.
  unfold prog_defmap.
  destruct ((PTree_Properties.of_list (prog_defs q)) ! id) as [d|] eqn:Q.
  - apply EQD in C; subst; auto.
  - exfalso.
    unfold Inject.side_b in SIDE; apply andb_prop in SIDE; destruct SIDE as [_ O].
    rewrite forallb_forall in O.
    assert (I : In id (Inject.one_side (prog_defs p) (prog_defs q))).
    { unfold Inject.one_side. apply filter_In; split.
      - apply in_map_iff. exists (id, g); auto.
      - unfold Inject.mem_t.
        match goal with |- context [ (PTree_Properties.of_list ?l) ! id ] =>
          destruct ((PTree_Properties.of_list l) ! id) as [u|] eqn:U end; auto.
        apply PTree_Properties.in_of_list in U. apply in_map_iff in U.
        destruct U as ([i d] & EQ & IN); simpl in EQ; inv EQ.
        destruct (PTree_Properties.of_list_dom (prog_defs q) id) as [d' D'].
        { apply in_map_iff. exists (id, d); auto. }
        congruence. }
    specialize (O _ I). fold m in O. unfold S in Sid. rewrite Sid in O; discriminate.
Qed.

Lemma check_main_eq : prog_main q = prog_main p.
Proof.
  unfold common_reach_b in COMMON; cbv zeta in COMMON; apply andb_prop in COMMON.
  destruct COMMON as [M _]. apply Pos.eqb_eq in M; auto.
Qed.

(** At a table [A] that [p] passes, the flags of [Transport] at [In ef A] hold: each reachable
    external function is in [A] ([check_ext_adm]), and each reachable function's builtins are
    ([check_fun_adm]).  At the empty table, [check_ext_noext] and [check_fun_noext]. *)
Lemma check_ext_adm : forall A, adm_ext_b A p = true -> forall id ef targs tres cc, S id = true ->
  (prog_defmap p) ! id = Some (Gfun (External ef targs tres cc)) -> In ef A.
Proof. intros A AD id ef targs tres cc Sid. exact (proj1 (adm_ext_sound A p id AD Sid) ef targs tres cc). Qed.

Lemma check_fun_adm : forall A, adm_ext_b A p = true -> forall id f, S id = true ->
  (prog_defmap p) ! id = Some (Gfun (Internal f)) -> Transport.fun_ok (fun ef => In ef A) S f.
Proof.
  intros A AD id f Sid D. pose proof (check_fun id f Sid D) as F. unfold Transport.fun_ok in *.
  exact (proj1 (stmt_ok_builtins (fun _ => True) (fun ef => In ef A) _) _ F (proj2 (adm_ext_sound A p id AD Sid) f D)).
Qed.

Lemma check_ext_noext : noext_b p = true -> forall id ef targs tres cc, S id = true ->
  (prog_defmap p) ! id = Some (Gfun (External ef targs tres cc)) -> False.
Proof. exact (check_ext_adm nil). Qed.

Lemma check_fun_noext : noext_b p = true -> forall id f, S id = true ->
  (prog_defmap p) ! id = Some (Gfun (Internal f)) -> Transport.fun_ok (fun _ => False) S f.
Proof. exact (check_fun_adm nil). Qed.

(** T3 in the run-transport form, at the checker: for every pair of Clight programs [p], [q]
    that pass [side_b] and [common_reach_b] and have the same composite tables, if [q]'s initial
    memory exists, each terminating run of [p] that calls no external function and runs no
    builtin is a run of [q] with the same number of steps, the empty trace and the same
    result. *)
Theorem checked_run_transport :
  prog_comp_env q = prog_comp_env p ->
  (exists tm0, Genv.init_mem q = Some tm0) ->
  forall n s0 t s1 r,
  Clight.initial_state p s0 -> Transport.starN_ne p n s0 t s1 -> Clight.final_state s1 r ->
  t = Events.E0 /\
  exists ts0 ts1, Clight.initial_state q ts0 /\ starN step1 (Clight.globalenv q) n ts0 t ts1 /\
    Clight.final_state ts1 r.
Proof.
  intros CENV TIM n s0 t s1 r I R F. split.
  - eapply Transport.starN_ne_E0; eauto.
  - eapply (Transport.run_transport (fun _ => True) (fun _ => True) p q S CENV check_def check_fun (fun _ _ _ _ _ _ _ => Logic.I)
              check_var check_main_eq check_main); eauto.
Qed.

Corollary checked_terminates :
  prog_comp_env q = prog_comp_env p ->
  (exists tm0, Genv.init_mem q = Some tm0) ->
  forall n s0 t s1 r,
  Clight.initial_state p s0 -> Transport.starN_ne p n s0 t s1 -> Clight.final_state s1 r ->
  BackendCertificateSemantics.lean_terminates (semantics1 q) Events.E0 r.
Proof.
  intros CENV TIM n s0 t s1 r I R F.
  destruct (checked_run_transport CENV TIM n s0 t s1 r I R F) as (-> & ts0 & ts1 & TI & TR & TF).
  econstructor; [exact TI | exact TR | exact TF].
Qed.

(** T3 in the run-transport form, every run, at the checker: for every pair [p], [q] as in
    [checked_run_transport], if moreover [noext_b p] holds, each terminating run of [p] has
    the empty trace and is a run of [q] with the same number of steps and the same result. *)
Theorem checked_run_transport_all :
  noext_b p = true ->
  prog_comp_env q = prog_comp_env p ->
  (exists tm0, Genv.init_mem q = Some tm0) ->
  forall n s0 t s1 r,
  Clight.initial_state p s0 -> starN step1 (Clight.globalenv p) n s0 t s1 -> Clight.final_state s1 r ->
  t = Events.E0 /\
  exists ts0 ts1, Clight.initial_state q ts0 /\ starN step1 (Clight.globalenv q) n ts0 t ts1 /\
    Clight.final_state ts1 r.
Proof.
  intros NE CENV TIM n s0 t s1 r I R F.
  exact (Transport.run_transport_all (fun _ => False) (fun _ => False) p q S CENV check_def (check_fun_noext NE)
           (check_ext_noext NE) check_var check_main_eq check_main (fun _ x => x) (fun _ x => x)
           n s0 t s1 r TIM I R F).
Qed.

(** T3 in the run-transport form at a table of admitted externals (L2 and L4), at
    the checker: for every pair [p], [q] as in [checked_run_transport], every table [A] that [p]
    passes ([adm_ext_b A p]) and every list [rows] of externals with their kinds that meets
    [Transport.row_ok] (the upper bound [Internalize.ext_meets] in [p]'s environment, the lower
    bound [Transport.ext_allows] in [q]'s, and [Transport.kind_inj]) and lists each external of
    [A], each terminating run of [p] is a run of [q] with the same number of steps, the same
    trace and the same result, and the trace is empty when the kinds of [rows] are silent
    ([Transport.kind_E0]). *)
Theorem checked_run_transport_adm : forall (A : list external_function) rows,
  adm_ext_b A p = true -> Forall (Transport.row_ok p q) rows -> incl A (map fst rows) ->
  prog_comp_env q = prog_comp_env p ->
  (exists tm0, Genv.init_mem q = Some tm0) ->
  forall n s0 t s1 r,
  Clight.initial_state p s0 -> starN step1 (Clight.globalenv p) n s0 t s1 -> Clight.final_state s1 r ->
  (Forall (fun r => Transport.kind_E0 (snd r)) rows -> t = Events.E0) /\
  exists ts0 ts1, Clight.initial_state q ts0 /\ starN step1 (Clight.globalenv q) n ts0 t ts1 /\
    Clight.final_state ts1 r.
Proof.
  intros A rows AD ROWS INC CENV TIM n s0 t s1 r I R F.
  assert (SIM : forall ef, In ef A \/ In ef A -> Transport.ext_sim (fun ef => In ef A) (fun ef => In ef A) p q S ef)
    by (intros ef [H | H]; eapply Transport.ext_sim_rows; try exact ROWS; try exact CENV; exact (INC ef H)).
  destruct (Transport.run_transport_adm (fun ef => In ef A) (fun ef => In ef A) p q S CENV check_def
    (check_fun_adm A AD) (check_ext_adm A AD) check_var check_main_eq check_main SIM n s0 t s1 r TIM I R F)
    as (T0 & G).
  split; [| exact G]. intros E. apply T0.
  intros ef [H | H]; eapply Transport.silent_rows; try exact ROWS; try exact E; exact (INC ef H).
Qed.

(** The same at [BackendCertificateSemantics.lean_terminates]: a terminating run of [p]
    (with any trace) has the empty trace, and [q] terminates with the same result. *)
Corollary checked_terminates_all :
  noext_b p = true ->
  prog_comp_env q = prog_comp_env p ->
  (exists tm0, Genv.init_mem q = Some tm0) ->
  forall t r, BackendCertificateSemantics.lean_terminates (semantics1 p) t r ->
  t = Events.E0 /\ BackendCertificateSemantics.lean_terminates (semantics1 q) Events.E0 r.
Proof.
  intros NE CENV TIM t r [s0 s1 n I R F].
  destruct (checked_run_transport_all NE CENV TIM n s0 t s1 r I R F) as (-> & ts0 & ts1 & TI & TR & TF).
  split; auto. econstructor; [exact TI | exact TR | exact TF].
Qed.

End CHECK.

(** * The intermediate program of the transport

    [mid p e], for every pair of Clight programs [p] (ours) and [e] (the renamed export): [e]'s
    definitions in [e]'s order, except that each identifier reachable from [p]'s [main] (the
    set of [side_b]) holds [p]'s definition, and that [e]'s [main] gives its place to [p]'s
    [main] with [p]'s definition; [e]'s public names, and [p]'s [main], composite types and
    composite table.  So [prog_comp_env (mid p e) = prog_comp_env p] holds by [eq_refl], and
    the three checks that [checked_terminates_all] asks of the pair [p], [mid p e] ([side_b],
    [common_reach_b], an initial memory) are booleans that c5.sh computes at each module; what
    is left is the simulation from [mid p e], which differs from [e] at [main] and at the
    definitions of the reachable set only. *)
Definition mid_defs (p e : program) : list (ident * globdef fundef type) :=
  let m := Inject.reach (prog_main p) (prog_defs p) in
  let pm := prog_defmap p in
  map (fun x =>
         if Pos.eqb (fst x) (prog_main e) then
           match pm ! (prog_main p) with Some d => (prog_main p, d) | None => x end
         else if Inject.mem_t m (fst x) then
           match pm ! (fst x) with Some d => (fst x, d) | None => x end
         else x) (prog_defs e).

Definition mid (p e : program) : program := {|
  prog_defs := mid_defs p e;
  prog_public := prog_public e;
  prog_main := prog_main p;
  prog_types := prog_types p;
  prog_comp_env := prog_comp_env p;
  prog_comp_env_eq := prog_comp_env_eq p |}.

(** * An initial memory, by a boolean check, for every program

    [checked_terminates_all] asks for [exists tm0, Genv.init_mem q = Some tm0].  [init_ok_b p] is
    ClightEq.v's [globals_init_b] at the definitions of [p] (the two premises of CompCert's
    [Genv.init_mem_exists] at each global variable), and [init_ok_b_sound], for every Clight
    program, is ClightEq.v's [init_mem_of_globals_init_b] at [program_of_program p]. *)
Definition init_ok_b (p : program) : bool := ClightEq.globals_init_b (prog_defs p).

Theorem init_ok_b_sound p : init_ok_b p = true -> exists m, Genv.init_mem (program_of_program p) = Some m.
Proof. intros H. apply ClightEq.init_mem_of_globals_init_b. exact H. Qed.

(** * The entry chain: composite tables, T3, then temporaries and skips, for every program pair

    The bridge's program [p] of an entry and the renamed export [e] differ in their composite
    tables, at the definitions reachable from [p]'s [main] and at [main].  [with_types p c] is
    [p] with [c]'s composite types and table; [main_swap p e] is [e]'s definitions with [e]'s
    [main] definition replaced by [p]'s (under [p]'s identifier, at the same position), [e]'s
    public names, and [p]'s [main] identifier, types and table.  [chain_adm_b A eqd p e], with
    [p' := with_types p e], checks [Cenv.defs_ok_b] of [p]'s definitions for the two tables,
    T3's checks at [p'] and [mid p' e] ([adm_ext_b A], [side_b], [common_reach_b],
    [init_ok_b]), and [Skip.check_norm (mid p' e) (main_swap p' e)]; [chain_b] is it at the
    empty table, and [chain_terminates_adm] (at a table, below) is [chain_terminates] with
    [checked_run_transport_adm].  [chain_terminates]: under [chain_b],
    every terminating run of [p] has the empty trace and is a run of [main_swap p' e], through
    [Cenv.cenv_sim] (to [p']), [checked_terminates_all] (to [mid p' e]) and
    [Skip.check_norm_sim] (to [main_swap p' e]).  [main_swap p' e] has [e]'s definitions,
    public names, order, types and table, except [e]'s [main]: its definition and identifier
    are [p]'s. *)
Definition with_types (p c : program) : program := {|
  prog_defs := prog_defs p;
  prog_public := prog_public p;
  prog_main := prog_main p;
  prog_types := prog_types c;
  prog_comp_env := prog_comp_env c;
  prog_comp_env_eq := prog_comp_env_eq c |}.

Definition main_swap_defs (p e : program) : list (ident * globdef fundef type) :=
  let pm := prog_defmap p in
  map (fun x =>
         if Pos.eqb (fst x) (prog_main e) then
           match pm ! (prog_main p) with Some d => (prog_main p, d) | None => x end
         else x) (prog_defs e).

Definition main_swap (p e : program) : program := {|
  prog_defs := main_swap_defs p e;
  prog_public := prog_public e;
  prog_main := prog_main p;
  prog_types := prog_types p;
  prog_comp_env := prog_comp_env p;
  prog_comp_env_eq := prog_comp_env_eq p |}.

Definition chain_adm_b (A : list external_function) (eqd : globdef fundef type -> globdef fundef type -> bool)
    (p e : program) : bool :=
  let p' := with_types p e in
  let q := mid p' e in
  Cenv.defs_ok_b (prog_comp_env p) (prog_comp_env e) (prog_defs p) &&
  adm_ext_b A p' && Inject.side_b p' q && common_reach_b eqd p' q && init_ok_b q &&
  Skip.check_norm q (main_swap p' e).

Notation chain_b := (chain_adm_b nil).

Lemma with_types_sim p c : Cenv.defs_ok_b (prog_comp_env p) (prog_comp_env c) (prog_defs p) = true ->
  forward_simulation (semantics1 p) (semantics1 (with_types p c)).
Proof. intros H. apply Cenv.cenv_sim. constructor; [reflexivity|reflexivity|reflexivity|exact H]. Qed.

Lemma fsim_terminates L L' : forward_simulation L L' -> forall t r,
  BackendCertificateSemantics.lean_terminates L t r -> BackendCertificateSemantics.lean_terminates L' t r.
Proof.
  intros F. exact (BackendCertificateSemantics.lean_forward_simulation_preserves_termination _ _
    (BackendCertificateSemantics.lean_forward_simulation_of_compcert _ _ F)).
Qed.

(** [chain_terminates_adm]: the chain at a table [A] of admitted externals, with
    [checked_run_transport_adm] in place of [checked_terminates_all].  Every [rows] that meets
    [Transport.row_ok] from [with_types p e] to [mid (with_types p e) e] and lists each
    external of [A]: every terminating run of [p] is a run of [main_swap (with_types p e) e]
    with the same trace and result, and the trace is empty when the kinds of [rows] are
    silent.  [chain_terminates] is its instance at the empty table. *)
Theorem chain_terminates_adm eqd (EQD : forall d d', eqd d d' = true -> d = d') A rows p e :
  chain_adm_b A eqd p e = true ->
  Forall (Transport.row_ok (with_types p e) (mid (with_types p e) e)) rows -> incl A (map fst rows) ->
  forall t r,
  BackendCertificateSemantics.lean_terminates (semantics1 p) t r ->
  (Forall (fun x => Transport.kind_E0 (snd x)) rows -> t = Events.E0) /\
  BackendCertificateSemantics.lean_terminates (semantics1 (main_swap (with_types p e) e)) t r.
Proof.
  unfold chain_adm_b. intros H ROWS INC t r R.
  apply andb_prop in H as [H NO]. apply andb_prop in H as [H I]. apply andb_prop in H as [H CM].
  apply andb_prop in H as [H SD]. apply andb_prop in H as [OK AD].
  destruct (fsim_terminates _ _ (with_types_sim p e OK) t r R) as [s0 s1 n I0 R0 F0].
  destruct (checked_run_transport_adm eqd EQD (with_types p e) (mid (with_types p e) e) SD CM A rows AD ROWS INC
    eq_refl (init_ok_b_sound _ I) n s0 t s1 r I0 R0 F0) as (T & ts0 & ts1 & TI & TR & TF).
  split; [exact T|].
  apply (fsim_terminates _ _ (Skip.check_norm_sim _ _ NO)). econstructor; [exact TI | exact TR | exact TF].
Qed.

Theorem chain_terminates eqd (EQD : forall d d', eqd d d' = true -> d = d') p e :
  chain_b eqd p e = true -> forall t r,
  BackendCertificateSemantics.lean_terminates (semantics1 p) t r ->
  t = Events.E0 /\
  BackendCertificateSemantics.lean_terminates (semantics1 (main_swap (with_types p e) e)) Events.E0 r.
Proof.
  intros H t r R.
  destruct (chain_terminates_adm eqd EQD nil nil p e H (Forall_nil _) (fun x (J : In x nil) => False_ind _ J) t r R)
    as [T Hq].
  pose proof (T (Forall_nil _)) as E. subst t. split; [reflexivity | exact Hq].
Qed.

Module Plug.
Import Events.

(** * A run inside a call, for every program

    The entry chain ends at [main_swap (with_types cq e) e], which differs from [e] at [main]
    only.  A [main] of the C0 shape calls the entry function once and returns its result, so
    the run of either [main] contains a run of that call.  [plug K s] puts the continuation [K]
    under the continuation of [s] ([capp], in place of [Kstop]).  For every Clight program and
    every call continuation [K]: [step_plug] and [starN_plug] (a step, a run, of [s] is one of
    [plug K s]), [step_unplug] (a step of [plug K s] is one of [s] unless [s] returns to
    [Kstop]) and [starN_unplug] (a run of [plug K s] that ends outside [plug K] passes through
    a return to [K], and its part before that return is a run of [s] to [Kstop]).  So the call
    of a [main] is a run that does not depend on the [main] that makes it. *)
Fixpoint capp (c k : cont) : cont :=
  match c with
  | Kstop => k
  | Kseq s c => Kseq s (capp c k)
  | Kloop1 s1 s2 c => Kloop1 s1 s2 (capp c k)
  | Kloop2 s1 s2 c => Kloop2 s1 s2 (capp c k)
  | Kswitch c => Kswitch (capp c k)
  | Kcall o f e le c => Kcall o f e le (capp c k)
  end.

Definition plug (K : cont) (s : Clight.state) : Clight.state :=
  match s with
  | State f st c e le m => State f st (capp c K) e le m
  | Callstate fd vs c m => Callstate fd vs (capp c K) m
  | Returnstate v c m => Returnstate v (capp c K) m
  end.

Definition fl_capp (K : cont) (x : option (statement * cont)) : option (statement * cont) :=
  match x with Some (s', c') => Some (s', capp c' K) | None => None end.

Section PLUG.

Variable ge : genv.
Variable K : cont.
Hypothesis KC : is_call_cont K.

Lemma call_cont_capp : forall c, call_cont (capp c K) = capp (call_cont c) K.
Proof.
  induction c; simpl; auto.
  destruct K; simpl in KC; try contradiction; reflexivity.
Qed.

Lemma is_call_capp : forall c, is_call_cont c -> is_call_cont (capp c K).
Proof. destruct c; simpl; tauto. Qed.

Lemma is_call_uncapp : forall c, is_call_cont (capp c K) -> is_call_cont c.
Proof. destruct c; simpl; tauto. Qed.

Lemma find_label_capp : forall lbl,
  (forall s c, find_label lbl s (capp c K) = fl_capp K (find_label lbl s c)) /\
  (forall ls c, find_label_ls lbl ls (capp c K) = fl_capp K (find_label_ls lbl ls c)).
Proof.
  intros lbl. apply Transport.stmt_lstmt_ind; simpl; intros; auto.
  - pose proof (H (Kseq s0 c)) as E; simpl in E; rewrite E.
    destruct (find_label lbl s (Kseq s0 c)) as [[a b]|]; simpl; auto.
  - rewrite H. destruct (find_label lbl s c) as [[a b]|]; simpl; auto.
  - pose proof (H (Kloop1 s s0 c)) as E; simpl in E; rewrite E.
    destruct (find_label lbl s (Kloop1 s s0 c)) as [[a b]|]; simpl; auto.
    pose proof (H0 (Kloop2 s s0 c)) as E'; simpl in E'; exact E'.
  - pose proof (H (Kswitch c)) as E; simpl in E; exact E.
  - destruct (ident_eq lbl l); simpl; auto.
  - pose proof (H (Kseq (seq_of_labeled_statement l) c)) as E; simpl in E; rewrite E.
    destruct (find_label lbl s (Kseq (seq_of_labeled_statement l) c)) as [[a b]|]; simpl; auto.
Qed.

Lemma step_plug : forall s t s', step1 ge s t s' -> step1 ge (plug K s) t (plug K s').
Proof.
  destruct 1; cbn [plug capp]; try (econstructor; eauto; fail).
  all: first [ rewrite <- call_cont_capp; econstructor; eauto; fail
             | econstructor; eauto using is_call_capp; fail
             | econstructor; rewrite call_cont_capp, (proj1 (find_label_capp lbl)), H; reflexivity ].
Qed.

Lemma starN_plug : forall n s t s', starN step1 ge n s t s' -> starN step1 ge n (plug K s) t (plug K s').
Proof. induction 1; econstructor; eauto using step_plug. Qed.

Ltac cinv :=
  match goal with
  | [ E : capp ?c K = _ |- _ ] =>
      destruct c; cbn [capp] in E;
      [ try (rewrite E in KC; simpl in KC; contradiction) | .. ];
      try discriminate; try (injection E; intros; subst)
  | [ E : _ = capp ?c K |- _ ] => symmetry in E; cinv
  end.

Lemma step_unplug : forall s t s2, step1 ge (plug K s) t s2 ->
  (exists v m, s = Returnstate v Kstop m) \/ (exists s', s2 = plug K s' /\ step1 ge s t s').
Proof.
  intros [f st c e le m | fd vs c m | v c m] t s2 H; cbn [plug] in H.
  - right. inversion H; subst; try cinv;
      try (eexists; split; cycle 1; [econstructor; eauto | reflexivity]; fail).
    all: first
      [ eexists; split; cycle 1; [eapply step_return_0; eauto | cbn [plug]; rewrite call_cont_capp; reflexivity]
      | eexists; split; cycle 1; [eapply step_return_1; eauto | cbn [plug]; rewrite call_cont_capp; reflexivity]
      | eexists; split; cycle 1; [eapply step_skip_call; eauto using is_call_uncapp | reflexivity]
      | match goal with [ G : find_label ?l ?b (call_cont (capp ?cc K)) = Some _ |- _ ] =>
          rewrite call_cont_capp, (proj1 (find_label_capp l)) in G;
          destruct (find_label l b (call_cont cc)) as [[? ?]|] eqn:FL; simpl in G; [|discriminate];
          injection G; intros; subst;
          eexists; split; cycle 1; [eapply step_goto; eauto | reflexivity]
        end ].
  - right. inversion H; subst.
    + eexists; split; cycle 1; [eapply step_internal_function; eauto | reflexivity].
    + eexists; split; cycle 1; [eapply step_external_function; eauto | reflexivity].
  - destruct c; cbn [capp] in H; [left; exists v, m; reflexivity | inversion H .. | ].
    right; inversion H; subst; eexists; split; cycle 1; [eapply step_returnstate | reflexivity].
Qed.

Lemma starN_unplug : forall n s t s2, starN step1 ge n s t s2 ->
  forall sg, s = plug K sg -> (forall sg', s2 <> plug K sg') ->
  exists n1 n2 t1 t2 v m, starN step1 ge n1 sg t1 (Returnstate v Kstop m) /\
    starN step1 ge n2 (Returnstate v K m) t2 s2 /\ t = t1 ** t2 /\ n = (n1 + n2)%nat.
Proof.
  induction 1 as [s | n s t t1 s1 t2 s2 ST R IH TT]; intros sg PS NP; subst s.
  - exfalso. exact (NP sg eq_refl).
  - destruct (step_unplug _ _ _ ST) as [(v & m & ->) | (sg1 & -> & ST')].
    + exists O, (S n), E0, t, v, m. split; [constructor|].
      split; [econstructor; eauto|]. split; reflexivity.
    + destruct (IH sg1 eq_refl NP) as (n1 & n2 & u1 & u2 & v & m & A & B & -> & ->).
      exists (S n1), n2, (t1 ** u1), u2, v, m. split; [econstructor; eauto|].
      split; [exact B|]. split; [subst t; rewrite Eapp_assoc; reflexivity | lia].
Qed.

End PLUG.

End Plug.

(** * The C0 main as a run transport, for every program pair

    A C0 entry [main] calls one function [g] on constant arguments and returns its result.
    [entry_fn] is the shape of the bridge's entry ([EntryPointClight.callEntry]: [tmp = g(al);
    return tmp;] with skips), [c0_fn] the shape of ccomp's [main] of the wrapper ([tmp =
    g(al); return (int) tmp; return z;]).  [set_main p g] is [p] with [main] [g]; its global
    environment and initial memory are [p]'s.  [main_call_terminates]: if [p]'s [main] is an
    [entry_fn] and [q]'s a [c0_fn] at the same [g], the function type and the result type, the
    two argument lists evaluate to the same non-pointer values ([ARGS]), every injection maps
    the result to itself and its conversion to [int] is the same [int] at every memory ([RET]),
    the checks of [checked_run_transport_adm] hold at [g] and a
    table [A] ([side_b], [common_reach_b] and [adm_ext_b A] of [set_main p g] and
    [set_main q g]), a list [rows] meets [Transport.row_ok] from [set_main p g] to
    [set_main q g] and lists each external of [A], [q] and [p] have the same composite table
    and [q]'s initial memory exists, then every terminating run of [p] is one of [q] with the
    same trace and the same result, and the trace is empty when the kinds of [rows] are
    silent: the run of [p] passes through the call of [g] ([Plug.starN_unplug]), that call
    is a run of [q] ([Transport.starN_adm] at [set_main p g] from the initial memories, with
    [Transport.ext_sim_rows] and [Transport.silent_rows]) and [q]'s [main] makes the same call
    ([Plug.starN_plug]) and returns the same [int]. *)
Module MainCall.
Import Integers Values Memory Cop Events.

Definition set_main (p : program) (i : ident) : program := {|
  prog_defs := prog_defs p;
  prog_public := prog_public p;
  prog_main := i;
  prog_types := prog_types p;
  prog_comp_env := prog_comp_env p;
  prog_comp_env_eq := prog_comp_env_eq p |}.

Definition entry_fn (tmp g : ident) (targs : list type) (tres : type) (cc : calling_convention)
    (al : list expr) : function := {|
  fn_return := Tint I32 Signed noattr;
  fn_callconv := cc_default;
  fn_params := nil;
  fn_vars := nil;
  fn_temps := (tmp, tres) :: nil;
  fn_body := Ssequence (Ssequence Sskip (Scall (Some tmp) (Evar g (Tfunction targs tres cc)) al))
                       (Ssequence Sskip (Sreturn (Some (Etempvar tmp tres)))) |}.

Definition c0_fn (tmp g : ident) (targs : list type) (tres : type) (cc : calling_convention)
    (al : list expr) (z : int) : function := {|
  fn_return := Tint I32 Signed noattr;
  fn_callconv := cc_default;
  fn_params := nil;
  fn_vars := nil;
  fn_temps := (tmp, tres) :: nil;
  fn_body := Ssequence (Ssequence (Scall (Some tmp) (Evar g (Tfunction targs tres cc)) al)
                                  (Sreturn (Some (Ecast (Etempvar tmp tres) (Tint I32 Signed noattr)))))
                       (Sreturn (Some (Econst_int z (Tint I32 Signed noattr)))) |}.

Lemma evar_fun : forall ge le m g targs tres cc vf,
  eval_expr ge empty_env le m (Evar g (Tfunction targs tres cc)) vf ->
  exists l, Genv.find_symbol ge g = Some l /\ vf = Vptr l Ptrofs.zero.
Proof.
  intros ge le m g targs tres cc vf H. inversion H; subst.
  match goal with [ L : eval_lvalue _ _ _ _ _ _ _ _ |- _ ] => inversion L; subst end.
  - rewrite PTree.gempty in *; discriminate.
  - match goal with [ D : deref_loc _ _ _ _ _ _ |- _ ] => inversion D; subst; simpl in *; try discriminate end.
    eexists; split; [eassumption | reflexivity].
Qed.

Lemma evar_fun_eval : forall (ge : genv) le m g ty l, Genv.find_symbol ge g = Some l ->
  access_mode ty = By_reference -> eval_expr ge empty_env le m (Evar g ty) (Vptr l Ptrofs.zero).
Proof.
  intros. eapply eval_Elvalue; [eapply eval_Evar_global; [apply PTree.gempty | eauto] |].
  apply deref_loc_reference; auto.
Qed.

Lemma etempvar_eval : forall (ge : genv) e le m x ty v,
  eval_expr ge e le m (Etempvar x ty) v -> le ! x = Some v.
Proof.
  intros. inversion H; subst; auto.
  match goal with [ L : eval_lvalue _ _ _ _ _ _ _ _ |- _ ] => inversion L end.
Qed.

Lemma returnstate_not_plug : forall K, K <> Kstop -> forall v m sg, Returnstate v Kstop m <> Plug.plug K sg.
Proof.
  intros K NK v m [f s c e le m' | fd vs c m' | v' c m'] E; simpl in E; try discriminate.
  injection E; intros _ C _. destruct c; simpl in C; try discriminate. congruence.
Qed.

Lemma starN_one {G St : Type} (step : G -> St -> trace -> St -> Prop) ge s t s' :
  step ge s t s' -> starN step ge 1 s t s'.
Proof. intros H; econstructor; [exact H | constructor | symmetry; apply E0_right]. Qed.

Ltac fwd :=
  match goal with
  | [ R : starN step1 _ _ _ _ _, F : Clight.final_state _ _ |- _ ] =>
      inversion R; subst; clear R;
      [ solve [inversion F] | ];
      match goal with [ ST : step1 _ _ _ _ |- _ ] => inversion ST; subst; clear ST end;
      try match goal with [ H : is_call_cont _ |- _ ] => simpl in H; contradiction end
  end.

Section MAINCALL.

Variable eqd : globdef fundef type -> globdef fundef type -> bool.
Hypothesis EQD : forall d d', eqd d d' = true -> d = d'.
Variables p q : program.
Variables (g tp tq : ident) (targs : list type) (tres : type) (cc : calling_convention)
  (alp alq : list expr) (z : int).
Hypothesis SIDE : Inject.side_b (set_main p g) (set_main q g) = true.
Hypothesis COMMON : common_reach_b eqd (set_main p g) (set_main q g) = true.
Variable A : list external_function.
Variable rows : list (external_function * extcall_sem).
Hypothesis ADM : adm_ext_b A (set_main p g) = true.
Hypothesis ROWS : Forall (Transport.row_ok (set_main p g) (set_main q g)) rows.
Hypothesis INC : incl A (map fst rows).
Hypothesis CENV : prog_comp_env q = prog_comp_env p.
Hypothesis TIM : exists tm0, Genv.init_mem q = Some tm0.
Hypothesis PMAIN : (prog_defmap p) ! (prog_main p) = Some (Gfun (Internal (entry_fn tp g targs tres cc alp))).
Hypothesis QMAIN : (prog_defmap q) ! (prog_main q) = Some (Gfun (Internal (c0_fn tq g targs tres cc alq z))).
Hypothesis ARGS : forall (ge : genv) e le m vs, eval_exprlist ge e le m alp targs vs ->
  (forall v, In v vs -> forall j, Val.inject j v v) /\
  forall (ge' : genv) e' le' m', eval_exprlist ge' e' le' m' alq targs vs.
Hypothesis RET : forall v r m, sem_cast v tres (Tint I32 Signed noattr) m = Some (Vint r) ->
  (forall j v', Val.inject j v v' -> v' = v) /\
  forall m', sem_cast v tres (Tint I32 Signed noattr) m' = Some (Vint r).

Let pc := set_main p g.
Let qc := set_main q g.
Let S := Inject.mem_t (Inject.reach g (prog_defs p)).

Lemma inject_list_self : forall j vs, (forall v, In v vs -> forall j, Val.inject j v v) -> Val.inject_list j vs vs.
Proof. induction vs as [|v vs IH]; intros H; constructor; [apply H; simpl; auto | apply IH; intros; apply H; simpl; auto]. Qed.

Theorem main_call_terminates : forall t r,
  BackendCertificateSemantics.lean_terminates (semantics1 p) t r ->
  (Forall (fun x => Transport.kind_E0 (snd x)) rows -> t = Events.E0) /\
  BackendCertificateSemantics.lean_terminates (semantics1 q) t r.
Proof.
  intros t r [s0 s1 n I R F].
  change (Clight.initial_state p s0) in I. change (starN step1 (Clight.globalenv p) n s0 t s1) in R.
  change (Clight.final_state s1 r) in F.
  destruct TIM as [tm0 TM].
  pose proof (check_def eqd EQD pc qc SIDE COMMON) as DEF.
  pose proof (check_fun_adm pc qc SIDE A ADM) as FUN.
  pose proof (check_ext_adm pc A ADM) as EXT.
  pose proof (check_var pc qc SIDE) as VAR.
  pose proof (check_main pc qc SIDE) as SG.
  pose proof (Transport.gmatch_j0 (fun ef => In ef A) (fun ef => In ef A) pc qc S DEF FUN EXT) as GM.
  inversion I as [b f m0 ge0 IM FS FF TY]; subst. clear I.
  unfold ge0 in FS, FF.
  destruct (proj1 (Genv.find_def_symbol _ _ _) PMAIN) as (b' & FS' & FD').
  assert (b' = b) as -> by congruence.
  apply Genv.find_funct_ptr_iff in FF.
  assert (f = Internal (entry_fn tp g targs tres cc alp)) as -> by congruence.
  (* the main frame of [p] up to the call *)
  fwd. match goal with [ FE : function_entry1 _ _ _ _ _ _ _ |- _ ] => inversion FE; subst; clear FE end.
  cbn [entry_fn fn_params fn_vars fn_temps fn_body app] in *.
  match goal with [ A : alloc_variables _ _ _ nil _ _ |- _ ] => inversion A; subst; clear A end.
  match goal with [ B : bind_parameters _ _ _ nil _ _ |- _ ] => inversion B; subst; clear B end.
  fwd. fwd. fwd. fwd.
  match goal with [ C : classify_fun _ = _ |- _ ] => simpl in C; injection C as <- <- <- end.
  match goal with [ V : eval_expr _ _ _ _ (Evar _ _) _ |- _ ] =>
    destruct (evar_fun _ _ _ _ _ _ _ _ V) as (l & FL & ->); clear V end.
  rewrite Genv.find_funct_find_funct_ptr in *.
  match goal with [ AL : eval_exprlist _ _ _ _ alp _ _ |- _ ] => destruct (ARGS _ _ _ _ _ AL) as [NP AQ] end.
  set (fp := entry_fn tp g targs tres cc alp) in *.
  match goal with [ R : starN step1 _ _ (Callstate ?fd ?vs ?K ?m) _ _ |- _ ] =>
    assert (NPL : forall sg', s1 <> Plug.plug K sg')
      by (inversion F; subst; apply returnstate_not_plug; discriminate);
    destruct (Plug.starN_unplug _ K I _ _ _ _ R (Callstate fd vs Kstop m) eq_refl NPL) as
      (n1 & n2 & u1 & u2 & v & m2 & AR & B & -> & ->); clear R NPL
  end.
  (* the call is a run of [q] *)
  match goal with [ FD : Genv.find_funct_ptr _ l = Some ?fd |- _ ] => rename FD into FDl end.
  destruct (Transport.gm_symb _ _ _ _ _ _ GM g l SG FL) as (l' & FL' & J).
  destruct (Transport.gm_funct _ _ _ _ _ _ GM _ _ _ _ J FDl) as (_ & FDl' & OK).
  match type of IM with _ = Some ?mi =>
    assert (MS0 : Transport.match_states (fun ef => In ef A) (fun ef => In ef A) pc qc S (Callstate fd vargs Kstop mi) (Callstate fd vargs Kstop tm0));
    [ apply Transport.ms_call with (j := Transport.j0 pc qc S) (e := empty_env); auto;
      [ exact (Transport.init_inject (fun ef => In ef A) (fun ef => In ef A) pc qc S DEF FUN EXT VAR mi tm0 IM TM)
      | rewrite <- (Genv.init_mem_genv_next _ IM); apply Ple_refl
      | apply inject_list_self; auto
      | constructor
      | exact I ] | ]
  end.
  assert (SIM : forall ef, In ef A \/ In ef A -> Transport.ext_sim (fun ef => In ef A) (fun ef => In ef A) pc qc S ef)
    by (intros efa [Hin | Hin]; eapply Transport.ext_sim_rows; try exact ROWS; try exact CENV; exact (INC efa Hin)).
  destruct (Transport.starN_adm (fun ef => In ef A) (fun ef => In ef A) pc qc S CENV SIM _ _ _ _ AR _ MS0)
    as (_ & T0 & ts & TR & MS1).
  (* the rest of [p]'s main *)
  clear AR. revert TR.
  fwd. fwd. fwd. fwd. fwd.
  match goal with [ V : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ ] => apply etempvar_eval in V; rewrite PTree.gss in V; injection V as <- end.
  match goal with [ R : starN step1 _ _ _ _ _ |- _ ] =>
    inversion R; subst; [| match goal with [ ST : step1 _ _ _ _ |- _ ] => inversion ST end ]
  end.
  inversion F; subst. intros TR.
  match goal with [ SC : sem_cast _ _ _ _ = Some (Vint r) |- _ ] => destruct (RET _ _ _ SC) as (VJ & SCX) end.
  inversion MS1; subst.
  match goal with [ VI : Val.inject _ _ ?tv |- _ ] => apply VJ in VI; subst tv end.
  match goal with [ MC : Transport.match_cont _ _ _ _ Kstop _ |- _ ] => inversion MC; subst end.
  (* [q]'s run *)
  destruct (proj1 (Genv.find_def_symbol _ _ _) QMAIN) as (bq & FSQ & FDQ).
  set (fq := c0_fn tq g targs tres cc alq z) in *.
  set (Kq := Kcall (Some tq) fq empty_env (create_undef_temps ((tq, tres) :: nil))
               (Kseq (Sreturn (Some (Ecast (Etempvar tq tres) (Tint I32 Signed noattr))))
                 (Kseq (Sreturn (Some (Econst_int z (Tint I32 Signed noattr)))) Kstop))).
  assert (Q1 : starN step1 (Clight.globalenv q) 4 (Callstate (Internal fq) nil Kstop tm0) Events.E0
                 (Callstate fd vargs Kq tm0)).
  { eapply starN_step; [ eapply step_internal_function; eapply function_entry1_intro with (m1 := tm0);
      [ constructor | constructor | constructor | reflexivity ] | | reflexivity ].
    eapply starN_step; [ apply step_seq | | reflexivity ].
    eapply starN_step; [ apply step_seq | | reflexivity ].
    apply starN_one.
    eapply step_call; [ reflexivity | apply evar_fun_eval; [exact FL' | reflexivity] | apply AQ
                      | rewrite Genv.find_funct_find_funct_ptr; exact FDl' | assumption ]. }
  pose proof (Plug.starN_plug (Clight.globalenv q) Kq I _ _ _ _ TR) as Q2.
  pose proof (SCX tm) as SCT.
  match type of SCT with sem_cast ?rv _ _ _ = _ =>
    assert (Q3 : starN step1 (Clight.globalenv q) 3 (Returnstate rv Kq tm) Events.E0
                   (Returnstate (Vint r) Kstop tm)) end.
  { eapply starN_step; [ apply step_returnstate | | reflexivity ].
    eapply starN_step; [ apply step_skip_seq | | reflexivity ].
    apply starN_one.
    eapply step_return_1 with (v := Vint r).
    - eapply eval_Ecast; [ apply eval_Etempvar; simpl; rewrite PTree.gss; reflexivity | apply SCX ].
    - reflexivity.
    - reflexivity. }
  pose proof (BackendCertificateSemantics.lean_starN_trans _ _ _ _ _ _ _ _ Q1 _ _ _
             (BackendCertificateSemantics.lean_starN_trans _ _ _ _ _ _ _ _ Q2 _ _ _ Q3)) as QT.
  rewrite E0_left, E0_right in QT. rewrite ?E0_left, ?E0_right.
  split.
  - intros KE. apply T0.
    intros efa [Hin | Hin]; eapply Transport.silent_rows; try exact ROWS; try exact KE; exact (INC efa Hin).
  - eapply (BackendCertificateSemantics.Lean_terminates (semantics1 q) _ _ (Callstate (Internal fq) nil Kstop tm0)
           (Returnstate (Vint r) Kstop tm) _).
    + eapply Clight.initial_state_intro; [exact TM | exact FSQ | apply Genv.find_funct_ptr_iff; exact FDQ | reflexivity].
    + exact QT.
    + constructor.
Qed.

End MAINCALL.

End MainCall.

(** * The C0 main by a boolean check, for every program pair

    [main_call_adm_b A eqd p q] reads the callee [g], the temporaries, the argument lists, the
    function type and the [return] constant off the two mains ([entry_parts], [c0_parts]),
    checks with [eqd] that [p]'s [main] is [entry_fn] and [q]'s is [c0_fn] at them, computes
    the checks of [checked_run_transport_adm] at [set_main p g] and [set_main q g] ([side_b],
    [common_reach_b], [adm_ext_b A]) and [init_ok_b q], and checks the arguments ([args_b]: each
    argument of [p] an [int] or [long] constant, each argument of [q] a cast of one, the two
    converting to the same [int] or [long] at the parameter type) and the result type
    ([ret_b]: an [int], [long] or pointer type; with 64-bit pointers the conversion of a
    pointer type to [int] is defined at a [long] only); [main_call_b] is it at the empty table.
    [main_call_adm_b_terminates]: when it holds, the composite tables are equal and a list
    [rows] meets [Transport.row_ok] from [p] to [q] and lists each external of [A],
    [MainCall.main_call_terminates] applies; [main_call_b_terminates] is its instance at the
    empty table.  [chain_main_terminates]:
    [chain_b] at [cq] and [e] and [main_call_b] at [main_swap (with_types cq e) e] and [e]
    carry every terminating run of [cq] to one of [e] with the empty trace and the same
    result (no other premise); [swap_main_terminates] is its second half. *)
Module MainCheck.
Import Integers Values Memory Cop.
Import MainCall.

Definition main_fn (p : program) : option function :=
  match (prog_defmap p) ! (prog_main p) with Some (Gfun (Internal f)) => Some f | _ => None end.

Definition entry_parts (f : function) :
    option (ident * ident * list type * type * calling_convention * list expr) :=
  match fn_temps f, fn_body f with
  | (tmp, _) :: _, Ssequence (Ssequence _ (Scall _ (Evar g (Tfunction targs tres cc)) al)) _ =>
      Some (tmp, g, targs, tres, cc, al)
  | _, _ => None
  end.

Definition c0_parts (f : function) : option (ident * list expr * int) :=
  match fn_temps f, fn_body f with
  | (tmp, _) :: _, Ssequence (Ssequence (Scall _ _ al) _) (Sreturn (Some (Econst_int z _))) =>
      Some (tmp, al, z)
  | _, _ => None
  end.

(** [const_of a]: the value and the type of an [int] or [long] constant [a]; [num_val v]: [v]
    is an [int] or a [long]; [num_cast v t t']: the conversion of [v] from [t] to [t'] when it
    is an [int] or a [long]; [num_eq]: the equality of two of them. *)
Definition const_of (a : expr) : option (val * type) :=
  match a with Econst_int n ty => Some (Vint n, ty) | Econst_long n ty => Some (Vlong n, ty) | _ => None end.

Definition num_val (v : val) : bool := match v with Vint _ | Vlong _ => true | _ => false end.

Definition num_cast (v : val) (t t' : type) : option val :=
  match sem_cast v t t' Mem.empty with Some w => if num_val w then Some w else None | None => None end.

Definition num_eq (v w : val) : bool :=
  match v, w with Vint x, Vint y => Int.eq x y | Vlong x, Vlong y => Int64.eq x y | _, _ => false end.

Definition const_arg_b (targ : type) (a a' : expr) : bool :=
  match const_of a, a' with
  | Some (v, ty), Ecast c ty'' =>
      match const_of c with
      | Some (v', ty') =>
          match num_cast v ty targ, num_cast v' ty' ty'' with
          | Some k, Some w => match num_cast w ty'' targ with Some k' => num_eq k k' | None => false end
          | _, _ => false
          end
      | None => false
      end
  | _, _ => false
  end.

Fixpoint args_b (al al' : list expr) (tys : list type) : bool :=
  match al, al', tys with
  | nil, nil, nil => true
  | a :: al, a' :: al', t :: tys => const_arg_b t a a' && args_b al al' tys
  | _, _, _ => false
  end.

Definition ret_b (t : type) : bool :=
  match t with Tint _ _ _ | Tlong _ _ | Tpointer _ _ => true | _ => false end.

Definition main_call_adm_b (A : list external_function) (eqd : globdef fundef type -> globdef fundef type -> bool)
    (p q : program) : bool :=
  match main_fn p, main_fn q with
  | Some fp, Some fq =>
      match entry_parts fp, c0_parts fq with
      | Some (tp, g, targs, tres, cc, alp), Some (tq, alq, z) =>
          eqd (Gfun (Internal fp)) (Gfun (Internal (entry_fn tp g targs tres cc alp))) &&
          eqd (Gfun (Internal fq)) (Gfun (Internal (c0_fn tq g targs tres cc alq z))) &&
          Inject.side_b (set_main p g) (set_main q g) &&
          common_reach_b eqd (set_main p g) (set_main q g) &&
          adm_ext_b A (set_main p g) && init_ok_b q && args_b alp alq targs && ret_b tres
      | _, _ => false
      end
  | _, _ => false
  end.

Notation main_call_b := (main_call_adm_b nil).

Lemma sem_cast_num_mem : forall v t t' m m', num_val v = true -> sem_cast v t t' m = sem_cast v t t' m'.
Proof. intros [|n|n|n|n|b o] t t' m m' N; try discriminate; unfold sem_cast; destruct (classify_cast t t'); reflexivity. Qed.

Lemma num_cast_sound : forall v t t' w m, num_val v = true -> num_cast v t t' = Some w ->
  num_val w = true /\ sem_cast v t t' m = Some w.
Proof.
  unfold num_cast; intros v t t' w m N H. rewrite (sem_cast_num_mem v t t' m Mem.empty N).
  destruct (sem_cast v t t' Mem.empty) as [w'|]; [|discriminate].
  destruct (num_val w') eqn:NW; [|discriminate]. injection H; intros <-. split; [exact NW | reflexivity].
Qed.

Lemma num_val_inject : forall v j, num_val v = true -> Val.inject j v v.
Proof. intros [|n|n|n|n|b o] j N; try discriminate; constructor. Qed.

Lemma num_eq_sound : forall v w, num_eq v w = true -> v = w.
Proof.
  intros [|n|n|n|n|b o] [|n'|n'|n'|n'|b' o'] H; try discriminate H; cbn [num_eq] in H.
  - apply Int.same_if_eq in H. subst. reflexivity.
  - apply Int64.same_if_eq in H. subst. reflexivity.
Qed.

Lemma const_of_view : forall a v ty, const_of a = Some (v, ty) ->
  num_val v = true /\ typeof a = ty /\
  (forall (ge : genv) e le m u, eval_expr ge e le m a u -> u = v) /\
  (forall (ge : genv) e le m, eval_expr ge e le m a v).
Proof.
  intros a v ty H. destruct a; cbn in H; try discriminate; injection H; intros <- <-;
    (split; [reflexivity | split; [reflexivity | split]];
     [ intros ge e le m u E; inversion E; subst;
       first [reflexivity | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion L end]
     | intros; constructor ]).
Qed.

Lemma const_arg_b_view : forall t a a', const_arg_b t a a' = true ->
  exists v ty c v' ty' ty'' k w, const_of a = Some (v, ty) /\ a' = Ecast c ty'' /\ const_of c = Some (v', ty') /\
    num_cast v ty t = Some k /\ num_cast v' ty' ty'' = Some w /\ num_cast w ty'' t = Some k.
Proof.
  intros t a a' H. unfold const_arg_b in H.
  destruct (const_of a) as [[v ty]|] eqn:CA; [|discriminate].
  destruct a'; try discriminate.
  match type of H with context [const_of ?c] => destruct (const_of c) as [[v' ty']|] eqn:CC; [|discriminate] end.
  repeat (match type of H with context [num_cast ?v ?x ?y] =>
            let E := fresh "E" in destruct (num_cast v x y) eqn:E; try discriminate end).
  apply num_eq_sound in H. subst. do 8 eexists. repeat split; first [eassumption | reflexivity].
Qed.

Lemma args_b_sound : forall alp alq targs, args_b alp alq targs = true ->
  forall (ge : genv) e le m vs, eval_exprlist ge e le m alp targs vs ->
  (forall v, In v vs -> forall j, Val.inject j v v) /\
  forall (ge' : genv) e' le' m', eval_exprlist ge' e' le' m' alq targs vs.
Proof.
  induction alp as [|a alp IH]; intros [|a' alq] [|t targs] B ge e le m vs EV; cbn in B; try discriminate.
  - inversion EV; subst. split; [intros v [] | intros; constructor].
  - apply andb_prop in B as [A B].
    destruct (const_arg_b_view _ _ _ A) as (v & ty & c & v' & ty' & ty'' & k & w & CA & -> & CC & K1 & K2 & K3).
    destruct (const_of_view _ _ _ CA) as (NA & TA & EA & _). subst ty.
    destruct (const_of_view _ _ _ CC) as (NC & TC & _ & EC). subst ty'.
    destruct (num_cast_sound _ _ _ _ m NA K1) as [NK C1'].
    destruct (num_cast_sound _ _ _ _ m NC K2) as [NW _].
    inversion EV; subst.
    match goal with EV' : eval_exprlist _ _ _ _ alp targs _ |- _ =>
      destruct (IH _ _ B _ _ _ _ _ EV') as [INJ EVq] end.
    match goal with E1 : eval_expr _ _ _ _ a ?u |- _ => apply EA in E1; subst u end.
    match goal with C1 : sem_cast v (typeof a) t _ = Some _ |- _ =>
      rewrite C1' in C1; injection C1; intros <- end.
    split.
    + intros u [<-|I] j; [exact (num_val_inject _ j NK) | exact (INJ u I j)].
    + intros ge' e' le' m'. econstructor.
      * eapply eval_Ecast; [apply EC | exact (proj2 (num_cast_sound _ _ _ _ m' NC K2))].
      * exact (proj2 (num_cast_sound _ _ _ _ m' NW K3)).
      * exact (EVq ge' e' le' m').
Qed.

Lemma ret_b_sound : forall tres, ret_b tres = true -> forall v r m,
  sem_cast v tres (Tint I32 Signed noattr) m = Some (Vint r) ->
  (forall j v', Val.inject j v v' -> v' = v) /\
  forall m', sem_cast v tres (Tint I32 Signed noattr) m' = Some (Vint r).
Proof.
  intros tres B v r m H. pose proof H as H0.
  assert (N : num_val v = true).
  { destruct tres; try discriminate;
      destruct v as [|x|x|x|x|x y]; unfold sem_cast, classify_cast in H; destruct Archi.ptr64; cbn in H;
      try discriminate; reflexivity. }
  split.
  - intros j v' I. destruct v; try discriminate; inversion I; reflexivity.
  - intros m'. rewrite (sem_cast_num_mem v tres _ m' m N). exact H0.
Qed.

(** Non-vacuity of the result premise (the lean-only
    rows; PREMISES P2): at the return types [unsigned long] and [void *], which [ret_b] admits,
    the conversion of
    the [long] 4294967298 to [int] is defined, the [int] [Int.repr 4294967298], whose value is 2
    (the low 32 bits), and [ret_b_sound] gives the [RET] of [MainCall.main_call_terminates] at
    this value: every injection maps it to itself and its conversion is the same at every
    memory. *)
Lemma ret_b_long_instance : forall tres, tres = Tlong Unsigned noattr \/ tres = Tpointer Tvoid noattr ->
  ret_b tres = true /\
  sem_cast (Vlong (Int64.repr 4294967298)) tres (Tint I32 Signed noattr) Mem.empty
    = Some (Vint (Int.repr 4294967298)) /\
  Int.unsigned (Int.repr 4294967298) = 2 /\
  (forall j v', Val.inject j (Vlong (Int64.repr 4294967298)) v' -> v' = Vlong (Int64.repr 4294967298)) /\
  forall m, sem_cast (Vlong (Int64.repr 4294967298)) tres (Tint I32 Signed noattr) m
    = Some (Vint (Int.repr 4294967298)).
Proof.
  intros tres T.
  assert (B : ret_b tres = true) by (destruct T; subst; reflexivity).
  assert (C : sem_cast (Vlong (Int64.repr 4294967298)) tres (Tint I32 Signed noattr) Mem.empty
                = Some (Vint (Int.repr 4294967298))) by (destruct T; subst; reflexivity).
  destruct (ret_b_sound _ B _ _ _ C) as (I & M).
  split; [exact B | split; [exact C | split; [reflexivity | exact (conj I M)]]].
Qed.

(** Non-vacuity of the argument premise (the lean-only
    rows; PREMISES P3): the two kinds of 64-bit argument of a certify row pass [args_b] at the
    parameter type
    [unsigned long]: the Lean entry passes a [long] constant ([Econst_long],
    EmitC/ZeroParameterMain.lean), the C call text [(uint64_t)4294967298u] a cast of a [long]
    constant and [(uint64_t)7] a cast of an [int] constant; and the entry's arguments evaluate
    to the two [long]s, the premise of [args_b_sound]. *)
Lemma args_b_long_instance :
  args_b [Econst_long (Int64.repr 4294967298) (Tlong Unsigned noattr);
          Econst_long (Int64.repr 7) (Tlong Unsigned noattr)]
         [Ecast (Econst_long (Int64.repr 4294967298) (Tlong Unsigned noattr)) (Tlong Unsigned noattr);
          Ecast (Econst_int (Int.repr 7) (Tint I32 Signed noattr)) (Tlong Unsigned noattr)]
         [Tlong Unsigned noattr; Tlong Unsigned noattr] = true /\
  forall (ge : genv) e le m,
    eval_exprlist ge e le m
      [Econst_long (Int64.repr 4294967298) (Tlong Unsigned noattr);
       Econst_long (Int64.repr 7) (Tlong Unsigned noattr)]
      [Tlong Unsigned noattr; Tlong Unsigned noattr]
      [Vlong (Int64.repr 4294967298); Vlong (Int64.repr 7)].
Proof.
  split; [reflexivity |].
  intros ge e le m.
  econstructor; [constructor | reflexivity | econstructor; [constructor | reflexivity | constructor]].
Qed.

(** Non-vacuity of [RET] at a tagged [Nat] result (PREMISES P2): the entry of
    [BridgeWide.pick] (audit/bridge/certify/tests/wide/BridgeWide.lean) returns a
    [lean_object *] holding the scalar [lean_box 40], the word 81 ([2 * 40 + 1]), a [long]
    value and not a heap address.  At every pointer return type [ret_b] admits it, its
    conversion to [int] is the [int] 81 in the empty memory, and [ret_b_sound] gives the [RET]
    of [MainCall.main_call_terminates] at this value: every injection maps it to itself and its
    conversion is the same at every memory. *)
Lemma ret_b_tagged_instance : forall t a,
  ret_b (Tpointer t a) = true /\
  sem_cast (Vlong (Int64.repr 81)) (Tpointer t a) (Tint I32 Signed noattr) Mem.empty
    = Some (Vint (Int.repr 81)) /\
  (forall j v', Val.inject j (Vlong (Int64.repr 81)) v' -> v' = Vlong (Int64.repr 81)) /\
  forall m, sem_cast (Vlong (Int64.repr 81)) (Tpointer t a) (Tint I32 Signed noattr) m
    = Some (Vint (Int.repr 81)).
Proof.
  intros t a.
  assert (C : sem_cast (Vlong (Int64.repr 81)) (Tpointer t a) (Tint I32 Signed noattr) Mem.empty
                = Some (Vint (Int.repr 81))) by first [reflexivity | vm_compute; reflexivity].
  destruct (ret_b_sound (Tpointer t a) eq_refl _ _ _ C) as (I & M).
  exact (conj eq_refl (conj C (conj I M))).
Qed.

(** The negative test of [ret_b]: a heap pointer result is rejected.  With 64-bit
    pointers ([Archi.ptr64]) no return type that [ret_b] admits ([Tint], [Tlong], [Tpointer])
    converts a pointer value [Vptr b o] to [int], at any block, offset and memory: [RET]'s
    premise never holds at a heap address, so [main_call_terminates] (and
    [main_call_adm_b_terminates]) state nothing about a call whose result is one.  The
    supported [Nat] result is the tagged word, a [Vlong] ([ret_b_tagged_instance]). *)
Lemma ret_ptr_rejected : forall tres b o m, ret_b tres = true ->
  sem_cast (Vptr b o) tres (Tint I32 Signed noattr) m = None.
Proof.
  intros tres b o m B. destruct tres; try discriminate B; first [reflexivity | vm_compute; reflexivity].
Qed.

Theorem main_call_adm_b_terminates (A : list external_function) rows eqd
  (EQD : forall d d', eqd d d' = true -> d = d') p q :
  main_call_adm_b A eqd p q = true -> prog_comp_env q = prog_comp_env p ->
  Forall (Transport.row_ok p q) rows -> incl A (map fst rows) -> forall t r,
  BackendCertificateSemantics.lean_terminates (semantics1 p) t r ->
  (Forall (fun x => Transport.kind_E0 (snd x)) rows -> t = Events.E0) /\
  BackendCertificateSemantics.lean_terminates (semantics1 q) t r.
Proof.
  unfold main_call_adm_b. intros B CENV ROWS INC t r R.
  destruct (main_fn p) as [fp|] eqn:MP; [|discriminate].
  destruct (main_fn q) as [fq|] eqn:MQ; [|discriminate].
  destruct (entry_parts fp) as [[[[[[tp g] targs] tres] cc] alp]|]; [|discriminate].
  destruct (c0_parts fq) as [[[tq alq] z]|]; [|discriminate].
  apply andb_prop in B as [B RET]. apply andb_prop in B as [B ARGS].
  apply andb_prop in B as [B INIT]. apply andb_prop in B as [B NOEXT].
  apply andb_prop in B as [B COMMON]. apply andb_prop in B as [B SIDE].
  apply andb_prop in B as [FP FQ]. apply EQD in FP. apply EQD in FQ.
  assert (PMAIN : (prog_defmap p) ! (prog_main p) = Some (Gfun (Internal (entry_fn tp g targs tres cc alp)))).
  { unfold main_fn in MP. destruct ((prog_defmap p) ! (prog_main p)) as [[[f|]|]|]; try discriminate.
    injection MP; intros ->. rewrite FP. reflexivity. }
  assert (QMAIN : (prog_defmap q) ! (prog_main q) = Some (Gfun (Internal (c0_fn tq g targs tres cc alq z)))).
  { unfold main_fn in MQ. destruct ((prog_defmap q) ! (prog_main q)) as [[[f|]|]|]; try discriminate.
    injection MQ; intros ->. rewrite FQ. reflexivity. }
  exact (MainCall.main_call_terminates eqd EQD p q g tp tq targs tres cc alp alq z SIDE COMMON A rows NOEXT ROWS INC
    CENV (init_ok_b_sound q INIT) PMAIN QMAIN (args_b_sound _ _ _ ARGS) (ret_b_sound _ RET) t r R).
Qed.

(** [main_call_b_terminates]: [main_call_adm_b_terminates] at the empty table. *)
Theorem main_call_b_terminates eqd (EQD : forall d d', eqd d d' = true -> d = d') p q :
  main_call_b eqd p q = true -> prog_comp_env q = prog_comp_env p -> forall t r,
  BackendCertificateSemantics.lean_terminates (semantics1 p) t r ->
  BackendCertificateSemantics.lean_terminates (semantics1 q) Events.E0 r.
Proof.
  intros B CENV t r R.
  destruct (main_call_adm_b_terminates nil nil eqd EQD p q B CENV (Forall_nil _)
    (fun x (J : In x nil) => False_ind _ J) t r R) as [T H].
  rewrite (T (Forall_nil _)) in H. exact H.
Qed.

Theorem chain_main_terminates eqd (EQD : forall d d', eqd d d' = true -> d = d') cq e :
  chain_b eqd cq e = true -> main_call_b eqd (main_swap (with_types cq e) e) e = true -> forall t r,
  BackendCertificateSemantics.lean_terminates (semantics1 cq) t r ->
  BackendCertificateSemantics.lean_terminates (semantics1 e) Events.E0 r.
Proof.
  intros C M t r R.
  destruct (chain_terminates eqd EQD cq e C t r R) as [_ H].
  exact (main_call_b_terminates eqd EQD _ e M eq_refl _ _ H).
Qed.

(** [swap_main_terminates]: [main_call_b] at [main_swap (with_types cq e) e] and [e] carries
    every terminating run of that program to one of [e] (the composite tables are equal by
    definition). *)
Theorem swap_main_terminates eqd (EQD : forall d d', eqd d d' = true -> d = d') cq e :
  main_call_b eqd (main_swap (with_types cq e) e) e = true -> forall t r,
  BackendCertificateSemantics.lean_terminates (semantics1 (main_swap (with_types cq e) e)) t r ->
  BackendCertificateSemantics.lean_terminates (semantics1 e) Events.E0 r.
Proof. intros M t r H. exact (main_call_b_terminates eqd EQD _ e M eq_refl t r H). Qed.

End MainCheck.

(** * The renaming of globals at a run of admitted externals, for every program pair and table

    [Globals.globals_sim] takes [Globals.ext_rename], an assumption on CompCert's
    [external_functions_sem] and [inline_assembly_sem] at every external function.  A run whose
    external calls and builtins are all in a table [A] ([Transport.starN_ax]) uses them at [A]
    only, so its renaming needs [Globals.ext_rename_at] at [A] only: [rn_starN_ax] renames such
    a run step by step ([Globals.step_g_at]).  For every Clight program [p] with [side_b p p] and
    [adm_ext_b A p] and every list [rows] that meets [Transport.row_ok] from [p] to itself and
    lists each external of [A] ([adm_run]: each run of [p] from an initial state is a
    [starN_ax] at [A], by [Transport.starN_adm] from [p] to itself, with the empty trace when
    the kinds of [rows] are silent), and every [tp] with [Globals.check_rn m p tp]
    ([rn_terminates_adm]): if [p] terminates with trace [t] and result [r] and [ext_rename_at]
    holds at [A] for [check_rn]'s renaming, [tp] terminates with the renamed trace and [r].  At
    the empty table the rows, the inclusion and [ext_rename_at] hold with no assumption and the
    trace is empty ([rn_terminates], tier 1). *)
Module NoExtRn.
Import Events.

Lemma adm_run p A rows : Inject.side_b p p = true -> adm_ext_b A p = true ->
  Forall (Transport.row_ok p p) rows -> incl A (map fst rows) ->
  forall n s0 t s1, Clight.initial_state p s0 -> starN step1 (Clight.globalenv p) n s0 t s1 ->
  Transport.starN_ax p (fun ef => In ef A \/ In ef A) n s0 t s1 /\
  (Forall (fun r => Transport.kind_E0 (snd r)) rows -> t = E0).
Proof.
  intros SD AD ROWS INC n s0 t s1 I R.
  assert (TIM : exists m0, Genv.init_mem p = Some m0) by (inversion I; eauto).
  destruct TIM as [m0 TIM].
  pose (S := Inject.mem_t (Inject.reach (prog_main p) (prog_defs p))).
  destruct (Transport.initial_match (fun ef => In ef A) (fun ef => In ef A) p p S (fun _ _ _ D => D)
    (check_fun_adm p p SD A AD) (check_ext_adm p A AD) (check_var p p SD) eq_refl (check_main p p SD) s0 m0 I TIM)
    as (ts0 & _ & MS).
  assert (SIM : forall ef, In ef A \/ In ef A -> Transport.ext_sim (fun ef => In ef A) (fun ef => In ef A) p p S ef)
    by (intros ef [H | H]; eapply Transport.ext_sim_rows; try exact ROWS; try reflexivity; exact (INC ef H)).
  destruct (Transport.starN_adm _ _ p p S eq_refl SIM n s0 t s1 R ts0 MS) as (AX & T0 & _).
  split; [exact AX |]. intros E. apply T0.
  intros ef [H | H]; eapply Transport.silent_rows; try exact ROWS; try exact E; exact (INC ef H).
Qed.

Lemma rn_starN_ax g h (HG : forall x, h (g x) = x) (GH : forall y, g (h y) = y) p tp P :
  Globals.match_rn g p tp -> Globals.ext_rename_at g P -> forall n s t s', Transport.starN_ax p P n s t s' ->
  starN step1 (Clight.globalenv tp) n (Globals.rst g s) (Globals.rtr g t) (Globals.rst g s').
Proof.
  intros TR EX. induction 1 as [s | n s t1 s' t2 s'' t AX ST R IH E].
  - rewrite Globals.rtr_E0. constructor.
  - econstructor.
    + exact (Globals.step_g_at g h HG GH p tp TR P EX s t1 s' ST AX).
    + exact IH.
    + subst t. apply Globals.rtr_app.
Qed.

Lemma rn_initial g h (HG : forall x, h (g x) = x) p tp s0 :
  Globals.match_rn g p tp -> Clight.initial_state p s0 -> Clight.initial_state tp (Globals.rst g s0).
Proof.
  intros TR I. pose proof (Globals.globalenv_rn g h HG p tp TR) as R.
  inversion I; subst. cbn [Globals.rst Globals.rk]. econstructor.
  - rewrite (Globals.init_mem_g g h HG p tp TR). eassumption.
  - rewrite (Globals.mr_main _ _ _ TR), (Globals.gr_symb _ _ _ R). eassumption.
  - apply (Globals.funct_ptr_g _ _ _ R). eassumption.
  - rewrite Globals.type_of_rfd. assumption.
Qed.

Lemma rn_final g s r : Clight.final_state s r -> Clight.final_state (Globals.rst g s) r.
Proof. intros F. inversion F; subst. cbn. constructor. Qed.

(** The renaming at a table: for every [m], [p], [tp], table [A] and list [rows] as above. *)
Theorem rn_terminates_adm m p tp A rows : Globals.check_rn m p tp = true -> Inject.side_b p p = true ->
  adm_ext_b A p = true -> Forall (Transport.row_ok p p) rows -> incl A (map fst rows) ->
  Globals.ext_rename_at (Temps.sw_app (Temps.sw_build m [])) (fun ef => In ef A) ->
  forall t r, BackendCertificateSemantics.lean_terminates (semantics1 p) t r ->
  (Forall (fun r => Transport.kind_E0 (snd r)) rows -> t = E0) /\
  BackendCertificateSemantics.lean_terminates (semantics1 tp) (Globals.rtr (Temps.sw_app (Temps.sw_build m [])) t) r.
Proof.
  intros C SD AD ROWS INC EX t r [s0 s1 n I R F].
  pose proof (Globals.check_rn_sound m p tp C) as TR.
  destruct (adm_run p A rows SD AD ROWS INC n s0 t s1 I R) as (AX & T0).
  split; [exact T0 |]. econstructor.
  - exact (rn_initial _ _ (Temps.sw_inv_app _) p tp s0 TR I).
  - exact (rn_starN_ax _ _ (Temps.sw_inv_app _) (Globals.sw_app_inv _) p tp (fun ef => In ef A \/ In ef A) TR
      (fun se se' SR ef H => EX se se' SR ef (or_ind (fun h => h) (fun h => h) H)) _ _ _ _ AX).
  - exact (rn_final _ s1 r F).
Qed.

(** Tier 1: [rn_terminates_adm] at the empty table, where the trace is empty. *)
Corollary rn_terminates m p tp : Globals.check_rn m p tp = true -> Inject.side_b p p = true ->
  noext_b p = true -> forall t r,
  BackendCertificateSemantics.lean_terminates (semantics1 p) t r ->
  BackendCertificateSemantics.lean_terminates (semantics1 tp) E0 r.
Proof.
  intros C SD NE t r T. destruct (rn_terminates_adm m p tp nil nil C SD NE (Forall_nil _)
    (fun x (H : In x nil) => False_ind _ H) (fun _ _ _ _ F => False_ind _ F) t r T) as (T0 & T1).
  rewrite (T0 (Forall_nil _)) in T1. exact T1.
Qed.

End NoExtRn.

(** [checked_terminates] uses [checked_run_transport], which uses [Transport.run_transport];
    [checked_terminates_all] uses [checked_run_transport_all], which uses
    [Transport.run_transport_all]; [chain_terminates_adm] uses [checked_run_transport_adm],
    [init_ok_b_sound], [Cenv.cenv_sim] and [Skip.check_norm_sim], and [chain_terminates] uses
    [chain_terminates_adm]; [Plug.starN_unplug] uses
    [Plug.step_unplug] and [Plug.starN_plug] uses [Plug.step_plug];
    [MainCall.main_call_terminates] uses [Plug.starN_unplug], [Plug.starN_plug],
    [Transport.init_inject], [Transport.ms_call], [Transport.starN_adm],
    [Transport.ext_sim_rows], [Transport.silent_rows] and the [check_*] lemmas
    ([check_ext_adm] and [check_fun_adm] use [adm_ext_sound], which uses [adm_ext_incl]), and
    [MainCheck.main_call_adm_b_terminates] uses it; [NoExtRn.rn_terminates_adm] uses [NoExtRn.adm_run] (with
    [Transport.starN_adm], [Transport.ext_sim_rows], [Transport.silent_rows], [check_fun_adm]
    and [check_ext_adm]) and [NoExtRn.rn_starN_ax], and [NoExtRn.rn_terminates] uses
    [NoExtRn.rn_terminates_adm]: this one block covers all the theorems of this file. *)
Definition checked_terminates_and_all :=
  conj (@checked_terminates) (conj (@checked_terminates_all) (conj (@checked_run_transport_adm) (conj (@init_ok_b_sound)
    (conj (@chain_terminates_adm) (conj (@chain_terminates) (conj (@Plug.starN_plug) (conj (@Plug.starN_unplug) (conj (@MainCall.main_call_terminates) (conj (@MainCheck.main_call_adm_b_terminates) (conj (@MainCheck.chain_main_terminates) (conj (@MainCheck.swap_main_terminates) (conj (@NoExtRn.rn_terminates_adm) (@NoExtRn.rn_terminates))))))))))))).

Print Assumptions checked_terminates_and_all.
