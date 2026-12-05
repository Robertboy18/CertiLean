(* Copyright (c) 2026 Robert Joseph George. All rights reserved.
   SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
   Authors: Robert Joseph George *)

(** * Composite tables that agree where the program consults them: the same behaviour, for
    every program

    Clight consults the composite table only for [sizeof] and alignments (the local
    variables and parameters of a function, [Esizeof], [Ealignof], pointer arithmetic on the
    pointee type, struct and union copies by assignment) and for field offsets ([Efield], from
    the member types of the composite).  [ex_b ce ce'], [st_b ce ce'], [fn_b ce ce'] decide,
    for an expression, a statement, a function, that the two tables [ce] and [ce'] give the
    same answers at each of those places.  [cenv_sim]: two programs with the same definitions,
    public names and [main], whose internal functions all pass [fn_b] for the two composite
    tables, have the same behaviour (a lock-step forward simulation of the first by the second,
    with equal states, and no premise).  So a composite of one table only, at a tag that the
    program does not consult (a tag named only behind pointers that are not used for
    arithmetic, or only in an external's signature), is proved harmless.
    [check_cenv_agree_sim]: the boolean form, for all programs. *)

From compcert Require Import Coqlib Maps Errors Integers AST Values Memory Globalenvs.
From compcert Require Import Smallstep Ctypes Cop Clight.
Require Frontend.FrontendCompare Frontend.Temps Frontend.Globals Bridge.ClightEq.
Import ListNotations.

(** * The checks *)

Section B.
Variables ce ce' : composite_env.

Definition sz_b (ty : type) : bool :=
  Z.eqb (sizeof ce ty) (sizeof ce' ty) && Z.eqb (alignof ce ty) (alignof ce' ty) &&
  Z.eqb (alignof_blockcopy ce ty) (alignof_blockcopy ce' ty).

(** The type whose size pointer arithmetic on [t] uses. *)
Definition elem (t : type) : type := match typeconv t with Tpointer u _ => u | _ => Tvoid end.

Definition bin_b (op : binary_operation) (t1 t2 : type) : bool :=
  match op with Oadd | Osub => sz_b (elem t1) && sz_b (elem t2) | _ => true end.

Definition fld_b (t : type) : bool :=
  match t with
  | Tstruct id _ | Tunion id _ =>
      match ce ! id, ce' ! id with
      | Some co, Some co' =>
          FrontendCompare.list_b (ClightEq.dec_b ClightEq.member_eq)
            (co_members co') (co_members co) &&
          forallb (fun m => sz_b (type_member m)) (co_members co)
      | None, _ => true
      | Some _, None => false
      end
  | _ => true
  end.

Fixpoint ex_b (a : expr) : bool :=
  match a with
  | Esizeof t _ | Ealignof t _ => sz_b t
  | Ebinop op a1 a2 _ => bin_b op (typeof a1) (typeof a2) && ex_b a1 && ex_b a2
  | Efield a1 _ _ => fld_b (typeof a1) && ex_b a1
  | Ederef a1 _ | Eaddrof a1 _ | Eunop _ a1 _ | Ecast a1 _ => ex_b a1
  | _ => true
  end.

Fixpoint st_b (s : statement) : bool :=
  match s with
  | Sassign a1 a2 => sz_b (typeof a1) && ex_b a1 && ex_b a2
  | Sset _ a => ex_b a
  | Scall _ a al => ex_b a && forallb ex_b al
  | Sbuiltin _ _ _ al => forallb ex_b al
  | Ssequence s1 s2 | Sloop s1 s2 => st_b s1 && st_b s2
  | Sifthenelse a s1 s2 => ex_b a && st_b s1 && st_b s2
  | Sreturn (Some a) => ex_b a
  | Sswitch a ls => ex_b a && ls_b ls
  | Slabel _ s => st_b s
  | _ => true
  end
with ls_b (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => true
  | LScons _ s ls => st_b s && ls_b ls
  end.

Definition fn_b (f : function) : bool :=
  forallb (fun xt => sz_b (snd xt)) (fn_params f ++ fn_vars f) && st_b (fn_body f).

Definition fd_b (fd : fundef) : bool :=
  match fd with Internal f => fn_b f | External _ _ _ _ => true end.

Definition defs_ok_b (l : list (ident * globdef fundef type)) : bool :=
  forallb (fun d => match snd d with Gfun fd => fd_b fd | Gvar _ => true end) l.

(** * Types *)

Lemma sz_sound ty : sz_b ty = true ->
  sizeof ce' ty = sizeof ce ty /\ alignof ce' ty = alignof ce ty /\
  alignof_blockcopy ce' ty = alignof_blockcopy ce ty.
Proof.
  unfold sz_b. intros H. apply andb_prop in H as [H C]. apply andb_prop in H as [A B].
  apply Z.eqb_eq in A, B, C. auto.
Qed.

Lemma binary_c op v1 t1 v2 t2 m : bin_b op t1 t2 = true ->
  sem_binary_operation ce' op v1 t1 v2 t2 m = sem_binary_operation ce op v1 t1 v2 t2 m.
Proof.
  destruct op; cbn [sem_binary_operation bin_b]; auto; intros H; apply andb_prop in H as [A B];
    apply sz_sound in A as (A & _); apply sz_sound in B as (B & _); revert A B; unfold elem.
  - unfold sem_add, classify_add, sem_add_ptr_int, sem_add_ptr_long.
    destruct (typeconv t1), (typeconv t2); intros A B; cbv beta iota; rewrite ?A, ?B; reflexivity.
  - unfold sem_sub, classify_sub.
    destruct (typeconv t1), (typeconv t2); intros A B; cbv beta iota; rewrite ?A, ?B; reflexivity.
Qed.

Lemma member_c pos m : sz_b (type_member m) = true ->
  layout_field ce' pos m = layout_field ce pos m /\ next_field ce' pos m = next_field ce pos m.
Proof.
  destruct m; cbn; [|auto]. intros A. apply sz_sound in A as (S & Al & _).
  unfold bitalignof, bitsizeof. rewrite S, Al. auto.
Qed.

Lemma field_c f ms : forallb (fun m => sz_b (type_member m)) ms = true ->
  field_offset ce' f ms = field_offset ce f ms.
Proof.
  unfold field_offset. generalize 0. induction ms as [|m ms IH]; intros pos H;
    cbn [forallb] in H; cbn [field_offset_rec]; [reflexivity|].
  apply andb_prop in H as [A B]. destruct (member_c pos m A) as [L N].
  destruct (ident_eq f (name_member m)); [exact L|rewrite N; apply IH, B].
Qed.

Lemma union_field_c f ms : forallb (fun m => sz_b (type_member m)) ms = true ->
  union_field_offset ce' f ms = union_field_offset ce f ms.
Proof.
  induction ms as [|m ms IH]; intros H; cbn [forallb] in H; cbn [union_field_offset]; [reflexivity|].
  apply andb_prop in H as [A B]. destruct (member_c 0 m A) as [L N].
  destruct (ident_eq f (name_member m)); [exact L|apply IH, B].
Qed.

Lemma fld_c t id a co : (t = Tstruct id a \/ t = Tunion id a) -> fld_b t = true -> ce ! id = Some co ->
  exists co', ce' ! id = Some co' /\ co_members co' = co_members co /\
    forallb (fun m => sz_b (type_member m)) (co_members co) = true.
Proof.
  intros T H C. assert (H' : match ce ! id, ce' ! id with
      | Some co, Some co' =>
          FrontendCompare.list_b (ClightEq.dec_b ClightEq.member_eq)
            (co_members co') (co_members co) &&
          forallb (fun m => sz_b (type_member m)) (co_members co)
      | None, _ => true
      | Some _, None => false
      end = true) by (destruct T; subst; exact H).
  rewrite C in H'. destruct (ce' ! id) as [co'|]; [|discriminate].
  apply andb_prop in H' as [M F].
  apply (Temps.list_b_eq _ _ (ClightEq.dec_b_ok _ ClightEq.member_eq)) in M. eauto.
Qed.

End B.

(** * Expressions, entry and statements *)

Section SEM.
Variables ge tge : genv.
Hypothesis GG : genv_genv tge = genv_genv ge.

Notation sz := (sz_b ge tge).

Lemma assign_c ty m b ofs bf v m' : sz ty = true ->
  assign_loc ge ty m b ofs bf v m' -> assign_loc tge ty m b ofs bf v m'.
Proof.
  intros S. apply sz_sound in S as (S & _ & Bc). destruct 1.
  - econstructor 1; eauto.
  - econstructor 2; rewrite ?S, ?Bc; eauto.
  - econstructor 3; eauto.
Qed.

Section EXPR.
Variables (e : env) (le : temp_env) (m : mem).

Lemma eval_c :
  (forall a v, eval_expr ge e le m a v -> ex_b ge tge a = true -> eval_expr tge e le m a v) /\
  (forall a b ofs bf, eval_lvalue ge e le m a b ofs bf -> ex_b ge tge a = true ->
                      eval_lvalue tge e le m a b ofs bf).
Proof.
  apply eval_expr_lvalue_ind; intros; cbn [ex_b] in *;
    repeat match goal with H : (_ && _)%bool = true |- _ => apply andb_prop in H; destruct H end.
  - apply eval_Econst_int.
  - apply eval_Econst_float.
  - apply eval_Econst_single.
  - apply eval_Econst_long.
  - apply eval_Etempvar. assumption.
  - apply eval_Eaddrof. auto.
  - eapply eval_Eunop; eauto.
  - eapply eval_Ebinop; eauto. rewrite (binary_c ge tge) by assumption. assumption.
  - eapply eval_Ecast; eauto.
  - match goal with X : sz_b _ _ _ = true |- _ => apply sz_sound in X as (Hs & _) end.
    rewrite <- Hs. apply eval_Esizeof.
  - match goal with X : sz_b _ _ _ = true |- _ => apply sz_sound in X as (_ & Hs & _) end.
    rewrite <- Hs. apply eval_Ealignof.
  - eapply eval_Elvalue; eauto.
  - apply eval_Evar_local. assumption.
  - apply eval_Evar_global; [assumption|]. rewrite GG. assumption.
  - apply eval_Ederef. auto.
  - destruct (fld_c ge tge _ id att co (or_introl H1) H4 H2) as (co' & C' & M & F).
    eapply eval_Efield_struct; eauto. rewrite M, (field_c _ _ _ _ F). assumption.
  - destruct (fld_c ge tge _ id att co (or_intror H1) H4 H2) as (co' & C' & M & F).
    eapply eval_Efield_union; eauto. rewrite M, (union_field_c _ _ _ _ F). assumption.
Qed.

Lemma eval_exprlist_c al tys vs : eval_exprlist ge e le m al tys vs ->
  forallb (ex_b ge tge) al = true -> eval_exprlist tge e le m al tys vs.
Proof.
  induction 1; cbn [forallb]; intros X; [constructor|].
  apply andb_prop in X as [A B]. econstructor; eauto. apply (proj1 eval_c); assumption.
Qed.

End EXPR.

Definition env_ok (e : env) : Prop :=
  forall id b ty, e ! id = Some (b, ty) -> sizeof tge ty = sizeof ge ty.

Lemma alloc_c e m vars e' m' : alloc_variables ge e m vars e' m' ->
  forallb (fun xt => sz (snd xt)) vars = true -> env_ok e ->
  alloc_variables tge e m vars e' m' /\ env_ok e'.
Proof.
  induction 1; cbn [forallb fst snd]; intros X O; [split; [constructor|exact O]|].
  apply andb_prop in X as [A B]. pose proof A as A'. apply sz_sound in A' as (S & _).
  destruct IHalloc_variables as [AL O']; [exact B| |].
  - intros x b ty' X. rewrite PTree.gsspec in X. destruct (peq x id).
    + injection X as <- <-. exact S.
    + exact (O _ _ _ X).
  - split; [|exact O']. econstructor; [rewrite S; eassumption|exact AL].
Qed.

Lemma bind_c e m ps vs m' : bind_parameters ge e m ps vs m' ->
  forallb (fun xt => sz (snd xt)) ps = true -> bind_parameters tge e m ps vs m'.
Proof.
  induction 1; cbn [forallb fst snd]; intros X; [constructor|].
  apply andb_prop in X as [A B]. econstructor; eauto. apply assign_c; assumption.
Qed.

Lemma blocks_c e : env_ok e -> blocks_of_env tge e = blocks_of_env ge e.
Proof.
  intros O. unfold blocks_of_env. apply map_ext_in. intros [x [b ty]] I.
  apply Globals.get_of_elements in I. unfold block_of_binding. rewrite (O _ _ _ I). reflexivity.
Qed.

Lemma entry_c f vs m e le m' : function_entry1 ge f vs m e le m' -> fn_b ge tge f = true ->
  function_entry1 tge f vs m e le m' /\ env_ok e.
Proof.
  intros [m1 NR AL BP LE] H. unfold fn_b in H. apply andb_prop in H as [A _].
  destruct (alloc_c _ _ _ _ _ AL A) as [AL' O].
  { intros x b ty X. rewrite PTree.gempty in X. discriminate. }
  rewrite forallb_app in A. apply andb_prop in A as [Ap _].
  split; [|exact O]. econstructor; eauto. apply bind_c; assumption.
Qed.

(** ** States *)

Fixpoint k_ok (k : cont) : Prop :=
  match k with
  | Kstop => True
  | Kseq s k => st_b ge tge s = true /\ k_ok k
  | Kloop1 s1 s2 k | Kloop2 s1 s2 k => st_b ge tge s1 = true /\ st_b ge tge s2 = true /\ k_ok k
  | Kswitch k => k_ok k
  | Kcall _ f e _ k => fn_b ge tge f = true /\ env_ok e /\ k_ok k
  end.

Definition s_ok (S : state) : Prop :=
  match S with
  | State f s k e _ _ => fn_b ge tge f = true /\ st_b ge tge s = true /\ k_ok k /\ env_ok e
  | Callstate fd _ k _ => fd_b ge tge fd = true /\ k_ok k
  | Returnstate _ k _ => k_ok k
  end.

Lemma call_cont_ok k : k_ok k -> k_ok (call_cont k).
Proof. induction k; cbn; tauto. Qed.

Lemma seq_ok ls : ls_b ge tge ls = true -> st_b ge tge (seq_of_labeled_statement ls) = true.
Proof.
  induction ls; cbn; auto. intros X. apply andb_prop in X as [A B].
  apply andb_true_intro. split; [exact A|exact (IHls B)].
Qed.

Lemma find_label_ok lbl :
  (forall s k s' k', find_label lbl s k = Some (s', k') -> st_b ge tge s = true -> k_ok k ->
     st_b ge tge s' = true /\ k_ok k') /\
  (forall ls k s' k', find_label_ls lbl ls k = Some (s', k') -> ls_b ge tge ls = true -> k_ok k ->
     st_b ge tge s' = true /\ k_ok k').
Proof.
  apply Temps.stmt_ls_ind; intros; cbn [find_label find_label_ls st_b ls_b] in *;
    try discriminate;
    repeat match goal with H : (_ && _)%bool = true |- _ => apply andb_prop in H; destruct H end.
  - destruct (find_label lbl s (Kseq s0 k)) as [[x y]|] eqn:F.
    + injection H1 as <- <-. eapply H; eauto. cbn. auto.
    + eapply H0; eauto.
  - destruct (find_label lbl s k) as [[x y]|] eqn:F.
    + injection H1 as <- <-. eapply H; eauto.
    + eapply H0; eauto.
  - destruct (find_label lbl s (Kloop1 s s0 k)) as [[x y]|] eqn:F.
    + injection H1 as <- <-. eapply H; eauto. cbn. auto.
    + eapply H0; eauto. cbn. auto.
  - eapply H; eauto.
  - destruct (ident_eq lbl l).
    + injection H0 as <- <-. auto.
    + eapply H; eauto.
  - destruct (find_label lbl s (Kseq (seq_of_labeled_statement l) k)) as [[x y]|] eqn:F.
    + injection H1 as <- <-. eapply H; eauto. cbn. split; [|auto]. apply seq_ok; assumption.
    + eapply H0; eauto.
Qed.

Lemma select_ok n ls : ls_b ge tge ls = true -> ls_b ge tge (select_switch n ls) = true.
Proof.
  intros H. unfold select_switch.
  assert (D : forall ls, ls_b ge tge ls = true -> ls_b ge tge (select_switch_default ls) = true).
  { induction ls0 as [|[c|] s ls0 IH]; cbn; auto. intros X. apply andb_prop in X as [_ X]. auto. }
  assert (C : forall ls ls', ls_b ge tge ls = true -> select_switch_case n ls = Some ls' ->
                             ls_b ge tge ls' = true).
  { induction ls0 as [|[c|] s ls0 IH]; cbn; intros ls' X E; try discriminate.
    - destruct (zeq c n); [injection E as <-; cbn; exact X|].
      apply andb_prop in X as [_ X]. exact (IH ls' X E).
    - apply andb_prop in X as [_ X]. exact (IH ls' X E). }
  destruct (select_switch_case n ls) eqn:E; eauto.
Qed.

Hypothesis FD : forall v fd, Genv.find_funct ge v = Some fd -> fd_b ge tge fd = true.

Ltac ev := first
  [ apply (proj1 (eval_c _ _ _)); [eassumption|assumption]
  | apply (proj2 (eval_c _ _ _)); [eassumption|assumption]
  | apply eval_exprlist_c; [eassumption|assumption] ].

Ltac fin := cbn [s_ok k_ok st_b ls_b] in *; rewrite ?andb_true_iff; tauto.

Lemma step_c S t S' : step1 ge S t S' -> s_ok S -> step1 tge S t S' /\ s_ok S'.
Proof.
  intros STEP O. destruct STEP; cbn [s_ok k_ok st_b fd_b] in O |- *;
    repeat match goal with
    | H : _ /\ _ |- _ => destruct H
    | H : (_ && _)%bool = true |- _ => apply andb_prop in H; destruct H
    end.
  - split; [|fin]. eapply step_assign; try ev; eauto. apply assign_c; assumption.
  - split; [|fin]. apply step_set. ev.
  - split; [|split; [eapply FD; eassumption|fin]].
    eapply step_call; try ev; eauto. rewrite GG. assumption.
  - split; [|fin]. eapply step_builtin; try ev. rewrite GG. assumption.
  - split; [|fin]. apply step_seq.
  - split; [|fin]. apply step_skip_seq.
  - split; [|fin]. apply step_continue_seq.
  - split; [|fin]. apply step_break_seq.
  - split; [eapply step_ifthenelse; try ev; eauto|destruct b; fin].
  - split; [|fin]. apply step_loop.
  - split; [|fin]. apply step_skip_or_continue_loop1. assumption.
  - split; [|fin]. apply step_break_loop1.
  - split; [|fin]. apply step_skip_loop2.
  - split; [|fin]. apply step_break_loop2.
  - split; [|apply call_cont_ok; assumption]. apply step_return_0.
    rewrite blocks_c by assumption. assumption.
  - split; [|apply call_cont_ok; assumption]. eapply step_return_1; try ev; eauto.
    rewrite blocks_c by assumption. assumption.
  - split; [|assumption]. apply step_skip_call; [assumption|]. rewrite blocks_c by assumption. assumption.
  - split; [eapply step_switch; try ev; eauto|].
    split; [assumption|split; [apply seq_ok, select_ok; assumption|fin]].
  - split; [|fin]. apply step_skip_break_switch. assumption.
  - split; [|fin]. apply step_continue_switch.
  - split; [|fin]. apply step_label.
  - assert (B : st_b ge tge (fn_body f) = true)
      by (unfold fn_b in *; apply andb_prop in H0 as [_ B]; exact B).
    destruct (proj1 (find_label_ok lbl) _ _ _ _ H B (call_cont_ok _ H2)) as [B' K'].
    split; [apply step_goto; assumption|fin].
  - destruct (entry_c _ _ _ _ _ _ H H0) as [EN O].
    split; [apply step_internal_function; assumption|].
    pose proof H0 as F0. unfold fn_b in F0. apply andb_prop in F0 as [_ B]. fin.
  - split; [|assumption]. apply step_external_function. rewrite GG. assumption.
  - split; [|fin]. apply step_returnstate.
Qed.

End SEM.

(** * The theorem, for every program *)

Record match_cenv (p tp : program) : Prop := {
  mc_defs : prog_defs tp = prog_defs p;
  mc_public : prog_public tp = prog_public p;
  mc_main : prog_main tp = prog_main p;
  mc_ok : defs_ok_b (prog_comp_env p) (prog_comp_env tp) (prog_defs p) = true }.

Theorem cenv_sim p tp : match_cenv p tp ->
  forward_simulation (semantics1 p) (semantics1 tp).
Proof.
  intros [D P M OK].
  assert (PP : program_of_program tp = program_of_program p)
    by (unfold program_of_program; rewrite D, P, M; reflexivity).
  assert (GG : genv_genv (globalenv tp) = genv_genv (globalenv p))
    by (change (Genv.globalenv (program_of_program tp) = Genv.globalenv (program_of_program p));
        rewrite PP; reflexivity).
  assert (FD : forall v fd, Genv.find_funct (globalenv p) v = Some fd ->
                            fd_b (globalenv p) (globalenv tp) fd = true).
  { intros v fd F. apply Genv.find_funct_inversion in F as [id I].
    unfold defs_ok_b in OK. rewrite forallb_forall in OK. exact (OK _ I). }
  apply forward_simulation_step
    with (match_states := fun S S' => S' = S /\ s_ok (globalenv p) (globalenv tp) S).
  - intros id. change (Senv.public_symbol (Genv.globalenv (program_of_program tp)) id =
                       Senv.public_symbol (Genv.globalenv (program_of_program p)) id).
    rewrite PP. reflexivity.
  - intros S H. inv H. exists (Callstate f nil Kstop m0). split.
    + apply (initial_state_intro tp b f m0).
      * rewrite PP. assumption.
      * rewrite M, PP. assumption.
      * rewrite PP. assumption.
      * assumption.
    + split; [reflexivity|]. split; [|exact I].
      apply (FD (Vptr b Ptrofs.zero)). rewrite Genv.find_funct_find_funct_ptr. assumption.
  - intros S S' r [-> _] H. exact H.
  - intros S t S1 H S' [-> O].
    destruct (step_c (globalenv p) (globalenv tp) GG FD _ _ _ H O) as [St O'].
    exists S1. split; [exact St|split; [reflexivity|exact O']].
Qed.

(** The boolean form. *)
Definition check_cenv_agree (p tp : program) : bool :=
  FrontendCompare.defs_b (prog_defs tp) (prog_defs p) &&
  FrontendCompare.list_b FrontendCompare.ident_b (prog_public tp) (prog_public p) &&
  FrontendCompare.ident_b (prog_main tp) (prog_main p) &&
  defs_ok_b (prog_comp_env p) (prog_comp_env tp) (prog_defs p).

Theorem check_cenv_agree_sim p tp : check_cenv_agree p tp = true ->
  forward_simulation (semantics1 p) (semantics1 tp).
Proof.
  unfold check_cenv_agree. intros H.
  apply andb_prop in H as [H O]. apply andb_prop in H as [H M]. apply andb_prop in H as [D P].
  apply cenv_sim. constructor.
  - exact (Globals.defs_b_eq _ _ D).
  - exact (Temps.list_b_eq _ _ Temps.ident_b_eq _ _ P).
  - exact (Temps.ident_b_eq _ _ M).
  - exact O.
Qed.

Print Assumptions check_cenv_agree_sim.
