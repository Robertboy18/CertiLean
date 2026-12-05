(* Copyright (c) 2026 Robert Joseph George. All rights reserved.
   SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
   Authors: Robert Joseph George *)

(** * Renamed temporaries keep the behaviour (C4 class "temporaries", ../README.md)

    [tr_function s f tf]: the Clight function [tf] is [f] with its temporaries renamed by the
    injective map [s]: [Etempvar], [Sset] and the result temporaries of [Scall] and
    [Sbuiltin] renamed by [s] ([rn], [rn_stmt]); return type, calling convention, parameters,
    local variables and every other part of the body kept; and [s x] is a declared temporary
    of [tf] exactly when [x] is one of [f] (in any order).  [match_prog p tp]: [tp] has the
    definitions of [p] in the same order under the same names, the same variables, external
    functions, public names, main and composite environment, and each internal function [f]
    of [p] is related to the one of [tp] by [tr_function s f] for some injective [s] chosen
    for that function.

    [temps_sim]: for all programs [p] and [tp] with [match_prog p tp], a forward simulation
    from [Clight.semantics1 p] to [Clight.semantics1 tp], with no premise on external calls:
    the two programs have equal symbol environments ([senv_match_eq]), so each external call
    of [p] is one of [tp] ([ext_match]).  It is lock-step: one step
    for one step, with the same memory, local variables and trace, and the temporaries
    related by [s] ([match_temps s le le']: [le' ! (s x) = le ! x] for every [x]).  So every
    behaviour of [p] is a behaviour of [tp] ([Behaviors.forward_simulation_behavior_improves]).
    Two corollaries, both over all programs: [rename_sim], for the program [rename sg p] that
    renames each internal function [f] of [p] by [sg f], for every family [sg] of injective
    maps; and [check_sim], for every pair with [check_prog p tp = true], the boolean check
    that C4 evaluates ([check_prog_sound]: the check implies [match_prog]).  Only CompCert
    3.18's dual-licensed Clight, Cop, Ctypes and common/ definitions are used. *)

From compcert Require Import Coqlib Maps Errors Integers AST Values Memory Globalenvs
  Smallstep Linking Ctypes Cop Clight.
From compcert Require Events.
Require Frontend.FrontendCompare Frontend.Internalize Bridge.ClightEq.
Import ListNotations.

(** * The renaming of the temporaries *)

Section RN.
Variable s : ident -> ident.

Fixpoint rn (a : expr) : expr :=
  match a with
  | Etempvar x ty => Etempvar (s x) ty
  | Ederef a ty => Ederef (rn a) ty
  | Eaddrof a ty => Eaddrof (rn a) ty
  | Eunop op a ty => Eunop op (rn a) ty
  | Ebinop op a1 a2 ty => Ebinop op (rn a1) (rn a2) ty
  | Ecast a ty => Ecast (rn a) ty
  | Efield a i ty => Efield (rn a) i ty
  | _ => a
  end.

Fixpoint rn_stmt (st : statement) : statement :=
  match st with
  | Sassign a1 a2 => Sassign (rn a1) (rn a2)
  | Sset x a => Sset (s x) (rn a)
  | Scall o a al => Scall (option_map s o) (rn a) (map rn al)
  | Sbuiltin o ef tys al => Sbuiltin (option_map s o) ef tys (map rn al)
  | Ssequence s1 s2 => Ssequence (rn_stmt s1) (rn_stmt s2)
  | Sifthenelse a s1 s2 => Sifthenelse (rn a) (rn_stmt s1) (rn_stmt s2)
  | Sloop s1 s2 => Sloop (rn_stmt s1) (rn_stmt s2)
  | Sreturn o => Sreturn (option_map rn o)
  | Sswitch a ls => Sswitch (rn a) (rn_ls ls)
  | Slabel l st => Slabel l (rn_stmt st)
  | Sskip | Sbreak | Scontinue | Sgoto _ => st
  end
with rn_ls (ls : labeled_statements) : labeled_statements :=
  match ls with
  | LSnil => LSnil
  | LScons c st ls => LScons c (rn_stmt st) (rn_ls ls)
  end.

Lemma typeof_rn : forall a, typeof (rn a) = typeof a.
Proof. destruct a; reflexivity. Qed.

Lemma rn_seq_of_ls : forall ls,
  rn_stmt (seq_of_labeled_statement ls) = seq_of_labeled_statement (rn_ls ls).
Proof. induction ls as [|c st ls IH]; simpl; congruence. Qed.

Lemma rn_select_switch : forall n ls, select_switch n (rn_ls ls) = rn_ls (select_switch n ls).
Proof.
  assert (D : forall ls, select_switch_default (rn_ls ls) = rn_ls (select_switch_default ls)).
  { induction ls as [|[c|] st ls IH]; simpl; auto. }
  assert (C : forall n ls, select_switch_case n (rn_ls ls) = option_map rn_ls (select_switch_case n ls)).
  { induction ls as [|[c|] st ls IH]; simpl; auto. destruct (zeq c n); simpl; auto. }
  intros n ls. unfold select_switch. rewrite C.
  destruct (select_switch_case n ls); simpl; auto.
Qed.

End RN.

(** * The relation between the programs *)

Definition inj (s : ident -> ident) : Prop := forall x y, s x = s y -> x = y.

Record tr_function (s : ident -> ident) (f tf : function) : Prop := {
  tr_inj : inj s;
  tr_return : fn_return tf = fn_return f;
  tr_callconv : fn_callconv tf = fn_callconv f;
  tr_params : fn_params tf = fn_params f;
  tr_vars : fn_vars tf = fn_vars f;
  tr_temps : forall x, In (s x) (var_names (fn_temps tf)) <-> In x (var_names (fn_temps f));
  tr_body : fn_body tf = rn_stmt s (fn_body f)
}.
Arguments tr_inj {s f tf}. Arguments tr_return {s f tf}. Arguments tr_callconv {s f tf}.
Arguments tr_params {s f tf}. Arguments tr_vars {s f tf}. Arguments tr_temps {s f tf}.
Arguments tr_body {s f tf}.

Inductive tr_fundef : fundef -> fundef -> Prop :=
  | tr_internal : forall s f tf, tr_function s f tf -> tr_fundef (Internal f) (Internal tf)
  | tr_external : forall ef targs tres cc,
      tr_fundef (External ef targs tres cc) (External ef targs tres cc).

(** [match_by R p tp]: the definitions of [p] and [tp] in the same order under the same names,
    the functions related by [R], the same variables, public names, main and composite
    environment. *)
Definition match_by (R : fundef -> fundef -> Prop) (p tp : program) : Prop :=
  match_program (fun _ f tf => R f tf) eq (program_of_program p) (program_of_program tp)
  /\ prog_comp_env tp = prog_comp_env p.

Definition match_prog : program -> program -> Prop := match_by tr_fundef.

(** * Temporary environments *)

Definition match_temps (s : ident -> ident) (le le' : temp_env) : Prop :=
  forall x, le' ! (s x) = le ! x.

Lemma match_temps_set : forall s le le' x v, inj s -> match_temps s le le' ->
  match_temps s (PTree.set x v le) (PTree.set (s x) v le').
Proof.
  intros s le le' x v I M y. rewrite !PTree.gsspec.
  destruct (peq (s y) (s x)) as [E|N]; destruct (peq y x) as [E'|N'].
  - reflexivity.
  - exfalso; apply N'; apply I; exact E.
  - exfalso; apply N; rewrite E'; reflexivity.
  - apply M.
Qed.

Lemma match_temps_opt : forall s le le' o v, inj s -> match_temps s le le' ->
  match_temps s (set_opttemp o v le) (set_opttemp (option_map s o) v le').
Proof. intros s le le' [x|] v I M; simpl; auto using match_temps_set. Qed.

Lemma create_undef_temps_get : forall l x,
  (create_undef_temps l) ! x = if in_dec peq x (var_names l) then Some Vundef else None.
Proof.
  induction l as [|[id ty] l IH]; intros x.
  - simpl. rewrite PTree.gempty. reflexivity.
  - change (create_undef_temps ((id, ty) :: l)) with (PTree.set id Vundef (create_undef_temps l)).
    change (var_names ((id, ty) :: l)) with (id :: var_names l).
    rewrite PTree.gsspec, IH.
    destruct (peq x id) as [->|N].
    + destruct (in_dec peq id (id :: var_names l)) as [_|N']; [reflexivity|].
      exfalso; apply N'; left; reflexivity.
    + destruct (in_dec peq x (var_names l)) as [A|A];
      destruct (in_dec peq x (id :: var_names l)) as [B|B]; auto.
      * exfalso; apply B; right; exact A.
      * exfalso; destruct B as [B|B]; [apply N; symmetry; exact B | apply A; exact B].
Qed.

Lemma match_temps_create : forall s l l',
  (forall x, In (s x) (var_names l') <-> In x (var_names l)) ->
  match_temps s (create_undef_temps l) (create_undef_temps l').
Proof.
  intros s l l' H x. rewrite !create_undef_temps_get.
  destruct (in_dec peq (s x) (var_names l')) as [A|A];
  destruct (in_dec peq x (var_names l)) as [B|B]; auto.
  - exfalso; apply B; apply H; exact A.
  - exfalso; apply A; apply H; exact B.
Qed.

(** * Continuations and states *)

(** The index [s] is the renaming of the function that the continuation runs in until its
    first [Kcall]; a [Kcall] frame records the renaming [s'] of its caller. *)
Inductive match_cont : (ident -> ident) -> cont -> cont -> Prop :=
  | match_Kstop : forall s, match_cont s Kstop Kstop
  | match_Kseq : forall s st k k', match_cont s k k' ->
      match_cont s (Kseq st k) (Kseq (rn_stmt s st) k')
  | match_Kloop1 : forall s s1 s2 k k', match_cont s k k' ->
      match_cont s (Kloop1 s1 s2 k) (Kloop1 (rn_stmt s s1) (rn_stmt s s2) k')
  | match_Kloop2 : forall s s1 s2 k k', match_cont s k k' ->
      match_cont s (Kloop2 s1 s2 k) (Kloop2 (rn_stmt s s1) (rn_stmt s s2) k')
  | match_Kswitch : forall s k k', match_cont s k k' ->
      match_cont s (Kswitch k) (Kswitch k')
  | match_Kcall : forall s s' o f tf e le le' k k',
      tr_function s' f tf -> match_temps s' le le' -> match_cont s' k k' ->
      match_cont s (Kcall o f e le k) (Kcall (option_map s' o) tf e le' k').

Lemma match_call_cont : forall s k k', match_cont s k k' ->
  forall s'', match_cont s'' (call_cont k) (call_cont k').
Proof. induction 1; intros s''; simpl; auto; econstructor; eauto. Qed.

Lemma match_is_call_cont : forall s k k', match_cont s k k' -> is_call_cont k -> is_call_cont k'.
Proof. intros s k k' H C; inv H; simpl in *; auto. Qed.

Lemma match_call_cont_any : forall s k k', match_cont s k k' -> is_call_cont k ->
  forall s'', match_cont s'' k k'.
Proof. intros s k k' H C s''; inv H; simpl in C; try contradiction; econstructor; eauto. Qed.

Lemma find_label_rn : forall s lbl st k k', match_cont s k k' ->
  match find_label lbl st k with
  | Some (st1, k1) =>
      exists k1', find_label lbl (rn_stmt s st) k' = Some (rn_stmt s st1, k1') /\ match_cont s k1 k1'
  | None => find_label lbl (rn_stmt s st) k' = None
  end
with find_label_ls_rn : forall s lbl ls k k', match_cont s k k' ->
  match find_label_ls lbl ls k with
  | Some (st1, k1) =>
      exists k1', find_label_ls lbl (rn_ls s ls) k' = Some (rn_stmt s st1, k1') /\ match_cont s k1 k1'
  | None => find_label_ls lbl (rn_ls s ls) k' = None
  end.
Proof.
  - intros s lbl st.
    destruct st as [ | a1 a2 | x a | o a al | o ef tys al | st1 st2 | a st1 st2 | st1 st2 | | | o
                   | a ls | l st1 | l]; intros k k' M; simpl; try reflexivity.
    + (* Ssequence *)
      assert (M1 : match_cont s (Kseq st2 k) (Kseq (rn_stmt s st2) k')) by (constructor; exact M).
      generalize (find_label_rn s lbl st1 _ _ M1).
      destruct (find_label lbl st1 (Kseq st2 k)) as [[st' k1]|]; intros R.
      * destruct R as (k1' & E & R). rewrite E. exists k1'; split; [reflexivity | exact R].
      * rewrite R. exact (find_label_rn s lbl st2 _ _ M).
    + (* Sifthenelse *)
      generalize (find_label_rn s lbl st1 _ _ M).
      destruct (find_label lbl st1 k) as [[st' k1]|]; intros R.
      * destruct R as (k1' & E & R). rewrite E. exists k1'; split; [reflexivity | exact R].
      * rewrite R. exact (find_label_rn s lbl st2 _ _ M).
    + (* Sloop *)
      assert (M1 : match_cont s (Kloop1 st1 st2 k) (Kloop1 (rn_stmt s st1) (rn_stmt s st2) k'))
        by (constructor; exact M).
      assert (M2 : match_cont s (Kloop2 st1 st2 k) (Kloop2 (rn_stmt s st1) (rn_stmt s st2) k'))
        by (constructor; exact M).
      generalize (find_label_rn s lbl st1 _ _ M1).
      destruct (find_label lbl st1 (Kloop1 st1 st2 k)) as [[st' k1]|]; intros R.
      * destruct R as (k1' & E & R). rewrite E. exists k1'; split; [reflexivity | exact R].
      * rewrite R. exact (find_label_rn s lbl st2 _ _ M2).
    + (* Sswitch *)
      assert (M1 : match_cont s (Kswitch k) (Kswitch k')) by (constructor; exact M).
      exact (find_label_ls_rn s lbl ls _ _ M1).
    + (* Slabel *)
      destruct (ident_eq lbl l); simpl.
      * exists k'; split; [reflexivity | exact M].
      * exact (find_label_rn s lbl st1 _ _ M).
  - intros s lbl ls. destruct ls as [|c st ls]; intros k k' M; simpl; [reflexivity|].
    assert (M1 : match_cont s (Kseq (seq_of_labeled_statement ls) k)
                   (Kseq (seq_of_labeled_statement (rn_ls s ls)) k')).
    { rewrite <- rn_seq_of_ls. constructor; exact M. }
    generalize (find_label_rn s lbl st _ _ M1).
    destruct (find_label lbl st (Kseq (seq_of_labeled_statement ls) k)) as [[st' k1]|]; intros R.
    + destruct R as (k1' & E & R). rewrite E. exists k1'; split; [reflexivity | exact R].
    + rewrite R. exact (find_label_ls_rn s lbl ls _ _ M).
Qed.

(** The states: a [Callstate] has a call continuation, and the continuations of [Callstate]
    and [Returnstate] are related under any index (the identity). *)
Inductive match_states : state -> state -> Prop :=
  | match_State : forall s f tf st k k' e le le' m,
      tr_function s f tf -> match_temps s le le' -> match_cont s k k' ->
      match_states (State f st k e le m) (State tf (rn_stmt s st) k' e le' m)
  | match_Callstate : forall fd tfd args k k' m,
      tr_fundef fd tfd -> match_cont (fun x => x) k k' -> is_call_cont k ->
      match_states (Callstate fd args k m) (Callstate tfd args k' m)
  | match_Returnstate : forall v k k' m,
      match_cont (fun x => x) k k' ->
      match_states (Returnstate v k m) (Returnstate v k' m).

Lemma match_State' : forall s f tf st k k' e le le' m tst,
  tr_function s f tf -> match_temps s le le' -> match_cont s k k' -> tst = rn_stmt s st ->
  match_states (State f st k e le m) (State tf tst k' e le' m).
Proof. intros; subst; constructor; auto. Qed.

(** * The simulation *)

(** Two programs related by [match_program_gen], for any relation of their functions and of
    their variables, have equal symbol environments: the same symbols, public names, volatile
    blocks and next block ([Genv.senv_match], [Genv.globalenvs_match]) make equal [Senv.t]
    records ([Internalize.senv_ext] of audit/compcert/Internalize.v, by functional
    extensionality and proof irrelevance).  So every external call or builtin of [p] is one of
    [tp] ([ext_match]), with no property of external calls assumed (CompCert's own route,
    [Events.external_call_symbols_preserved], needs its axiom [external_functions_properties],
    which the trusted list does not accept).  Used by every simulation of this directory. *)
Lemma senv_match_eq {C F1 V1 F2 V2} {LC : Linker C} {LF : Linker F1} {LV : Linker V1}
  (mf : C -> F1 -> F2 -> Prop) (mv : V1 -> V2 -> Prop) (ctx : C)
  (p : AST.program F1 V1) (tp : AST.program F2 V2) :
  match_program_gen mf mv ctx p tp -> Genv.to_senv (Genv.globalenv tp) = Genv.to_senv (Genv.globalenv p).
Proof.
  intros M. apply Internalize.senv_ext.
  - exact (Genv.senv_match M).
  - destruct (Genv.globalenvs_match M) as [NX _ _]. exact NX.
Qed.

Lemma ext_match {C F1 V1 F2 V2} {LC : Linker C} {LF : Linker F1} {LV : Linker V1}
  (mf : C -> F1 -> F2 -> Prop) (mv : V1 -> V2 -> Prop) (ctx : C)
  (p : AST.program F1 V1) (tp : AST.program F2 V2) :
  match_program_gen mf mv ctx p tp -> forall ef vargs m t vres m',
  Events.external_call ef (Genv.globalenv p) vargs m t vres m' ->
  Events.external_call ef (Genv.globalenv tp) vargs m t vres m'.
Proof. intros M ef vargs m t vres m' H. rewrite (senv_match_eq mf mv ctx p tp M). exact H. Qed.

(** * Two programs related by [match_by R], for every relation [R]

    [tge] has the symbols, public names and composite environment of [ge], finds an
    [R]-related function wherever [ge] finds one, and has the related initial state; an
    expression with its temporaries renamed by [s] has the same values.  Used here with
    [R = tr_fundef] and in [Skip.v] with [R = Skip.sk_fundef]. *)

Section GENV.

Variable R : fundef -> fundef -> Prop.
Variables p tp : program.
Hypothesis TR : match_by R p tp.

Let ge := globalenv p.
Let tge : genv := Build_genv (Genv.globalenv tp) (genv_cenv ge).

Lemma tge_eq : globalenv tp = tge.
Proof. unfold tge, ge, globalenv; simpl. rewrite (proj2 TR). reflexivity. Qed.

Lemma symbols_preserved : forall id, Genv.find_symbol tge id = Genv.find_symbol ge id.
Proof. exact (Genv.find_symbol_match (proj1 TR)). Qed.

Lemma senv_preserved : Senv.equiv ge tge.
Proof. exact (Genv.senv_match (proj1 TR)). Qed.

Lemma functions_translated : forall v fd, Genv.find_funct ge v = Some fd ->
  exists tfd, Genv.find_funct tge v = Some tfd /\ R fd tfd.
Proof.
  intros v fd H. destruct (Genv.find_funct_match (proj1 TR) _ H) as (cu & tfd & A & B & _).
  exists tfd; split; assumption.
Qed.

Lemma function_ptr_translated : forall b fd, Genv.find_funct_ptr ge b = Some fd ->
  exists tfd, Genv.find_funct_ptr tge b = Some tfd /\ R fd tfd.
Proof.
  intros b fd H. destruct (Genv.find_funct_ptr_match (proj1 TR) _ H) as (cu & tfd & A & B & _).
  exists tfd; split; assumption.
Qed.

Lemma type_of_fundef_tr : forall fd tfd, tr_fundef fd tfd -> type_of_fundef tfd = type_of_fundef fd.
Proof.
  intros fd tfd H; destruct H as [s f tf T|]; simpl; auto.
  unfold type_of_function. rewrite T.(tr_params), T.(tr_return), T.(tr_callconv). reflexivity.
Qed.

Section EXPR.
Variable s : ident -> ident.
Variables (e : env) (le le' : temp_env) (m : mem).
Hypothesis MT : match_temps s le le'.

Lemma eval_rn :
  (forall a v, eval_expr ge e le m a v -> eval_expr tge e le' m (rn s a) v) /\
  (forall a b ofs bf, eval_lvalue ge e le m a b ofs bf -> eval_lvalue tge e le' m (rn s a) b ofs bf).
Proof.
  apply eval_expr_lvalue_ind; intros; cbn [rn].
  - apply eval_Econst_int.
  - apply eval_Econst_float.
  - apply eval_Econst_single.
  - apply eval_Econst_long.
  - apply eval_Etempvar. rewrite MT. assumption.
  - apply eval_Eaddrof. assumption.
  - eapply eval_Eunop. eassumption. rewrite typeof_rn. assumption.
  - eapply eval_Ebinop. eassumption. eassumption. rewrite !typeof_rn. assumption.
  - eapply eval_Ecast. eassumption. rewrite typeof_rn. assumption.
  - exact (eval_Esizeof tge e le' m _ _).
  - exact (eval_Ealignof tge e le' m _ _).
  - eapply eval_Elvalue. eassumption. rewrite typeof_rn. assumption.
  - apply eval_Evar_local. assumption.
  - apply eval_Evar_global. assumption. rewrite symbols_preserved. assumption.
  - apply eval_Ederef. assumption.
  - eapply eval_Efield_struct. eassumption. rewrite typeof_rn. eassumption. eassumption. assumption.
  - eapply eval_Efield_union. eassumption. rewrite typeof_rn. eassumption. eassumption. assumption.
Qed.

Lemma eval_expr_rn : forall a v, eval_expr ge e le m a v -> eval_expr tge e le' m (rn s a) v.
Proof. exact (proj1 eval_rn). Qed.

Lemma eval_lvalue_rn : forall a b ofs bf,
  eval_lvalue ge e le m a b ofs bf -> eval_lvalue tge e le' m (rn s a) b ofs bf.
Proof. exact (proj2 eval_rn). Qed.

Lemma eval_exprlist_rn : forall al tys vs,
  eval_exprlist ge e le m al tys vs -> eval_exprlist tge e le' m (map (rn s) al) tys vs.
Proof.
  induction 1; cbn [map].
  - constructor.
  - econstructor. apply eval_expr_rn; eassumption. rewrite typeof_rn; eassumption. assumption.
Qed.

End EXPR.

Lemma alloc_variables_tr : forall e m vars e' m',
  alloc_variables ge e m vars e' m' -> alloc_variables tge e m vars e' m'.
Proof. induction 1; econstructor; eauto. Qed.

Lemma bind_parameters_tr : forall e m params vs m',
  bind_parameters ge e m params vs m' -> bind_parameters tge e m params vs m'.
Proof. induction 1; econstructor; eauto. Qed.

Lemma function_entry_tr : forall s f tf vargs m e le m',
  tr_function s f tf -> function_entry1 ge f vargs m e le m' ->
  exists le', function_entry1 tge tf vargs m e le' m' /\ match_temps s le le'.
Proof.
  intros s f tf vargs m e le m' T H. inv H.
  exists (create_undef_temps (fn_temps tf)). split.
  - econstructor.
    + rewrite T.(tr_params), T.(tr_vars). assumption.
    + rewrite T.(tr_params), T.(tr_vars). apply alloc_variables_tr. eassumption.
    + rewrite T.(tr_params). apply bind_parameters_tr. assumption.
    + reflexivity.
  - apply match_temps_create. exact T.(tr_temps).
Qed.

Lemma initial_tr : (forall fd tfd, R fd tfd -> type_of_fundef tfd = type_of_fundef fd) ->
  forall S, initial_state p S -> exists fd tfd m0, S = Callstate fd nil Kstop m0 /\
    R fd tfd /\ initial_state tp (Callstate tfd nil Kstop m0).
Proof.
  intros TY S H; inv H.
  exploit function_ptr_translated; eauto. intros (tf & A & B).
  exists f, tf, m0. split; [reflexivity | split; [exact B|]].
  econstructor.
  - apply (Genv.init_mem_match (proj1 TR)). assumption.
  - rewrite (Genv.find_symbol_match (proj1 TR)).
    replace (prog_main tp) with (prog_main p) by (symmetry; exact (match_program_main (proj1 TR))).
    eassumption.
  - exact A.
  - rewrite (TY _ _ B). assumption.
Qed.

End GENV.

Section SIM.

Variables p tp : program.
Hypothesis TR : match_prog p tp.

Let ge := globalenv p.
Let tge : genv := Build_genv (Genv.globalenv tp) (genv_cenv ge).

Ltac inv_cont :=
  match goal with
  | H : match_cont _ (Kseq _ _) _ |- _ => inv H
  | H : match_cont _ (Kloop1 _ _ _) _ |- _ => inv H
  | H : match_cont _ (Kloop2 _ _ _) _ |- _ => inv H
  | H : match_cont _ (Kswitch _) _ |- _ => inv H
  | H : match_cont _ (Kcall _ _ _ _ _) _ |- _ => inv H
  end.

Lemma step_sim : forall S1 t S2, step1 ge S1 t S2 ->
  forall R1, match_states S1 R1 -> exists R2, step1 tge R1 t R2 /\ match_states S2 R2.
Proof.
  induction 1; intros R1 MS; inv MS; cbn [rn_stmt option_map].
  - (* assign *)
    eexists; split.
    + eapply step_assign; eauto using (eval_expr_rn _ _ _ TR), (eval_lvalue_rn _ _ _ TR); rewrite ?typeof_rn; eauto.
    + eapply match_State'; eauto.
  - (* set *)
    eexists; split.
    + eapply step_set; eauto using (eval_expr_rn _ _ _ TR).
    + eapply match_State'; eauto. apply match_temps_set; eauto using tr_inj.
  - (* call *)
    exploit (functions_translated _ _ _ TR); eauto. intros (tfd & A & B).
    eexists; split.
    + pose proof (type_of_fundef_tr _ _ B) as TB.
      eapply step_call; eauto using (eval_expr_rn _ _ _ TR), (eval_exprlist_rn _ _ _ TR);
        rewrite ?typeof_rn, ?TB; eassumption.
    + econstructor; eauto. econstructor; eauto. exact I.
  - (* builtin *)
    eexists; split.
    + eapply step_builtin; eauto using (eval_exprlist_rn _ _ _ TR).
      eapply (ext_match _ _ _ _ _ (proj1 TR)); eassumption.
    + eapply match_State'; eauto. apply match_temps_opt; eauto using tr_inj.
  - (* seq *)
    eexists; split.
    + apply step_seq.
    + eapply match_State'; eauto. constructor; eauto.
  - (* skip seq *)
    inv_cont. eexists; split.
    + apply step_skip_seq.
    + eapply match_State'; eauto.
  - (* continue seq *)
    inv_cont. eexists; split.
    + apply step_continue_seq.
    + eapply match_State'; eauto.
  - (* break seq *)
    inv_cont. eexists; split.
    + apply step_break_seq.
    + eapply match_State'; eauto.
  - (* ifthenelse *)
    eexists; split.
    + eapply step_ifthenelse; eauto using (eval_expr_rn _ _ _ TR). rewrite typeof_rn; eassumption.
    + eapply match_State'; eauto. destruct b; reflexivity.
  - (* loop *)
    eexists; split.
    + apply step_loop.
    + eapply match_State'; eauto. constructor; eauto.
  - (* skip or continue loop1 *)
    inv_cont. eexists; split.
    + apply step_skip_or_continue_loop1. destruct H as [->| ->]; [left | right]; reflexivity.
    + eapply match_State'; eauto. constructor; eauto.
  - (* break loop1 *)
    inv_cont. eexists; split.
    + apply step_break_loop1.
    + eapply match_State'; eauto.
  - (* skip loop2 *)
    inv_cont. eexists; split.
    + apply step_skip_loop2.
    + eapply match_State'; eauto.
  - (* break loop2 *)
    inv_cont. eexists; split.
    + apply step_break_loop2.
    + eapply match_State'; eauto.
  - (* return 0 *)
    eexists; split.
    + apply step_return_0. eassumption.
    + constructor. eapply match_call_cont; eauto.
  - (* return 1 *)
    match goal with T : tr_function _ _ _ |- _ => pose proof T.(tr_return) as RT end.
    eexists; split.
    + eapply step_return_1; eauto using (eval_expr_rn _ _ _ TR);
        rewrite ?typeof_rn, ?RT; eassumption.
    + constructor. eapply match_call_cont; eauto.
  - (* skip call *)
    eexists; split.
    + apply step_skip_call. eapply match_is_call_cont; eauto. eassumption.
    + constructor. eapply match_call_cont_any; eauto.
  - (* switch *)
    eexists; split.
    + eapply step_switch; eauto using (eval_expr_rn _ _ _ TR). rewrite typeof_rn; eassumption.
    + eapply match_State'; [eauto | eauto | constructor; eauto |].
      rewrite rn_seq_of_ls, rn_select_switch. reflexivity.
  - (* skip or break switch *)
    inv_cont. eexists; split.
    + apply step_skip_break_switch. destruct H as [->| ->]; [left | right]; reflexivity.
    + eapply match_State'; eauto.
  - (* continue switch *)
    inv_cont. eexists; split.
    + apply step_continue_switch.
    + eapply match_State'; eauto.
  - (* label *)
    eexists; split.
    + apply step_label.
    + eapply match_State'; eauto.
  - (* goto *)
    match goal with
    | T : tr_function ?s _ _, MC : match_cont _ k ?k2 |- _ =>
        pose proof T.(tr_body) as BD;
        generalize (find_label_rn s lbl (fn_body f) (call_cont k) (call_cont k2)
                      (match_call_cont _ _ _ MC s))
    end.
    rewrite H. intros (k1' & A & B).
    eexists; split.
    + apply step_goto. rewrite BD. exact A.
    + eapply match_State'; eauto.
  - (* internal function *)
    match goal with T : tr_fundef (Internal _) _ |- _ => inv T end.
    exploit (function_entry_tr p tp); eauto. intros (le' & A & B).
    eexists; split.
    + apply step_internal_function. exact A.
    + match goal with T : tr_function _ _ _ |- _ => pose proof T.(tr_body) as BD end.
      eapply match_State'; [eauto | eauto | eapply match_call_cont_any; eauto | exact BD].
  - (* external function *)
    match goal with T : tr_fundef (External _ _ _ _) _ |- _ => inv T end.
    eexists; split.
    + apply step_external_function.
      eapply (ext_match _ _ _ _ _ (proj1 TR)); eassumption.
    + constructor. assumption.
  - (* returnstate *)
    inv_cont. eexists; split.
    + apply step_returnstate.
    + eapply match_State'; eauto. apply match_temps_opt; eauto using tr_inj.
Qed.

Lemma initial_states_sim : forall S, initial_state p S ->
  exists R, initial_state tp R /\ match_states S R.
Proof.
  intros S H. destruct (initial_tr _ _ _ TR type_of_fundef_tr S H) as (fd & tfd & m0 & -> & B & C).
  exists (Callstate tfd nil Kstop m0); split; [exact C|]. constructor; auto. constructor. exact I.
Qed.

Lemma final_states_sim : forall S R r, match_states S R -> final_state S r -> final_state R r.
Proof.
  intros S R r M F; inv F; inv M.
  match goal with H : match_cont _ Kstop _ |- _ => inv H end. constructor.
Qed.

Theorem temps_sim : forward_simulation (semantics1 p) (semantics1 tp).
Proof.
  apply forward_simulation_step with (match_states := match_states).
  - intros id. exact (proj1 (proj2 (senv_preserved _ _ _ TR)) id).
  - exact initial_states_sim.
  - exact final_states_sim.
  - intros S1 t S1' H R1 M.
    destruct (step_sim _ _ _ H _ M) as (R2 & A & B).
    exists R2; split; [|exact B].
    change (step1 (globalenv tp) R1 t R2). rewrite (tge_eq _ _ _ TR). exact A.
Qed.

End SIM.

(** * The instance: renaming the temporaries of every internal function of a program *)

Definition rename_function (s : ident -> ident) (f : function) : function :=
  mkfunction (fn_return f) (fn_callconv f) (fn_params f) (fn_vars f)
    (map (fun xt => (s (fst xt), snd xt)) (fn_temps f)) (rn_stmt s (fn_body f)).

Definition rename_fundef (sg : function -> ident -> ident) (fd : fundef) : fundef :=
  match fd with
  | Internal f => Internal (rename_function (sg f) f)
  | External ef targs tres cc => External ef targs tres cc
  end.

Definition rename (sg : function -> ident -> ident) (p : program) : program := {|
  Ctypes.prog_defs := AST.prog_defs (AST.transform_program (rename_fundef sg) (program_of_program p));
  Ctypes.prog_public := Ctypes.prog_public p;
  Ctypes.prog_main := Ctypes.prog_main p;
  Ctypes.prog_types := Ctypes.prog_types p;
  Ctypes.prog_comp_env := Ctypes.prog_comp_env p;
  Ctypes.prog_comp_env_eq := Ctypes.prog_comp_env_eq p |}.

Lemma rename_function_tr : forall s f, inj s -> tr_function s f (rename_function s f).
Proof.
  intros s f I. constructor; try reflexivity; [exact I|].
  intros x. unfold rename_function; simpl. induction (fn_temps f) as [|[y ty] l IH]; simpl.
  - tauto.
  - split; intros [E|H].
    + left. apply I. exact E.
    + right. apply IH. exact H.
    + left. rewrite E. reflexivity.
    + right. apply IH. exact H.
Qed.

Lemma match_rename : forall sg p, (forall f, inj (sg f)) ->
  match_program (fun _ f tf => tr_fundef f tf) eq (program_of_program p)
    (AST.transform_program (rename_fundef sg) (program_of_program p)).
Proof.
  intros sg p I.
  destruct (match_transform_program (rename_fundef sg) (program_of_program p)) as [D MP].
  split; [|exact MP].
  eapply list_forall2_imply; [exact D|].
  intros [id1 g1] [id2 g2] _ _ [E G]. split; [exact E|]. simpl in *.
  inv G.
  - econstructor; [eassumption|]. destruct f1 as [f|ef targs tres cc]; simpl.
    + eapply tr_internal. apply rename_function_tr. apply I.
    + constructor.
  - apply match_globdef_var. assumption.
Qed.

Theorem rename_sim : forall sg p, (forall f, inj (sg f)) ->
  forward_simulation (semantics1 p) (semantics1 (rename sg p)).
Proof.
  intros sg p I. apply temps_sim. split; [exact (match_rename sg p I) | reflexivity].
Qed.

(** * The check: C4's booleans decide [match_prog]

    [check_prog p tp] pairs the temporaries of each internal function of [p] with those of
    [tp] in order of first use ([FrontendCompare.temp_order]), builds from the pairs a
    permutation of [ident] as a list of transpositions ([sw_build]; the permutation is
    injective whatever the pairs are), and checks with C4's boolean equalities that [tp] is
    [p] with each function renamed by its permutation.  [check_prog_sound]: if the check
    holds, [match_prog p tp], for all programs; so [check_sim]: a forward simulation. *)

Definition swap (a b x : ident) : ident := if peq x a then b else if peq x b then a else x.

Definition sw_app (l : list (ident * ident)) (x : ident) : ident :=
  fold_left (fun x ab => swap (fst ab) (snd ab) x) l x.

Definition sw_inv (l : list (ident * ident)) (y : ident) : ident :=
  fold_right (fun ab y => swap (fst ab) (snd ab) y) y l.

(** The transposition that sends the image of [x] to [y] is appended, for each pair [(x, y)]. *)
Fixpoint sw_build (pairs acc : list (ident * ident)) : list (ident * ident) :=
  match pairs with
  | [] => acc
  | (x, y) :: rest => sw_build rest (acc ++ [(sw_app acc x, y)])
  end.

Lemma sw_inv_app : forall l x, sw_inv l (sw_app l x) = x.
Proof.
  induction l as [|[a b] l IH]; intros x; simpl; auto.
  rewrite IH. unfold swap.
  destruct (peq x a); destruct (peq x b); subst;
    repeat (destruct peq; subst; try congruence); congruence.
Qed.

Lemma sw_app_inj : forall l, inj (sw_app l).
Proof. intros l x y E. rewrite <- (sw_inv_app l x), <- (sw_inv_app l y), E. reflexivity. Qed.

Definition sw_temps (f tf : function) : list (ident * ident) :=
  sw_build (combine (FrontendCompare.temp_order f) (FrontendCompare.temp_order tf)) [].

Definition check_temps (f tf : function) : bool :=
  let sw := sw_temps f tf in
  FrontendCompare.type_b (fn_return tf) (fn_return f) &&
  FrontendCompare.cc_b (fn_callconv tf) (fn_callconv f) &&
  FrontendCompare.vars_b (fn_params tf) (fn_params f) &&
  FrontendCompare.vars_b (fn_vars tf) (fn_vars f) &&
  forallb (fun x => ClightEq.in_b (sw_app sw x) (var_names (fn_temps tf))) (var_names (fn_temps f)) &&
  forallb (fun y => ClightEq.in_b (sw_inv sw y) (var_names (fn_temps f))) (var_names (fn_temps tf)) &&
  FrontendCompare.stmt_b (fn_body tf) (rn_stmt (sw_app sw) (fn_body f)).

Definition check_def (d e : ident * globdef fundef type) : bool :=
  FrontendCompare.ident_b (fst d) (fst e) &&
  match snd d, snd e with
  | Gfun (Internal f), Gfun (Internal tf) => check_temps f tf
  | Gfun fd, Gfun tfd => FrontendCompare.fundef_b fd tfd
  | Gvar v, Gvar w => FrontendCompare.globvar_b v w
  | _, _ => false
  end.

Definition check_prog (p tp : program) : bool :=
  FrontendCompare.list_b check_def (prog_defs p) (prog_defs tp) &&
  FrontendCompare.list_b FrontendCompare.ident_b (prog_public p) (prog_public tp) &&
  FrontendCompare.ident_b (prog_main p) (prog_main tp) &&
  FrontendCompare.list_b FrontendCompare.composite_b (prog_types p) (prog_types tp).

(** C4's boolean equalities are equalities (with audit/bridge/rocq/ClightEq.v's [dec_b_ok]). *)

Lemma list_b_eq : forall A (f : A -> A -> bool), (forall a b, f a b = true -> a = b) ->
  forall l m, FrontendCompare.list_b f l m = true -> l = m.
Proof.
  intros A f F; induction l as [|a l IH]; destruct m as [|b m]; simpl; intros H;
    try discriminate; auto.
  apply andb_prop in H; destruct H as [H1 H2]. f_equal; auto.
Qed.

Lemma option_b_eq : forall A (f : A -> A -> bool), (forall a b, f a b = true -> a = b) ->
  forall o p, FrontendCompare.option_b f o p = true -> o = p.
Proof. intros A f F [a|] [b|]; simpl; intros H; try discriminate; auto. f_equal; auto. Qed.

Lemma pair_b_eq : forall A B (f : A -> A -> bool) (g : B -> B -> bool),
  (forall a b, f a b = true -> a = b) -> (forall a b, g a b = true -> a = b) ->
  forall x y, FrontendCompare.pair_b f g x y = true -> x = y.
Proof.
  intros A B f g F G [a1 b1] [a2 b2]; unfold FrontendCompare.pair_b; simpl; intros H.
  apply andb_prop in H; destruct H. f_equal; auto.
Qed.

Lemma ident_b_eq : forall x y, FrontendCompare.ident_b x y = true -> x = y.
Proof. intros x y H; apply Pos.eqb_eq; exact H. Qed.

Lemma type_b_eq : forall x y, FrontendCompare.type_b x y = true -> x = y.
Proof. exact (ClightEq.dec_b_ok _ type_eq). Qed.

Lemma vars_b_eq : forall x y, FrontendCompare.vars_b x y = true -> x = y.
Proof. exact (list_b_eq _ _ (pair_b_eq _ _ _ _ ident_b_eq type_b_eq)). Qed.

Ltac to_eq :=
  repeat match goal with
  | H : (_ && _)%bool = true |- _ => apply andb_prop in H; destruct H
  | H : FrontendCompare.ident_b _ _ = true |- _ => apply ident_b_eq in H; subst
  | H : FrontendCompare.type_b _ _ = true |- _ => apply type_b_eq in H; subst
  | H : FrontendCompare.vars_b _ _ = true |- _ => apply vars_b_eq in H; subst
  | H : FrontendCompare.ef_b _ _ = true |- _ => apply ClightEq.dec_b_ok in H; subst
  | H : FrontendCompare.cc_b _ _ = true |- _ => apply ClightEq.dec_b_ok in H; subst
  | H : FrontendCompare.attr_b _ _ = true |- _ => apply ClightEq.dec_b_ok in H; subst
  | H : ClightEq.dec_b _ _ _ = true |- _ => apply ClightEq.dec_b_ok in H; subst
  | H : Bool.eqb _ _ = true |- _ => apply eqb_prop in H; subst
  | H : FrontendCompare.list_b FrontendCompare.type_b _ _ = true |- _ =>
      apply (list_b_eq _ _ type_b_eq) in H; subst
  | H : FrontendCompare.list_b FrontendCompare.ident_b _ _ = true |- _ =>
      apply (list_b_eq _ _ ident_b_eq) in H; subst
  | H : FrontendCompare.list_b (ClightEq.dec_b ?d) _ _ = true |- _ =>
      apply (list_b_eq _ _ (ClightEq.dec_b_ok _ d)) in H; subst
  | H : FrontendCompare.option_b FrontendCompare.ident_b _ _ = true |- _ =>
      apply (option_b_eq _ _ ident_b_eq) in H; subst
  | H : FrontendCompare.option_b Z.eqb _ _ = true |- _ =>
      apply (option_b_eq _ _ (fun a b => proj1 (Z.eqb_eq a b))) in H; subst
  end.

Lemma expr_b_eq : forall a b, FrontendCompare.expr_b a b = true -> a = b.
Proof.
  intros a; induction a; intros c; destruct c; simpl; intros H; try discriminate; to_eq;
    repeat match goal with
    | IH : forall b, FrontendCompare.expr_b ?a b = true -> ?a = b,
      H : FrontendCompare.expr_b ?a _ = true |- _ => apply IH in H; subst
    end; reflexivity.
Qed.

Scheme stmt_ind2 := Induction for statement Sort Prop
  with ls_ind2 := Induction for labeled_statements Sort Prop.
Combined Scheme stmt_ls_ind from stmt_ind2, ls_ind2.

Lemma stmt_b_eq_both :
  (forall a b, FrontendCompare.stmt_b a b = true -> a = b) /\
  (forall a b, FrontendCompare.lstmt_b a b = true -> a = b).
Proof.
  apply (stmt_ls_ind (fun a => forall b, FrontendCompare.stmt_b a b = true -> a = b)
                     (fun a => forall b, FrontendCompare.lstmt_b a b = true -> a = b));
    intros; destruct b; simpl in *; try discriminate; to_eq;
    repeat match goal with
    | H : FrontendCompare.list_b FrontendCompare.expr_b _ _ = true |- _ =>
        apply (list_b_eq _ _ expr_b_eq) in H; subst
    | H : FrontendCompare.option_b FrontendCompare.expr_b _ _ = true |- _ =>
        apply (option_b_eq _ _ expr_b_eq) in H; subst
    | H : FrontendCompare.expr_b _ _ = true |- _ => apply expr_b_eq in H; subst
    | IH : forall b, FrontendCompare.stmt_b ?a b = true -> ?a = b,
      H : FrontendCompare.stmt_b ?a _ = true |- _ => apply IH in H; subst
    | IH : forall b, FrontendCompare.lstmt_b ?a b = true -> ?a = b,
      H : FrontendCompare.lstmt_b ?a _ = true |- _ => apply IH in H; subst
    end; reflexivity.
Qed.

Lemma stmt_b_eq : forall a b, FrontendCompare.stmt_b a b = true -> a = b.
Proof. exact (proj1 stmt_b_eq_both). Qed.

Lemma check_temps_sound : forall f tf, check_temps f tf = true ->
  tr_function (sw_app (sw_temps f tf)) f tf.
Proof.
  intros f tf H. unfold check_temps in H. cbv zeta in H.
  repeat (apply andb_prop in H; destruct H as [H ?]).
  repeat match goal with
  | H : forallb _ _ = true |- _ => rewrite forallb_forall in H
  end.
  match goal with H : FrontendCompare.stmt_b _ _ = true |- _ => apply stmt_b_eq in H end.
  to_eq. constructor; auto using sw_app_inj.
  intros x; split; intros A.
  - match goal with
    | H : forall y, In y (var_names (fn_temps tf)) -> ClightEq.in_b (sw_inv _ y) _ = true |- _ =>
        specialize (H _ A); rewrite sw_inv_app in H; apply ClightEq.in_b_iff; exact H
    end.
  - match goal with
    | H : forall x, In x (var_names (fn_temps f)) -> ClightEq.in_b (sw_app _ x) _ = true |- _ =>
        apply ClightEq.in_b_iff; apply H; exact A
    end.
Qed.

Lemma check_def_sound : forall (p : program) d e, check_def d e = true ->
  match_ident_globdef (fun _ f tf => tr_fundef f tf) eq (program_of_program p) d e.
Proof.
  intros p [id d] [id' e] H. unfold check_def in H; simpl in H.
  apply andb_prop in H; destruct H as [I H]. apply ident_b_eq in I; subst id'.
  split; [reflexivity|]; simpl.
  destruct d as [[f|ef targs tres cc]|v]; destruct e as [[tf|ef' targs' tres' cc']|w];
    try discriminate.
  - eapply match_globdef_fun; [apply linkorder_refl|].
    eapply tr_internal. apply check_temps_sound. exact H.
  - simpl in H. to_eq. eapply match_globdef_fun; [apply linkorder_refl|]. constructor.
  - unfold FrontendCompare.globvar_b in H. to_eq.
    destruct v as [i init ro vo], w as [i' init' ro' vo']; simpl in *; subst.
    apply match_globdef_var. constructor. reflexivity.
Qed.

Theorem check_prog_sound : forall p tp, check_prog p tp = true -> match_prog p tp.
Proof.
  intros p tp H. unfold check_prog in H.
  repeat (apply andb_prop in H; destruct H as [H ?]).
  rename H into D.
  assert (T : prog_types tp = prog_types p).
  { symmetry. eapply list_b_eq; [|eassumption].
    intros [i su m a] [j sv n b]; simpl; intros C; to_eq; reflexivity. }
  split; [split; [|split]|].
  - simpl. revert D. generalize (prog_defs p) (prog_defs tp).
    induction l as [|d l IH]; intros [|e l'] D; simpl in D; try discriminate.
    + constructor.
    + apply andb_prop in D; destruct D as [D1 D2]. constructor; auto using check_def_sound.
  - simpl. symmetry. apply ident_b_eq. assumption.
  - simpl. symmetry. eapply list_b_eq; [exact ident_b_eq | eassumption].
  - pose proof (prog_comp_env_eq p) as Ep. pose proof (prog_comp_env_eq tp) as Et.
    rewrite T, Ep in Et. congruence.
Qed.

Theorem check_sim : forall p tp, check_prog p tp = true ->
  forward_simulation (semantics1 p) (semantics1 tp).
Proof. intros p tp H. exact (temps_sim p tp (check_prog_sound p tp H)). Qed.

Print Assumptions check_sim.
