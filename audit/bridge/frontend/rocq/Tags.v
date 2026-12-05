(* Copyright (c) 2026 Robert Joseph George. All rights reserved.
   SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
   Authors: Robert Joseph George *)

(** * Renamed composite tags (C4 classes "signature", "external-signature", "variable-type",
    ../README.md): the same behaviour, for every program

    [rn t ty]: the type [ty] with every [Tstruct]/[Tunion] tag renamed by [t] (through
    pointers, arrays and function types); [rx], [rs], [rf], [rfd], [rk], [rst]: the same on
    every type annotation of an expression, statement, function, function definition
    (internal and external signatures), continuation and state.  [cenv_rn t ce ce']: for every
    tag [id], the composite of [t id] in [ce'] is the one of [id] in [ce] with its member
    types renamed (same kind, attributes, size, alignment and rank), and [t id] is absent from
    [ce'] when [id] is absent from [ce] (tags of [ce'] outside the image of [t] are free).

    Proved for every type and every pair of tables in the relation: [complete_type], [sizeof],
    [alignof], [alignof_blockcopy], [access_mode], [field_offset], [union_field_offset],
    [field_type], [Clight.deref_loc], [Clight.assign_loc] and [blocks_of_env] are kept, and for
    an injective [t] so are [sem_cast] ([cast_rn]), [sem_unary_operation] ([unary_rn]),
    [sem_binary_operation] ([binary_rn]), [bool_val], [sem_switch_arg] and [classify_fun];
    [eval_expr], [eval_lvalue] and [eval_exprlist] of [rx] ([eval_tags]) and
    [function_entry1] ([entry_tags]) hold in the renamed local environment [rn_env e].

    [tags_sim]: for every program [p] and [tp] whose definitions are [p]'s renamed by an
    injective [t] ([rfd] on functions, [rn] on variable types; same names, public list and
    main) and whose composite tables are in [cenv_rn t], a forward simulation of
    [Clight.semantics1 p] by [Clight.semantics1 tp], in lock step with the states [rst S].
    [check_tags_sim]: if the boolean [check_tags m p tp] holds, a forward simulation from [p]
    to [tp]; it composes [tags_sim] with [Skip.check_norm_sim], so renamed temporaries,
    [Sskip] and the grouping of sequences may differ as well. *)

From compcert Require Import Coqlib Maps Errors Integers AST Values Memory Globalenvs Ctypes Cop.
From compcert Require Import Smallstep Linking.
From compcert Require Clight.
Require Frontend.FrontendCompare Frontend.Temps Frontend.Skip Bridge.ClightEq.
Import ListNotations.

Section RN.
Variable t : ident -> ident.

Fixpoint rn (ty : type) : type :=
  match ty with
  | Tpointer a q => Tpointer (rn a) q
  | Tarray a n q => Tarray (rn a) n q
  | Tfunction args res cc => Tfunction (map rn args) (rn res) cc
  | Tstruct id q => Tstruct (t id) q
  | Tunion id q => Tunion (t id) q
  | _ => ty
  end.

Definition rn_member (m : member) : member :=
  match m with
  | Member_plain id ty => Member_plain id (rn ty)
  | _ => m
  end.

Definition rn_co (co co' : composite) : Prop :=
  co_su co' = co_su co /\ co_members co' = map rn_member (co_members co) /\
  co_attr co' = co_attr co /\ co_sizeof co' = co_sizeof co /\
  co_alignof co' = co_alignof co /\ co_rank co' = co_rank co.

Definition cenv_rn (ce ce' : composite_env) : Prop :=
  forall id, match ce ! id, ce' ! (t id) with
             | Some co, Some co' => rn_co co co'
             | None, None => True
             | _, _ => False
             end.

Lemma attr_rn ty : attr_of_type (rn ty) = attr_of_type ty.
Proof. destruct ty; reflexivity. Qed.

Lemma access_rn ty : access_mode (rn ty) = access_mode ty.
Proof. destruct ty; try destruct i; try destruct s; try destruct f; reflexivity. Qed.

Lemma volatile_rn ty : type_is_volatile (rn ty) = type_is_volatile ty.
Proof. unfold type_is_volatile. rewrite access_rn, attr_rn. reflexivity. Qed.

Lemma name_rn m : name_member (rn_member m) = name_member m.
Proof. destruct m; reflexivity. Qed.

Lemma padding_rn m : member_is_padding (rn_member m) = member_is_padding m.
Proof. destruct m; reflexivity. Qed.

Section CE.
Variables ce ce' : composite_env.
Hypothesis CE : cenv_rn ce ce'.

Ltac tag id := generalize (CE id); destruct (ce ! id), (ce' ! (t id)); intros H;
  try contradiction; try (destruct H as (?&?&?&?&?&?); congruence); reflexivity.

Lemma compl_rn ty : complete_type ce' (rn ty) = complete_type ce ty.
Proof. induction ty; cbn; auto; tag i. Qed.

Lemma sizeof_rn ty : sizeof ce' (rn ty) = sizeof ce ty.
Proof. induction ty; cbn; try rewrite IHty; auto; tag i. Qed.

Lemma alignof_rn ty : alignof ce' (rn ty) = alignof ce ty.
Proof. induction ty; cbn; try rewrite IHty; auto; tag i. Qed.

Lemma blockcopy_rn ty : alignof_blockcopy ce' (rn ty) = alignof_blockcopy ce ty.
Proof. induction ty; cbn; try rewrite IHty; auto; tag i. Qed.

Lemma next_field_rn pos m : next_field ce' pos (rn_member m) = next_field ce pos m.
Proof.
  destruct m; cbn; auto. unfold bitalignof, bitsizeof. rewrite sizeof_rn, alignof_rn; auto.
Qed.

Lemma layout_field_rn pos m : layout_field ce' pos (rn_member m) = layout_field ce pos m.
Proof. destruct m; cbn; auto. unfold bitalignof. rewrite alignof_rn; auto. Qed.

Lemma field_offset_rn id ms : field_offset ce' id (map rn_member ms) = field_offset ce id ms.
Proof.
  unfold field_offset. generalize 0. induction ms as [|m ms IH]; intros pos; cbn; auto.
  rewrite name_rn, layout_field_rn, next_field_rn, IH; auto.
Qed.

Lemma union_field_offset_rn id ms :
  union_field_offset ce' id (map rn_member ms) = union_field_offset ce id ms.
Proof. induction ms as [|m ms IH]; cbn; auto. rewrite name_rn, layout_field_rn, IH; auto. Qed.

Lemma rn_tint ty sz sg a : rn ty = Tint sz sg a -> ty = Tint sz sg a.
Proof. destruct ty; cbn; congruence. Qed.

Lemma load_rn ty sz sg pos w m a v :
  load_bitfield (rn ty) sz sg pos w m a v <-> load_bitfield ty sz sg pos w m a v.
Proof.
  split; intros H.
  - remember (rn ty) as ty' eqn:E. destruct H. symmetry in E. apply rn_tint in E. subst.
    econstructor; eauto.
  - destruct H. cbn. econstructor; eauto.
Qed.

Lemma store_rn ty sz sg pos w m a v m' v' :
  store_bitfield (rn ty) sz sg pos w m a v m' v' <-> store_bitfield ty sz sg pos w m a v m' v'.
Proof.
  split; intros H.
  - remember (rn ty) as ty' eqn:E. destruct H. symmetry in E. apply rn_tint in E. subst.
    econstructor; eauto.
  - destruct H. cbn. econstructor; eauto.
Qed.

Lemma deref_rn ty m b ofs bf v :
  Clight.deref_loc (rn ty) m b ofs bf v <-> Clight.deref_loc ty m b ofs bf v.
Proof.
  split; intros H; destruct H.
  - econstructor 1; [rewrite <- access_rn; eauto | eauto].
  - econstructor 2; rewrite <- access_rn; auto.
  - econstructor 3; rewrite <- access_rn; auto.
  - econstructor 4; apply load_rn; auto.
  - econstructor 1; [rewrite access_rn; eauto | eauto].
  - econstructor 2; rewrite access_rn; auto.
  - econstructor 3; rewrite access_rn; auto.
  - econstructor 4; apply load_rn; auto.
Qed.

Lemma assign_rn ty m b ofs bf v m' :
  Clight.assign_loc ce' (rn ty) m b ofs bf v m' <-> Clight.assign_loc ce ty m b ofs bf v m'.
Proof.
  split; intros H; destruct H.
  1-3: rewrite ?access_rn, ?sizeof_rn, ?blockcopy_rn in *.
  - econstructor 1; eauto.
  - econstructor 2; eauto.
  - econstructor 3; apply store_rn; eauto.
  - econstructor 1; [rewrite access_rn|]; eauto.
  - econstructor 2; rewrite ?access_rn, ?sizeof_rn, ?blockcopy_rn; eauto.
  - econstructor 3; apply store_rn; eauto.
Qed.

End CE.

Lemma field_type_rn id ms :
  field_type id (map rn_member ms) =
  match field_type id ms with OK ty => OK (rn ty) | Error e => Error e end.
Proof.
  induction ms as [|m ms IH]; cbn; auto. rewrite name_rn.
  destruct ident_eq; auto. destruct m; reflexivity.
Qed.

Definition rn_cast (c : classify_cast_cases) : classify_cast_cases :=
  match c with
  | cast_case_struct id1 id2 => cast_case_struct (t id1) (t id2)
  | cast_case_union id1 id2 => cast_case_union (t id1) (t id2)
  | _ => c
  end.

Lemma classify_cast_rn t1 t2 : classify_cast (rn t1) (rn t2) = rn_cast (classify_cast t1 t2).
Proof.
  destruct t2; destruct t1; try destruct i; try destruct i0; try destruct f; try destruct f0;
    reflexivity.
Qed.

Hypothesis INJ : forall x y, t x = t y -> x = y.

Lemma cast_rn v t1 t2 m : sem_cast v (rn t1) (rn t2) m = sem_cast v t1 t2 m.
Proof.
  unfold sem_cast. rewrite classify_cast_rn. destruct (classify_cast t1 t2); auto; cbn;
    destruct v; auto; destruct (ident_eq id1 id2), (ident_eq (t id1) (t id2)); subst;
    auto; try congruence; exfalso; auto.
Qed.

Lemma typeconv_rn ty : typeconv (rn ty) = rn (typeconv ty).
Proof. destruct ty; try destruct i; reflexivity. Qed.

Lemma basic_rn c : rn (binarith_type c) = binarith_type c.
Proof. destruct c; reflexivity. Qed.

Lemma classify_binarith_rn t1 t2 : classify_binarith (rn t1) (rn t2) = classify_binarith t1 t2.
Proof. destruct t1; destruct t2; reflexivity. Qed.

Lemma cast_basic v t1 c m :
  sem_cast v (rn t1) (binarith_type c) m = sem_cast v t1 (binarith_type c) m.
Proof. rewrite <- (cast_rn v t1 (binarith_type c)), basic_rn; reflexivity. Qed.

Lemma binarith_rn f1 f2 f3 f4 v1 t1 v2 t2 m :
  sem_binarith f1 f2 f3 f4 v1 (rn t1) v2 (rn t2) m = sem_binarith f1 f2 f3 f4 v1 t1 v2 t2 m.
Proof. unfold sem_binarith. rewrite classify_binarith_rn, !cast_basic. reflexivity. Qed.

Definition rn_add (c : classify_add_cases) : classify_add_cases :=
  match c with
  | add_case_pi ty si => add_case_pi (rn ty) si
  | add_case_pl ty => add_case_pl (rn ty)
  | add_case_ip si ty => add_case_ip si (rn ty)
  | add_case_lp ty => add_case_lp (rn ty)
  | add_default => add_default
  end.

Definition rn_sub (c : classify_sub_cases) : classify_sub_cases :=
  match c with
  | sub_case_pi ty si => sub_case_pi (rn ty) si
  | sub_case_pp ty => sub_case_pp (rn ty)
  | sub_case_pl ty => sub_case_pl (rn ty)
  | sub_default => sub_default
  end.

Lemma classify_add_rn t1 t2 : classify_add (rn t1) (rn t2) = rn_add (classify_add t1 t2).
Proof.
  unfold classify_add. rewrite !typeconv_rn.
  destruct (typeconv t1); destruct (typeconv t2); reflexivity.
Qed.

Lemma classify_sub_rn t1 t2 : classify_sub (rn t1) (rn t2) = rn_sub (classify_sub t1 t2).
Proof.
  unfold classify_sub. rewrite !typeconv_rn.
  destruct (typeconv t1); destruct (typeconv t2); reflexivity.
Qed.

Lemma classify_cmp_rn t1 t2 : classify_cmp (rn t1) (rn t2) = classify_cmp t1 t2.
Proof.
  unfold classify_cmp. rewrite !typeconv_rn.
  destruct (typeconv t1); destruct (typeconv t2); reflexivity.
Qed.

Lemma classify_shift_rn t1 t2 : classify_shift (rn t1) (rn t2) = classify_shift t1 t2.
Proof.
  unfold classify_shift. rewrite !typeconv_rn.
  destruct (typeconv t1); destruct (typeconv t2); reflexivity.
Qed.

Lemma switch_rn v ty : sem_switch_arg v (rn ty) = sem_switch_arg v ty.
Proof. destruct ty; reflexivity. Qed.

Lemma bool_rn v ty m : bool_val v (rn ty) m = bool_val v ty m.
Proof.
  unfold bool_val, classify_bool. destruct ty; try destruct i; try destruct f; reflexivity.
Qed.

Lemma classify_fun_rn ty :
  classify_fun (rn ty) =
  match classify_fun ty with
  | fun_case_f args res cc => fun_case_f (map rn args) (rn res) cc
  | fun_default => fun_default
  end.
Proof. destruct ty; try destruct ty; reflexivity. Qed.

Lemma unary_rn op v ty m : sem_unary_operation op v (rn ty) m = sem_unary_operation op v ty m.
Proof.
  destruct op; cbn [sem_unary_operation];
    unfold sem_notbool, sem_notint, sem_neg, sem_absfloat, classify_notint, classify_neg;
    rewrite ?bool_rn; destruct ty; try destruct i; try destruct f; reflexivity.
Qed.

Section BIN.
Variables ce ce' : composite_env.
Hypothesis CE : cenv_rn ce ce'.

Lemma binary_rn op v1 t1 v2 t2 m :
  sem_binary_operation ce' op v1 (rn t1) v2 (rn t2) m = sem_binary_operation ce op v1 t1 v2 t2 m.
Proof.
  destruct op; cbn [sem_binary_operation];
    unfold sem_add, sem_sub, sem_mul, sem_div, sem_mod, sem_and, sem_or, sem_xor, sem_shl,
      sem_shr, sem_shift, sem_cmp;
    rewrite ?classify_add_rn, ?classify_sub_rn, ?classify_cmp_rn, ?classify_shift_rn,
      ?binarith_rn; auto.
  - destruct (classify_add t1 t2); cbn [rn_add]; unfold sem_add_ptr_int, sem_add_ptr_long;
      rewrite ?(sizeof_rn _ _ CE), ?binarith_rn; reflexivity.
  - destruct (classify_sub t1 t2); cbn [rn_sub]; rewrite ?(sizeof_rn _ _ CE), ?binarith_rn;
      reflexivity.
Qed.

End BIN.

Fixpoint rx (a : Clight.expr) : Clight.expr :=
  match a with
  | Clight.Econst_int i ty => Clight.Econst_int i (rn ty)
  | Clight.Econst_float f ty => Clight.Econst_float f (rn ty)
  | Clight.Econst_single f ty => Clight.Econst_single f (rn ty)
  | Clight.Econst_long i ty => Clight.Econst_long i (rn ty)
  | Clight.Evar x ty => Clight.Evar x (rn ty)
  | Clight.Etempvar x ty => Clight.Etempvar x (rn ty)
  | Clight.Ederef a ty => Clight.Ederef (rx a) (rn ty)
  | Clight.Eaddrof a ty => Clight.Eaddrof (rx a) (rn ty)
  | Clight.Eunop op a ty => Clight.Eunop op (rx a) (rn ty)
  | Clight.Ebinop op a1 a2 ty => Clight.Ebinop op (rx a1) (rx a2) (rn ty)
  | Clight.Ecast a ty => Clight.Ecast (rx a) (rn ty)
  | Clight.Efield a f ty => Clight.Efield (rx a) f (rn ty)
  | Clight.Esizeof ty1 ty => Clight.Esizeof (rn ty1) (rn ty)
  | Clight.Ealignof ty1 ty => Clight.Ealignof (rn ty1) (rn ty)
  end.

Lemma typeof_rx a : Clight.typeof (rx a) = rn (Clight.typeof a).
Proof. destruct a; reflexivity. Qed.

Definition rn_env (e : Clight.env) : Clight.env :=
  PTree.map1 (fun bt => (fst bt, rn (snd bt))) e.

Lemma rn_env_get e x : (rn_env e) ! x = option_map (fun bt => (fst bt, rn (snd bt))) (e ! x).
Proof. apply PTree.gmap1. Qed.

Section EXPR.
Import Clight.
Variables ge ge' : genv.
Hypothesis SYM : forall x, Genv.find_symbol ge' x = Genv.find_symbol ge x.
Hypothesis CE : cenv_rn ge ge'.
Variables (e : env) (le : temp_env) (m : mem).

Lemma eval_tags :
  (forall a v, eval_expr ge e le m a v -> eval_expr ge' (rn_env e) le m (rx a) v) /\
  (forall a b ofs bf, eval_lvalue ge e le m a b ofs bf ->
                      eval_lvalue ge' (rn_env e) le m (rx a) b ofs bf).
Proof.
  apply eval_expr_lvalue_ind; intros; cbn [rx].
  - apply eval_Econst_int.
  - apply eval_Econst_float.
  - apply eval_Econst_single.
  - apply eval_Econst_long.
  - apply eval_Etempvar. assumption.
  - apply eval_Eaddrof. assumption.
  - eapply eval_Eunop. eassumption. rewrite typeof_rx, unary_rn. assumption.
  - eapply eval_Ebinop. eassumption. eassumption.
    rewrite !typeof_rx, (binary_rn _ _ CE). assumption.
  - eapply eval_Ecast. eassumption. rewrite typeof_rx, cast_rn. assumption.
  - rewrite <- (sizeof_rn _ _ CE). apply eval_Esizeof.
  - rewrite <- (alignof_rn _ _ CE). apply eval_Ealignof.
  - eapply eval_Elvalue. eassumption. rewrite typeof_rx. apply deref_rn. assumption.
  - apply eval_Evar_local. rewrite rn_env_get, H. reflexivity.
  - apply eval_Evar_global. rewrite rn_env_get, H. reflexivity. rewrite SYM. assumption.
  - apply eval_Ederef. assumption.
  - generalize (CE id). rewrite H2. destruct ((genv_cenv ge') ! (t id)) as [co'|] eqn:E;
      [|contradiction]. intros (_ & MS & _).
    eapply eval_Efield_struct. eassumption. rewrite typeof_rx, H1. reflexivity. eassumption.
    rewrite MS, (field_offset_rn _ _ CE). assumption.
  - generalize (CE id). rewrite H2. destruct ((genv_cenv ge') ! (t id)) as [co'|] eqn:E;
      [|contradiction]. intros (_ & MS & _).
    eapply eval_Efield_union. eassumption. rewrite typeof_rx, H1. reflexivity. eassumption.
    rewrite MS, (union_field_offset_rn _ _ CE). assumption.
Qed.

Lemma eval_exprlist_tags al tys vs :
  eval_exprlist ge e le m al tys vs ->
  eval_exprlist ge' (rn_env e) le m (map rx al) (map rn tys) vs.
Proof.
  induction 1; cbn [map].
  - constructor.
  - econstructor. apply (proj1 eval_tags); eassumption.
    rewrite typeof_rx, cast_rn; eassumption. assumption.
Qed.

End EXPR.

(** * Statements, functions, continuations and states *)

Section ST.
Import Clight.

Fixpoint rs (s : statement) : statement :=
  match s with
  | Sskip => Sskip
  | Sassign a1 a2 => Sassign (rx a1) (rx a2)
  | Sset x a => Sset x (rx a)
  | Scall o a al => Scall o (rx a) (map rx al)
  | Sbuiltin o ef tys al => Sbuiltin o ef (map rn tys) (map rx al)
  | Ssequence s1 s2 => Ssequence (rs s1) (rs s2)
  | Sifthenelse a s1 s2 => Sifthenelse (rx a) (rs s1) (rs s2)
  | Sloop s1 s2 => Sloop (rs s1) (rs s2)
  | Sbreak => Sbreak
  | Scontinue => Scontinue
  | Sreturn o => Sreturn (option_map rx o)
  | Sswitch a ls => Sswitch (rx a) (rls ls)
  | Slabel l s => Slabel l (rs s)
  | Sgoto l => Sgoto l
  end
with rls (ls : labeled_statements) : labeled_statements :=
  match ls with
  | LSnil => LSnil
  | LScons c s ls => LScons c (rs s) (rls ls)
  end.

Definition rv (xt : ident * type) : ident * type := (fst xt, rn (snd xt)).

Definition rf (f : function) : function :=
  mkfunction (rn (fn_return f)) (fn_callconv f) (map rv (fn_params f)) (map rv (fn_vars f))
    (map rv (fn_temps f)) (rs (fn_body f)).

Definition rfd (fd : fundef) : fundef :=
  match fd with
  | Internal f => Internal (rf f)
  | External ef targs tres cc => External ef (map rn targs) (rn tres) cc
  end.

Fixpoint rk (k : cont) : cont :=
  match k with
  | Kstop => Kstop
  | Kseq s k => Kseq (rs s) (rk k)
  | Kloop1 s1 s2 k => Kloop1 (rs s1) (rs s2) (rk k)
  | Kloop2 s1 s2 k => Kloop2 (rs s1) (rs s2) (rk k)
  | Kswitch k => Kswitch (rk k)
  | Kcall o f e le k => Kcall o (rf f) (rn_env e) le (rk k)
  end.

Definition rst (S : state) : state :=
  match S with
  | State f s k e le m => State (rf f) (rs s) (rk k) (rn_env e) le m
  | Callstate fd args k m => Callstate (rfd fd) args (rk k) m
  | Returnstate v k m => Returnstate v (rk k) m
  end.

Lemma call_cont_rk k : call_cont (rk k) = rk (call_cont k).
Proof. induction k; cbn; auto. Qed.

Lemma is_call_rk k : is_call_cont k -> is_call_cont (rk k).
Proof. destruct k; cbn; auto. Qed.

Lemma seq_of_rls ls : seq_of_labeled_statement (rls ls) = rs (seq_of_labeled_statement ls).
Proof. induction ls; cbn; congruence. Qed.

Lemma select_rls n ls : select_switch n (rls ls) = rls (select_switch n ls).
Proof.
  assert (D : forall ls, select_switch_default (rls ls) = rls (select_switch_default ls)).
  { induction ls0 as [|[c|] s ls0 IH]; cbn; auto. }
  assert (C : forall ls, select_switch_case n (rls ls) = option_map rls (select_switch_case n ls)).
  { induction ls0 as [|[c|] s ls0 IH]; cbn; auto. destruct zeq; auto. }
  unfold select_switch. rewrite C. destruct (select_switch_case n ls); cbn; auto.
Qed.

Lemma find_label_rs lbl :
  (forall s k, find_label lbl (rs s) (rk k) =
     option_map (fun sk => (rs (fst sk), rk (snd sk))) (find_label lbl s k)) /\
  (forall ls k, find_label_ls lbl (rls ls) (rk k) =
     option_map (fun sk => (rs (fst sk), rk (snd sk))) (find_label_ls lbl ls k)).
Proof.
  apply Frontend.Temps.stmt_ls_ind; intros; cbn [rs rls find_label find_label_ls]; auto.
  - change (Kseq (rs s0) (rk k)) with (rk (Kseq s0 k)). rewrite H.
    destruct (find_label lbl s (Kseq s0 k)); cbn; auto.
  - rewrite H. destruct (find_label lbl s k); cbn; auto.
  - change (Kloop1 (rs s) (rs s0) (rk k)) with (rk (Kloop1 s s0 k)).
    change (Kloop2 (rs s) (rs s0) (rk k)) with (rk (Kloop2 s s0 k)).
    rewrite H, H0. destruct (find_label lbl s (Kloop1 s s0 k)); cbn; auto.
  - change (Kswitch (rk k)) with (rk (Kswitch k)). apply H.
  - destruct ident_eq; auto.
  - rewrite seq_of_rls. change (Kseq (rs (seq_of_labeled_statement l)) (rk k))
      with (rk (Kseq (seq_of_labeled_statement l) k)). rewrite H.
    destruct (find_label lbl s (Kseq (seq_of_labeled_statement l) k)); cbn; auto.
Qed.

Lemma params_rv l : type_of_params (map rv l) = map rn (type_of_params l).
Proof. unfold type_of_params. rewrite !map_map. reflexivity. Qed.

Lemma type_of_rfd fd : type_of_fundef (rfd fd) = rn (type_of_fundef fd).
Proof. destruct fd; cbn; [unfold type_of_function; cbn; rewrite params_rv|]; reflexivity. Qed.

Lemma undef_rv l : create_undef_temps (map rv l) = create_undef_temps l.
Proof.
  induction l as [|[x ty] l IH]; cbn [map create_undef_temps rv fst snd]; [reflexivity|].
  rewrite IH; reflexivity.
Qed.

Lemma names_rv l : var_names (map rv l) = var_names l.
Proof. unfold var_names. rewrite map_map. reflexivity. Qed.

Lemma rn_env_set e x b ty : rn_env (PTree.set x (b, ty) e) = PTree.set x (b, rn ty) (rn_env e).
Proof.
  apply PTree.extensionality. intros y. rewrite rn_env_get, !PTree.gsspec, rn_env_get.
  destruct peq; reflexivity.
Qed.

Lemma rn_env_empty : rn_env empty_env = empty_env.
Proof. apply PTree.extensionality. intros y. rewrite rn_env_get, !PTree.gempty. reflexivity. Qed.

Section ENTRY.
Variables ge ge' : genv.
Hypothesis CE : cenv_rn ge ge'.

Lemma alloc_tags e m vars e' m' :
  alloc_variables ge e m vars e' m' ->
  alloc_variables ge' (rn_env e) m (map rv vars) (rn_env e') m'.
Proof.
  induction 1; cbn [map rv fst snd]; econstructor; cbn [fst snd].
  - rewrite (sizeof_rn _ _ CE). eassumption.
  - rewrite <- rn_env_set. assumption.
Qed.

Lemma bind_tags e m ps vs m' :
  bind_parameters ge e m ps vs m' -> bind_parameters ge' (rn_env e) m (map rv ps) vs m'.
Proof.
  induction 1; cbn [map rv fst snd]; econstructor.
  - cbn [fst snd]. rewrite rn_env_get, H. reflexivity.
  - cbn [snd]. apply (assign_rn _ _ CE). eassumption.
  - assumption.
Qed.

Lemma blocks_tags e : blocks_of_env ge' (rn_env e) = blocks_of_env ge e.
Proof.
  unfold blocks_of_env.
  assert (L : list_forall2 (fun a b => fst a = fst b /\ snd a = (fst (snd b), rn (snd (snd b))))
                (PTree.elements (rn_env e)) (PTree.elements e)).
  { apply (PTree.elements_canonical_order' (R := fun x y => x = (fst y, rn (snd y)))).
    intros i. rewrite rn_env_get.
    destruct (e ! i) as [[b ty]|]; constructor; reflexivity. }
  induction L as [|a al b bl [A B] L IH]; cbn; auto.
  destruct a as [x1 [b1 ty1]], b as [x2 [b2 ty2]]; cbn in A, B |- *.
  inversion B; subst. rewrite IH. unfold block_of_binding; cbn.
  rewrite (sizeof_rn _ _ CE). reflexivity.
Qed.

Lemma entry_tags f vs m e le m' :
  function_entry1 ge f vs m e le m' -> function_entry1 ge' (rf f) vs m (rn_env e) le m'.
Proof.
  intros [m1 NR AL BP LE]. econstructor; cbn [rf fn_params fn_vars fn_temps].
  - rewrite !names_rv. exact NR.
  - rewrite <- map_app, <- rn_env_empty. apply alloc_tags. exact AL.
  - apply bind_tags. exact BP.
  - rewrite undef_rv. exact LE.
Qed.

End ENTRY.

End ST.

(** * The simulation *)

Definition match_tags (p tp : Clight.program) : Prop :=
  match_program (fun _ f tf => tf = rfd f) (fun ty ty' => ty' = rn ty)
    (program_of_program p) (program_of_program tp) /\
  cenv_rn (prog_comp_env p) (prog_comp_env tp).

Section SIM.
Import Clight.
Variables p tp : program.
Hypothesis TR : match_tags p tp.

Let ge := globalenv p.
Let tge := globalenv tp.

Let SYM : forall x, Genv.find_symbol tge x = Genv.find_symbol ge x.
Proof. exact (Genv.find_symbol_match (proj1 TR)). Qed.

Let CE : cenv_rn ge tge.
Proof. exact (proj2 TR). Qed.

Let funct : forall v fd, Genv.find_funct ge v = Some fd -> Genv.find_funct tge v = Some (rfd fd).
Proof.
  intros v fd H. destruct (Genv.find_funct_match (proj1 TR) _ H) as (cu & tfd & A & B & _).
  subst. exact A.
Qed.

Ltac ev := first
  [ apply (proj1 (eval_tags _ _ SYM CE _ _ _)); eassumption
  | apply (proj2 (eval_tags _ _ SYM CE _ _ _)); eassumption
  | apply (eval_exprlist_tags _ _ SYM CE _ _ _); eassumption ].

Ltac ext := eapply (Temps.ext_match _ _ _ _ _ (proj1 TR)); eassumption.

Lemma step_tags S tr S' : step1 ge S tr S' -> step1 tge (rst S) tr (rst S').
Proof.
  destruct 1; cbn [rst rs rk option_map].
  - eapply step_assign; try ev. rewrite !typeof_rx, cast_rn; eassumption.
    rewrite typeof_rx. apply (assign_rn _ _ CE). eassumption.
  - apply step_set. ev.
  - eapply step_call; try ev.
    + rewrite typeof_rx, classify_fun_rn, H. reflexivity.
    + apply funct. eassumption.
    + rewrite type_of_rfd, H3. reflexivity.
  - eapply step_builtin; try ev. ext.
  - apply step_seq.
  - apply step_skip_seq.
  - apply step_continue_seq.
  - apply step_break_seq.
  - replace (rs (if b then s1 else s2)) with (if b then rs s1 else rs s2) by (destruct b; auto).
    eapply step_ifthenelse; try ev. rewrite typeof_rx, bool_rn. eassumption.
  - apply step_loop.
  - apply step_skip_or_continue_loop1. destruct H; subst; auto.
  - apply step_break_loop1.
  - apply step_skip_loop2.
  - apply step_break_loop2.
  - rewrite <- call_cont_rk. apply step_return_0. rewrite (blocks_tags _ _ CE). assumption.
  - rewrite <- call_cont_rk. eapply step_return_1; try ev.
    + cbn [rf fn_return]. rewrite typeof_rx, cast_rn. eassumption.
    + rewrite (blocks_tags _ _ CE). assumption.
  - apply step_skip_call. apply is_call_rk. assumption. rewrite (blocks_tags _ _ CE). assumption.
  - rewrite <- seq_of_rls, <- select_rls. eapply step_switch; try ev.
    rewrite typeof_rx, switch_rn. assumption.
  - apply step_skip_break_switch. destruct H; subst; auto.
  - apply step_continue_switch.
  - apply step_label.
  - apply step_goto. cbn [rf fn_body]. rewrite call_cont_rk, (proj1 (find_label_rs lbl)), H.
    reflexivity.
  - apply step_internal_function. apply (entry_tags _ _ CE). assumption.
  - apply step_external_function. ext.
  - apply step_returnstate.
Qed.

Theorem tags_sim : forward_simulation (semantics1 p) (semantics1 tp).
Proof.
  apply forward_simulation_step with (match_states := fun S S' => S' = rst S).
  - intros id. exact (proj1 (proj2 (Genv.senv_match (proj1 TR))) id).
  - intros S H. inv H. exists (Callstate (rfd f) nil Kstop m0). split; [|reflexivity].
    destruct (Genv.find_funct_ptr_match (proj1 TR) _ H2) as (cu & tf & A & B & _). subst.
    econstructor.
    + apply (Genv.init_mem_match (proj1 TR)). assumption.
    + rewrite (Genv.find_symbol_match (proj1 TR)).
      replace (prog_main tp) with (prog_main p)
        by (symmetry; exact (match_program_main (proj1 TR))).
      eassumption.
    + exact A.
    + rewrite type_of_rfd, H3. reflexivity.
  - intros S S' r M H. subst. inv H. constructor.
  - intros S tr S1 H S' M. subst. exists (rst S1). split; [apply step_tags; exact H|reflexivity].
Qed.

End SIM.

End RN.

(** * The check, and its soundness for all programs

    [check_tags m p tp]: the renaming [tmap m n] is [m] (a list of pairs [(tag of p, tag of
    tp)]) on its domain and [x + n] elsewhere, for [n] above every tag of [m] and every tag
    of [tp]'s composite table, so it is injective when the second components of [m] are
    distinct; [check_cenv] decides [cenv_rn] for it; then [Skip.check_norm] compares
    [retag], which is [p] with its definitions renamed and [tp]'s composite table, with
    [tp].  [check_tags_sim]: [tags_sim] composed with [Skip.check_norm_sim]. *)

Fixpoint look (m : list (ident * ident)) (x : ident) : option ident :=
  match m with
  | [] => None
  | (a, b) :: m => if peq x a then Some b else look m x
  end.

Definition tmap (m : list (ident * ident)) (n x : ident) : ident :=
  match look m x with Some y => y | None => (x + n)%positive end.

Definition bound (m : list (ident * ident)) (ce : composite_env) : positive :=
  Pos.succ (fold_right Pos.max 1%positive (map snd m ++ map fst (PTree.elements ce))).

Definition rn_co_b (t : ident -> ident) (co co' : composite) : bool :=
  ClightEq.dec_b FrontendCompare.su_eq (co_su co') (co_su co) &&
  FrontendCompare.list_b (ClightEq.dec_b ClightEq.member_eq) (co_members co')
    (map (rn_member t) (co_members co)) &&
  FrontendCompare.attr_b (co_attr co') (co_attr co) && Z.eqb (co_sizeof co') (co_sizeof co) &&
  Z.eqb (co_alignof co') (co_alignof co) && Nat.eqb (co_rank co') (co_rank co).

Definition check_cenv (m : list (ident * ident)) (ce ce' : composite_env) : bool :=
  let t := tmap m (bound m ce') in
  proj_sumbool (list_norepet_dec peq (map snd m)) &&
  forallb (fun ic => match ce' ! (t (fst ic)) with
                     | Some co' => rn_co_b t (snd ic) co'
                     | None => false
                     end) (PTree.elements ce) &&
  forallb (fun xy => match ce ! (fst xy), ce' ! (snd xy) with
                     | None, Some _ => false
                     | _, _ => true
                     end) m.

Definition rg (t : ident -> ident) (g : globdef Clight.fundef type) : globdef Clight.fundef type :=
  match g with
  | Gfun fd => Gfun (rfd t fd)
  | Gvar v => Gvar (mkglobvar (rn t (gvar_info v)) (gvar_init v) (gvar_readonly v) (gvar_volatile v))
  end.

Definition retag (t : ident -> ident) (p tp : Clight.program) : Clight.program := {|
  prog_defs := map (fun d => (fst d, rg t (snd d))) (prog_defs p);
  prog_public := prog_public p;
  prog_main := prog_main p;
  prog_types := prog_types tp;
  prog_comp_env := prog_comp_env tp;
  prog_comp_env_eq := prog_comp_env_eq tp |}.

Definition check_tags (m : list (ident * ident)) (p tp : Clight.program) : bool :=
  check_cenv m (prog_comp_env p) (prog_comp_env tp) &&
  Skip.check_norm (retag (tmap m (bound m (prog_comp_env tp))) p tp) tp.

Lemma look_in m x y : look m x = Some y -> In (x, y) m.
Proof.
  induction m as [|[a b] m IH]; cbn; [discriminate|].
  destruct (peq x a) as [<-|_]; intros H; [injection H as <-; left; reflexivity|right; auto].
Qed.

Lemma max_in l y : In y l -> Pos.le y (fold_right Pos.max 1%positive l).
Proof.
  induction l as [|a l IH]; cbn; [tauto|]. intros [<-|H]; [apply Pos.le_max_l|].
  eapply Pos.le_trans; [exact (IH H)|apply Pos.le_max_r].
Qed.

Lemma bound_snd m ce y : In y (map snd m) -> Pos.lt y (bound m ce).
Proof. intros H. apply Pos.lt_succ_r, max_in, in_or_app. left. exact H. Qed.

Lemma bound_key m ce k co : ce ! k = Some co -> Pos.lt k (bound m ce).
Proof.
  intros H. apply Pos.lt_succ_r, max_in, in_or_app. right.
  exact (in_map fst _ _ (PTree.elements_correct _ _ H)).
Qed.

Lemma norepet_snd (m : list (ident * ident)) a a' b :
  list_norepet (map snd m) -> In (a, b) m -> In (a', b) m -> a = a'.
Proof.
  induction m as [|[x y] m IH]; cbn; [tauto|]. intros N A B. inv N.
  destruct A as [A|A], B as [B|B].
  - congruence.
  - inv A. apply (in_map snd) in B. contradiction.
  - inv B. apply (in_map snd) in A. contradiction.
  - eauto.
Qed.

Lemma tmap_inj m n : list_norepet (map snd m) -> (forall y, In y (map snd m) -> Pos.lt y n) ->
  forall x x', tmap m n x = tmap m n x' -> x = x'.
Proof.
  intros N B x x'. unfold tmap.
  destruct (look m x) as [y|] eqn:L, (look m x') as [y'|] eqn:L'; intros E; subst.
  - apply look_in in L, L'. eapply norepet_snd; eauto.
  - apply look_in in L. specialize (B _ (in_map snd _ _ L)). cbn in B. lia.
  - apply look_in in L'. specialize (B _ (in_map snd _ _ L')). cbn in B. lia.
  - lia.
Qed.

Lemma rn_co_b_sound t co co' : rn_co_b t co co' = true -> rn_co t co co'.
Proof.
  unfold rn_co_b, rn_co. intros H. repeat (apply andb_prop in H; destruct H as [H ?]).
  repeat match goal with
  | H : ClightEq.dec_b FrontendCompare.su_eq _ _ = true |- _ => apply ClightEq.dec_b_ok in H
  | H : FrontendCompare.attr_b _ _ = true |- _ => apply ClightEq.dec_b_ok in H
  | H : FrontendCompare.list_b _ _ _ = true |- _ =>
      apply (Temps.list_b_eq _ _ (ClightEq.dec_b_ok _ ClightEq.member_eq)) in H
  | H : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H
  | H : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in H
  end.
  repeat split; assumption.
Qed.

Lemma check_cenv_sound m ce ce' : check_cenv m ce ce' = true ->
  (forall x y, tmap m (bound m ce') x = tmap m (bound m ce') y -> x = y) /\
  cenv_rn (tmap m (bound m ce')) ce ce'.
Proof.
  unfold check_cenv. cbv zeta. intros H.
  apply andb_prop in H as [H M]. apply andb_prop in H as [N C].
  destruct (list_norepet_dec peq (map snd m)) as [N'|]; [clear N|discriminate].
  rewrite forallb_forall in C, M. split.
  - apply tmap_inj; [exact N'|]. intros y Y. apply bound_snd. exact Y.
  - intros id. destruct (ce ! id) as [co|] eqn:E.
    + specialize (C _ (PTree.elements_correct _ _ E)). cbn [fst snd] in C.
      destruct (ce' ! (tmap m (bound m ce') id)) as [co'|];
        [apply rn_co_b_sound; exact C|discriminate].
    + unfold tmap. destruct (look m id) as [y|] eqn:L.
      * specialize (M _ (look_in _ _ _ L)). cbn [fst snd] in M. rewrite E in M.
        destruct (ce' ! y); [discriminate|exact I].
      * destruct (ce' ! (id + bound m ce')%positive) as [co'|] eqn:F; [|exact I].
        apply (bound_key m) in F. lia.
Qed.

Lemma match_retag t p tp :
  match_program (fun _ f tf => tf = rfd t f) (fun ty ty' => ty' = rn t ty)
    (program_of_program p) (program_of_program (retag t p tp)).
Proof.
  split; [|split; reflexivity]. cbn.
  induction (prog_defs p) as [|[id g] l IH]; constructor; [|exact IH].
  split; [reflexivity|]. cbn. destruct g as [fd|[i init ro vo]].
  - eapply match_globdef_fun; [apply linkorder_refl|reflexivity].
  - apply match_globdef_var. constructor. reflexivity.
Qed.

Theorem check_tags_sim : forall m p tp, check_tags m p tp = true ->
  forward_simulation (Clight.semantics1 p) (Clight.semantics1 tp).
Proof.
  intros m p tp H. apply andb_prop in H as [C N].
  destruct (check_cenv_sound _ _ _ C) as [I R].
  eapply compose_forward_simulations; [|exact (Skip.check_norm_sim _ _ N)].
  exact (tags_sim _ I p _ (conj (match_retag _ p tp) R)).
Qed.

Print Assumptions check_tags_sim.
