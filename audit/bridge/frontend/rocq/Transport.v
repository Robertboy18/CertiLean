(* Copyright (c) 2026 Robert Joseph George. All rights reserved.
   SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
   Authors: Robert Joseph George *)

(** T3, the run-transport form.

    A forward simulation of ours by the export would need
    [InjectCall.ext_inject] and [Events.symbols_inject], hence equal public symbols, which the
    five modules do not have.  This file proves another form instead: one
    terminating run of a program [p] becomes a run of a program [q] through a memory
    injection, for every pair [p], [q], when the run passes no external call (no [Callstate]
    of an [External] function and no [Sbuiltin]).  Such a run has the empty trace, so neither
    an external-call property nor a condition on public symbols is used.

    The invariant on source states: a set [S] of names (a boolean function) that is closed in
    [p] (every global that the body of a function of [S] names, outside its parameters and
    local variables, is in [S], and so is every [Init_addrof] of a variable of [S]), whose
    definitions are the same in [q], and that contains [main].  A global block of [p] whose
    name is in [S] goes to the block of the same name in [q], at displacement 0, whatever the
    order of the globals; the other global blocks of [p] are not mapped, and the run never
    names them.  The composite environments are equal.

    The results: [step_match] (one step of [p] from a state that is not an external call is
    a step of [q], with the same trace, between related states), [init_inject] (the initial
    memories of [p] and [q] are related by the injection [j0] of the names of [S]), and
    [run_transport] (the run itself, for every [p] and [q] and every such [S]), and
    [run_transport_all] (when no function of [S] is external and none runs a builtin: every
    terminating run of [p], with no condition on the run).
    With external calls (L2, L4): [step_adm] is [step_match] at a state whose external call or builtin
    meets [ext_sim] (the call in [p]'s environment is a call in [q]'s at injected arguments,
    with no condition on public symbols); [ext_sim_kind] gives [ext_sim] from a contract kind
    [K] with an upper bound ([Internalize.ext_meets]), a lower bound ([ext_allows], the form of
    a field of [LeanRuntimeContracts]) and [kind_inj], proved once per kind ([readonly_inj],
    [alloc_init_inj], by [Mem.alloc_parallel_inject], [empty_inj], with [kind_inj_iff] and
    [kind_inj_ex] for the same outcomes in another form; [ctor_store_inj], by
    [Mem.storev_mapped_inject], for [ctor_store_sem], the store of [lean_ctor_set]); [ext_sim_rows] lifts it to every table
    of rows; [run_transport_adm] is the run at every flag whose externals meet [ext_sim], with
    the empty trace when they are [silent] ([silent_rows] at rows of silent kinds), and
    [run_transport_all] is its corollary at empty flags.
    [TransportCheck.v] discharges the conditions on [S] from [Inject.v]'s checker.
    [SimplLocalsproof] (a CompCert file under a non-commercial license) is only Required, as
    a compiled library, for [deref_loc_inject] and [alloc_variables_nextblock]; no text of
    any CompCert file is copied here. *)

From compcert Require Import Coqlib Maps Integers Values Memory Memdata Globalenvs Events.
From compcert Require Import Smallstep AST Ctypes Cop Clight.
From compcert Require SimplLocalsproof.
From Bridge Require LeanRuntimeContracts.
From Frontend Require Internalize Globals.
Import ListNotations.

(** Every outcome of the contract [K] is a call of [ef] in [ge]: a lower bound on [ef]'s
    semantics, the form of each field of the contract records ([LeanRuntimeContracts]), the
    converse of [Internalize.ext_meets]. *)
Definition ext_allows (K : Internalize.contract) (ef : external_function) (ge : genv) : Prop :=
  forall vargs m t v m', K vargs m t v m' -> external_call ef ge vargs m t v m'.

(** A kind is silent when each of its outcomes, in every symbol environment, has the empty
    trace. *)
Definition kind_E0 (K : extcall_sem) : Prop :=
  forall se vargs m t v m', K se vargs m t v m' -> t = E0.

Lemma readonly_E0 : forall f, kind_E0 (LeanRuntimeContracts.readonly_sem f).
Proof. intros f se vargs m t v m' K; inversion K; auto. Qed.

Lemma alloc_init_E0 : forall spec, kind_E0 (LeanRuntimeContracts.alloc_init_sem spec).
Proof. intros spec se vargs m t v m' K; inversion K; auto. Qed.

(** A table of two rows, one per kind: [lean_alloc_ctor] at [alloc_init_sem ctor_spec] and
    [lean_box_uint32] at [readonly_sem box_uint32_result] (compose/Satisfiable.v proves both
    rows' [row_ok] at a concrete external semantics, LeanRuntimeHelpers.v's model, at every
    pair of programs). *)
Definition alloc_box_rows : list (external_function * extcall_sem) :=
  [(EF_external "lean_alloc_ctor"%string LeanRuntimeContracts.sig_alloc_ctor,
    LeanRuntimeContracts.alloc_init_sem LeanRuntimeContracts.ctor_spec);
   (EF_external "lean_box_uint32"%string LeanRuntimeContracts.sig_box_uint32,
    LeanRuntimeContracts.readonly_sem LeanRuntimeContracts.box_uint32_result)].

(** The outcomes of [lean_ctor_set(o, i, v)] as its body has them: the store
    of [v] at field [i] of [o] ([LeanRuntimeContracts.field_offset]), with the empty trace and
    no result, in every symbol environment.  lean.h's [static inline] body
    ([*(lean_ctor_obj_cptr(o) + i) = v], lean.h:860) assigns through a pointer to a type that
    is not volatile, and Clight's [assign_loc] stores such a value by [Mem.storev] whatever the
    block.  The model's [LeanRuntimeContracts.ctor_set_sem] is CompCert's [volatile_store_sem]
    at the field instead, which at a volatile block of one program's environment has an event
    that another program's environment need not allow, so no kind meets [row_ok] (below) at
    every pair of programs at that model. *)
Definition ctor_store_sem : extcall_sem := fun _ vargs m t v m' =>
  exists b o i x, vargs = Vptr b o :: Vint i :: x :: nil /\
    Mem.storev Mptr m (Vptr b (Ptrofs.add o (LeanRuntimeContracts.field_offset i))) x = Some m' /\
    t = E0 /\ v = Vundef.

(** The table of the three helpers that the translation of wrapOf's field entry calls
    (FrontendTable.v's [wrapof_A]): [alloc_box_rows] and [lean_ctor_set] at [ctor_store_sem]
    (compose/FrontendTable.v's [helper_rows_satisfiable] proves the three rows' [row_ok] at
    one external semantics with [extcall_properties], at every pair of programs). *)
Definition helper_rows : list (external_function * extcall_sem) :=
  alloc_box_rows ++
  [(EF_external "lean_ctor_set"%string LeanRuntimeContracts.sig_ctor_set, ctor_store_sem)].

Lemma box_uint32_inject : forall j args m v m' args',
  LeanRuntimeContracts.box_uint32_result args m = Some v -> Mem.inject j m m' ->
  Val.inject_list j args args' ->
  exists v', LeanRuntimeContracts.box_uint32_result args' m' = Some v' /\ Val.inject j v v'.
Proof.
  intros j args m v m' args' F MI L. unfold LeanRuntimeContracts.box_uint32_result in *.
  destruct args as [|[] [|]]; simpl in F; try discriminate. inversion F; subst.
  inversion L; subst. match goal with V : Val.inject _ (Vint _) _ |- _ => inversion V; subst end.
  match goal with L' : Val.inject_list _ nil _ |- _ => inversion L'; subst end.
  eexists; split; [reflexivity | constructor].
Qed.

Lemma no_args_inject : forall j args m v m' args',
  LeanRuntimeContracts.no_args_result args m = Some v -> Mem.inject j m m' ->
  Val.inject_list j args args' ->
  exists v', LeanRuntimeContracts.no_args_result args' m' = Some v' /\ Val.inject j v v'.
Proof.
  intros j args m v m' args' F MI L. unfold LeanRuntimeContracts.no_args_result in *.
  destruct args; simpl in F; try discriminate. inversion F; subst. inversion L; subst.
  eexists; split; [reflexivity | constructor].
Qed.

(** The empty kind ([LeanRuntimeContracts.empty_sem], a call that does not return) has no
    outcome, so every external allows it, in every environment. *)
Lemma empty_allows : forall ef (ge : genv), ext_allows (LeanRuntimeContracts.empty_sem ge) ef ge.
Proof. intros ef ge vargs m t v m' O. exact (False_ind _ O). Qed.

(** * Names that a statement uses *)

(** Two flags, predicates on external functions, the same for the whole file: [BOK ef] is what
    an [Sbuiltin] statement of [ef] must meet, and [XOK ef] what an [External ef] function in
    the set [S] below must meet.  [run_transport] holds at every value of the flags, and
    [TransportCheck] uses it at [fun _ => True] (both allowed: the run itself passes neither).
    At [fun _ => False] the flags exclude both from every function of [S], and then every run
    is one without external calls ([run_transport_all]); at a table [A] of admitted externals,
    every run calls only externals of [A] ([match_ax], [run_transport_adm]). *)
Section FLAGS.

Variables BOK XOK : external_function -> Prop.

Fixpoint expr_ok (P : ident -> Prop) (a : expr) : Prop :=
  match a with
  | Evar x _ => P x
  | Ederef b _ | Eaddrof b _ | Eunop _ b _ | Ecast b _ | Efield b _ _ => expr_ok P b
  | Ebinop _ b c _ => expr_ok P b /\ expr_ok P c
  | _ => True
  end.

Fixpoint exprs_ok (P : ident -> Prop) (l : list expr) : Prop :=
  match l with
  | nil => True
  | a :: l' => expr_ok P a /\ exprs_ok P l'
  end.

Fixpoint stmt_ok (P : ident -> Prop) (s : statement) : Prop :=
  match s with
  | Sassign a b => expr_ok P a /\ expr_ok P b
  | Sset _ a => expr_ok P a
  | Scall _ a al => expr_ok P a /\ exprs_ok P al
  | Sbuiltin _ ef _ al => BOK ef /\ exprs_ok P al
  | Ssequence s1 s2 | Sloop s1 s2 => stmt_ok P s1 /\ stmt_ok P s2
  | Sifthenelse a s1 s2 => expr_ok P a /\ stmt_ok P s1 /\ stmt_ok P s2
  | Sreturn (Some a) => expr_ok P a
  | Sswitch a ls => expr_ok P a /\ lstmt_ok P ls
  | Slabel _ s1 => stmt_ok P s1
  | _ => True
  end
with lstmt_ok (P : ident -> Prop) (ls : labeled_statements) : Prop :=
  match ls with
  | LSnil => True
  | LScons _ s ls' => stmt_ok P s /\ lstmt_ok P ls'
  end.

Scheme stmt_ind2 := Induction for statement Sort Prop
  with lstmt_ind2 := Induction for labeled_statements Sort Prop.
Combined Scheme stmt_lstmt_ind from stmt_ind2, lstmt_ind2.

Lemma expr_ok_mono : forall (P P' : ident -> Prop), (forall x, P x -> P' x) ->
  forall a, expr_ok P a -> expr_ok P' a.
Proof. intros P P' H; induction a; simpl; intuition. Qed.

Lemma exprs_ok_mono : forall (P P' : ident -> Prop), (forall x, P x -> P' x) ->
  forall l, exprs_ok P l -> exprs_ok P' l.
Proof. intros P P' H; induction l; simpl; intuition; eapply expr_ok_mono; eauto. Qed.

Lemma stmt_ok_mono : forall (P P' : ident -> Prop), (forall x, P x -> P' x) ->
  (forall s, stmt_ok P s -> stmt_ok P' s) /\ (forall ls, lstmt_ok P ls -> lstmt_ok P' ls).
Proof.
  intros P P' H; apply stmt_lstmt_ind; simpl; intros; auto;
    repeat match goal with
           | [ o : option expr |- _ ] => destruct o
           | [ h : _ /\ _ |- _ ] => destruct h
           end;
    repeat split; auto; try (eapply expr_ok_mono; eauto); try (eapply exprs_ok_mono; eauto).
Qed.

Lemma seq_of_ls_ok : forall P ls, lstmt_ok P ls -> stmt_ok P (seq_of_labeled_statement ls).
Proof. induction ls; simpl; intuition. Qed.

Lemma select_switch_ok : forall P n ls, lstmt_ok P ls -> lstmt_ok P (select_switch n ls).
Proof.
  intros P n ls OK. unfold select_switch.
  assert (D : forall l, lstmt_ok P l -> lstmt_ok P (select_switch_default l)).
  { induction l; simpl; intuition. destruct o; simpl; auto. }
  assert (C : forall l l', lstmt_ok P l -> select_switch_case n l = Some l' -> lstmt_ok P l').
  { induction l; simpl; intros; try discriminate. destruct o.
    - destruct (zeq z n); [inv H0; simpl; auto | intuition].
    - intuition. }
  destruct (select_switch_case n ls) eqn:E; eauto.
Qed.

Lemma option_rel_mono : forall {A B} (R R' : A -> B -> Prop) x y,
  (forall a b, R a b -> R' a b) -> option_rel R x y -> option_rel R' x y.
Proof. intros A B R R' x y H1 H2; destruct H2; constructor; auto. Qed.

Lemma list_forall2_nth : forall {A B} (R : A -> B -> Prop) l1 l2, list_forall2 R l1 l2 ->
  forall n a, nth_error l1 n = Some a -> exists b, nth_error l2 n = Some b /\ R a b.
Proof.
  induction 1; intros n a E; destruct n; simpl in E; try discriminate.
  - inv E. exists b1; auto.
  - simpl; eauto.
Qed.

Lemma nth_forall2 : forall {A B} (R : A -> B -> Prop) l1 l2 d1 d2 k, list_forall2 R l1 l2 ->
  (k < length l1)%nat -> R (nth k l1 d1) (nth k l2 d2).
Proof.
  induction l1; intros l2 d1 d2 k F L; inv F; simpl in *; [lia |].
  destruct k; auto. apply IHl1; auto; lia.
Qed.

(** * The simulation *)

Section TRANSPORT.

Variables p q : program.
Variable S : ident -> bool.

Let ge := globalenv p.
Let tge := globalenv q.

Hypothesis CENV : prog_comp_env q = prog_comp_env p.

Lemma cenv_eq : genv_cenv tge = genv_cenv ge.
Proof. exact CENV. Qed.

Definition P_e (e : env) (x : ident) : Prop := S x = true \/ e ! x <> None.

Definition fun_ok (f : function) : Prop :=
  stmt_ok (fun x => S x = true \/ In x (var_names (fn_params f ++ fn_vars f))) (fn_body f).

Definition fd_ok (fd : fundef) : Prop :=
  match fd with Internal f => fun_ok f | External ef _ _ _ => XOK ef end.

Record gmatch (j : meminj) : Prop := {
  gm_symb : forall id b, S id = true -> Genv.find_symbol ge id = Some b ->
            exists b', Genv.find_symbol tge id = Some b' /\ j b = Some (b', 0);
  gm_funct : forall b b' d fd, j b = Some (b', d) -> Genv.find_funct_ptr ge b = Some fd ->
            d = 0 /\ Genv.find_funct_ptr tge b' = Some fd /\ fd_ok fd
}.

Definition env_match (j : meminj) (e te : env) : Prop :=
  forall x, option_rel (fun bt tbt => snd tbt = snd bt /\ j (fst bt) = Some (fst tbt, 0))
                       (e ! x) (te ! x).

Definition temps_match (j : meminj) (le tle : temp_env) : Prop :=
  forall x v, le ! x = Some v -> exists tv, tle ! x = Some tv /\ Val.inject j v tv.

Lemma env_match_incr : forall j j' e te, env_match j e te -> inject_incr j j' -> env_match j' e te.
Proof.
  intros j j' e te H I x. eapply option_rel_mono; [|apply H]. intros a b [A B]; split; auto.
Qed.

Lemma temps_match_incr : forall j j' le tle, temps_match j le tle -> inject_incr j j' ->
  temps_match j' le tle.
Proof.
  intros j j' le tle H I x v E. destruct (H x v E) as (tv & A & B). exists tv; split; auto.
  eapply val_inject_incr; eauto.
Qed.

Lemma temps_match_set : forall j le tle x v tv, temps_match j le tle -> Val.inject j v tv ->
  temps_match j (PTree.set x v le) (PTree.set x tv tle).
Proof.
  intros j le tle x v tv H V y w E. rewrite PTree.gsspec in *. destruct (peq y x).
  - inv E. exists tv; auto.
  - auto.
Qed.

Lemma temps_match_opt : forall j le tle o v tv, temps_match j le tle -> Val.inject j v tv ->
  temps_match j (set_opttemp o v le) (set_opttemp o tv tle).
Proof. intros; destruct o; simpl; auto using temps_match_set. Qed.

Lemma create_undef_temps_undef : forall l x v, (create_undef_temps l) ! x = Some v -> v = Vundef.
Proof.
  induction l as [|[y t] l IH]; simpl; intros x v E.
  - rewrite PTree.gempty in E; discriminate.
  - rewrite PTree.gsspec in E. destruct (peq x y); [inv E; auto | eauto].
Qed.

Lemma temps_match_undef : forall j l, temps_match j (create_undef_temps l) (create_undef_temps l).
Proof.
  intros j l x v E. exists v; split; auto.
  rewrite (create_undef_temps_undef _ _ _ E); constructor.
Qed.

Lemma funct_range : forall b fd, Genv.find_funct_ptr ge b = Some fd -> Plt b (Genv.genv_next ge).
Proof.
  intros b fd E. rewrite Genv.find_funct_ptr_iff in E. unfold Genv.find_def in E.
  eapply Genv.genv_defs_range; eauto.
Qed.

(** ** Expressions *)

Section EXPR.

Variables (j : meminj) (e te : env) (le tle : temp_env) (m tm : mem).
Hypothesis GM : gmatch j.
Hypothesis EM : env_match j e te.
Hypothesis TM : temps_match j le tle.
Hypothesis MI : Mem.inject j m tm.

Lemma eval_inject :
  (forall a v, eval_expr ge e le m a v -> expr_ok (P_e e) a ->
     exists tv, eval_expr tge te tle tm a tv /\ Val.inject j v tv) /\
  (forall a b ofs bf, eval_lvalue ge e le m a b ofs bf -> expr_ok (P_e e) a ->
     exists tb tofs, eval_lvalue tge te tle tm a tb tofs bf /\
                     Val.inject j (Vptr b ofs) (Vptr tb tofs)).
Proof.
  apply eval_expr_lvalue_ind; intros.
  - (* int *) eexists; split; [constructor | auto].
  - (* float *) eexists; split; [constructor | auto].
  - (* single *) eexists; split; [constructor | auto].
  - (* long *) eexists; split; [constructor | auto].
  - (* tempvar *) destruct (TM _ _ H) as (tv & A & B). exists tv; split; [constructor; auto | auto].
  - (* addrof *) destruct (H0 H1) as (tb & tofs & A & B).
    exists (Vptr tb tofs); split; [constructor; auto | auto].
  - (* unop *) destruct (H0 H2) as (tv1 & A & B).
    destruct (sem_unary_operation_inject _ _ _ _ _ _ _ _ H1 B MI) as (tv & C & D).
    exists tv; split; [econstructor; eauto | auto].
  - (* binop *) destruct H4 as [O1 O2]. destruct (H0 O1) as (tv1 & A1 & B1).
    destruct (H2 O2) as (tv2 & A2 & B2).
    destruct (sem_binary_operation_inject _ _ _ _ _ _ _ _ _ _ _ _ H3 B1 B2 MI) as (tv & C & D).
    exists tv; split; auto. econstructor; eauto. rewrite cenv_eq; exact C.
  - (* cast *) destruct (H0 H2) as (tv1 & A & B).
    destruct (sem_cast_inject _ _ _ _ _ _ _ _ H1 B MI) as (tv & C & D).
    exists tv; split; [econstructor; eauto | auto].
  - (* sizeof *) exists (Vptrofs (Ptrofs.repr (sizeof ge ty1))); split; auto.
    rewrite <- cenv_eq. constructor.
  - (* alignof *) exists (Vptrofs (Ptrofs.repr (alignof ge ty1))); split; auto.
    rewrite <- cenv_eq. constructor.
  - (* lvalue *) destruct (H0 H2) as (tb & tofs & A & B).
    destruct (SimplLocalsproof.deref_loc_inject _ _ _ MI _ _ _ _ _ _ _ H1 B) as (tv & C & D).
    exists tv; split; [econstructor; eauto | auto].
  - (* local *) pose proof (EM id) as R. rewrite H in R. inv R. destruct y as [tb tty].
    destruct H3 as [A B]; simpl in A, B; subst tty.
    exists tb, Ptrofs.zero; split; [constructor; auto |].
    econstructor; eauto; try (rewrite Ptrofs.add_zero; auto).
  - (* global *) destruct H1 as [H1 | H1]; [| contradiction].
    destruct (gm_symb _ GM _ _ H1 H0) as (tb & A & B).
    pose proof (EM id) as R. rewrite H in R. inv R.
    exists tb, Ptrofs.zero; split; [apply eval_Evar_global; auto |].
    econstructor; eauto; try (rewrite Ptrofs.add_zero; auto).
  - (* deref *) destruct (H0 H1) as (tv & A & B). inv B.
    eexists; eexists; split; [constructor; eauto | econstructor; eauto].
  - (* field struct *) destruct (H0 H4) as (tv & A & B). inv B.
    eexists; eexists; split.
    + eapply eval_Efield_struct; eauto; rewrite cenv_eq; eauto.
    + econstructor; eauto. rewrite ! Ptrofs.add_assoc. f_equal. apply Ptrofs.add_commut.
  - (* field union *) destruct (H0 H4) as (tv & A & B). inv B.
    eexists; eexists; split.
    + eapply eval_Efield_union; eauto; rewrite cenv_eq; eauto.
    + econstructor; eauto. rewrite ! Ptrofs.add_assoc. f_equal. apply Ptrofs.add_commut.
Qed.

Lemma eval_expr_inj : forall a v, eval_expr ge e le m a v -> expr_ok (P_e e) a ->
  exists tv, eval_expr tge te tle tm a tv /\ Val.inject j v tv.
Proof. apply eval_inject. Qed.

Lemma eval_lvalue_inj : forall a b ofs bf, eval_lvalue ge e le m a b ofs bf -> expr_ok (P_e e) a ->
  exists tb tofs, eval_lvalue tge te tle tm a tb tofs bf /\ Val.inject j (Vptr b ofs) (Vptr tb tofs).
Proof. apply eval_inject. Qed.

Lemma eval_exprlist_inj : forall al tyl vl, eval_exprlist ge e le m al tyl vl -> exprs_ok (P_e e) al ->
  exists tvl, eval_exprlist tge te tle tm al tyl tvl /\ Val.inject_list j vl tvl.
Proof.
  induction 1; intros OK.
  - exists nil; split; constructor.
  - destruct OK as [O1 O2]. destruct (eval_expr_inj _ _ H O1) as (tv1 & A & B).
    destruct (sem_cast_inject _ _ _ _ _ _ _ _ H0 B MI) as (tv2 & C & D).
    destruct (IHeval_exprlist O2) as (tvl & E & F).
    exists (tv2 :: tvl); split; [econstructor; eauto | constructor; auto].
Qed.

End EXPR.

(** ** Stores, allocation and deallocation *)

Lemma assign_loc_inject : forall ty m b ofs bf v m' j tm tb tofs tv,
  assign_loc ge ty m b ofs bf v m' -> Mem.inject j m tm ->
  Val.inject j (Vptr b ofs) (Vptr tb tofs) -> Val.inject j v tv ->
  exists tm', assign_loc tge ty tm tb tofs bf tv tm' /\ Mem.inject j m' tm'.
Proof.
  intros until tv; intros AL MI PI VI. rewrite cenv_eq. inv AL.
  - (* by value *)
    destruct (Mem.storev_mapped_inject _ _ _ _ _ _ _ _ _ MI H0 PI VI) as (tm' & A & B).
    exists tm'; split; auto. eapply assign_loc_value; eauto.
  - (* by copy *)
    inv VI. rename b' into bs. rename ofs' into ofss. rename b2 into tbs. rename delta into ds.
    inv PI. rename delta into d.
    destruct (zle (sizeof ge ty) 0) as [Z0 | ZP].
    + assert (E : bytes = nil).
      { match goal with LB : Mem.loadbytes _ _ _ _ = Some bytes |- _ =>
          pose proof (Mem.loadbytes_length _ _ _ _ _ LB) as L end.
        assert (Z0' : Z.to_nat (sizeof ge ty) = O).
        { destruct (sizeof ge ty); simpl; auto; lia. }
        rewrite Z0' in L. destruct bytes; auto. discriminate. }
      subst bytes.
      assert (SB : { tm' | Mem.storebytes tm tb (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr d))) nil = Some tm' }).
      { apply Mem.range_perm_storebytes. intros z Z; simpl in Z; lia. }
      destruct SB as [tm' SB].
      exists tm'; split.
      * eapply assign_loc_copy; eauto; try (intros; lia).
        apply Mem.loadbytes_empty; auto.
      * eapply Mem.storebytes_empty_inject; eauto.
    + exploit Mem.loadbytes_inject; eauto. intros (tbytes & LB & BI).
      exploit Mem.storebytes_mapped_inject; eauto. intros (tm' & SB & MI').
      pose proof (Mem.loadbytes_range_perm _ _ _ _ _ H3) as RS.
      pose proof (Mem.storebytes_range_perm _ _ _ _ _ H4) as RD.
      rewrite (Mem.loadbytes_length _ _ _ _ _ H3) in RD. rewrite Z2Nat.id in RD by lia.
      assert (PS : Mem.perm m bs (Ptrofs.unsigned ofss) Cur Readable) by (apply RS; lia).
      assert (PD : Mem.perm m b (Ptrofs.unsigned ofs) Cur Writable) by (apply RD; lia).
      match goal with J : j bs = Some _ |- _ =>
        assert (AS := Mem.address_inject _ _ _ _ _ _ _ _ MI PS J) end.
      match goal with J : j b = Some _ |- _ =>
        assert (AD := Mem.address_inject _ _ _ _ _ _ _ _ MI PD J) end.
      exists tm'; split; [| exact MI'].
      assert (AL1 : sizeof ge ty > 0 ->
                    (alignof_blockcopy ge ty | Ptrofs.unsigned (Ptrofs.add ofss (Ptrofs.repr ds)))).
      { intros _. rewrite AS. eapply Mem.aligned_area_inject with (m := m); eauto.
        apply alignof_blockcopy_1248. apply sizeof_alignof_blockcopy_compat.
        intros z Z; eapply Mem.perm_implies; [apply RS; auto | constructor]. }
      assert (AL2 : sizeof ge ty > 0 ->
                    (alignof_blockcopy ge ty | Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr d)))).
      { intros _. rewrite AD. eapply Mem.aligned_area_inject with (m := m); eauto.
        apply alignof_blockcopy_1248. apply sizeof_alignof_blockcopy_compat.
        intros z Z; eapply Mem.perm_implies; [apply RD; auto | constructor]. }
      assert (DJ : tbs <> tb \/
                   Ptrofs.unsigned (Ptrofs.add ofss (Ptrofs.repr ds)) = Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr d)) \/
                   Ptrofs.unsigned (Ptrofs.add ofss (Ptrofs.repr ds)) + sizeof ge ty <= Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr d)) \/
                   Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr d)) + sizeof ge ty <= Ptrofs.unsigned (Ptrofs.add ofss (Ptrofs.repr ds))).
      { rewrite AS, AD. eapply Mem.disjoint_or_equal_inject with (m := m); eauto.
        intros z Z; eapply Mem.perm_cur_max; eapply Mem.perm_implies; [apply RS; auto | constructor].
        intros z Z; eapply Mem.perm_cur_max; eapply Mem.perm_implies; [apply RD; auto | constructor]. }
      assert (LB' : Mem.loadbytes tm tbs (Ptrofs.unsigned (Ptrofs.add ofss (Ptrofs.repr ds))) (sizeof ge ty) = Some tbytes)
        by (rewrite AS; auto).
      assert (SB' : Mem.storebytes tm tb (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr d))) tbytes = Some tm')
        by (rewrite AD; auto).
      eapply assign_loc_copy; [eauto | exact AL1 | exact AL2 | exact DJ | exact LB' | exact SB'].
  - (* bitfield *)
    inv H. inv VI.
    exploit Mem.loadv_inject; eauto. intros (v2 & A & B). inv B.
    exploit Mem.storev_mapped_inject; eauto. intros (tm' & C & D).
    exists tm'; split; auto. eapply assign_loc_bitfield. econstructor; eauto.
Qed.

Lemma bind_parameters_nextblock : forall ce e m params vl m', bind_parameters ce e m params vl m' ->
  Mem.nextblock m' = Mem.nextblock m.
Proof.
  induction 1; auto. rewrite IHbind_parameters. eapply SimplLocalsproof.assign_loc_nextblock; eauto.
Qed.

Lemma free_list_nextblock : forall l m m', Mem.free_list m l = Some m' ->
  Mem.nextblock m' = Mem.nextblock m.
Proof.
  induction l as [|[[b lo] hi] l IH]; simpl; intros m m' E.
  - inv E; auto.
  - destruct (Mem.free m b lo hi) as [m1|] eqn:F; try discriminate.
    rewrite (IH _ _ E). eapply Mem.nextblock_free; eauto.
Qed.

(** [gmatch] survives every extension of the injection whose new blocks were not valid in [m]
    (so not global blocks of [p]): stack allocations ([gmatch_alloc]) and external calls
    ([ext_sim_kind], at [inject_separated]). *)
Lemma gmatch_new : forall j j' m, gmatch j -> Ple (Genv.genv_next ge) (Mem.nextblock m) ->
  inject_incr j j' -> (forall b b' d, j b = None -> j' b = Some (b', d) -> ~ Mem.valid_block m b) ->
  gmatch j'.
Proof.
  intros j j' m GM NB INC NEW. constructor.
  - intros id b1 Sid FS. destruct (gm_symb _ GM _ _ Sid FS) as (b' & A & B). eauto.
  - intros b1 b' d fd J F. destruct (j b1) as [[b2 d2]|] eqn:J1.
    + rewrite (INC _ _ _ J1) in J. inv J. eapply gm_funct; eauto.
    + pose proof (NEW _ _ _ J1 J) as NV. apply funct_range in F.
      exfalso. apply NV. unfold Mem.valid_block. eapply Plt_Ple_trans; eauto.
Qed.

Lemma gmatch_alloc : forall j j' m b lo hi m1,
  gmatch j -> Ple (Genv.genv_next ge) (Mem.nextblock m) -> Mem.alloc m lo hi = (m1, b) ->
  inject_incr j j' -> (forall b', b' <> b -> j' b' = j b') -> gmatch j'.
Proof.
  intros j j' m b lo hi m1 GM NB AL INC SAME. apply (gmatch_new j j' m GM NB INC).
  intros b1 b2 d N J. destruct (peq b1 b).
  - subst b1. eapply Mem.fresh_block_alloc; eauto.
  - rewrite SAME in J by auto. congruence.
Qed.

Lemma alloc_variables_inject : forall e m vars e' m', alloc_variables ge e m vars e' m' ->
  forall j te tm, Mem.inject j m tm -> env_match j e te -> gmatch j ->
  Ple (Genv.genv_next ge) (Mem.nextblock m) ->
  exists j' te' tm', alloc_variables tge te tm vars te' tm' /\ Mem.inject j' m' tm' /\
    env_match j' e' te' /\ inject_incr j j' /\ gmatch j'.
Proof.
  induction 1; intros j te tm MI EM GM NB.
  - exists j, te, tm. split; [constructor | auto].
  - destruct (Mem.alloc_parallel_inject _ _ _ _ _ _ _ 0 (sizeof ge ty) MI H (Z.le_refl _) (Z.le_refl _))
      as (j1 & tm1 & tb1 & A & B & C & D & E).
    assert (GM1 : gmatch j1) by (eapply gmatch_alloc; eauto).
    assert (EM1 : env_match j1 (PTree.set id (b1, ty) e) (PTree.set id (tb1, ty) te)).
    { intros x. rewrite ! PTree.gsspec. destruct (peq x id).
      - constructor; simpl; auto.
      - eapply option_rel_mono; [|apply EM]. intros a b [F G]; split; auto. }
    assert (NB1 : Ple (Genv.genv_next ge) (Mem.nextblock m1)).
    { rewrite (Mem.nextblock_alloc _ _ _ _ _ H). eapply Ple_trans; eauto. apply Ple_succ. }
    destruct (IHalloc_variables _ _ _ B EM1 GM1 NB1) as (j' & te' & tm' & F & G & K & L & M).
    exists j', te', tm'. split; [| split; [exact G | split; [exact K | split; [eapply inject_incr_trans; eauto | exact M]]]].
    eapply alloc_variables_cons; [rewrite cenv_eq; exact A | exact F].
Qed.

Lemma alloc_variables_names : forall e m vars e' m', alloc_variables ge e m vars e' m' ->
  forall x, In x (var_names vars) \/ e ! x <> None -> e' ! x <> None.
Proof.
  induction 1; simpl; intros x H'.
  - destruct H'; [contradiction | auto].
  - apply IHalloc_variables. destruct H' as [[A | A] | A].
    + right. subst. rewrite PTree.gss. discriminate.
    + left; auto.
    + right. rewrite PTree.gsspec. destruct (peq x id); [discriminate | auto].
Qed.

Lemma bind_parameters_inject : forall e m params vargs m', bind_parameters ge e m params vargs m' ->
  forall j te tm tvargs, Mem.inject j m tm -> env_match j e te -> Val.inject_list j vargs tvargs ->
  exists tm', bind_parameters tge te tm params tvargs tm' /\ Mem.inject j m' tm'.
Proof.
  induction 1; intros j te tm tvargs MI EM VL.
  - inv VL. exists tm; split; [constructor | auto].
  - inv VL. pose proof (EM id) as R. rewrite H in R. inv R. destruct y as [tb tty].
    match goal with HR : snd _ = snd _ /\ _ |- _ => destruct HR as [A B] end.
    simpl in A, B; subst tty.
    assert (PI : Val.inject j (Vptr b Ptrofs.zero) (Vptr tb Ptrofs.zero)).
    { econstructor; eauto; try (rewrite Ptrofs.add_zero; auto). }
    match goal with VI : Val.inject j v1 _ |- _ =>
      destruct (assign_loc_inject _ _ _ _ _ _ _ _ _ _ _ _ H0 MI PI VI) as (tm1 & C & D) end.
    match goal with VL : Val.inject_list j vl _ |- _ =>
      destruct (IHbind_parameters _ _ _ _ D EM VL) as (tm' & F & G) end.
    exists tm'; split; auto. econstructor; eauto.
Qed.

Lemma blocks_of_env_match : forall j e te, env_match j e te ->
  list_forall2 (fun x y => j (fst (fst x)) = Some (fst (fst y), 0) /\ snd (fst x) = snd (fst y) /\ snd x = snd y)
               (blocks_of_env ge e) (blocks_of_env tge te).
Proof.
  intros j e te EM. unfold blocks_of_env.
  generalize (PTree.elements_canonical_order' e te EM).
  generalize (PTree.elements e) (PTree.elements te). induction 1; simpl; constructor; auto.
  destruct a1 as [x [b ty]]; destruct b1 as [y [tb tty]]; simpl in *.
  destruct H as [_ [A B]]; subst tty. unfold block_of_binding; simpl. try rewrite cenv_eq; try rewrite CENV; auto.
Qed.

Lemma free_list_inject : forall j l tl,
  list_forall2 (fun x y => j (fst (fst x)) = Some (fst (fst y), 0) /\ snd (fst x) = snd (fst y) /\ snd x = snd y) l tl ->
  forall m tm m', Mem.inject j m tm -> Mem.free_list m l = Some m' ->
  exists tm', Mem.free_list tm tl = Some tm' /\ Mem.inject j m' tm'.
Proof.
  intros j. induction 1; simpl; intros m tm m' MI E.
  - inv E. exists tm; auto.
  - destruct a1 as [[b lo] hi]; destruct b1 as [[tb tlo] thi]; simpl in H.
    destruct H as (A & B & C); subst.
    destruct (Mem.free m b tlo thi) as [m1|] eqn:F; try discriminate.
    destruct (Mem.free_parallel_inject _ _ _ _ _ _ _ _ _ MI F A) as (tm1 & D & G).
    rewrite ! Z.add_0_r in D. rewrite D. eauto.
Qed.

(** ** Continuations and states *)

Inductive match_cont (j : meminj) : env -> cont -> cont -> Prop :=
  | mc_stop : forall e, match_cont j e Kstop Kstop
  | mc_seq : forall e s k tk, stmt_ok (P_e e) s -> match_cont j e k tk ->
      match_cont j e (Kseq s k) (Kseq s tk)
  | mc_loop1 : forall e s1 s2 k tk, stmt_ok (P_e e) s1 -> stmt_ok (P_e e) s2 -> match_cont j e k tk ->
      match_cont j e (Kloop1 s1 s2 k) (Kloop1 s1 s2 tk)
  | mc_loop2 : forall e s1 s2 k tk, stmt_ok (P_e e) s1 -> stmt_ok (P_e e) s2 -> match_cont j e k tk ->
      match_cont j e (Kloop2 s1 s2 k) (Kloop2 s1 s2 tk)
  | mc_switch : forall e k tk, match_cont j e k tk -> match_cont j e (Kswitch k) (Kswitch tk)
  | mc_call : forall e optid f e' le k te' tle tk,
      stmt_ok (P_e e') (fn_body f) -> env_match j e' te' -> temps_match j le tle ->
      match_cont j e' k tk ->
      match_cont j e (Kcall optid f e' le k) (Kcall optid f te' tle tk).

Lemma match_cont_incr : forall j j' e k tk, match_cont j e k tk -> inject_incr j j' ->
  match_cont j' e k tk.
Proof.
  induction 1; intros; econstructor; eauto using env_match_incr, temps_match_incr.
Qed.

Lemma match_cont_call_cont : forall j e k tk, match_cont j e k tk ->
  match_cont j e (call_cont k) (call_cont tk).
Proof. induction 1; simpl; auto; econstructor; eauto. Qed.

Lemma match_cont_is_call : forall j e k tk, match_cont j e k tk -> is_call_cont k -> is_call_cont tk.
Proof. destruct 1; simpl; auto. Qed.

Lemma match_cont_call_env : forall j e k tk, match_cont j e k tk -> is_call_cont k ->
  forall e', match_cont j e' k tk.
Proof. destruct 1; simpl; intros; try contradiction; econstructor; eauto. Qed.

Definition fl_rel (j : meminj) (e : env) (x y : option (statement * cont)) : Prop :=
  match x, y with
  | Some (s, k), Some (ts, tk) => ts = s /\ stmt_ok (P_e e) s /\ match_cont j e k tk
  | None, None => True
  | _, _ => False
  end.

Lemma find_label_match : forall j e lbl,
  (forall s, stmt_ok (P_e e) s -> forall k tk, match_cont j e k tk ->
     fl_rel j e (find_label lbl s k) (find_label lbl s tk)) /\
  (forall ls, lstmt_ok (P_e e) ls -> forall k tk, match_cont j e k tk ->
     fl_rel j e (find_label_ls lbl ls k) (find_label_ls lbl ls tk)).
Proof.
  intros j e lbl. apply stmt_lstmt_ind; simpl; intros; auto.
  - (* seq *) destruct H1 as [O1 O2].
    specialize (H O1 (Kseq s0 k) (Kseq s0 tk) ltac:(constructor; auto)).
    destruct (find_label lbl s (Kseq s0 k)) as [[a b]|];
    destruct (find_label lbl s (Kseq s0 tk)) as [[c d]|]; simpl in H; try contradiction; auto.
  - (* if *) destruct H1 as (O0 & O1 & O2).
    specialize (H O1 k tk H2).
    destruct (find_label lbl s k) as [[a b]|];
    destruct (find_label lbl s tk) as [[c d]|]; simpl in H; try contradiction; auto.
  - (* loop *) destruct H1 as [O1 O2].
    specialize (H O1 (Kloop1 s s0 k) (Kloop1 s s0 tk) ltac:(constructor; auto)).
    destruct (find_label lbl s (Kloop1 s s0 k)) as [[a b]|];
    destruct (find_label lbl s (Kloop1 s s0 tk)) as [[c d]|]; simpl in H; try contradiction; auto.
    apply H0; auto. constructor; auto.
  - (* switch *) destruct H0 as [O0 O1]. apply H; auto. constructor; auto.
  - (* label *) destruct (ident_eq lbl l); simpl; auto.
  - (* LScons *) destruct H1 as [O1 O2].
    specialize (H O1 (Kseq (seq_of_labeled_statement l) k) (Kseq (seq_of_labeled_statement l) tk)
                  ltac:(constructor; auto using seq_of_ls_ok)).
    destruct (find_label lbl s (Kseq (seq_of_labeled_statement l) k)) as [[a b]|];
    destruct (find_label lbl s (Kseq (seq_of_labeled_statement l) tk)) as [[c d]|];
    simpl in H; try contradiction; auto.
Qed.

(** A state that is not an external call: not the [Callstate] of an [External] function and not
    an [Sbuiltin] statement. *)
Definition no_ext (s : state) : Prop :=
  match s with
  | Callstate (External _ _ _ _) _ _ _ => False
  | State _ (Sbuiltin _ _ _ _) _ _ _ _ => False
  | _ => True
  end.

Inductive match_states : state -> state -> Prop :=
  | ms_state : forall j f s k e le m tk te tle tm,
      gmatch j -> Mem.inject j m tm -> Ple (Genv.genv_next ge) (Mem.nextblock m) ->
      env_match j e te -> temps_match j le tle ->
      stmt_ok (P_e e) s -> stmt_ok (P_e e) (fn_body f) -> match_cont j e k tk ->
      match_states (State f s k e le m) (State f s tk te tle tm)
  | ms_call : forall j fd vargs k m tvargs tk tm e,
      gmatch j -> Mem.inject j m tm -> Ple (Genv.genv_next ge) (Mem.nextblock m) ->
      fd_ok fd -> Val.inject_list j vargs tvargs -> match_cont j e k tk -> is_call_cont k ->
      match_states (Callstate fd vargs k m) (Callstate fd tvargs tk tm)
  | ms_return : forall j v k m tv tk tm e,
      gmatch j -> Mem.inject j m tm -> Ple (Genv.genv_next ge) (Mem.nextblock m) ->
      Val.inject j v tv -> match_cont j e k tk ->
      match_states (Returnstate v k m) (Returnstate tv tk tm).

Lemma sem_switch_arg_inject : forall j v tv ty n, sem_switch_arg v ty = Some n -> Val.inject j v tv ->
  sem_switch_arg tv ty = Some n.
Proof.
  intros j v tv ty n E V. unfold sem_switch_arg in *.
  destruct (classify_switch ty); destruct v; try discriminate; inv V; auto.
Qed.

Lemma free_env_inject : forall j e te m tm m', env_match j e te -> Mem.inject j m tm ->
  Mem.free_list m (blocks_of_env ge e) = Some m' ->
  exists tm', Mem.free_list tm (blocks_of_env tge te) = Some tm' /\ Mem.inject j m' tm'.
Proof.
  intros. eapply free_list_inject; eauto. eapply blocks_of_env_match; eauto.
Qed.

Lemma step_match : forall s ts, match_states s ts -> forall t s', step1 ge s t s' -> no_ext s ->
  exists ts', step1 tge ts t ts' /\ match_states s' ts'.
Proof.
  intros s ts MS; destruct MS as [j f s k e le m tk te tle tm GM MI NB EM TM OK OKF MC
                                 | j fd vargs k m tvargs tk tm e GM MI NB FD VL MC CC
                                 | j v k m tv tk tm e GM MI NB VI MC];
  intros t s' ST NE; unfold step1 in ST; inv ST; simpl in NE; try contradiction.
  - (* assign *) destruct OK as [O1 O2].
    exploit eval_lvalue_inj; eauto. intros (tb & tofs & A & B).
    exploit eval_expr_inj; eauto. intros (tv2 & C & D).
    exploit sem_cast_inject; eauto. intros (tv & E & F).
    exploit assign_loc_inject; eauto. intros (tm' & G & K).
    eexists; split.
    + eapply step_assign; eauto.
    + econstructor; eauto; try (erewrite SimplLocalsproof.assign_loc_nextblock; eauto); try exact I.
  - (* set *) exploit eval_expr_inj; eauto. intros (tv & A & B).
    eexists; split.
    + eapply step_set; eauto.
    + econstructor; eauto using temps_match_set; try exact I.
  - (* call *) destruct OK as [O1 O2].
    exploit eval_expr_inj; eauto. intros (tvf & A & B).
    exploit eval_exprlist_inj; eauto. intros (tvl & C & D).
    match goal with FF : Genv.find_funct _ vf = Some fd |- _ =>
      destruct (Genv.find_funct_inv _ _ FF) as [b E]; subst vf;
      rewrite Genv.find_funct_find_funct_ptr in FF end.
    inv B. exploit gm_funct; eauto. intros (Z & F & G); subst delta.
    rewrite Ptrofs.add_zero_l in A. change (Ptrofs.repr 0) with Ptrofs.zero in A.
    eexists; split.
    + eapply step_call; eauto; rewrite Genv.find_funct_find_funct_ptr; eauto.
    + econstructor; eauto; try (econstructor; eauto); simpl; auto.
  - (* seq *) destruct OK as [O1 O2]. eexists; split.
    + apply step_seq.
    + econstructor; eauto; constructor; auto.
  - (* skip seq *) inv MC. eexists; split; [apply step_skip_seq | econstructor; eauto].
  - (* continue seq *) inv MC. eexists; split; [apply step_continue_seq | econstructor; eauto].
  - (* break seq *) inv MC. eexists; split; [apply step_break_seq | econstructor; eauto].
  - (* if *) destruct OK as (O0 & O1 & O2).
    exploit eval_expr_inj; eauto. intros (tv & A & B).
    eexists; split.
    + eapply step_ifthenelse; eauto. eapply bool_val_inject; eauto.
    + econstructor; eauto; destruct b; auto.
  - (* loop *) destruct OK as [O1 O2]. eexists; split.
    + apply step_loop.
    + econstructor; eauto; constructor; auto.
  - (* skip or continue loop1 *) inv MC. eexists; split.
    + apply step_skip_or_continue_loop1; auto.
    + econstructor; eauto; constructor; auto.
  - (* break loop1 *) inv MC. eexists; split; [apply step_break_loop1 | econstructor; eauto; exact I].
  - (* skip loop2 *) inv MC. eexists; split; [apply step_skip_loop2 | econstructor; eauto; simpl; auto].
  - (* break loop2 *) inv MC. eexists; split; [apply step_break_loop2 | econstructor; eauto; exact I].
  - (* return 0 *) exploit free_env_inject; eauto. intros (tm' & A & B).
    eexists; split.
    + eapply step_return_0; eauto.
    + econstructor; eauto; try (erewrite free_list_nextblock; eauto); try (apply match_cont_call_cont; eauto).
  - (* return 1 *) exploit eval_expr_inj; eauto. intros (tv & A & B).
    exploit sem_cast_inject; eauto. intros (tv' & C & D).
    exploit free_env_inject; eauto. intros (tm' & E & F).
    eexists; split.
    + eapply step_return_1; eauto.
    + econstructor; eauto; try (erewrite free_list_nextblock; eauto); try (apply match_cont_call_cont; eauto).
  - (* skip call *) exploit free_env_inject; eauto. intros (tm' & A & B).
    eexists; split.
    + eapply step_skip_call; eauto. eapply match_cont_is_call; eauto.
    + econstructor; eauto; try (erewrite free_list_nextblock; eauto).
  - (* switch *) destruct OK as [O0 O1].
    exploit eval_expr_inj; eauto. intros (tv & A & B).
    eexists; split.
    + eapply step_switch; eauto. eapply sem_switch_arg_inject; eauto.
    + econstructor; eauto; try (apply seq_of_ls_ok; apply select_switch_ok; auto); constructor; auto.
  - (* skip break switch *) inv MC. eexists; split.
    + apply step_skip_break_switch; auto.
    + econstructor; eauto; exact I.
  - (* continue switch *) inv MC. eexists; split; [apply step_continue_switch | econstructor; eauto].
  - (* label *) eexists; split; [apply step_label | econstructor; eauto].
  - (* goto *)
    destruct (find_label_match j e lbl) as [FL _].
    pose proof (FL _ OKF _ _ (match_cont_call_cont _ _ _ _ MC)) as R.
    match goal with FE : find_label lbl (fn_body f) (call_cont k) = Some _ |- _ => rewrite FE in R end.
    destruct (find_label lbl (fn_body f) (call_cont tk)) as [[ts tk']|] eqn:E;
      simpl in R; try contradiction.
    destruct R as (A & B & C); subst ts.
    eexists; split; [eapply step_goto; eauto | econstructor; eauto].
  - (* internal call *)
    match goal with FE : function_entry1 _ _ _ _ _ _ _ |- _ => inv FE end.
    simpl in FD.
    assert (EM0 : env_match j empty_env empty_env).
    { intros x. unfold empty_env. rewrite PTree.gempty. constructor. }
    exploit alloc_variables_inject; eauto. intros (j' & te & tm1 & A & B & C & D & G).
    match goal with BP : bind_parameters _ _ _ _ _ _ |- _ =>
      destruct (bind_parameters_inject _ _ _ _ _ BP j' te tm1 tvargs B C
                  (val_inject_list_incr _ _ _ _ D VL)) as (tm' & E & F) end.
    match goal with AV : alloc_variables ge empty_env m _ ?e1 _ |- _ =>
      assert (OKB : stmt_ok (P_e e1) (fn_body f));
      [ refine (proj1 (stmt_ok_mono _ (P_e e1) _) _ FD);
        intros x [X | X]; [left; auto | right];
        eapply alloc_variables_names; [exact AV | left; exact X] | ] end.
    eexists; split.
    + eapply step_internal_function. econstructor; eauto.
    + apply ms_state with (j := j'); auto.
      * match goal with BP : bind_parameters ge _ _ _ _ _ |- _ =>
          rewrite (bind_parameters_nextblock _ _ _ _ _ _ BP) end.
        eapply Ple_trans; [exact NB | eapply SimplLocalsproof.alloc_variables_nextblock; eauto].
      * apply temps_match_undef.
      * eapply match_cont_call_env; eauto. eapply match_cont_incr; eauto.
  - (* return to the caller *) inv MC. eexists; split.
    + apply step_returnstate.
    + econstructor; eauto; try (apply temps_match_opt; auto); exact I.
  Unshelve. all: exact (PTree.empty _).
Qed.

(** * Steps at admitted external calls (L2)

    [ext_sim ef]: every call of [ef] in [p]'s environment, from a memory that the injection [j]
    of a [gmatch] relates to a memory of [q] and at arguments that [j] relates, is a call of
    [ef] in [q]'s environment at the related arguments and memory, with the same trace, for
    some [j'] that extends [j], keeps [gmatch] and relates the results and the final memories,
    and the call does not lower [Mem.nextblock].  [step_adm]: [step_match] at every state whose
    external call or builtin, if it has one, meets [ext_sim] ([Globals.ax ext_sim]); with no
    external call it is [step_match]. *)

Definition ext_sim (ef : external_function) : Prop :=
  forall j vargs m t vres m' tvargs tm,
  gmatch j -> Ple (Genv.genv_next ge) (Mem.nextblock m) -> Mem.inject j m tm ->
  Val.inject_list j vargs tvargs -> external_call ef ge vargs m t vres m' ->
  exists j' tvres tm', external_call ef tge tvargs tm t tvres tm' /\ gmatch j' /\
    Mem.inject j' m' tm' /\ Val.inject j' vres tvres /\ inject_incr j j' /\
    Ple (Mem.nextblock m) (Mem.nextblock m').

Lemma no_ext_dec : forall s, no_ext s \/ ~ no_ext s.
Proof.
  destruct s as [f st k e le m | fd vs k m | v k m]; [destruct st | destruct fd |]; simpl; tauto.
Qed.

Lemma step_adm_ext : forall j ef targs tres cc vargs k m tvargs tk tm e t vres m',
  gmatch j -> Mem.inject j m tm -> Ple (Genv.genv_next ge) (Mem.nextblock m) ->
  Val.inject_list j vargs tvargs -> match_cont j e k tk -> ext_sim ef ->
  external_call ef ge vargs m t vres m' ->
  exists ts', step1 tge (Callstate (External ef targs tres cc) tvargs tk tm) t ts' /\
    match_states (Returnstate vres k m') ts'.
Proof.
  intros j ef targs tres cc vargs k m tvargs tk tm e t vres m' GM MI NB VL MC AX EC.
  destruct (AX _ _ _ _ _ _ _ _ GM NB MI VL EC) as (j' & tv & tm' & C & GM' & MI' & VI & INC & NB').
  exists (Returnstate tv tk tm'); split.
  + eapply step_external_function; eauto.
  + apply ms_return with (j := j') (e := e); auto;
      first [ eapply Ple_trans; eassumption | eapply match_cont_incr; eassumption ].
Qed.

Lemma step_adm : forall s ts, match_states s ts -> forall t s', step1 ge s t s' ->
  Globals.ax ext_sim s -> exists ts', step1 tge ts t ts' /\ match_states s' ts'.
Proof.
  intros s ts MS t s' ST AX.
  destruct (no_ext_dec s) as [NE | NE]; [exact (step_match _ _ MS _ _ ST NE) |].
  revert t s' ST AX NE.
  destruct MS as [j f s k e le m tk te tle tm GM MI NB EM TM OK OKF MC
                 | j fd vargs k m tvargs tk tm e GM MI NB FD VL MC CC
                 | j v k m tv tk tm e GM MI NB VI MC];
    intros t s' ST AX NE; unfold step1 in ST; inv ST; simpl in NE, AX;
    try (exfalso; apply NE;
         first [ exact I | match goal with H : _ = Sskip \/ _ = _ |- _ => destruct H; subst; exact I end ]);
    unfold ext_sim in AX.
  - (* builtin *) destruct OK as [_ O2].
    exploit eval_exprlist_inj; eauto. intros (tvl & A & B).
    match goal with EC : external_call _ _ _ _ _ _ _ |- _ =>
      destruct (AX _ _ _ _ _ _ _ _ GM NB MI B EC) as (j' & tv & tm' & C & GM' & MI' & VI & INC & NB') end.
    eexists; split.
    + eapply step_builtin; eauto.
    + apply ms_state with (j := j'); auto; try exact I;
        first [ eapply Ple_trans; eassumption
              | eapply env_match_incr; eassumption
              | apply temps_match_opt; [eapply temps_match_incr; eassumption | assumption]
              | eapply match_cont_incr; eassumption ].
  - (* external function *)
    match goal with EC : external_call _ _ _ _ _ _ _ |- _ =>
      exact (step_adm_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ GM MI NB VL MC AX EC) end.
Qed.

(** ** Contract kinds

    A kind is a semantics [K] of external calls ([extcall_sem]).  [kind_inj K]: [K] commutes
    with memory injections from [p]'s environment to [q]'s, with no condition on the symbols
    (CompCert's [ec_mem_inject] asks for [symbols_inject], Events.v:450, hence equal public
    symbols).  [ext_sim_kind]: an external [ef] whose calls in [p]'s environment are outcomes of
    [K] there ([Internalize.ext_meets], an upper bound) and for which every outcome of [K] in
    [q]'s environment is a call ([ext_allows], a lower bound, the form of a contract record's
    field) meets [ext_sim].  The kinds are proved here, each once: [readonly_inj] (CompCert-free
    reads: [LeanRuntimeContracts.readonly_sem], the lean.h scalar helpers and the loads),
    [alloc_init_inj] (a fresh block and stores, [LeanRuntimeContracts.alloc_init_sem], by
    [Mem.alloc_parallel_inject]: [lean_alloc_ctor]), [empty_inj] (no outcome: a call that
    does not return) and [ctor_store_inj] (the store of [lean_ctor_set]'s body, by
    [Mem.storev_mapped_inject]); [kind_inj_iff] and [kind_inj_ex] carry them to the same outcomes in
    another form ([answer_readonly_inj], and compose/WrapOfComparison.v's allocation kinds). *)

Definition kind_inj (K : extcall_sem) : Prop :=
  forall j vargs m t v m' tvargs tm, K ge vargs m t v m' -> Mem.inject j m tm ->
  Val.inject_list j vargs tvargs ->
  exists j' tv tm', K tge tvargs tm t tv tm' /\ Mem.inject j' m' tm' /\ Val.inject j' v tv /\
    inject_incr j j' /\ inject_separated j j' m tm /\ Ple (Mem.nextblock m) (Mem.nextblock m').

Lemma ext_sim_kind : forall (K : extcall_sem) ef, Internalize.ext_meets (K ge) ef ge ->
  ext_allows (K tge) ef tge -> kind_inj K -> ext_sim ef.
Proof.
  intros K ef UP LO KI j vargs m t vres m' tvargs tm GM NB MI VL EC.
  destruct (KI _ _ _ _ _ _ _ _ (UP _ _ _ _ _ EC) MI VL) as (j' & tv & tm' & A & B & C & D & E & F).
  exists j', tv, tm'.
  exact (conj (LO _ _ _ _ _ A) (conj (gmatch_new _ _ _ GM NB D (fun b b' d N J => proj1 (E b b' d N J)))
    (conj B (conj C (conj D F))))).
Qed.

Lemma readonly_inj : forall f : list val -> mem -> option val,
  (forall j args m v m' args', f args m = Some v -> Mem.inject j m m' -> Val.inject_list j args args' ->
     exists v', f args' m' = Some v' /\ Val.inject j v v') ->
  kind_inj (LeanRuntimeContracts.readonly_sem f).
Proof.
  intros f FI j vargs m t v m' tvargs tm R. destruct R as [args m0 v0 E]. intros MI VL.
  destruct (FI _ _ _ _ _ _ E MI VL) as (v' & A & B).
  exists j, v', tm. split; [constructor; exact A |]. split; [exact MI |]. split; [exact B |].
  split; [apply inject_incr_refl |]. split; [intros b b' d J J'; congruence | apply Ple_refl].
Qed.

Lemma alloc_init_inj : forall spec,
  (forall args r, spec args = Some r -> Forall LeanRuntimeContracts.numeric args) ->
  (forall args sz l, spec args = Some (sz, l) -> LeanRuntimeContracts.stores_numeric l) ->
  kind_inj (LeanRuntimeContracts.alloc_init_sem spec).
Proof.
  intros spec SA SS j vargs m t v m' tvargs tm R. destruct R as [args sz l m0 m1 b m2 SP AL ST].
  intros MI VL.
  rewrite (LeanRuntimeContracts.numeric_inject_list _ _ _ (SA _ _ SP) VL).
  destruct (Mem.alloc_parallel_inject _ _ _ _ _ _ _ (- size_chunk Mptr) (Ptrofs.unsigned sz) MI AL
              (Z.le_refl _) (Z.le_refl _)) as (j' & tm1 & tb & TA & MI1 & INC & J & SAME).
  pose proof (LeanRuntimeContracts.object_stores_numeric spec SS _ _ _ SP) as NUM.
  destruct (LeanRuntimeContracts.store_list_inject _ _ _ _ _ _ _ MI1 J NUM ST) as (tm2 & TS & MI2).
  exists j', (Vptr tb Ptrofs.zero), tm2.
  split; [econstructor; eauto |]. split; [exact MI2 |].
  split; [econstructor; [exact J | first [symmetry; apply Ptrofs.add_zero | rewrite Ptrofs.add_zero; auto | reflexivity]] |].
  split; [exact INC |].
  split.
  - intros b1 b2 d F1 F2. destruct (eq_block b1 b).
    + subst b1. rewrite J in F2. inv F2. split; eapply Mem.fresh_block_alloc; eauto.
    + rewrite SAME in F2 by auto. congruence.
  - rewrite (LeanRuntimeContracts.store_list_nextblock _ _ _ _ ST), (Mem.nextblock_alloc _ _ _ _ _ AL).
    apply Ple_succ.
Qed.

(** A kind given in another form (an oracle answer, a union over a word) meets [kind_inj] when
    a kind with the same outcomes in every environment does ([kind_inj_iff]), and a union of
    kinds, one per index, when each does ([kind_inj_ex]).  The empty kind meets it
    ([empty_inj]), and so do the oracle's read-only answers ([answer_readonly_inj], from
    [readonly_inj]). *)
Lemma kind_inj_iff : forall K K' : extcall_sem,
  (forall se vargs m t v m', K se vargs m t v m' <-> K' se vargs m t v m') -> kind_inj K -> kind_inj K'.
Proof.
  intros K K' E KI j vargs m t v m' tvargs tm O MI VL.
  destruct (KI j vargs m t v m' tvargs tm (proj2 (E _ _ _ _ _ _) O) MI VL) as (j' & tv & tm' & A & R).
  exists j', tv, tm'. exact (conj (proj1 (E _ _ _ _ _ _) A) R).
Qed.

Lemma kind_inj_ex : forall (X : Type) (K : X -> extcall_sem), (forall x, kind_inj (K x)) ->
  kind_inj (fun se vargs m t v m' => exists x, K x se vargs m t v m').
Proof.
  intros X K KI j vargs m t v m' tvargs tm [x O] MI VL.
  destruct (KI x j vargs m t v m' tvargs tm O MI VL) as (j' & tv & tm' & A & R).
  exists j', tv, tm'. split; [exact (ex_intro _ x A) | exact R].
Qed.

Lemma empty_inj : kind_inj LeanRuntimeContracts.empty_sem.
Proof. intros j vargs m t v m' tvargs tm O. exact (False_ind _ O). Qed.

(** [ctor_store_sem] meets [kind_inj]: the store through the injected pointer at the same
    field ([Mem.storev_mapped_inject]), at the same injection and the same next block
    ([Mem.nextblock_store]). *)
Lemma ctor_store_inj : kind_inj ctor_store_sem.
Proof.
  assert (LC: forall j a l tl, Val.inject_list j (a :: l) tl ->
    exists ta tl', tl = ta :: tl' /\ Val.inject j a ta /\ Val.inject_list j l tl').
  { intros j a l tl H. inversion H; subst. do 2 eexists. split; [reflexivity|]. split; assumption. }
  assert (LP: forall j b o tv, Val.inject j (Vptr b o) tv ->
    exists b2 d, j b = Some (b2, d) /\ tv = Vptr b2 (Ptrofs.add o (Ptrofs.repr d))).
  { intros j b o tv H. inversion H; subst. do 2 eexists. split; [eassumption | reflexivity]. }
  assert (LI: forall j i tv, Val.inject j (Vint i) tv -> tv = Vint i).
  { intros j i tv H. inversion H; subst. reflexivity. }
  intros j vargs m t v m' tvargs tm (b & o & i & x & -> & ST & -> & ->) MI VL.
  destruct (LC _ _ _ _ VL) as (tp & tl1 & -> & IP & VL1).
  destruct (LC _ _ _ _ VL1) as (ti & tl2 & -> & II & VL2).
  destruct (LC _ _ _ _ VL2) as (tx & tl3 & -> & IX & VL3).
  inversion VL3; subst.
  apply LI in II; subst ti.
  destruct (LP _ _ _ _ IP) as (b2 & d & J & ->).
  set (f := LeanRuntimeContracts.field_offset i) in *.
  assert (A: Val.inject j (Vptr b (Ptrofs.add o f)) (Vptr b2 (Ptrofs.add (Ptrofs.add o (Ptrofs.repr d)) f))).
  { econstructor; [exact J|]. rewrite !Ptrofs.add_assoc. f_equal. apply Ptrofs.add_commut. }
  destruct (Mem.storev_mapped_inject _ _ _ _ _ _ _ _ _ MI ST A IX) as (tm' & ST2 & MI2).
  exists j, Vundef, tm'. split; [exists b2, (Ptrofs.add o (Ptrofs.repr d)), i, tx; auto|].
  split; [exact MI2|]. split; [constructor|]. split; [apply inject_incr_refl|].
  split; [intros b1 b1' d1 N J1; congruence|].
  rewrite (Mem.nextblock_store _ _ _ _ _ _ (Mem.storev_store _ _ _ _ _ _ ST)). apply Ple_refl.
Qed.

Lemma answer_readonly_inj : forall f : list val -> mem -> option val,
  (forall j args m v m' args', f args m = Some v -> Mem.inject j m m' -> Val.inject_list j args args' ->
     exists v', f args' m' = Some v' /\ Val.inject j v v') ->
  kind_inj (fun _ vargs m t v m' => LeanRuntimeContracts.answer_readonly f vargs m = Some (t, v, m')).
Proof.
  intros f FI. apply (kind_inj_iff (LeanRuntimeContracts.readonly_sem f)); [| exact (readonly_inj f FI)].
  intros se vargs m t v m'. cbv beta. split.
  - intros R. destruct R as [args m0 v0 E]. unfold LeanRuntimeContracts.answer_readonly. rewrite E. reflexivity.
  - intros A. apply LeanRuntimeContracts.answer_readonly_inv in A as (E & -> & ->). constructor. exact E.
Qed.

(** The table form: a list of rows, each an external and its kind, with the row's three
    conditions ([row_ok]); every external of the list meets [ext_sim] ([ext_sim_rows]), one
    lemma for every list. *)
Definition row_ok (r : external_function * extcall_sem) : Prop :=
  Internalize.ext_meets (snd r ge) (fst r) ge /\ ext_allows (snd r tge) (fst r) tge /\ kind_inj (snd r).

Lemma ext_sim_rows : forall rows, Forall row_ok rows -> forall ef, In ef (map fst rows) -> ext_sim ef.
Proof.
  intros rows F ef I. apply in_map_iff in I. destruct I as ([ef' K] & E & I). simpl in E; subst ef'.
  destruct (proj1 (Forall_forall _ _) F _ I) as (A & B & C). exact (ext_sim_kind K ef A B C).
Qed.

(** * The initial memories

    The set [S] meets three conditions: each definition of [p] named in [S] is the same
    definition in [q] ([S_def]), each internal function of [p] named in [S] names only globals
    of [S] ([S_fun]), and each variable of [p] named in [S] takes the address of globals of [S]
    only ([S_var]).  The initial injection [j0] maps the block of each name of [S] to the
    block of the same name in [q], whatever the order of the globals. *)

Hypothesis S_def : forall id g, S id = true -> (prog_defmap p) ! id = Some g ->
  (prog_defmap q) ! id = Some g.
Hypothesis S_fun : forall id f, S id = true -> (prog_defmap p) ! id = Some (Gfun (Internal f)) ->
  fun_ok f.
Hypothesis S_ext : forall id ef targs tres cc, S id = true ->
  (prog_defmap p) ! id = Some (Gfun (External ef targs tres cc)) -> XOK ef.
Hypothesis S_var : forall id v x o, S id = true -> (prog_defmap p) ! id = Some (Gvar v) ->
  In (Init_addrof x o) (gvar_init v) -> S x = true.

Definition j0 (b : block) : option (block * Z) :=
  match Genv.invert_symbol ge b with
  | Some id =>
      if S id then match Genv.find_symbol tge id with Some b' => Some (b', 0) | None => None end
      else None
  | None => None
  end.

Lemma j0_def : forall b b' d, j0 b = Some (b', d) ->
  exists id g, d = 0 /\ S id = true /\ Genv.find_symbol ge id = Some b /\
    Genv.find_symbol tge id = Some b' /\ (prog_defmap p) ! id = Some g /\
    Genv.find_def ge b = Some g /\ Genv.find_def tge b' = Some g.
Proof.
  unfold j0; intros b b' d J.
  destruct (Genv.invert_symbol ge b) as [id|] eqn:I; [| discriminate].
  destruct (S id) eqn:Sid; [| discriminate].
  destruct (Genv.find_symbol tge id) as [b1|] eqn:TF; inv J.
  apply Genv.invert_find_symbol in I.
  destruct (prog_defmap_dom p id (Genv.find_symbol_inversion _ _ I)) as [g G].
  pose proof G as G'.
  apply Genv.find_def_symbol in G'; destruct G' as (b0 & F0 & D0).
  pose proof (S_def _ _ Sid G) as TG.
  apply Genv.find_def_symbol in TG; destruct TG as (b2 & F2 & D2).
  exists id, g; repeat split; auto.
  - unfold ge in *; simpl in *. unfold Clight.fundef in *. congruence.
  - unfold tge in *; simpl in *. unfold Clight.fundef in *. congruence.
Qed.

Lemma gmatch_j0 : gmatch j0.
Proof.
  constructor.
  - intros id b Sid F.
    pose proof F as F'.
    apply Genv.find_invert_symbol in F'.
    destruct (prog_defmap_dom p id (Genv.find_symbol_inversion _ _ F)) as [g G].
    apply S_def in G; auto.
    apply Genv.find_def_symbol in G; destruct G as (b' & TF & _).
    exists b'; split; auto.
    unfold j0. rewrite F', Sid.
    replace (Genv.find_symbol tge id) with (Some b') by (symmetry; exact TF); auto.
  - intros b b' d fd J FF.
    destruct (j0_def _ _ _ J) as (id & g & -> & Sid & F & TF & G & D & TD).
    apply Genv.find_funct_ptr_iff in FF.
    assert (g = Gfun fd) by congruence; subst g.
    split; auto; split.
    + apply Genv.find_funct_ptr_iff; auto.
    + destruct fd; simpl; [eapply S_fun | eapply S_ext]; eauto.
Qed.

Lemma getN_nth : forall n p0 c i, (i < n)%nat ->
  nth i (Mem.getN n p0 c) Undef = ZMap.get (p0 + Z.of_nat i) c.
Proof.
  induction n; intros p0 c i L; simpl; [lia |].
  destruct i; simpl.
  - f_equal; lia.
  - rewrite IHn by lia. f_equal; lia.
Qed.

Lemma bytes_inject : forall j il, gmatch j -> (forall x o, In (Init_addrof x o) il -> S x = true) ->
  list_forall2 (memval_inject j) (Genv.bytes_of_init_data_list ge il)
    (Genv.bytes_of_init_data_list tge il).
Proof.
  induction il as [|d il IH]; intros GM A; simpl; [constructor |].
  apply list_forall2_app; [| apply IH; auto; intros x o I; eapply A; right; eauto].
  destruct d; simpl; try apply inj_bytes_inject.
  - induction (Z.to_nat z); simpl; constructor; auto; constructor.
  - unfold ge, tge in *; simpl in *; unfold Clight.fundef in *.
    destruct (Genv.find_symbol (Genv.globalenv p) i) as [b|] eqn:F.
    + destruct (gm_symb _ GM i b (A i i0 (or_introl eq_refl)) F) as (b' & TF & J).
      simpl in TF; unfold Clight.fundef in TF; rewrite TF.
      apply inj_value_inject. econstructor; eauto. rewrite Ptrofs.add_zero; auto.
    + destruct (Genv.find_symbol (Genv.globalenv q) i); [| apply repeat_Undef_inject_self].
      destruct Archi.ptr64; simpl; repeat constructor.
Qed.

Lemma perm_any_kind : forall m b ofs k pe, Mem.perm m b ofs Cur pe -> Mem.perm m b ofs k pe.
Proof.
  intros; destruct k; auto. apply Mem.perm_cur_max; auto.
Qed.

Lemma init_inject : forall m0 tm0, Genv.init_mem p = Some m0 -> Genv.init_mem q = Some tm0 ->
  Mem.inject j0 m0 tm0.
Proof.
  intros m0 tm0 IM TIM.
  pose proof (Genv.init_mem_characterization_gen _ IM) as GI.
  pose proof (Genv.init_mem_characterization_gen _ TIM) as TGI.
  pose proof (Genv.init_mem_genv_next _ IM) as NB.
  pose proof (Genv.init_mem_genv_next _ TIM) as TNB.
  constructor; [constructor | | | | | |].
  - intros b b' d ofs k pe J P.
    destruct (j0_def _ _ _ J) as (id & g & -> & Sid & F & TF & G & D & TD).
    rewrite Z.add_0_r.
    specialize (GI _ _ D); specialize (TGI _ _ TD).
    destruct g as [fd|v].
    + destruct GI as [_ G2]; destruct TGI as [T1 _].
      destruct (G2 _ _ _ P) as [-> ->]. apply perm_any_kind; auto.
    + destruct GI as (_ & G2 & _); destruct TGI as (T1 & _).
      destruct (G2 _ _ _ P) as [R O].
      eapply Mem.perm_implies; [| exact O]. apply perm_any_kind; apply T1; lia.
  - intros b b' d ofs sz pe J _ _.
    destruct (j0_def _ _ _ J) as (id & g & -> & _). apply Z.divide_0_r.
  - intros b ofs b' d J P.
    destruct (j0_def _ _ _ J) as (id & g & -> & Sid & F & TF & G & D & TD).
    rewrite Z.add_0_r.
    specialize (GI _ _ D); specialize (TGI _ _ TD).
    destruct g as [fd|v].
    + destruct GI as [_ G2]. destruct (G2 _ _ _ P) as [_ E]; discriminate.
    + destruct GI as (_ & G2 & _ & G4); destruct TGI as (_ & _ & _ & T4).
      destruct (G2 _ _ _ P) as [R O].
      assert (VOL : gvar_volatile v = false).
      { unfold Genv.perm_globvar in O; destruct (gvar_volatile v); auto; inv O. }
      specialize (G4 VOL); specialize (T4 VOL).
      Local Transparent Mem.loadbytes.
      unfold Mem.loadbytes in G4, T4.
      destruct (Mem.range_perm_dec m0 b 0 _ Cur Readable); [| discriminate].
      destruct (Mem.range_perm_dec tm0 b' 0 _ Cur Readable); [| discriminate].
      injection G4 as G4; injection T4 as T4.
      assert (BI := bytes_inject j0 (gvar_init v) gmatch_j0
                     (fun x o I => S_var id v x o Sid G I)).
      set (n := Z.to_nat (init_data_list_size (gvar_init v))) in *.
      assert (L : (Z.to_nat ofs < n)%nat) by (unfold n; apply Z2Nat.inj_lt; lia).
      assert (OF : ofs = 0 + Z.of_nat (Z.to_nat ofs)) by (rewrite Z2Nat.id by lia; lia).
      assert (E1 : ZMap.get ofs (PMap.get b (Mem.mem_contents m0)) =
                   nth (Z.to_nat ofs) (Mem.getN n 0 (PMap.get b (Mem.mem_contents m0))) Undef)
        by (rewrite getN_nth by auto; rewrite <- OF; auto).
      assert (E2 : ZMap.get ofs (PMap.get b' (Mem.mem_contents tm0)) =
                   nth (Z.to_nat ofs) (Mem.getN n 0 (PMap.get b' (Mem.mem_contents tm0))) Undef)
        by (rewrite getN_nth by auto; rewrite <- OF; auto).
      rewrite E1, E2.
      replace (Mem.getN n 0 (PMap.get b (Mem.mem_contents m0)))
        with (Genv.bytes_of_init_data_list ge (gvar_init v)) by (symmetry; exact G4).
      replace (Mem.getN n 0 (PMap.get b' (Mem.mem_contents tm0)))
        with (Genv.bytes_of_init_data_list tge (gvar_init v)) by (symmetry; exact T4).
      apply nth_forall2; auto.
      replace (Genv.bytes_of_init_data_list ge (gvar_init v))
        with (Mem.getN n 0 (PMap.get b (Mem.mem_contents m0))) by exact G4.
      rewrite Mem.getN_length; auto.
  - intros b NV. unfold j0.
    destruct (Genv.invert_symbol ge b) eqn:I; auto. exfalso; apply NV.
    apply Genv.invert_find_symbol in I.
    unfold Mem.valid_block; rewrite <- NB. eapply Genv.genv_symb_range; exact I.
  - intros b b' d J.
    destruct (j0_def _ _ _ J) as (id & g & -> & Sid & F & TF & _).
    unfold Mem.valid_block; rewrite <- TNB. eapply Genv.genv_symb_range; exact TF.
  - intros b1 b1' d1 b2 b2' d2 ofs1 ofs2 NE J1 J2 _ _. left.
    destruct (j0_def _ _ _ J1) as (id1 & g1 & -> & _ & F1 & TF1 & _).
    destruct (j0_def _ _ _ J2) as (id2 & g2 & -> & _ & F2 & TF2 & _).
    destruct (peq id1 id2) as [<-|N]; [congruence |].
    eapply Genv.global_addresses_distinct; eauto.
  - intros b b' d ofs J _.
    destruct (j0_def _ _ _ J) as (id & g & -> & _).
    generalize (Ptrofs.unsigned_range_2 ofs); lia.
  - intros b ofs b' d k pe J TP. left.
    destruct (j0_def _ _ _ J) as (id & g & -> & Sid & F & TF & G & D & TD).
    rewrite Z.add_0_r in TP.
    specialize (GI _ _ D); specialize (TGI _ _ TD).
    destruct g as [fd|v].
    + destruct GI as [G1 _]; destruct TGI as [_ T2].
      destruct (T2 _ _ _ TP) as [-> ->]. apply perm_any_kind; auto.
    + destruct GI as (G1 & _); destruct TGI as (_ & T2 & _).
      destruct (T2 _ _ _ TP) as [R O].
      eapply Mem.perm_implies; [| exact O]. apply perm_any_kind; apply G1; lia.
  - intros b b' d ofs J _ _.
    destruct (j0_def _ _ _ J) as (id & g & -> & _); auto.
Qed.

(** * Runs with no external call *)

(** A run of [n] steps of [p] in which no state before the last calls an external function
    or runs a builtin. *)
Inductive starN_ne : nat -> state -> trace -> state -> Prop :=
  | starN_ne_refl : forall s, starN_ne O s E0 s
  | starN_ne_step : forall n s t1 s' t2 s'' t,
      no_ext s -> step1 ge s t1 s' -> starN_ne n s' t2 s'' -> t = t1 ** t2 ->
      starN_ne (Datatypes.S n) s t s''.

(** Only the external calls and the builtins emit events, so such a run has the empty
    trace. *)
Lemma no_ext_step_E0 : forall s t s', step1 ge s t s' -> no_ext s -> t = E0.
Proof.
  destruct 1; simpl; intros; auto; contradiction.
Qed.

Lemma starN_ne_E0 : forall n s t s', starN_ne n s t s' -> t = E0.
Proof.
  induction 1 as [| n s t1 s' t2 s'' t NE ST R IH E]; auto.
  rewrite E, IH, (no_ext_step_E0 _ _ _ ST NE); auto.
Qed.

Lemma starN_ne_match : forall n s t s', starN_ne n s t s' -> forall ts, match_states s ts ->
  exists ts', starN step1 tge n ts t ts' /\ match_states s' ts'.
Proof.
  induction 1 as [| n s t1 s' t2 s'' t NE ST R IH E]; intros ts MS.
  - exists ts; split; auto. constructor.
  - destruct (step_match _ _ MS _ _ ST NE) as (ts1 & ST1 & MS1).
    destruct (IH _ MS1) as (ts2 & ST2 & MS2).
    exists ts2; split; auto. econstructor; eauto.
Qed.

(** A run of [n] steps of [p] in which every state before the last that calls an external
    function or runs a builtin calls one that meets [P] ([Globals.ax P]). *)
Inductive starN_ax (P : external_function -> Prop) : nat -> state -> trace -> state -> Prop :=
  | starN_ax_refl : forall s, starN_ax P O s E0 s
  | starN_ax_step : forall n s t1 s' t2 s'' t,
      Globals.ax P s -> step1 ge s t1 s' -> starN_ax P n s' t2 s'' -> t = t1 ** t2 ->
      starN_ax P (Datatypes.S n) s t s''.

Hypothesis MAIN : prog_main q = prog_main p.
Hypothesis S_main : S (prog_main p) = true.

Lemma initial_match : forall s0 tm0, initial_state p s0 -> Genv.init_mem q = Some tm0 ->
  exists ts0, initial_state q ts0 /\ match_states s0 ts0.
Proof.
  intros s0 tm0 I TIM. inversion I as [b f m0 ge0 IM FS FF TY]; subst.
  destruct (gm_symb _ gmatch_j0 _ _ S_main FS) as (b' & TF & J).
  destruct (gm_funct _ gmatch_j0 _ _ _ _ J FF) as (_ & TFF & OK).
  exists (Callstate f nil Kstop tm0); split.
  - eapply initial_state_intro; eauto. rewrite MAIN; exact TF.
  - apply ms_call with (j := j0) (e := empty_env); auto.
    all: first [ apply gmatch_j0 | apply init_inject; auto | constructor
               | rewrite <- (Genv.init_mem_genv_next _ IM); apply Ple_refl ].
Qed.

Lemma final_match : forall s ts r, match_states s ts -> final_state s r -> final_state ts r.
Proof.
  intros s ts r MS F. inv F. inv MS.
  match goal with [ H : Val.inject _ (Vint _) _ |- _ ] => inv H end.
  match goal with [ H : match_cont _ _ Kstop _ |- _ ] => inv H end.
  constructor.
Qed.

(** T3 in the run-transport form: a terminating run of [p] that calls no external function
    and runs no builtin is a run of [q] with the same number of steps, the same (empty)
    trace and the same result. *)
Theorem run_transport : forall n s0 t s1 r,
  (exists tm0, Genv.init_mem q = Some tm0) ->
  initial_state p s0 -> starN_ne n s0 t s1 -> final_state s1 r ->
  exists ts0 ts1, initial_state q ts0 /\ starN step1 tge n ts0 t ts1 /\ final_state ts1 r.
Proof.
  intros n s0 t s1 r [tm0 TIM] I R F.
  destruct (initial_match _ _ I TIM) as (ts0 & TI & MS).
  destruct (starN_ne_match _ _ _ _ R _ MS) as (ts1 & TR & MS1).
  exists ts0, ts1; split; auto; split; auto. eapply final_match; eauto.
Qed.

(** * Runs with admitted external calls (L2 and L4)

    [match_ax]: a state related to a state of [q] runs a builtin that meets [BOK] or calls an
    external that meets [XOK], if any (a related [State] runs a statement of a function of [S],
    and a related [Callstate] calls a function of [S]).  [ax_step_E0]: a step whose external
    call or builtin, if any, is [silent] (its calls in [p]'s environment have the empty trace)
    has the empty trace.  [starN_adm]: when every external that meets [BOK] or [XOK] meets
    [ext_sim], every run of [p] from a related state is a [starN_ax] at those externals and a
    run of [q] with the same number of steps and the same trace, between related states, and
    that trace is empty when those externals are moreover silent. *)
Lemma match_ax : forall s ts, match_states s ts -> Globals.ax (fun ef => BOK ef \/ XOK ef) s.
Proof.
  intros s ts MS; destruct MS; simpl; auto.
  - match goal with H : stmt_ok _ ?st |- context [?st] => destruct st; simpl in H |- *; tauto end.
  - match goal with H : fd_ok ?f |- context [?f] => destruct f; simpl in H |- *; tauto end.
Qed.

Definition silent (ef : external_function) : Prop :=
  forall vargs m t v m', external_call ef ge vargs m t v m' -> t = E0.

Lemma ax_step_E0 : forall s t s', step1 ge s t s' -> Globals.ax silent s -> t = E0.
Proof.
  destruct 1; simpl; intros; auto; match goal with SI : silent _ |- _ => eapply SI; eassumption end.
Qed.

(** L4: at a table of rows with [row_ok] whose kinds are silent, every external of the table is
    silent; with [starN_adm] or [run_transport_adm], every such run has the empty trace. *)
Lemma silent_rows : forall rows, Forall row_ok rows -> Forall (fun r => kind_E0 (snd r)) rows ->
  forall ef, In ef (map fst rows) -> silent ef.
Proof.
  intros rows F E ef I. apply in_map_iff in I. destruct I as ([ef' K] & EQ & I). simpl in EQ; subst ef'.
  destruct (proj1 (Forall_forall _ _) F _ I) as (UP & _ & _).
  intros vargs m t v m' EC. exact (proj1 (Forall_forall _ _) E _ I _ _ _ _ _ _ (UP _ _ _ _ _ EC)).
Qed.

Lemma ax_mono : forall (P Q : external_function -> Prop), (forall ef, P ef -> Q ef) ->
  forall s, Globals.ax P s -> Globals.ax Q s.
Proof.
  intros P Q PQ s. destruct s as [f st k e le m | fd vs k m | v k m]; [destruct st | destruct fd |];
    simpl; auto.
Qed.

Lemma starN_adm : (forall ef, BOK ef \/ XOK ef -> ext_sim ef) -> forall n s t s',
  starN step1 ge n s t s' -> forall ts, match_states s ts ->
  starN_ax (fun ef => BOK ef \/ XOK ef) n s t s' /\
  ((forall ef, BOK ef \/ XOK ef -> silent ef) -> t = E0) /\
  exists ts', starN step1 tge n ts t ts' /\ match_states s' ts'.
Proof.
  intros AD. induction 1 as [s | n s t t1 s' t2 s'' ST R IH E]; intros ts MS.
  - split; [constructor | split; [auto | exists ts; split; auto; constructor]].
  - pose proof (match_ax _ _ MS) as AX.
    destruct (step_adm _ _ MS _ _ ST (ax_mono _ _ AD _ AX)) as (ts1 & ST1 & MS1).
    destruct (IH _ MS1) as (A2 & T2 & ts2 & ST2 & MS2).
    split; [exact (starN_ax_step _ n s t1 s' t2 s'' t AX ST A2 E) | split].
    + intros SI. rewrite E, (T2 SI), (ax_step_E0 _ _ _ ST (ax_mono _ _ SI _ AX)). reflexivity.
    + exists ts2; split; auto. econstructor; eauto.
Qed.

(** T3 in the run-transport form at admitted externals: when every external that meets [BOK]
    or [XOK] meets [ext_sim] (for instance every external of a table of rows with [row_ok],
    [ext_sim_rows]), every terminating run of [p] is a run of [q] with the same number of
    steps, the same trace and the same result, and the trace is empty when those externals
    are silent. *)
Theorem run_transport_adm : (forall ef, BOK ef \/ XOK ef -> ext_sim ef) -> forall n s0 t s1 r,
  (exists tm0, Genv.init_mem q = Some tm0) ->
  initial_state p s0 -> starN step1 ge n s0 t s1 -> final_state s1 r ->
  ((forall ef, BOK ef \/ XOK ef -> silent ef) -> t = E0) /\
  exists ts0 ts1, initial_state q ts0 /\ starN step1 tge n ts0 t ts1 /\ final_state ts1 r.
Proof.
  intros AD n s0 t s1 r [tm0 TIM] I R F.
  destruct (initial_match _ _ I TIM) as (ts0 & TI & MS).
  destruct (starN_adm AD _ _ _ _ R _ MS) as (_ & T0 & ts1 & TR & MS1).
  split; [exact T0 |]. exists ts0, ts1; split; auto; split; auto. eapply final_match; eauto.
Qed.

(** T3 in the run-transport form, every run: when no function of [S] is external and none
    runs a builtin (empty flags, so [S_fun] and [S_ext] say so), every terminating run of [p]
    has the empty trace and is a run of [q] with the same number of steps and the same
    result ([run_transport_adm] at empty flags). *)
Theorem run_transport_all : (forall ef, ~ BOK ef) -> (forall ef, ~ XOK ef) -> forall n s0 t s1 r,
  (exists tm0, Genv.init_mem q = Some tm0) ->
  initial_state p s0 -> starN step1 ge n s0 t s1 -> final_state s1 r ->
  t = E0 /\ exists ts0 ts1, initial_state q ts0 /\ starN step1 tge n ts0 t ts1 /\ final_state ts1 r.
Proof.
  intros NB NX n s0 t s1 r TIM I R F.
  assert (V : forall ef, BOK ef \/ XOK ef -> False) by (intros ef [B | X]; [exact (NB ef B) | exact (NX ef X)]).
  destruct (run_transport_adm (fun ef H => False_ind _ (V ef H)) n s0 t s1 r TIM I R F) as (T0 & G).
  split; [apply T0; intros ef H; destruct (V ef H) | exact G].
Qed.

End TRANSPORT.

End FLAGS.
