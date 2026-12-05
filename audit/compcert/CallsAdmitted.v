(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** * D: [calls_admitted] for every program that passes a check

  [InternalizeOn.internalize_on] replaces external helpers by internal bodies at the
  arguments a predicate [A] admits, given [calls_admitted fe A p]: every call state at an
  external function that a run of [p] reaches has arguments [A] admits.  This file gives a
  boolean check on the program text and proves that it implies [calls_admitted], at every
  Clight program and every function entry whose environment holds only the function's
  parameters and variables (both of Clight's, [entry1_locals] and [entry2_locals]).
  - [adm]: a table that gives, for some external functions, a boolean test of the argument
    list ([None]: every argument list is admitted); [admits adm] is the predicate
    [internalize_on] takes.
  - [const_val], [const_args]: the value of an argument built from integer constants, sizes of
    [scalar] types and casts, the same in every environment and memory ([const_val_eval], [const_args_eval]).
  - [prog_ok adm p]: every call in the body of every internal function of [p] is direct
    (the callee is [Evar id] of a function type, [id] not a parameter or variable of the
    function, so the call goes to the global [id]), and at a callee that is an external
    function with a test in [adm] the arguments are constants that pass the test; [main],
    if it is such an external function, passes the test at no arguments.  Calls of
    internal functions and of externals without a test are not constrained.
  - [prog_ok_calls_admitted]: [prog_ok adm p = true] gives [calls_admitted fe (admits adm) p],
    by an invariant of the states a run reaches ([inv]: the current function, statement and
    continuation pass the check, the environment holds only the function's names, and a call
    state at an external function has admitted arguments).
  - [ctor_adm], [ctor_admits], [ctor_calls_admitted]: the instance at [lean_alloc_ctor]
    ([EF_external "lean_alloc_ctor" sig_alloc_ctor]) with [ctor_spec]'s bounds, the
    predicate of HelperCtor.v's [alloc_ctor_ext_meets_on]; the same check covers every other
    helper by its own entry in a table ([adm_table]).
  - [ctor_internalizes_on]: the step [ion_body] of [internalized_on] at [lean_alloc_ctor]:
    an internal function of the external's type whose body meets the field
    [alloc_init_sem ctor_spec] replaces the external; its [ext_meets_on] premise is
    [HelperCtor.alloc_ctor_ext_meets_on] at the arguments [ctor_adm] admits.  Every program
    pair.
  - [ext_prog t p]: [p] with each definition at an identifier of the table of helpers [t]
    replaced by the table's function there; [ext_bodies fe A t p]: at each identifier of [t],
    every definition of [p] is an internal function that internalizes the table's function;
    [ext_internalized_on]: then [ext_prog t p] is internalized into [p]; [ext_internalize_on]:
    at [function_entry2], if [ext_prog t p] passes [prog_ok adm], [semantics2] of
    [ext_prog t p] is simulated by [semantics2 p].  Every program, every table of helpers and
    every admission table.  [ctor_bodies]: the one-entry table at [lean_alloc_ctor], at a
    program with distinct names whose body there meets the field at [function_entry2]
    (Ctor<X>.alloc_ctor_export's form).  helper_exports.sh --adm applies them at the seven
    exports after SimplLocals (Adm<X>.export_internalize_on).
  - [simpl_ext_prog]: SimplLocals commutes with [ext_prog] at a table of externals
    ([ext_only]).  [ext_route]: from CompCert's own proofs
    ([ClightBackendSemantics.simpl_correct], SimplLocals, and
    [ClightBackendSemantics.back_correct], the passes from Cshmgen on, at the compilation
    [Compiler.transf_clight_program p = OK tp] of the program [p] with the helpers' bodies) and
    [ext_internalize_on]'s simulation, [Clight.semantics1] of [p] with the table's bodies
    replaced by externals is simulated by [Asm.semantics tp].  Every program and table of
    externals.  [ctor_route]:
    [ext_route] at the one-entry table at [lean_alloc_ctor], from [ctor_bodies] and
    [ext_internalize_on], with [extcall_properties] at [lean_alloc_ctor] from CompCert's
    [Events.external_functions_properties] (premise: the runtime record); every program.  helper_exports.sh --adm applies it at the seven
    exports (Adm<X>.export_route, one program each), and WrapOfInternalize.v at wrapOf's field
    entry.
  Scope: every Clight program and every table; the check refuses calls through function
  pointers or local names, and arguments of a tested helper that are not constants. *)

From Stdlib Require Import String List.
From compcert Require Import Coqlib Maps Errors AST Integers Values Memory Globalenvs.
From compcert Require Import Events Smallstep Ctypes Cop Clight.
From compcert Require SimplLocals Asm Compiler.
Require Import Bridge.Internalize Bridge.InternalizeOn.
Require Bridge.LeanRuntimeContracts Bridge.HelperCtor Bridge.ClightBackendSemantics.

(** ** Constant arguments *)

Definition nonptr (v: val) : bool := match v with Vptr _ _ => false | _ => true end.

(** A type whose size does not depend on the composite environment. *)
Definition scalar (t: type) : bool :=
  match t with Tstruct _ _ | Tunion _ _ | Tarray _ _ _ => false | _ => true end.

Lemma sizeof_scalar: forall env env' t, scalar t = true -> sizeof env t = sizeof env' t.
Proof. intros env env' t S. destruct t; try discriminate S; reflexivity. Qed.

(** The value of an integer constant, of the size of a [scalar] type, or of a cast of one, if it
    is not a pointer. *)
Fixpoint const_val (a: expr) : option val :=
  match a with
  | Econst_int i _ => Some (Vint i)
  | Econst_long i _ => Some (Vlong i)
  | Esizeof t _ => if scalar t then Some (Vptrofs (Ptrofs.repr (sizeof (PTree.empty _) t))) else None
  | Ecast b ty =>
      match const_val b with
      | Some v =>
          match sem_cast v (typeof b) ty Mem.empty with
          | Some w => if nonptr w then Some w else None
          | None => None
          end
      | None => None
      end
  | _ => None
  end.

(** The arguments [al] cast to the parameter types [tyl], as [eval_exprlist] casts them. *)
Fixpoint const_args (al: list expr) (tyl: list type) : option (list val) :=
  match al, tyl with
  | nil, nil => Some nil
  | a :: al', ty :: tyl' =>
      match const_val (Ecast a ty), const_args al' tyl' with
      | Some v, Some vs => Some (v :: vs)
      | _, _ => None
      end
  | _, _ => None
  end.

(** A cast of a value that is not a pointer does not read the memory. *)
Lemma sem_cast_nonptr: forall v t1 t2 m m', nonptr v = true ->
  sem_cast v t1 t2 m = sem_cast v t1 t2 m'.
Proof.
  intros v t1 t2 m m' N. destruct v; try discriminate N;
  unfold sem_cast; destruct (classify_cast t1 t2); reflexivity.
Qed.

Lemma const_val_nonptr: forall a v, const_val a = Some v -> nonptr v = true.
Proof.
  induction a; cbn [const_val]; intros v E; try discriminate E.
  - injection E as <-. reflexivity.
  - injection E as <-. reflexivity.
  - destruct (const_val a) as [w|]; [|discriminate E].
    destruct (sem_cast w (typeof a) t Mem.empty) as [u|]; [|discriminate E].
    destruct (nonptr u) eqn:N; [injection E as <-; exact N | discriminate E].
  - destruct (scalar t) eqn:S; [injection E as <- | discriminate E].
    unfold Vptrofs. destruct Archi.ptr64; reflexivity.
Qed.

(** In every environment and memory, a constant evaluates to [const_val]'s value only. *)
Lemma const_val_eval: forall ge e le m a v w, const_val a = Some v ->
  eval_expr ge e le m a w -> w = v.
Proof.
  intros ge e le m. induction a; cbn [const_val]; intros v w E X; try discriminate E.
  - injection E as <-. inv X; [reflexivity | inv H].
  - injection E as <-. inv X; [reflexivity | inv H].
  - destruct (const_val a) as [u|] eqn:C; [|discriminate E].
    destruct (sem_cast u (typeof a) t Mem.empty) as [u'|] eqn:S; [|discriminate E].
    destruct (nonptr u') eqn:N; [injection E as <- | discriminate E].
    inv X; [|match goal with H: eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end].
    match goal with H: eval_expr _ _ _ _ a _ |- _ => rewrite (IHa _ _ eq_refl H) in * end.
    rewrite (sem_cast_nonptr _ _ _ _ Mem.empty (const_val_nonptr _ _ C)) in *. congruence.
  - destruct (scalar t) eqn:S; [injection E as <- | discriminate E].
    inv X; [|match goal with H: eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end].
    rewrite (sizeof_scalar ge (PTree.empty _) t S). reflexivity.
Qed.

Lemma const_args_eval: forall ge e le m al tyl vl vs, const_args al tyl = Some vs ->
  eval_exprlist ge e le m al tyl vl -> vl = vs.
Proof.
  intros ge e le m al tyl vl vs E X. revert vs E. induction X; cbn [const_args]; intros vs E.
  - injection E as <-. reflexivity.
  - destruct (const_val (Ecast a ty)) as [u|] eqn:C; [|discriminate E].
    destruct (const_args bl tyl) as [us|]; [|discriminate E]. injection E as <-.
    rewrite (IHX _ eq_refl). f_equal.
    apply (const_val_eval ge e le m (Ecast a ty) u v2 C). econstructor; eauto.
Qed.

(** ** The check *)

(** The names of a function's parameters and variables: the domain of its environment. *)
Definition locals (f: function) : list ident := var_names (fn_params f ++ fn_vars f).

Definition is_local (L: list ident) (id: ident) : bool := existsb (Pos.eqb id) L.

Section CHECK.

(** The table: an argument test per external function, or [None] (every argument list). *)
Variable adm: external_function -> option (list val -> bool).

Definition admits (ef: external_function) (vargs: list val) : Prop :=
  match adm ef with Some g => g vargs = true | None => True end.

(** The test of the external function defined at [id], if it has one. *)
Definition guard (defs: PTree.t (globdef fundef type)) (id: ident) : option (list val -> bool) :=
  match defs ! id with
  | Some (Gfun (External ef _ _ _)) => adm ef
  | _ => None
  end.

(** A call of [a] on [al] in a function whose local names are [L]: a direct call of the
    global [id], with constant arguments that pass [id]'s test if it has one. *)
Definition call_ok (defs: PTree.t (globdef fundef type)) (L: list ident) (a: expr) (al: list expr) : bool :=
  match a with
  | Evar id (Tfunction targs _ _) =>
      negb (is_local L id) &&
      match guard defs id with
      | Some g => match const_args al targs with Some vs => g vs | None => false end
      | None => true
      end
  | _ => false
  end.

Fixpoint stmt_ok (defs: PTree.t (globdef fundef type)) (L: list ident) (s: statement) {struct s} : bool :=
  match s with
  | Scall _ a al => call_ok defs L a al
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 => stmt_ok defs L s1 && stmt_ok defs L s2
  | Sswitch _ ls => lstmt_ok defs L ls
  | Slabel _ s1 => stmt_ok defs L s1
  | _ => true
  end
with lstmt_ok (defs: PTree.t (globdef fundef type)) (L: list ident) (ls: labeled_statements) {struct ls} : bool :=
  match ls with
  | LSnil => true
  | LScons _ s1 ls' => stmt_ok defs L s1 && lstmt_ok defs L ls'
  end.

Definition fun_ok (defs: PTree.t (globdef fundef type)) (f: function) : bool :=
  stmt_ok defs (locals f) (fn_body f).

(** The check of a program: every internal function's body, and [main]. *)
Definition prog_ok (p: program) : bool :=
  forallb (fun d => match snd d with Gfun (Internal f) => fun_ok (prog_defmap p) f | _ => true end)
    (prog_defs p) &&
  match guard (prog_defmap p) (prog_main p) with Some g => g nil | None => true end.

(** ** The invariant *)

(** A function entry whose environment holds only the function's parameters and variables. *)
Definition entry_locals (fe: entry) : Prop :=
  forall ge f vargs m e le m', fe ge f vargs m e le m' ->
  forall id x, e ! id = Some x -> In id (locals f).

Definition env_in (L: list ident) (e: env) : Prop := forall id x, e ! id = Some x -> In id L.

Section INV.

Variable defs: PTree.t (globdef fundef type).

Fixpoint cont_ok (L: list ident) (k: cont) : Prop :=
  match k with
  | Kstop => True
  | Kseq s k' => stmt_ok defs L s = true /\ cont_ok L k'
  | Kloop1 s1 s2 k' | Kloop2 s1 s2 k' => stmt_ok defs L s1 = true /\ stmt_ok defs L s2 = true /\ cont_ok L k'
  | Kswitch k' => cont_ok L k'
  | Kcall _ f e _ k' => fun_ok defs f = true /\ env_in (locals f) e /\ cont_ok (locals f) k'
  end.

Definition fd_ok (fd: fundef) (vargs: list val) : Prop :=
  match fd with
  | Internal f => fun_ok defs f = true
  | External ef _ _ _ => admits ef vargs
  end.

Definition inv (s: state) : Prop :=
  match s with
  | State f st k e _ _ =>
      fun_ok defs f = true /\ stmt_ok defs (locals f) st = true /\ cont_ok (locals f) k /\ env_in (locals f) e
  | Callstate fd vargs k _ => fd_ok fd vargs /\ forall L, cont_ok L k
  | Returnstate _ k _ => forall L, cont_ok L k
  end.

Lemma call_cont_ok: forall L k, cont_ok L k -> forall L', cont_ok L' (call_cont k).
Proof.
  intros L k. induction k; cbn [cont_ok call_cont]; intros H L'; try tauto.
  - exact (IHk (proj2 H) L').
  - exact (IHk (proj2 (proj2 H)) L').
  - exact (IHk (proj2 (proj2 H)) L').
  - exact (IHk H L').
Qed.

Lemma is_call_cont_ok: forall L k, is_call_cont k -> cont_ok L k -> forall L', cont_ok L' k.
Proof. intros L k C H L'. destruct k; cbn in C; try contradiction; exact H. Qed.

Lemma seq_of_labeled_ok: forall L ls, lstmt_ok defs L ls = true ->
  stmt_ok defs L (seq_of_labeled_statement ls) = true.
Proof.
  intros L. induction ls; cbn; intros H; [reflexivity|].
  apply andb_true_iff in H. apply andb_true_iff. split; [apply H | apply IHls, H].
Qed.

Lemma select_switch_ok: forall L n ls, lstmt_ok defs L ls = true ->
  lstmt_ok defs L (select_switch n ls) = true.
Proof.
  intros L n ls H. unfold select_switch.
  assert (D: forall ls, lstmt_ok defs L ls = true -> lstmt_ok defs L (select_switch_default ls) = true).
  { induction ls0; cbn; intros X; [exact X|]. destruct o; [|exact X].
    apply IHls0. apply andb_true_iff in X. apply X. }
  assert (C: forall ls ls', lstmt_ok defs L ls = true -> select_switch_case n ls = Some ls' ->
    lstmt_ok defs L ls' = true).
  { induction ls0; cbn; intros ls' X E; [discriminate E|]. destruct o as [c|].
    - destruct (zeq c n); [injection E as <-; exact X|].
      apply andb_true_iff in X. exact (IHls0 _ (proj2 X) E).
    - apply andb_true_iff in X. exact (IHls0 _ (proj2 X) E). }
  destruct (select_switch_case n ls) as [ls'|] eqn:E; [exact (C _ _ H E) | exact (D _ H)].
Qed.

Lemma find_label_ok: forall lbl L s k s' k', stmt_ok defs L s = true -> cont_ok L k ->
  find_label lbl s k = Some (s', k') -> stmt_ok defs L s' = true /\ cont_ok L k'
with find_label_ls_ok: forall lbl L ls k s' k', lstmt_ok defs L ls = true -> cont_ok L k ->
  find_label_ls lbl ls k = Some (s', k') -> stmt_ok defs L s' = true /\ cont_ok L k'.
Proof.
  - intros lbl L s. destruct s; cbn [find_label stmt_ok]; intros k s' k' H K E; try discriminate E.
    + apply andb_true_iff in H. destruct H as [H1 H2].
      destruct (find_label lbl s1 (Kseq s2 k)) as [[s0 k0]|] eqn:F.
      * injection E as <- <-. exact (find_label_ok lbl L s1 (Kseq s2 k) _ _ H1 (conj H2 K) F).
      * exact (find_label_ok lbl L s2 _ _ _ H2 K E).
    + apply andb_true_iff in H. destruct H as [H1 H2].
      destruct (find_label lbl s1 k) as [[s0 k0]|] eqn:F.
      * injection E as <- <-. exact (find_label_ok lbl L s1 _ _ _ H1 K F).
      * exact (find_label_ok lbl L s2 _ _ _ H2 K E).
    + apply andb_true_iff in H. destruct H as [H1 H2].
      destruct (find_label lbl s1 (Kloop1 s1 s2 k)) as [[s0 k0]|] eqn:F.
      * injection E as <- <-. exact (find_label_ok lbl L s1 (Kloop1 s1 s2 k) _ _ H1 (conj H1 (conj H2 K)) F).
      * exact (find_label_ok lbl L s2 (Kloop2 s1 s2 k) _ _ H2 (conj H1 (conj H2 K)) E).
    + exact (find_label_ls_ok lbl L l (Kswitch k) _ _ H K E).
    + destruct (ident_eq lbl l) as [_|_].
      * injection E as <- <-. exact (conj H K).
      * exact (find_label_ok lbl L s _ _ _ H K E).
  - intros lbl L ls. destruct ls; cbn [find_label_ls lstmt_ok]; intros k s' k' H K E; [discriminate E|].
    apply andb_true_iff in H. destruct H as [H1 H2].
    destruct (find_label lbl s (Kseq (seq_of_labeled_statement ls) k)) as [[s0 k0]|] eqn:F.
    + injection E as <- <-.
      exact (find_label_ok lbl L s (Kseq (seq_of_labeled_statement ls) k) _ _ H1 (conj (seq_of_labeled_ok L ls H2) K) F).
    + exact (find_label_ls_ok lbl L ls k _ _ H2 K E).
Qed.

End INV.

Lemma alloc_variables_dom: forall ge e0 m vars e m', alloc_variables ge e0 m vars e m' ->
  forall id x, e ! id = Some x -> (exists y, e0 ! id = Some y) \/ In id (var_names vars).
Proof.
  induction 1; intros id0 x E; [left; exists x; exact E|].
  destruct (IHalloc_variables id0 x E) as [[y Y] | I].
  - rewrite PTree.gsspec in Y. destruct (peq id0 id) as [->|N].
    + right. left. reflexivity.
    + left. exists y. exact Y.
  - right. right. exact I.
Qed.

Lemma entry1_locals: entry_locals function_entry1.
Proof.
  intros ge f vargs m e le m' H id x E. inv H.
  destruct (alloc_variables_dom _ _ _ _ _ _ H1 id x E) as [[y Y] | I].
  - rewrite PTree.gempty in Y. discriminate Y.
  - exact I.
Qed.

Lemma entry2_locals: entry_locals function_entry2.
Proof.
  intros ge f vargs m e le m' H id x E. inv H.
  destruct (alloc_variables_dom _ _ _ _ _ _ H3 id x E) as [[y Y] | I].
  - rewrite PTree.gempty in Y. discriminate Y.
  - unfold locals, var_names. rewrite map_app. apply in_or_app. right. exact I.
Qed.

Section PROGRAM.

Variable fe: entry.
Hypothesis FL: entry_locals fe.
Variable p: program.
Hypothesis OK: prog_ok p = true.

Let ge := globalenv p.
Let defs := prog_defmap p.

Lemma internal_ok: forall b f, Genv.find_funct_ptr ge b = Some (Internal f) -> fun_ok defs f = true.
Proof.
  intros b f F. destruct (Genv.find_funct_ptr_inversion p b F) as [id I].
  apply andb_true_iff in OK. destruct OK as [A _]. rewrite forallb_forall in A.
  exact (A _ I).
Qed.

Lemma found_def: forall id b fd, Genv.find_symbol ge id = Some b -> Genv.find_funct_ptr ge b = Some fd ->
  defs ! id = Some (Gfun fd).
Proof.
  intros id b fd S F. apply Genv.find_def_symbol. exists b. split; [exact S|].
  apply Genv.find_funct_ptr_iff. exact F.
Qed.

Lemma guard_external: forall (dm: PTree.t (globdef fundef type)) id ef targs tres cc,
  dm ! id = Some (Gfun (External ef targs tres cc)) -> guard dm id = adm ef.
Proof. intros dm id ef targs tres cc D. unfold guard. rewrite D. reflexivity. Qed.

(** The callee's definition passes [fd_ok]: a direct call goes to the global it names. *)
Lemma call_target_ok: forall f e le m a al tyargs tyres cconv vf vargs fd,
  env_in (locals f) e -> call_ok defs (locals f) a al = true ->
  classify_fun (typeof a) = fun_case_f tyargs tyres cconv ->
  eval_expr ge e le m a vf -> eval_exprlist ge e le m al tyargs vargs ->
  Genv.find_funct ge vf = Some fd -> fd_ok defs fd vargs.
Proof.
  intros f e le m a al tyargs tyres cconv vf vargs fd EI C CF Ev El F.
  destruct a; try discriminate C. destruct t; try discriminate C.
  cbn [call_ok] in C. apply andb_true_iff in C. destruct C as [NL C].
  cbn in CF. injection CF as <- <- <-.
  inv Ev. match goal with H: eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv H end.
  - exfalso. match goal with H: e ! i = Some _ |- _ => apply EI in H; rename H into IL end.
    unfold is_local in NL. apply negb_true_iff in NL.
    assert (X: existsb (Pos.eqb i) (locals f) = true) by (apply existsb_exists; exists i; split; [exact IL | apply Pos.eqb_refl]).
    congruence.
  - match goal with H: deref_loc _ _ _ _ _ _ |- _ => inv H end;
      try match goal with H: access_mode _ = _ |- _ => discriminate H end.
    unfold Genv.find_funct in F. destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero) as [_|N]; [|congruence].
    match goal with H: Genv.find_symbol _ i = Some _ |- _ => pose proof (found_def _ _ _ H F) as D end.
    destruct fd as [g|ef targs' tres' cc'].
    + exact (internal_ok _ _ F).
    + cbn [fd_ok]. rewrite (guard_external _ _ _ _ _ _ D) in C. unfold admits.
      destruct (adm ef) as [g|]; [|exact I].
      destruct (const_args al l) as [vs|] eqn:CA; [|discriminate C].
      rewrite (const_args_eval _ _ _ _ _ _ _ _ CA El). exact C.
Qed.

Lemma inv_step: forall s t s', stepf fe ge s t s' -> inv defs s -> inv defs s'.
Proof.
  unfold stepf. intros s t s' H I. inv H; cbn [inv stmt_ok cont_ok] in *;
    repeat match goal with H: _ /\ _ |- _ => destruct H | H: (_ && _)%bool = true |- _ => apply andb_true_iff in H end;
    try solve [repeat split; auto].
  all: first
    [ (* call *) solve [split; [eapply call_target_ok; eauto | intros _; repeat split; auto]]
    | (* if *) solve [destruct b; repeat split; auto]
    | (* loop *) solve [repeat split; auto; apply andb_true_iff; split; auto]
    | (* return *) solve [intros L; eapply call_cont_ok; eauto]
    | (* return to a call continuation *) solve [intros L; eapply is_call_cont_ok; eauto]
    | (* switch *) solve [repeat split; auto; apply seq_of_labeled_ok, select_switch_ok; assumption]
    | (* goto *) solve [match goal with
        | Fo: fun_ok defs ?f = true, Ko: cont_ok defs (locals ?f) ?k,
          Hf: find_label ?lbl _ (call_cont ?k) = Some (?s, ?k') |- _ =>
            destruct (find_label_ok defs lbl (locals f) (fn_body f) (call_cont k) s k' Fo
              (call_cont_ok defs _ k Ko (locals f)) Hf) as [S K]
        end; repeat split; auto]
    | (* function entry *) solve [repeat split; auto; intros id x E; eapply FL; eauto]
    | (* return state *) solve [match goal with Hk: list ident -> _ |- _ => destruct (Hk nil) as (? & ? & ?) end;
        repeat split; auto] ].
Qed.

Lemma inv_init: forall s, initial_state p s -> inv defs s.
Proof.
  intros s H. inv H. cbn [inv]. split; [|intros L; exact I].
  destruct f as [g|ef targs tres cc].
  - exact (internal_ok _ _ H2).
  - cbn [fd_ok]. apply andb_true_iff in OK. destruct OK as [_ M].
    rewrite (guard_external (prog_defmap p) _ _ _ _ _ (found_def _ _ _ H1 H2)) in M. unfold admits.
    destruct (adm ef); [exact M | exact I].
Qed.

Lemma inv_star: forall s t s', star (stepf fe) ge s t s' -> inv defs s -> inv defs s'.
Proof. induction 1; intros I; auto. apply IHstar. eapply inv_step; eauto. Qed.

(** THE CHECK GIVES [calls_admitted]: at every function entry whose environment holds only
    the function's names, every program that passes [prog_ok adm], every reachable call
    state at an external function has arguments [admits adm]. *)
Theorem prog_ok_calls_admitted: calls_admitted fe admits p.
Proof.
  intros s0 t ef targs tres cc vargs k m I R.
  exact (proj1 (inv_star _ _ _ R (inv_init _ I))).
Qed.

End PROGRAM.

End CHECK.

(** [prog_ok_calls_admitted] at Clight's two function entries. *)
Corollary prog_ok_calls_admitted1: forall adm p, prog_ok adm p = true ->
  calls_admitted function_entry1 (admits adm) p.
Proof. intros adm p OK. exact (prog_ok_calls_admitted adm _ entry1_locals p OK). Qed.

Corollary prog_ok_calls_admitted2: forall adm p, prog_ok adm p = true ->
  calls_admitted function_entry2 (admits adm) p.
Proof. intros adm p OK. exact (prog_ok_calls_admitted adm _ entry2_locals p OK). Qed.

(** ** Tables *)

(** A table from a list of external functions and their tests (the first entry of an
    external function counts). *)
Fixpoint adm_table (l: list (external_function * (list val -> bool))) (ef: external_function) :
    option (list val -> bool) :=
  match l with
  | nil => None
  | (ef', g) :: l' => if external_function_eq ef ef' then Some g else adm_table l' ef
  end.

(** [lean_alloc_ctor]'s test: the arguments [ctor_spec] accepts. *)
Definition ctor_ok (vargs: list val) : bool :=
  match LeanRuntimeContracts.ctor_spec vargs with Some _ => true | None => false end.

Definition ctor_ef : external_function :=
  EF_external "lean_alloc_ctor" LeanRuntimeContracts.sig_alloc_ctor.

Definition ctor_adm : external_function -> option (list val -> bool) := adm_table ((ctor_ef, ctor_ok) :: nil).

(** At [lean_alloc_ctor], [admits ctor_adm] is HelperCtor.v's predicate. *)
Lemma ctor_admits: forall vargs, admits ctor_adm ctor_ef vargs <-> LeanRuntimeContracts.ctor_spec vargs <> None.
Proof.
  intros vargs. unfold admits, ctor_adm, adm_table.
  destruct (external_function_eq ctor_ef ctor_ef) as [_|N]; [|congruence].
  unfold ctor_ok. destruct (LeanRuntimeContracts.ctor_spec vargs); split; congruence.
Qed.

(** THE INSTANCE AT [lean_alloc_ctor]: a program that passes [prog_ok ctor_adm] (direct
    calls, and constant arguments within lean.h's bounds at every call of
    [lean_alloc_ctor]) has [calls_admitted] at the predicate that is [ctor_spec]'s at
    [lean_alloc_ctor] and [True] elsewhere, at both function entries. *)
Theorem ctor_calls_admitted: forall p, prog_ok ctor_adm p = true ->
  calls_admitted function_entry1 (admits ctor_adm) p /\ calls_admitted function_entry2 (admits ctor_adm) p.
Proof. intros p OK. exact (conj (prog_ok_calls_admitted1 _ _ OK) (prog_ok_calls_admitted2 _ _ OK)). Qed.

(** ** A body at [lean_alloc_ctor] *)

(** THE STEP [ion_body] AT [lean_alloc_ctor]: in every pair of global environments [ge],
    [tge], an internal function [f] of the external's type whose body meets the field
    [alloc_init_sem ctor_spec ge] in [tge] internalizes [EF_external "lean_alloc_ctor"
    sig_alloc_ctor] at the predicate [admits ctor_adm].  [HelperCtor.alloc_ctor_ext_meets_on]
    at the arguments [ctor_spec] accepts, which are the ones [ctor_adm] admits
    ([ctor_admits]).  Premises: the runtime record at [external_functions_sem]
    and [extcall_properties] at [lean_alloc_ctor]. *)
Lemma ctor_internalizes_on fe (ge tge: genv) targs tres cc f :
  LeanRuntimeContracts.LeanRuntimeContracts external_functions_sem ->
  extcall_properties (external_functions_sem "lean_alloc_ctor" LeanRuntimeContracts.sig_alloc_ctor)
    LeanRuntimeContracts.sig_alloc_ctor ->
  type_of_function f = Tfunction targs tres cc ->
  body_meets fe (LeanRuntimeContracts.alloc_init_sem LeanRuntimeContracts.ctor_spec ge) f tge ->
  internalizes_on fe (admits ctor_adm) ge tge
    (External ctor_ef targs tres cc) (Internal f).
Proof.
  intros Rc EP TY BM.
  apply ion_body with (K := LeanRuntimeContracts.alloc_init_sem LeanRuntimeContracts.ctor_spec ge);
    [exact TY| |exact BM].
  intros vargs m t v m' AD X.
  exact (HelperCtor.alloc_ctor_ext_meets_on ge Rc EP vargs m t v m'
    (proj1 (ctor_admits vargs) AD) X).
Qed.

(** ** Bodies replaced by externals, at a table of helpers *)

(** The external function [ef] at the type of the internal function [f]. *)
Definition ext_fd (ef: external_function) (f: function) : fundef :=
  External ef (type_of_params (fn_params f)) (fn_return f) (fn_callconv f).

(** A table of helpers: the function that replaces the definitions at an identifier (the first
    entry of the identifier counts). *)
Fixpoint ext_find (t: list (ident * fundef)) (i: ident) : option fundef :=
  match t with
  | nil => None
  | (j, fd) :: t' => if Pos.eqb i j then Some fd else ext_find t' i
  end.

(** [p] with each definition at an identifier of the table [t] replaced by its function. *)
Definition ext_def (t: list (ident * fundef)) (d: ident * globdef fundef type) :
    ident * globdef fundef type :=
  match ext_find t (fst d) with Some fd => (fst d, Gfun fd) | None => d end.

Definition ext_prog (t: list (ident * fundef)) (p: program) : program := {|
  prog_defs := map (ext_def t) (prog_defs p);
  prog_public := prog_public p;
  prog_main := prog_main p;
  prog_types := prog_types p;
  prog_comp_env := prog_comp_env p;
  prog_comp_env_eq := prog_comp_env_eq p |}.

(** The table's helpers are bodies of [p] that internalize their entries: at each identifier
    of [t], every definition of [p] is an internal function [f], and [f] internalizes the
    table's function there. *)
Definition ext_bodies (fe: entry) A (t: list (ident * fundef)) (p: program) : Prop :=
  forall id fd g, ext_find t id = Some fd -> In (id, g) (prog_defs p) ->
  exists f, g = Gfun (Internal f) /\
  internalizes_on fe A (Clight.globalenv (ext_prog t p)) (Clight.globalenv p) fd (Internal f).

(** A PROGRAM WITH THE BODIES OF A TABLE REPLACED: if the table's helpers are bodies of [p]
    that internalize their entries, [ext_prog t p] is internalized into [p].  Every program,
    every table, every predicate and function entry. *)
Lemma ext_internalized_on fe A (p: program) t :
  ext_bodies fe A t p -> internalized_on fe A (ext_prog t p) p.
Proof.
  intros D. split; [|reflexivity].
  unfold ext_bodies in D.
  set (ge := Clight.globalenv (ext_prog t p)) in *.
  set (tge := Clight.globalenv p) in *.
  set (ctx := program_of_program (ext_prog t p)).
  unfold Linking.match_program, Linking.match_program_gen.
  split; [|split; reflexivity].
  change (AST.prog_defs (program_of_program p)) with (prog_defs p).
  change (AST.prog_defs ctx) with (map (ext_def t) (prog_defs p)).
  revert D. generalize (prog_defs p) as l.
  induction l as [|[i g] l IH]; intros D; cbn [map]; constructor.
  - unfold ext_def; cbn [fst snd]. destruct (ext_find t i) as [fd|] eqn:E.
    + destruct (D i fd g E (or_introl eq_refl)) as (f & -> & I).
      split; [reflexivity|]. econstructor; [apply Linking.linkorder_refl | exact I].
    + split; [reflexivity|]. destruct g as [fd|v].
      * econstructor; [apply Linking.linkorder_refl | apply ion_same].
      * constructor. destruct v; constructor; reflexivity.
  - apply IH. intros id fd g' E H. exact (D id fd g' E (or_intror H)).
Qed.

(** [internalize_on] AT A TABLE OF BODIES, AFTER SIMPLLOCALS: if the table's helpers are
    bodies of [p] that internalize their entries at [function_entry2] and [ext_prog t p] passes
    [prog_ok adm], then Clight's [semantics2] of [ext_prog t p] is simulated by [semantics2 p].
    Every program, every table and every admission table. *)
Theorem ext_internalize_on adm (p: program) t :
  ext_bodies function_entry2 (admits adm) t p ->
  prog_ok adm (ext_prog t p) = true ->
  forward_simulation (Clight.semantics2 (ext_prog t p)) (Clight.semantics2 p).
Proof.
  intros D OK.
  exact (internalize_on function_entry2 entry2_cenv _ _ p (ext_internalized_on _ _ p t D)
    (prog_ok_calls_admitted2 _ _ OK)).
Qed.

(** THE TABLE AT [lean_alloc_ctor]: if [p]'s definitions have distinct names and [p] defines
    [id] as an internal function [f] whose body meets the field [alloc_init_sem ctor_spec] at
    [function_entry2] at every symbol environment (Ctor<X>.alloc_ctor_export's form), the
    one-entry table [(id, ext_fd ctor_ef f)] has its body in [p] ([ctor_internalizes_on]).
    Premises: the runtime record and [extcall_properties] at [lean_alloc_ctor].  Every
    program. *)
Corollary ctor_bodies (p: program) id f :
  LeanRuntimeContracts.LeanRuntimeContracts external_functions_sem ->
  extcall_properties (external_functions_sem "lean_alloc_ctor" LeanRuntimeContracts.sig_alloc_ctor)
    LeanRuntimeContracts.sig_alloc_ctor ->
  list_norepet (prog_defs_names p) ->
  (prog_defmap p) ! id = Some (Gfun (Internal f)) ->
  (forall se, body_meets function_entry2
    (LeanRuntimeContracts.alloc_init_sem LeanRuntimeContracts.ctor_spec se) f (Clight.globalenv p)) ->
  ext_bodies function_entry2 (admits ctor_adm) ((id, ext_fd ctor_ef f) :: nil) p.
Proof.
  intros Rc EP NR DM BM i fd g E IN. cbn [ext_find] in E.
  destruct (Pos.eqb i id) eqn:Q; [|discriminate E]. apply Pos.eqb_eq in Q. subst i.
  injection E as <-. exists f. split.
  - rewrite (prog_defmap_norepet _ _ _ NR IN) in DM. congruence.
  - apply ctor_internalizes_on; [exact Rc | exact EP | reflexivity | apply BM].
Qed.

(** ** The route from the program with externals to CompCert's assembly *)

(** A table whose functions are all external. *)
Definition ext_only (t: list (ident * fundef)) : Prop :=
  forall i fd, ext_find t i = Some fd -> exists ef targs tres cc, fd = External ef targs tres cc.

(** One definition of [ext_def] at a pair. *)
Lemma ext_def_eq t i (g: globdef fundef type) :
  ext_def t (i, g) = match ext_find t i with Some fd => (i, Gfun fd) | None => (i, g) end.
Proof. reflexivity. Qed.

(** SIMPLLOCALS LEAVES EXTERNALS: if SimplLocals translates [p] to [p2], it translates [p] with
    the bodies at a table of externals replaced to [p2] with the same replacement (SimplLocals
    maps an external to itself, [SimplLocals.transf_fundef]).  Every program, every table of
    externals. *)
Lemma simpl_ext_prog t (p p2: program) :
  ext_only t -> SimplLocals.transf_program p = OK p2 ->
  SimplLocals.transf_program (ext_prog t p) = OK (ext_prog t p2).
Proof.
  intros X T.
  assert (M: forall l l2,
    @transf_globdefs fundef fundef type type (fun _ f => SimplLocals.transf_fundef f)
      (fun _ v => OK v) l = OK l2 ->
    @transf_globdefs fundef fundef type type (fun _ f => SimplLocals.transf_fundef f)
      (fun _ v => OK v) (map (ext_def t) l) = OK (map (ext_def t) l2)).
  { induction l as [|[i g] l IH]; intros l2 G.
    - cbn in G. injection G as <-. reflexivity.
    - destruct g as [fd0|v]; cbn [transf_globdefs transf_globvar bind] in G.
      + destruct (SimplLocals.transf_fundef fd0) as [fd0'|] eqn:F; [|discriminate G].
        destruct (@transf_globdefs fundef fundef type type (fun _ f => SimplLocals.transf_fundef f)
          (fun _ v => OK v) l) as [l'|] eqn:L; [|discriminate G].
        injection G as <-. specialize (IH l' eq_refl). cbn [map]. rewrite !ext_def_eq.
        destruct (ext_find t i) as [fd|] eqn:E.
        * destruct (X i fd E) as (ef & targs & tres & cc & ->).
          cbn [transf_globdefs bind SimplLocals.transf_fundef]. rewrite IH. reflexivity.
        * cbn [transf_globdefs bind]. rewrite F. cbn [bind]. rewrite IH. reflexivity.
      + destruct (@transf_globdefs fundef fundef type type (fun _ f => SimplLocals.transf_fundef f)
          (fun _ v => OK v) l) as [l'|] eqn:L; [|discriminate G].
        injection G as <-. specialize (IH l' eq_refl). cbn [map]. rewrite !ext_def_eq.
        destruct (ext_find t i) as [fd|] eqn:E.
        * destruct (X i fd E) as (ef & targs & tres & cc & ->).
          cbn [transf_globdefs bind SimplLocals.transf_fundef]. rewrite IH. reflexivity.
        * cbn [transf_globdefs transf_globvar bind]. rewrite IH. reflexivity. }
  unfold SimplLocals.transf_program, transform_partial_program, transform_partial_program2 in *.
  cbn [AST.prog_defs AST.prog_public AST.prog_main program_of_program ext_prog prog_defs] in *.
  destruct (@transf_globdefs fundef fundef type type (fun _ f => SimplLocals.transf_fundef f)
    (fun _ v => OK v) (prog_defs p)) as [l2|] eqn:G; [|discriminate T].
  cbn [bind] in T. injection T as <-. rewrite (M _ _ G). reflexivity.
Qed.

(** THE ROUTE AT SEMANTICS2: let SimplLocals translate [p] (the program as ccomp compiles it,
    with the helpers' bodies) to [p2], let [semantics2] of [p2] with the bodies of a table [t]
    of externals replaced be simulated by [semantics2 p2] ([ext_internalize_on]'s conclusion),
    and let CompCert's compiler compile [p] to the assembly [tp].  Then [Clight.semantics1] of
    [p] with the same bodies replaced ([ext_prog t p]) is simulated by [Asm.semantics tp]:
    CompCert's SimplLocals proof ([ClightBackendSemantics.simpl_correct]) at [simpl_ext_prog],
    the simulation, and CompCert's proofs of the passes from Cshmgen on
    ([ClightBackendSemantics.back_correct]) at [p]'s compilation.  The full compiler runs on
    [p] only, never on [ext_prog t p].  Every program, every table of externals. *)
Theorem ext_route t (p p2: program) tp :
  ext_only t ->
  SimplLocals.transf_program p = OK p2 ->
  forward_simulation (Clight.semantics2 (ext_prog t p2)) (Clight.semantics2 p2) ->
  Compiler.transf_clight_program p = OK tp ->
  forward_simulation (Clight.semantics1 (ext_prog t p)) (Asm.semantics tp).
Proof.
  intros X T I C.
  exact (compose_forward_simulations
    (ClightBackendSemantics.simpl_correct _ _ (simpl_ext_prog t p p2 X T))
    (compose_forward_simulations I (ClightBackendSemantics.back_correct p p2 tp T C))).
Qed.

(** The one-entry table at [lean_alloc_ctor] is a table of externals. *)
Lemma ctor_ext_only id f : ext_only ((id, ext_fd ctor_ef f) :: nil).
Proof.
  intros i fd E. cbn [ext_find] in E. destruct (Pos.eqb i id); [|discriminate E].
  injection E as <-. do 4 eexists. reflexivity.
Qed.

(** THE ROUTE AT [lean_alloc_ctor]: let SimplLocals translate [p] to [p2], let [p2]'s
    definitions have distinct names, let [p2] define [id] as an internal function [f] whose
    body meets the field [alloc_init_sem ctor_spec] at [function_entry2] at every symbol
    environment (exact final memory), and let [p2] with the external [ctor_ef] at [id] pass
    [prog_ok ctor_adm] (the facts helper_exports.sh --ctor and --adm prove at each export).  Then
    the assembly [tp] that CompCert's compiler gives from [p] simulates [Clight.semantics1] of
    [p] with the external at [id].  [ext_route] at [ctor_bodies] and [ext_internalize_on].
    Premise: the runtime record at [external_functions_sem].  The upper bound [ext_meets_on]
    needs ([extcall_properties] at [lean_alloc_ctor]) is CompCert's
    [Events.external_functions_properties], so it is not a premise.  Every
    program. *)
Corollary ctor_route (p p2: program) id f tp :
  LeanRuntimeContracts.LeanRuntimeContracts external_functions_sem ->
  SimplLocals.transf_program p = OK p2 ->
  list_norepet (prog_defs_names p2) ->
  (prog_defmap p2) ! id = Some (Gfun (Internal f)) ->
  (forall se, body_meets function_entry2
    (LeanRuntimeContracts.alloc_init_sem LeanRuntimeContracts.ctor_spec se) f (Clight.globalenv p2)) ->
  prog_ok ctor_adm (ext_prog ((id, ext_fd ctor_ef f) :: nil) p2) = true ->
  Compiler.transf_clight_program p = OK tp ->
  forward_simulation (Clight.semantics1 (ext_prog ((id, ext_fd ctor_ef f) :: nil) p)) (Asm.semantics tp).
Proof.
  intros Rc T NR DM BM OK C.
  exact (ext_route _ p p2 tp (ctor_ext_only id f) T
    (ext_internalize_on ctor_adm p2 _
      (ctor_bodies p2 id f Rc (external_functions_properties _ _) NR DM BM) OK) C).
Qed.
