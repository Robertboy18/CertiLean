(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** * D1: a runtime helper called as an external function, or compiled as an internal one

  The Lean-side Clight program [p] calls a lean.h helper as an external function, whose
  semantics the contract records constrain as premises; ccomp's export [p'] of the same C
  contains the helper's [static inline] body as an internal function instead.  For every
  pair of Clight programs [p], [p'] with [internalized fe p p'] (the definitions match one to
  one as in [Linking.match_program]: the same, or an external function of [p] replaced in
  [p'] by an internal one of the same type; the same composite types), [internalize] proves
  [forward_simulation (sem fe p) (sem fe p')], with CompCert's
  [Smallstep.forward_simulation_plus]: the match relation is
  equality of states, except that the call state of a replaced helper matches the call state
  of its body.  [fe] is any function-entry relation that depends on the global environment
  only through its composite environment ([fe_cenv]); [sem function_entry1 p] is
  [Clight.semantics1 p] and [sem function_entry2 p] is [Clight.semantics2 p] by definition
  ([sem_clight]), and [entry1_cenv], [entry2_cenv] prove [fe_cenv] for both.

  The premises.  For each replaced helper [ef] with body [f], a contract [K] (the outcomes it
  allows: arguments and memory before the call, trace, result and memory after it) such that
  the external's semantics meets [K] ([ext_meets]: every outcome [external_call ef] allows in
  [p], [K] allows) and the body meets [K] ([body_meets]: for every outcome [K] allows and
  every caller continuation, the call of [f] in [p'] at those arguments and that memory
  returns that result with that trace and exactly that memory).  Nothing else: every
  external call or builtin [p] can make, [p'] can make ([ext_pres]), because the two symbol
  environments are equal ([senv_eq], from [senv_ext]: equal symbols, public symbols, volatile
  blocks and next block make equal [Senv.t] records, by functional extensionality and
  [Classical_Prop.proof_irrelevance]).  CompCert's own route,
  [Events.external_call_symbols_preserved], uses its axiom [external_functions_properties],
  which the trusted list of compose/run.sh does not accept.

  Not the release route.  [ext_meets] bounds CompCert's Parameter [external_functions_sem]
  from above (the external allows only outcomes of [K]), while the contract records bound it
  from below (it allows the contract's outcomes), so no record gives it; and the compiled
  program, in which ccomp has the helper's body, never calls the helper as an external.  The
  release route is the direct lemmas of HelperBodies.v ([is_error_direct],
  [ctor_set_direct]), which state each body against its contract field and take no premise on
  the Parameter.  The results here stay as stated; [annot_sim] is their instance with no
  premise left, at the builtin [EF_annot_val], whose semantics is not the Parameter.

  Memory.  [body_meets] asks for the memory [K] says, exactly.  With [function_entry2] a body
  whose locals are all temporaries ([fn_vars = nil], as SimplLocals makes every local whose
  address is not taken) allocates and frees nothing, so it can meet a contract that leaves
  memory unchanged, as the lean.h scalar helpers' contracts do.  With [function_entry1] the
  parameters live in memory: the call leaves a freed block and moves [Mem.nextblock], so a
  body with parameters or variables meets no such contract there.  [internalize_simpl]
  therefore joins at [semantics2]: CompCert's SimplLocals for
  [p] (semantics1 to semantics2), the internalization of the two SimplLocals outputs, and
  CompCert's backend from the second; with [L := Asm.semantics tp] for the assembly [tp] ccomp
  produces from [p'], its conclusion is ShortPath.v's premise
  [forward_simulation (Clight.semantics1 p) (Asm.semantics tp)] for the Lean-side [p].
  (Behaviors.v's [forward_simulation_same_safe_behavior] turns [internalize] into "every
  behaviour of [p] that does not go wrong is one of [p']"; it uses
  [ClassicalEpsilon.constructive_indefinite_description], which the trusted list does not
  accept, so this file stops at the simulations.)

  Every statement is over every program and every set of helpers.  [internalized_refl] is
  the instance where nothing is replaced. *)

From Stdlib Require Import String.
From Stdlib Require FunctionalExtensionality Classical_Prop.
From compcert Require Import Coqlib Maps Errors AST Linking Integers Values Memory Globalenvs.
From compcert Require Import Events Smallstep Ctypes Cop Clight.

(** The outcomes a contract allows: arguments and memory before the call, then trace, result
    and memory after it. *)
Definition contract := list val -> mem -> trace -> val -> mem -> Prop.

Definition entry := genv -> function -> list val -> mem -> env -> temp_env -> mem -> Prop.

(** Clight's step [Clight.step] with the function entry [fe]; [step1] is
    [stepf function_entry1] and [step2] is [stepf function_entry2]. *)
Definition stepf (fe: entry) (ge: genv) := step ge (fe ge).

(** Clight's semantics of [p] with entry [fe], as [Clight.semantics1] and [Clight.semantics2]. *)
Definition sem (fe: entry) (p: program) :=
  Semantics_gen (stepf fe) (initial_state p) final_state (globalenv p) (globalenv p).

Lemma sem_clight: forall p, sem function_entry1 p = semantics1 p /\ sem function_entry2 p = semantics2 p.
Proof. split; reflexivity. Qed.

(** Every outcome the external call [ef] allows in [ge], [K] allows.  Not the release route: an
    upper bound on the Parameter [external_functions_sem] that the contract records do not
    give (see the header and HelperBodies.v's direct lemmas). *)
Definition ext_meets (K: contract) (ef: external_function) (ge: genv) : Prop :=
  forall vargs m t v m', external_call ef ge vargs m t v m' -> K vargs m t v m'.

(** For every outcome [K] allows and every caller continuation, the call of [f] in [tge]
    returns that result with that trace and that memory. *)
Definition body_meets (fe: entry) (K: contract) (f: function) (tge: genv) : Prop :=
  forall vargs m t v m' k, K vargs m t v m' -> is_call_cont k ->
  star (stepf fe) tge (Callstate (Internal f) vargs k m) t (Returnstate v k m').

(** [fd'] is [fd], or [fd] is an external function and [fd'] an internal one of the same type
    whose body meets a contract the external's semantics meets. *)
Inductive internalizes (fe: entry) (ge tge: genv) : fundef -> fundef -> Prop :=
  | int_same: forall fd, internalizes fe ge tge fd fd
  | int_body: forall K ef targs tres cc f,
      type_of_function f = Tfunction targs tres cc ->
      ext_meets K ef ge -> body_meets fe K f tge ->
      internalizes fe ge tge (External ef targs tres cc) (Internal f).

Definition internalized (fe: entry) (p p': program) : Prop :=
  match_program (fun _ => internalizes fe (globalenv p) (globalenv p')) eq p p' /\
  prog_types p' = prog_types p.

Definition fe_cenv (fe: entry) : Prop :=
  forall ge1 ge2, genv_cenv ge1 = genv_cenv ge2 ->
  forall f vargs m e le m', fe ge1 f vargs m e le m' -> fe ge2 f vargs m e le m'.

(** Two symbol environments with the same symbols, public symbols, volatile blocks and next
    block are equal: [invert_symbol] follows from [find_symbol], and the proof fields are
    equal by proof irrelevance. *)
Lemma senv_ext: forall s1 s2: Senv.t, Senv.equiv s1 s2 -> Senv.nextblock s2 = Senv.nextblock s1 -> s2 = s1.
Proof.
  intros [f1 p1 i1 v1 n1 a1 b1 c1 d1 e1 g1] [f2 p2 i2 v2 n2 a2 b2 c2 d2 e2 g2] (F & P & V) N.
  simpl in *.
  apply FunctionalExtensionality.functional_extensionality in F.
  apply FunctionalExtensionality.functional_extensionality in P.
  apply FunctionalExtensionality.functional_extensionality in V.
  subst.
  assert (I: i2 = i1).
  { apply FunctionalExtensionality.functional_extensionality. intros b.
    destruct (i1 b) as [id|] eqn:H1.
    - apply c2, b1, H1.
    - destruct (i2 b) as [id|] eqn:H2; auto.
      rewrite (c1 _ _ (b2 _ _ H2)) in H1. discriminate. }
  subst. f_equal; apply Classical_Prop.proof_irrelevance.
Qed.

Section SIM.

Variable fe: entry.
Hypothesis FE: fe_cenv fe.
Variables p p': program.
Hypothesis INT: internalized fe p p'.

Let ge := globalenv p.
Let tge := globalenv p'.

Lemma cenv_eq: genv_cenv tge = genv_cenv ge.
Proof.
  unfold tge, ge. destruct p, p'; simpl. destruct INT as [_ EQ]. simpl in EQ. congruence.
Qed.

Lemma symb_eq: forall s, Genv.find_symbol tge s = Genv.find_symbol ge s.
Proof. exact (Genv.find_symbol_match (proj1 INT)). Qed.

Lemma senv_eq: Genv.to_senv tge = Genv.to_senv ge.
Proof.
  apply senv_ext.
  - exact (Genv.senv_match (proj1 INT)).
  - destruct (Genv.globalenvs_match (proj1 INT)) as [NX _ _]. exact NX.
Qed.

Lemma ext_pres: forall ef vargs m t v m',
  external_call ef ge vargs m t v m' -> external_call ef tge vargs m t v m'.
Proof. intros. rewrite senv_eq. auto. Qed.

Lemma eval_pres: forall e le m,
  (forall a v, eval_expr ge e le m a v -> eval_expr tge e le m a v) /\
  (forall a b ofs bf, eval_lvalue ge e le m a b ofs bf -> eval_lvalue tge e le m a b ofs bf).
Proof.
  intros e le m. apply eval_expr_lvalue_ind; intros; try solve [econstructor; eauto].
  - econstructor; eauto. rewrite cenv_eq; auto.
  - rewrite <- cenv_eq. constructor.
  - rewrite <- cenv_eq. constructor.
  - eapply eval_Evar_global; eauto. rewrite symb_eq; auto.
  - eapply eval_Efield_struct; eauto; rewrite cenv_eq; eauto.
  - eapply eval_Efield_union; eauto; rewrite cenv_eq; eauto.
Qed.

Lemma expr_pres: forall e le m a v, eval_expr ge e le m a v -> eval_expr tge e le m a v.
Proof. intros. apply (eval_pres e le m); auto. Qed.

Lemma lvalue_pres: forall e le m a b ofs bf,
  eval_lvalue ge e le m a b ofs bf -> eval_lvalue tge e le m a b ofs bf.
Proof. intros. apply (eval_pres e le m); auto. Qed.

Lemma exprlist_pres: forall e le m al tyl vl,
  eval_exprlist ge e le m al tyl vl -> eval_exprlist tge e le m al tyl vl.
Proof. induction 1; econstructor; eauto using expr_pres. Qed.

Lemma assign_pres: forall ty m b ofs bf v m',
  assign_loc ge ty m b ofs bf v m' -> assign_loc tge ty m b ofs bf v m'.
Proof. intros. rewrite cenv_eq. auto. Qed.

Lemma free_pres: forall m e m',
  Mem.free_list m (blocks_of_env ge e) = Some m' -> Mem.free_list m (blocks_of_env tge e) = Some m'.
Proof. intros. unfold blocks_of_env, block_of_binding in *. rewrite cenv_eq. auto. Qed.

Lemma entry_pres: forall f vargs m e le m', fe ge f vargs m e le m' -> fe tge f vargs m e le m'.
Proof. apply FE. symmetry. apply cenv_eq. Qed.

Lemma funct_pres: forall v fd, Genv.find_funct ge v = Some fd ->
  exists fd', Genv.find_funct tge v = Some fd' /\ internalizes fe ge tge fd fd'.
Proof.
  intros. destruct (Genv.find_funct_match (proj1 INT) v H) as (cu & fd' & A & B & _).
  exists fd'; auto.
Qed.

Lemma type_pres: forall fd fd', internalizes fe ge tge fd fd' -> type_of_fundef fd' = type_of_fundef fd.
Proof. destruct 1; simpl; auto. Qed.

Inductive match_states: state -> state -> Prop :=
  | match_same: forall s, match_states s s
  | match_call: forall fd fd' vargs k m,
      internalizes fe ge tge fd fd' -> is_call_cont k ->
      match_states (Callstate fd vargs k m) (Callstate fd' vargs k m).

(** A step of [p] is a step of [p'], except a call, which reaches the call state of the
    matching definition. *)
Lemma step_same: forall s t s', stepf fe ge s t s' ->
  exists s2, plus (stepf fe) tge s t s2 /\ match_states s' s2.
Proof.
  unfold stepf. intros s t s' H. inv H;
  try solve [eexists; split; [apply plus_one; econstructor;
    eauto using expr_pres, lvalue_pres, exprlist_pres, assign_pres, free_pres, entry_pres, ext_pres
    | apply match_same]].
  destruct (funct_pres _ _ H3) as (fd' & A & B).
  exists (Callstate fd' vargs (Kcall optid f e le k) m); split.
  - apply plus_one. eapply step_call; eauto using expr_pres, exprlist_pres.
    rewrite (type_pres _ _ B); auto.
  - apply match_call; simpl; auto.
Qed.

Lemma sim: forall s1 t s1', stepf fe ge s1 t s1' -> forall s2, match_states s1 s2 ->
  exists s2', plus (stepf fe) tge s2 t s2' /\ match_states s1' s2'.
Proof.
  intros s1 t s1' H s2 M. destruct M as [s | fd fd' vargs k m IZ CC].
  - apply step_same; auto.
  - destruct IZ as [fd | K ef targs tres cc f TY EM BM].
    + apply step_same; auto.
    + unfold stepf in H. inv H.
      exists (Returnstate vres k m'); split; [|apply match_same].
      match goal with X: external_call _ _ _ _ _ _ _ |- _ =>
        destruct (star_inv (BM _ _ _ _ _ k (EM _ _ _ _ _ X) CC)) as [[EQ _] | P];
        [discriminate | exact P] end.
Qed.

Lemma init: forall s1, initial_state p s1 -> exists s2, initial_state p' s2 /\ match_states s1 s2.
Proof.
  intros s1 H. inv H.
  destruct (Genv.find_funct_ptr_match (proj1 INT) b H2) as (cu & f' & A & B & _).
  exists (Callstate f' nil Kstop m0); split.
  - econstructor.
    + eapply (Genv.init_mem_match (proj1 INT)); eauto.
    + replace (prog_main p') with (prog_main p).
      * rewrite <- H1. apply symb_eq.
      * generalize (match_program_main (proj1 INT)). simpl; auto.
    + eauto.
    + rewrite (type_pres _ _ B); auto.
  - apply match_call; simpl; auto.
Qed.

Lemma final: forall s1 s2 r, match_states s1 s2 -> final_state s1 r -> final_state s2 r.
Proof. intros s1 s2 r M F. inv F. inv M. constructor. Qed.

(** Not the release route for the lean.h helpers: its premise [internalized] takes
    [ext_meets] at each replaced helper (see the header). *)
Theorem internalize: forward_simulation (sem fe p) (sem fe p').
Proof.
  destruct (Genv.senv_match (proj1 INT)) as (_ & PUB & _).
  apply forward_simulation_plus with (match_states := match_states).
  - exact PUB.
  - exact init.
  - exact final.
  - exact sim.
Qed.

End SIM.

Lemma alloc_cenv: forall ge1 ge2, genv_cenv ge1 = genv_cenv ge2 ->
  forall e m vars e' m', alloc_variables ge1 e m vars e' m' -> alloc_variables ge2 e m vars e' m'.
Proof.
  intros ge1 ge2 EQ. induction 1 as [|e m id ty vars m1 b1 m2 e2 A _ IH]; [constructor|].
  eapply alloc_variables_cons; [rewrite <- EQ; exact A | exact IH].
Qed.

Lemma bind_cenv: forall ge1 ge2, genv_cenv ge1 = genv_cenv ge2 ->
  forall e m params vl m', bind_parameters ge1 e m params vl m' -> bind_parameters ge2 e m params vl m'.
Proof.
  intros ge1 ge2 EQ e. induction 1 as [|m id ty params v1 vl b m1 m2 G A _ IH]; [constructor|].
  eapply bind_parameters_cons; [exact G | rewrite <- EQ; exact A | exact IH].
Qed.

Lemma entry1_cenv: fe_cenv function_entry1.
Proof. intros ge1 ge2 EQ f vargs m e le m' H. inv H. econstructor; eauto using alloc_cenv, bind_cenv. Qed.

Lemma entry2_cenv: fe_cenv function_entry2.
Proof. intros ge1 ge2 EQ f vargs m e le m' H. inv H. econstructor; eauto using alloc_cenv. Qed.

(** The join at [semantics2]: [S] is CompCert's SimplLocals for [p] (SimplLocalsproof.v,
    [transf_program_correct], at [q := SimplLocals.transf_program p]), [B] its backend from
    [q'] (the SimplLocals output of ccomp's export), [L] for example [Asm.semantics tp]. *)
Corollary internalize_simpl: forall p q q' L,
  forward_simulation (semantics1 p) (semantics2 q) ->
  internalized function_entry2 q q' ->
  forward_simulation (semantics2 q') L -> forward_simulation (semantics1 p) L.
Proof.
  intros p q q' L S I B.
  exact (compose_forward_simulations S (compose_forward_simulations (internalize _ entry2_cenv q q' I) B)).
Qed.

(** The instance where nothing is replaced: every program with itself. *)
Lemma internalized_refl: forall fe p, internalized fe p p.
Proof.
  intros fe p. split; [|auto]. split; [|split; auto].
  assert (G: forall l, list_forall2
    (match_ident_globdef (fun _: AST.program fundef type => internalizes fe (globalenv p) (globalenv p))
      (@eq type) (program_of_program p)) l l).
  { induction l as [|[id g] defs IH]; constructor; auto. split; auto. destruct g as [fd|[i init ro vo]].
    - eapply match_globdef_fun; [apply linkorder_refl | apply int_same].
    - constructor. constructor. auto. }
  apply G.
Qed.

(** ** A concrete instance with a replaced helper

  The helper [h] returns its [int] argument through CompCert's [EF_annot_val] (the builtin
  [__builtin_annot_intval]): in [annot_prog annot_ext] it is that external function, in
  [annot_prog (Internal annot_fn)] it is the internal function
  [int h(int x) { int r = __builtin_annot_intval("lean", x); return r; }] at [semantics2]
  ([x], [r] temporaries).  The contract is the builtin's semantics; [annot_body] proves the
  body meets it in every global environment, for every argument and memory, and [annot_sim]
  is [internalize] at the pair, with no premise left. *)

Definition annot_ef := EF_annot_val 1%positive "lean"%string AST.Tint.

Definition annot_fn : function := {|
  fn_return := type_int32s; fn_callconv := cc_default;
  fn_params := (1%positive, type_int32s) :: nil; fn_vars := nil; fn_temps := (2%positive, type_int32s) :: nil;
  fn_body := Ssequence (Sbuiltin (Some 2%positive) annot_ef (type_int32s :: nil) (Etempvar 1%positive type_int32s :: nil))
                       (Sreturn (Some (Etempvar 2%positive type_int32s))) |}.

Definition annot_ext : fundef := External annot_ef (type_int32s :: nil) type_int32s cc_default.

Definition annot_prog (fd: fundef) : program := {|
  prog_defs := (3%positive, Gfun fd) :: nil; prog_public := nil; prog_main := 3%positive;
  prog_types := nil; prog_comp_env := PTree.empty _; prog_comp_env_eq := eq_refl |}.

Lemma annot_body: forall ge tge,
  body_meets function_entry2 (fun vargs m t v m' => external_call annot_ef ge vargs m t v m') annot_fn tge.
Proof.
  intros ge tge vargs m t v m' k K CC. simpl in K. inv K. inv H.
  assert (CK: call_cont k = k) by (destruct k; simpl in CC; tauto).
  eapply star_step.
  { apply step_internal_function. econstructor; simpl.
    - constructor.
    - repeat constructor. simpl; tauto.
    - intros a b A B. simpl in A, B. destruct A as [<-|[]]; destruct B as [<-|[]]. discriminate.
    - constructor.
    - reflexivity. }
  eapply star_step. { apply step_seq. }
  eapply star_step.
  { apply step_builtin with (vargs := Vint i :: nil).
    - econstructor; [constructor; reflexivity | reflexivity | constructor].
    - simpl. constructor. constructor. }
  eapply star_step. { apply step_skip_seq. }
  eapply star_step.
  { eapply step_return_1; [constructor; reflexivity | reflexivity | reflexivity]. }
  rewrite CK. apply star_refl.
  all: reflexivity.
Qed.

Lemma annot_internalized: internalized function_entry2 (annot_prog annot_ext) (annot_prog (Internal annot_fn)).
Proof.
  split; [|reflexivity]. split; [|split; reflexivity].
  constructor; [|constructor]. split; [reflexivity|].
  eapply match_globdef_fun; [apply linkorder_refl|].
  eapply int_body; [reflexivity | intros ? ? ? ? ? E; exact E | apply annot_body].
Qed.

Lemma annot_sim: forward_simulation (semantics2 (annot_prog annot_ext)) (semantics2 (annot_prog (Internal annot_fn))).
Proof. exact (internalize _ entry2_cenv _ _ annot_internalized). Qed.
