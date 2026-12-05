(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** * D: SimplLocals in the table's contracts ([SemK.sem_K])

    [simpl_K KT] is the shape of CompCert's [SimplLocalsproof.transf_program_correct] at
    [SemK.sem_K]: every SimplLocals output [tp] of a Clight program [p] simulates [p], from
    [sem_K KT function_entry1 p] to [sem_K KT function_entry2 tp].  [simpl_K_inject] proves
    it at every program and every table [KT] whose contracts inject ([k_inject]: the clause
    [ec_mem_inject] of CompCert's [extcall_properties] at one symbol environment, with no
    signature; [k_inject_of] gives it from [extcall_properties] at any signature), with
    CompCert's own SimplLocals proof ([SimplLocalsproof.step_simulation],
    [initial_states_simulation], [final_states_simulation], [match_cont_extcall],
    [match_cont_incr_bounds], [match_transf_program], [senv_preserved]), Required and not
    copied.

    The proof.  CompCert's proof is at [Clight.step1], where an external call runs
    [external_call], not a contract.  The table's externals are therefore frozen: [frz_prog]
    replaces each [cold] external of a program (one with a contract, or an [EF_memcpy] at the
    alignment 3, which has no behaviour) by [EF_memcpy i 3], [i] its index in a list [L] of
    the externals of both programs, so a frozen call of it cannot step.  SimplLocals commutes
    with the freezing ([frz_simpl]), so CompCert's lemmas hold between the two frozen
    programs; their steps are [stepK] steps of the unfrozen programs ([plus_back]), since
    the frozen programs agree with the unfrozen ones up to the frozen definitions ([m_step],
    the matching of [Internalize]'s SIM section at every relation [R] between the matched
    definitions).  A contract step ([stepK_contract]) is simulated directly: CompCert's
    call-state invariant gives an injection [j] of the memories and arguments, and the
    contract's [k_inject] gives the target's outcome and the invariant after it.

    The uses of the [extcall_properties] fields.  Of the table's contracts, only
    [ec_mem_inject], as [k_inject] (in [sim_contract]; [k_inject_of] takes it at the empty
    symbol environment [se0], where [symbols_inject] holds at every injection).  CompCert's
    [step_simulation] uses, for the calls that are not the table's ([external_call]),
    [ec_mem_inject] through [external_call_mem_inject], [ec_symbols_preserved] through
    [external_call_symbols_preserved] and [ec_valid_block] through [external_call_nextblock],
    all of [Events.external_functions_properties] and [inline_assembly_properties] (both
    printed by Print Assumptions; compose/run.sh checks them against log/trusted-compiled.txt).

    Scope: every Clight program, every SimplLocals output of it and every table whose
    contracts inject. *)

From compcert Require Import Coqlib Maps Errors AST Linking Integers Values Memory Globalenvs.
From compcert Require Import Events Smallstep Ctypes Cop Clight.
From compcert Require SimplLocals SimplLocalsproof.
Require Import Bridge.Internalize Bridge.SemK.

(** ** Two programs whose definitions match by a relation [R] that keeps the function type *)

Section MATCH.

Variable fe: entry.
Hypothesis FE: fe_cenv fe.
Variable R: fundef -> fundef -> Prop.
Hypothesis RTY: forall fd fd', R fd fd' -> type_of_fundef fd' = type_of_fundef fd.
Variables q q': program.
Hypothesis M: match_program (fun _ => R) eq q q'.
Hypothesis TYP: prog_types q' = prog_types q.

Let ge := globalenv q.
Let tge := globalenv q'.

Lemma m_cenv: genv_cenv tge = genv_cenv ge.
Proof. unfold tge, ge. destruct q, q'; simpl in TYP |- *. congruence. Qed.

Lemma m_symb: forall s, Genv.find_symbol tge s = Genv.find_symbol ge s.
Proof. exact (Genv.find_symbol_match M). Qed.

Lemma m_senv: Genv.to_senv tge = Genv.to_senv ge.
Proof.
  apply senv_ext.
  - exact (Genv.senv_match M).
  - destruct (Genv.globalenvs_match M) as [NX _ _]. exact NX.
Qed.

Lemma m_ext: forall ef vargs m t v m',
  external_call ef ge vargs m t v m' -> external_call ef tge vargs m t v m'.
Proof. intros. rewrite m_senv. auto. Qed.

Lemma m_eval: forall e le m,
  (forall a v, eval_expr ge e le m a v -> eval_expr tge e le m a v) /\
  (forall a b ofs bf, eval_lvalue ge e le m a b ofs bf -> eval_lvalue tge e le m a b ofs bf).
Proof.
  intros e le m. apply eval_expr_lvalue_ind; intros; try solve [econstructor; eauto].
  - econstructor; eauto. rewrite m_cenv; auto.
  - rewrite <- m_cenv. constructor.
  - rewrite <- m_cenv. constructor.
  - eapply eval_Evar_global; eauto. rewrite m_symb; auto.
  - eapply eval_Efield_struct; eauto; rewrite m_cenv; eauto.
  - eapply eval_Efield_union; eauto; rewrite m_cenv; eauto.
Qed.

Lemma m_expr: forall e le m a v, eval_expr ge e le m a v -> eval_expr tge e le m a v.
Proof. intros. apply (m_eval e le m); auto. Qed.

Lemma m_lvalue: forall e le m a b ofs bf,
  eval_lvalue ge e le m a b ofs bf -> eval_lvalue tge e le m a b ofs bf.
Proof. intros. apply (m_eval e le m); auto. Qed.

Lemma m_exprlist: forall e le m al tyl vl,
  eval_exprlist ge e le m al tyl vl -> eval_exprlist tge e le m al tyl vl.
Proof. induction 1; econstructor; eauto using m_expr. Qed.

Lemma m_assign: forall ty m b ofs bf v m',
  assign_loc ge ty m b ofs bf v m' -> assign_loc tge ty m b ofs bf v m'.
Proof. intros. rewrite m_cenv. auto. Qed.

Lemma m_free: forall m e m',
  Mem.free_list m (blocks_of_env ge e) = Some m' -> Mem.free_list m (blocks_of_env tge e) = Some m'.
Proof. intros. unfold blocks_of_env, block_of_binding in *. rewrite m_cenv. auto. Qed.

Lemma m_entry: forall f vargs m e le m', fe ge f vargs m e le m' -> fe tge f vargs m e le m'.
Proof. apply FE. symmetry. apply m_cenv. Qed.

Lemma m_funct: forall v fd, Genv.find_funct ge v = Some fd ->
  exists fd', Genv.find_funct tge v = Some fd' /\ R fd fd'.
Proof.
  intros. destruct (Genv.find_funct_match M v H) as (cu & fd' & A & B & _).
  exists fd'; auto.
Qed.

(** The state reached in [q'] is the one reached in [q], except that a call state's
    definition is its [R]-match. *)
Inductive rst: state -> state -> Prop :=
  | rst_same: forall s, (forall fd vargs k m, s <> Callstate fd vargs k m) -> rst s s
  | rst_call: forall fd fd' vargs k m, R fd fd' -> rst (Callstate fd vargs k m) (Callstate fd' vargs k m).

(** Every step of [q], from every state, is a step of [q'] to the [rst]-matching state. *)
Lemma m_step: forall s t s', stepf fe ge s t s' -> exists s'', stepf fe tge s t s'' /\ rst s' s''.
Proof using FE RTY M TYP.
  unfold stepf. intros s t s' H. inv H;
  try solve [eexists; split; [econstructor;
    eauto using m_expr, m_lvalue, m_exprlist, m_assign, m_free, m_entry, m_ext
    | apply rst_same; intros; discriminate]].
  match goal with X: Genv.find_funct _ _ = Some _ |- _ => destruct (m_funct _ _ X) as (fd' & A & B) end.
  exists (Callstate fd' vargs (Kcall optid f e le k) m); split.
  - eapply step_call; eauto using m_expr, m_exprlist. rewrite (RTY _ _ B); auto.
  - apply rst_call; exact B.
Qed.

End MATCH.

(** ** Externals without behaviour, indices, the externals of a program *)

(** [EF_memcpy sz 3] has no behaviour (alignments are 1, 2, 4 or 8). *)
Definition nob (ef: external_function) : bool :=
  match ef with EF_memcpy _ al => Z.eqb al 3 | _ => false end.

Lemma nob_false: forall ef ge vargs m t v m', external_call ef ge vargs m t v m' -> nob ef = false.
Proof.
  intros ef ge vargs m t v m' X. destruct ef; try reflexivity.
  simpl. destruct (Z.eqb_spec al 3); auto. subst. simpl in X. inv X. lia.
Qed.

(** The first position of [ef] in [l]. *)
Fixpoint idx (ef: external_function) (l: list external_function) : option nat :=
  match l with
  | nil => None
  | e :: l' => if external_function_eq ef e then Some O else option_map S (idx ef l')
  end.

Lemma idx_in: forall l ef, In ef l -> exists i, idx ef l = Some i.
Proof.
  induction l as [|e l IH]; simpl; intros ef I; [contradiction|].
  destruct (external_function_eq ef e); [eauto|].
  destruct I as [E|I]; [congruence|]. destruct (IH ef I) as [i E]. rewrite E. simpl. eauto.
Qed.

Lemma idx_inj: forall l a b i, idx a l = Some i -> idx b l = Some i -> a = b.
Proof.
  induction l as [|e l IH]; simpl; intros a b i A B; [discriminate|].
  destruct (external_function_eq a e) as [EA|NA], (external_function_eq b e) as [EB|NB].
  - congruence.
  - destruct (idx b l); simpl in B; [congruence | discriminate].
  - destruct (idx a l); simpl in A; [congruence | discriminate].
  - destruct (idx a l) as [x|] eqn:IA, (idx b l) as [y|] eqn:IB; simpl in A, B; try discriminate.
    assert (x = y) by congruence. subst y. eauto.
Qed.

(** The external functions defined in [l]. *)
Fixpoint exts (l: list (ident * globdef fundef type)) : list external_function :=
  match l with
  | nil => nil
  | (_, Gfun (External ef _ _ _)) :: l' => ef :: exts l'
  | _ :: l' => exts l'
  end.

Lemma exts_in: forall l id ef targs tres cc, In (id, Gfun (External ef targs tres cc)) l -> In ef (exts l).
Proof.
  induction l as [|[i g] l IH]; simpl; intros id ef targs tres cc H; [contradiction|].
  destruct H as [E|H].
  - inv E. simpl. auto.
  - destruct g as [[f|ef' ? ? ?]|v]; simpl; try right; eauto.
Qed.

(** A call state of an external of [L] calls an external of [L]. *)
Definition occ (L: list external_function) (s: state) : Prop :=
  forall ef targs tres cc vargs k m, s = Callstate (External ef targs tres cc) vargs k m -> In ef L.

(** The empty symbol environment; [symbols_inject] holds at it for every injection. *)
Definition se0 : Senv.t := Genv.to_senv (Genv.empty_genv fundef type nil).

Lemma se0_inject: forall j, symbols_inject j se0 se0.
Proof.
  intros j. unfold symbols_inject. repeat split; intros; try reflexivity;
  match goal with H: _ = _ |- _ => cbv in H; discriminate H end.
Qed.

(** A contract INJECTS: the clause [ec_mem_inject] of [extcall_properties], with no symbol
    environment and no signature.  From an outcome at [m1] and arguments [vargs], an injection
    [f] of [m1] into [m1'] and of [vargs] into [vargs'] gives an outcome at [m1'] and
    [vargs'] with the same trace, a result, memory and injection [f'] that extend it. *)
Definition k_inject (K: contract) : Prop :=
  forall vargs m1 t vres m2 f m1' vargs',
  K vargs m1 t vres m2 -> Mem.inject f m1 m1' -> Val.inject_list f vargs vargs' ->
  exists f' vres' m2', K vargs' m1' t vres' m2' /\ Val.inject f' vres vres' /\ Mem.inject f' m2 m2' /\
    Mem.unchanged_on (loc_unmapped f) m1 m2 /\ Mem.unchanged_on (loc_out_of_reach f m1) m1' m2' /\
    inject_incr f f' /\ inject_separated f f' m1 m1'.

(** [ec_mem_inject] of a semantics [sem] that does not depend on the symbol environment
    gives [k_inject] at every environment [se].  Every [sem], signature and [se]. *)
Lemma k_inject_of (sem: extcall_sem) sg se :
  extcall_properties sem sg ->
  (forall se1 se2 vargs m t v m', sem se1 vargs m t v m' -> sem se2 vargs m t v m') ->
  k_inject (sem se).
Proof.
  intros P SE vargs m1 t vres m2 f m1' vargs' K MI VI.
  destruct (@ec_mem_inject _ _ P se0 se0 vargs m1 t vres m2 f m1' vargs' (se0_inject f)
    (SE _ _ _ _ _ _ _ K) MI VI) as (f' & vres' & m2' & K' & R).
  exists f', vres', m2'. split; [exact (SE _ _ _ _ _ _ _ K') | exact R].
Qed.

(** SimplLocals keeps an external definition. *)
Lemma tr_ext: forall ef targs tres cc tfd,
  SimplLocals.transf_fundef (External ef targs tres cc) = OK tfd -> tfd = External ef targs tres cc.
Proof. intros. simpl in H. congruence. Qed.

(** ** Freezing the cold externals *)

Section FREEZE.

Variable KT: ktable.
Variable L: list external_function.

(** An external with a contract, or one without behaviour. *)
Definition cold (ef: external_function) : bool :=
  match KT ef with Some _ => true | None => nob ef end.

Definition frz (ef: external_function) : external_function :=
  if cold ef then match idx ef L with Some i => EF_memcpy (Z.of_nat i) 3 | None => ef end else ef.

Definition frz_fd (fd: fundef) : fundef :=
  match fd with
  | Internal f => Internal f
  | External ef targs tres cc => External (frz ef) targs tres cc
  end.

Definition frz_st (s: state) : state :=
  match s with
  | Callstate fd vargs k m => Callstate (frz_fd fd) vargs k m
  | _ => s
  end.

Definition frz_def (d: ident * globdef fundef type) : ident * globdef fundef type :=
  match d with
  | (i, Gfun fd) => (i, Gfun (frz_fd fd))
  | _ => d
  end.

Definition frz_prog (q: program) : program :=
  {| prog_defs := map frz_def (prog_defs q);
     prog_public := prog_public q;
     prog_main := prog_main q;
     prog_types := prog_types q;
     prog_comp_env := prog_comp_env q;
     prog_comp_env_eq := prog_comp_env_eq q |}.

Lemma cold_kt: forall ef, cold ef = false -> KT ef = None.
Proof. unfold cold; intros ef C. destruct (KT ef); [discriminate | reflexivity]. Qed.

Lemma nob_cold: forall ef, nob ef = true -> cold ef = true.
Proof. unfold cold; intros. destruct (KT ef); auto. Qed.

Lemma frz_warm: forall ef, cold ef = false -> frz ef = ef.
Proof. intros ef C. unfold frz. rewrite C. auto. Qed.

Lemma frz_cold: forall ef, cold ef = true -> In ef L -> exists i, frz ef = EF_memcpy (Z.of_nat i) 3 /\ idx ef L = Some i.
Proof. intros ef C I. destruct (idx_in _ _ I) as [i E]. exists i. unfold frz. rewrite C, E. auto. Qed.

Lemma frz_inj: forall a b, In a L -> In b L -> frz a = frz b -> a = b.
Proof.
  intros a b IA IB E.
  destruct (cold a) eqn:CA, (cold b) eqn:CB.
  - destruct (frz_cold a CA IA) as (i & FA & XA), (frz_cold b CB IB) as (j & FB & XB).
    rewrite FA, FB in E. injection E as E. apply Nat2Z.inj in E. subst j. eapply idx_inj; eauto.
  - destruct (frz_cold a CA IA) as (i & FA & _). rewrite FA, (frz_warm b CB) in E. subst b.
    rewrite nob_cold in CB; [discriminate | reflexivity].
  - destruct (frz_cold b CB IB) as (j & FB & _). rewrite FB, (frz_warm a CA) in E. subst a.
    rewrite nob_cold in CA; [discriminate | reflexivity].
  - rewrite (frz_warm a CA), (frz_warm b CB) in E. auto.
Qed.

Lemma frz_type: forall fd, type_of_fundef (frz_fd fd) = type_of_fundef fd.
Proof. destruct fd; reflexivity. Qed.

Lemma rty_f: forall a b, b = frz_fd a -> type_of_fundef b = type_of_fundef a.
Proof. intros a b E. subst. apply frz_type. Qed.

Lemma rty_b: forall a b, a = frz_fd b -> type_of_fundef b = type_of_fundef a.
Proof. intros a b E. subst. symmetry. apply frz_type. Qed.

Lemma rst_f: forall X Y, rst (fun a b => b = frz_fd a) X Y -> Y = frz_st X.
Proof.
  intros X Y H. destruct H as [s N | fd fd' vargs k m HR].
  - destruct s as [ | fd vargs k m | ]; try reflexivity. exfalso; exact (N _ _ _ _ eq_refl).
  - cbv beta in HR. subst fd'. reflexivity.
Qed.

Lemma rst_b: forall Y X, rst (fun a b => a = frz_fd b) Y X -> frz_st X = Y.
Proof.
  intros Y X H. destruct H as [s N | fd fd' vargs k m HR].
  - destruct s as [ | fd vargs k m | ]; try reflexivity. exfalso; exact (N _ _ _ _ eq_refl).
  - cbv beta in HR. subst fd. reflexivity.
Qed.

(** The frozen program matches the program, in both directions. *)
Lemma frz_fwd: forall q: program, match_program (fun _ fd fd' => fd' = frz_fd fd) eq q (frz_prog q).
Proof.
  intros q. unfold match_program, match_program_gen. split; [|split; reflexivity].
  change (AST.prog_defs (program_of_program (frz_prog q))) with (map frz_def (prog_defs q)).
  change (AST.prog_defs (program_of_program q)) with (prog_defs q).
  induction (prog_defs q) as [|[i g] l IH]; simpl; constructor; auto.
  destruct g as [fd|v]; split; simpl; auto.
  - econstructor; [apply linkorder_refl | reflexivity].
  - constructor. destruct v; constructor; reflexivity.
Qed.

Lemma frz_bwd: forall q: program, match_program (fun _ fd' fd => fd' = frz_fd fd) eq (frz_prog q) q.
Proof.
  intros q. unfold match_program, match_program_gen. split; [|split; reflexivity].
  change (AST.prog_defs (program_of_program (frz_prog q))) with (map frz_def (prog_defs q)).
  change (AST.prog_defs (program_of_program q)) with (prog_defs q).
  induction (prog_defs q) as [|[i g] l IH]; simpl; constructor; auto.
  destruct g as [fd|v]; split; simpl; auto.
  - econstructor; [apply linkorder_refl | reflexivity].
  - constructor. destruct v; constructor; reflexivity.
Qed.

Lemma frz_defs: forall (c1 c2: AST.program fundef type) l l',
  list_forall2 (match_ident_globdef (fun _ f tf => SimplLocals.transf_fundef f = OK tf) eq c1) l l' ->
  list_forall2 (match_ident_globdef (fun _ f tf => SimplLocals.transf_fundef f = OK tf) eq c2)
    (map frz_def l) (map frz_def l').
Proof.
  intros c1 c2 l l' H. induction H as [|a1 al b1 bl HP T IH]; simpl; constructor; auto.
  destruct a1 as [i g], b1 as [i' g'], HP as [FST G]. simpl in FST, G. subst i'.
  destruct G as [ctx' f1 f2 LO MF | v1 v2 MV]; split; simpl; auto.
  - econstructor; [apply linkorder_refl |]. destruct f1 as [f|ef targs tres cc]; simpl in MF |- *.
    + monadInv MF. simpl. rewrite EQ. reflexivity.
    + inv MF. reflexivity.
  - constructor; auto.
Qed.

(** SimplLocals commutes with the freezing. *)
Lemma frz_simpl: forall q q', SimplLocalsproof.match_prog q q' ->
  SimplLocalsproof.match_prog (frz_prog q) (frz_prog q').
Proof.
  intros q q' [[DEFS [MAIN PUB]] TYP].
  split; [split; [exact (frz_defs _ _ _ _ DEFS) | split; [exact MAIN | exact PUB]] | exact TYP].
Qed.

Lemma occ_def: forall (q: program) id fd vargs k m,
  incl (exts (prog_defs q)) L -> In (id, Gfun fd) (prog_defs q) -> occ L (Callstate fd vargs k m).
Proof.
  intros q id fd vargs k m I IN ef targs tres cc vargs' k' m' E. inv E.
  apply I. exact (exts_in _ id ef targs tres cc IN).
Qed.

Lemma occ_ptr: forall (q: program) b fd vargs k m,
  incl (exts (prog_defs q)) L -> Genv.find_funct_ptr (Genv.globalenv q) b = Some fd -> occ L (Callstate fd vargs k m).
Proof.
  intros q b fd vargs k m I F. apply Genv.find_funct_ptr_inversion in F. destruct F as [id IN].
  exact (occ_def q id fd vargs k m I IN).
Qed.

(** Every state a step reaches calls an external of its program, if any. *)
Lemma occ_stepf: forall fe (q: program) S t S',
  incl (exts (prog_defs q)) L -> stepf fe (globalenv q) S t S' -> occ L S'.
Proof.
  intros fe q S t S' I H. unfold stepf in H. inv H; try (intros ? ? ? ? ? ? ? E; discriminate E).
  match goal with X: Genv.find_funct _ _ = Some _ |- _ =>
    apply Genv.find_funct_inversion in X; destruct X as [id IN] end.
  exact (occ_def q id _ _ _ _ I IN).
Qed.

Lemma occ_step: forall fe (q: program) S t S',
  incl (exts (prog_defs q)) L -> stepK KT fe (globalenv q) S t S' -> occ L S'.
Proof.
  intros fe q S t S' I H. inv H.
  - eapply occ_stepf; eauto.
  - intros ? ? ? ? ? ? ? E; discriminate E.
Qed.

(** A state that steps and calls no contract is its own freezing. *)
Lemma frz_kfree: forall fe ge S t S', kfree KT S -> stepf fe ge S t S' -> frz_st S = S.
Proof.
  intros fe ge S t S' KF H. destruct S as [f s k e le m | fd vargs k m | v k m]; try reflexivity.
  destruct fd as [f | ef targs tres cc]; [reflexivity|]. cbn [frz_st frz_fd].
  rewrite frz_warm; [reflexivity|].
  unfold cold. rewrite (KF ef targs tres cc vargs k m eq_refl). simpl.
  unfold stepf in H. inv H. eapply nob_false; eauto.
Qed.

(** A frozen call of a cold external does not step. *)
Lemma frz_stuck: forall fe ge ef targs tres cc vargs k m t S', cold ef = true -> In ef L ->
  ~ stepf fe ge (frz_st (Callstate (External ef targs tres cc) vargs k m)) t S'.
Proof.
  intros fe ge ef targs tres cc vargs k m t S' C I H.
  destruct (frz_cold ef C I) as (i & F & _). cbn [frz_st frz_fd] in H. rewrite F in H.
  unfold stepf in H. inv H.
  match goal with X: external_call _ _ _ _ _ _ _ |- _ => apply nob_false in X; simpl in X; discriminate X end.
Qed.

(** A step of [q] from a state that calls no contract is a step of the frozen program. *)
Lemma fwd_step: forall fe, fe_cenv fe -> forall (q: program) S t S', kfree KT S ->
  stepf fe (globalenv q) S t S' -> stepf fe (globalenv (frz_prog q)) S t (frz_st S') /\ frz_st S = S.
Proof.
  intros fe FE q S t S' KF H. split; [| eapply frz_kfree; eauto].
  destruct (m_step fe FE (fun a b => b = frz_fd a) rty_f q (frz_prog q) (frz_fwd q) eq_refl _ _ _ H)
    as (S'' & ST & RS).
  rewrite <- (rst_f _ _ RS). exact ST.
Qed.

(** A step of the frozen program is a [stepK] step of [q]. *)
Lemma bwd: forall fe, fe_cenv fe -> forall (q: program) X t Y,
  stepf fe (globalenv (frz_prog q)) (frz_st X) t Y -> occ L X ->
  exists X', stepK KT fe (globalenv q) X t X' /\ frz_st X' = Y.
Proof.
  intros fe FE q X t Y H O.
  assert (W: frz_st X = X /\ kfree KT X).
  { destruct X as [f s k e le m | [f | ef targs tres cc] vargs k m | v k m];
      try (split; [reflexivity | intros ? ? ? ? ? ? ? E; discriminate E]).
    destruct (cold ef) eqn:C.
    - exfalso. exact (frz_stuck fe _ ef targs tres cc vargs k m t Y C (O ef targs tres cc vargs k m eq_refl) H).
    - split; [cbn [frz_st frz_fd]; rewrite (frz_warm ef C); reflexivity |].
      intros ? ? ? ? ? ? ? E. inv E. apply cold_kt; auto. }
  destruct W as [E K]. rewrite E in H.
  destruct (m_step fe FE (fun a b => a = frz_fd b) rty_b (frz_prog q) q (frz_bwd q) eq_refl _ _ _ H)
    as (X' & S & RS).
  exists X'; split; [apply stepK_clight; auto | apply rst_b; auto].
Qed.

Lemma star_back: forall fe, fe_cenv fe -> forall (q: program), incl (exts (prog_defs q)) L ->
  forall Y0 t Y, star (stepf fe) (globalenv (frz_prog q)) Y0 t Y ->
  forall X0, frz_st X0 = Y0 -> occ L X0 ->
  exists X, star (stepK KT fe) (globalenv q) X0 t X /\ frz_st X = Y /\ occ L X.
Proof.
  intros fe FE q I. induction 1 as [A | A t1 B t2 C t' ST _ IH E]; intros X0 F O.
  - exists X0; split; [apply star_refl | split; [exact F | exact O]].
  - subst A. destruct (bwd fe FE q _ _ _ ST O) as (X1 & S1 & F1).
    destruct (IH X1 F1 (occ_step _ _ _ _ _ I S1)) as (X & S & FX & OX).
    exists X; split; [eapply star_step; eauto | exact (conj FX OX)].
Qed.

Lemma plus_back: forall fe, fe_cenv fe -> forall (q: program), incl (exts (prog_defs q)) L ->
  forall Y0 t Y, plus (stepf fe) (globalenv (frz_prog q)) Y0 t Y ->
  forall X0, frz_st X0 = Y0 -> occ L X0 ->
  exists X, plus (stepK KT fe) (globalenv q) X0 t X /\ frz_st X = Y /\ occ L X.
Proof.
  intros fe FE q I Y0 t Y. destruct 1 as [A t1 B t2 C t' ST SS E]; intros X0 F O. subst A.
  destruct (bwd fe FE q _ _ _ ST O) as (X1 & S1 & F1).
  destruct (star_back fe FE q I _ _ _ SS X1 F1 (occ_step _ _ _ _ _ I S1)) as (X & S & FX & OX).
  exists X; split; [eapply plus_left; eauto | exact (conj FX OX)].
Qed.

(** ** The simulation *)

Section SIMPL.

Hypothesis INJ: forall ef K, KT ef = Some K -> k_inject K.
Variables p tp: program.
Hypothesis TR: SimplLocals.transf_program p = OK tp.
Hypothesis IP: incl (exts (prog_defs p)) L.
Hypothesis ITP: incl (exts (prog_defs tp)) L.

Local Abbreviation p0 := (frz_prog p).
Local Abbreviation tp0 := (frz_prog tp).

Lemma frz_m: SimplLocalsproof.match_prog p0 tp0.
Proof. apply frz_simpl. apply SimplLocalsproof.match_transf_program. exact TR. Qed.

(** CompCert's SimplLocals invariant between the frozen states. *)
Definition match_K (S T: state) : Prop :=
  SimplLocalsproof.match_states p0 (frz_st S) (frz_st T) /\ occ L S /\ occ L T.

Lemma sim_clight: forall S t S', kfree KT S -> stepf function_entry1 (globalenv p) S t S' ->
  forall T, match_K S T -> exists T', plus (stepK KT function_entry2) (globalenv tp) T t T' /\ match_K S' T'.
Proof.
  intros S t S' KF ST T (MS & OS & OT).
  destruct (fwd_step function_entry1 entry1_cenv p S t S' KF ST) as [ST0 E].
  rewrite E in MS.
  destruct (SimplLocalsproof.step_simulation p0 tp0 frz_m _ _ _ ST0 _ MS) as (T0 & PT & MS').
  destruct (plus_back function_entry2 entry2_cenv tp ITP _ _ _ PT T eq_refl OT) as (T' & P & FT & OT').
  exists T'; split; [exact P|]. split; [rewrite FT; exact MS'|]. split; [|exact OT'].
  exact (occ_stepf _ p S t S' IP ST).
Qed.

(** A contract step: [k_inject] of the contract, at the injection of CompCert's invariant. *)
Lemma sim_contract: forall ef targs tres cc vargs k m K t v m', KT ef = Some K -> K vargs m t v m' ->
  forall T, match_K (Callstate (External ef targs tres cc) vargs k m) T ->
  exists T', plus (stepK KT function_entry2) (globalenv tp) T t T' /\ match_K (Returnstate v k m') T'.
Proof.
  intros ef targs tres cc vargs k m K t v m' KE KS T (MS & OS & OT).
  assert (IE: In ef L) by exact (OS ef targs tres cc vargs k m eq_refl).
  destruct T as [f s tk e le tm | [f | ef' targs' tres' cc'] tvargs tk tm | tv tk tm];
    cbn [frz_st frz_fd] in MS; inv MS.
  - apply tr_ext in TRFD. discriminate TRFD.
  - assert (IE': In ef' L) by exact (OT ef' targs' tres' cc' tvargs tk tm eq_refl).
    apply tr_ext in TRFD.
    assert (EF: ef' = ef) by (apply frz_inj; [exact IE' | exact IE | congruence]). subst ef'.
    destruct (INJ ef K KE vargs m t v m' j tm tvargs KS MINJ AINJ)
      as (j' & tv & tm' & KS' & RINJ & MINJ' & UNCH & UNCH' & INCR & SEP).
    exists (Returnstate tv tk tm'); split.
    + apply plus_one. eapply stepK_contract; [exact KE | exact KS'].
    + split; [| split; intros ? ? ? ? ? ? ? X; discriminate X].
      cbn [frz_st].
      eapply SimplLocalsproof.match_return_state; [idtac | exact MINJ' | exact RINJ].
      intros cenv.
      apply SimplLocalsproof.match_cont_incr_bounds with (bound := Mem.nextblock m) (tbound := Mem.nextblock tm).
      * eapply SimplLocalsproof.match_cont_extcall;
          [exact (MCONT cenv) | exact UNCH | exact INCR | exact SEP | apply Ple_refl | apply Ple_refl].
      * eapply Mem.unchanged_on_nextblock; eauto.
      * eapply Mem.unchanged_on_nextblock; eauto.
Qed.

Lemma sim_K: forall S t S', stepK KT function_entry1 (globalenv p) S t S' ->
  forall T, match_K S T -> exists T', plus (stepK KT function_entry2) (globalenv tp) T t T' /\ match_K S' T'.
Proof. intros S t S' H. destruct H; [eapply sim_clight | eapply sim_contract]; eauto. Qed.

Lemma init_K: forall S, initial_state p S -> exists T, initial_state tp T /\ match_K S T.
Proof.
  intros S H. inv H.
  assert (I0: initial_state p0 (frz_st (Callstate f nil Kstop m0))).
  { destruct (Genv.find_funct_ptr_match (frz_fwd p) b H2) as (cu & f0 & A & B & _). cbv beta in B. subst f0.
    cbn [frz_st]. econstructor.
    - eapply (Genv.init_mem_match (frz_fwd p)); eauto.
    - etransitivity; [apply (Genv.find_symbol_match (frz_fwd p)) | exact H1].
    - exact A.
    - rewrite frz_type. exact H3. }
  destruct (SimplLocalsproof.initial_states_simulation p0 tp0 frz_m _ I0) as (R0 & IR & MR).
  inv IR.
  match goal with X: Genv.find_funct_ptr _ _ = Some _ |- _ =>
    destruct (Genv.find_funct_ptr_match (frz_bwd tp) _ X) as (cu & g0 & A & B & _) end.
  cbv beta in B. subst.
  eexists; split.
  - econstructor.
    + eapply (Genv.init_mem_match (frz_bwd tp)); eauto.
    + etransitivity; [apply (Genv.find_symbol_match (frz_bwd tp)) | eassumption].
    + exact A.
    + rewrite <- frz_type. eassumption.
  - split; [exact MR|]. split.
    + exact (occ_ptr p _ _ _ _ _ IP H2).
    + eapply occ_ptr; [exact ITP | eassumption].
Qed.

Lemma final_K: forall S T r, match_K S T -> final_state S r -> final_state T r.
Proof.
  intros S T r (MS & _ & _) F. inv F.
  pose proof (SimplLocalsproof.final_states_simulation p0 _ _ r MS (final_state_intro r m)) as F0.
  destruct T; cbn [frz_st] in F0; inv F0; constructor.
Qed.

Theorem simpl_at: forward_simulation (sem_K KT function_entry1 p) (sem_K KT function_entry2 tp).
Proof.
  destruct (SimplLocalsproof.senv_preserved p tp (SimplLocalsproof.match_transf_program p tp TR)) as (_ & PUB & _).
  apply forward_simulation_plus with (match_states := match_K).
  - exact PUB.
  - exact init_K.
  - exact final_K.
  - exact sim_K.
Qed.

End SIMPL.

End FREEZE.

(** [SimplLocalsproof.transf_program_correct]'s shape at [sem_K KT]. *)
Definition simpl_K (KT: ktable) : Prop :=
  forall p tp, SimplLocals.transf_program p = OK tp ->
  forward_simulation (sem_K KT function_entry1 p) (sem_K KT function_entry2 tp).

(** SimplLocals in the table's contracts, at every program and every table whose contracts
    inject. *)
Theorem simpl_K_inject: forall KT, (forall ef K, KT ef = Some K -> k_inject K) -> simpl_K KT.
Proof.
  intros KT INJ p tp TR.
  apply simpl_at with (L := exts (prog_defs p) ++ exts (prog_defs tp)); auto using incl_appl, incl_appr, incl_refl.
Qed.
