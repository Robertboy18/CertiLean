(* Copyright (c) 2026 Robert Joseph George. All rights reserved.
   SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
   Authors: Robert Joseph George *)

(** * (c2) of the [SemK.sem_K] route, the Temps, Skip, [Skip.check_norm] and Tags links of the
    entry chain in the table's contracts

    Scope: every program and table, except [wrapof7_norm], [wrapof_ccomp_runs_swap] and
    [wrapof_ccomp_runs_swap_nv] (wrapOf's field entry, one program, and WrapOfWrap's table
    [SemK.kt_of SemKWrapOf.wrapof_h] with [lean_alloc_ctor]).

    - [sim_runs_K]: a simulation of the steps of [SemK.stepK KT function_entry1] in the star
      form, with matching initial and final states, gives [SemKChain.runs_K KT p tp].  Every
      table, two programs and relation.
    - [temps_runs_K]: Frontend.Temps (the renaming of temporaries, lockstep) at [sem_K], every
      [Temps.match_prog p tp] and table.  [skip_runs_K]: Frontend.Skip (the [Sskip] and
      sequence normalization, a stuttering simulation) at [sem_K], every [Skip.match_prog p tp]
      and table: [skip_step_K] is [Skip.step_sim] with the target's steps in [stepK]
      ([admin_star_K], [lift_K]: the target's own steps are steps of statements, never a call
      of an external) and, at a step matched by no step, [Skip.measure] decreasing,
      [skip_contract_K] the contract step.  [skip_sim_K]: the forward
      simulation diagram, [BackendCertificateSemantics.lean_forward_simulation] from
      [sem_K KT function_entry1 p] to [sem_K KT function_entry1 tp] (index [Skip.measure],
      order [lt]), from these two step lemmas; [skip_runs_K] is its corollary by
      [lean_forward_simulation_preserves_termination].
    - [norm_runs_K]: [Skip.check_norm p tp] (the last conjunct of
      [TransportCheck.chain_adm_b]) at [sem_K], every two programs and table: Skip to
      [norm_prog p], Temps to [norm_prog tp], Skip back.
    - [check_norm_refl]: [Skip.check_norm p p] at every program, by one proof (each boolean
      equality of [Temps.check_prog] is reflexive and [Temps.sw_temps f f] renames nothing,
      [sw_temps_id]), not by evaluation.  [mid_swap_self]: at every program [p] whose
      definitions have distinct names, [TransportCheck.mid (with_types p p) p] is
      [main_swap (with_types p p) p].  [chain_adm_head]: [chain_adm_b] is SemKChain's
      [chain_head_b] and [Skip.check_norm].
    - [tags_runs_K]: Frontend.Tags (the renaming of struct and union tags, lockstep, states
      mapped by [Tags.rst]) at [sem_K], every injective [tg], [Tags.match_tags tg p tp] and
      table ([kfree_rst]: a renamed state calls an external with a contract only if the state
      does).  [check_tags_runs_K]: [Tags.check_tags m p tp] at [sem_K] (Tags to
      [Tags.retag], then [norm_runs_K]), every map, two programs and table.
    - [wrapof_ccomp_runs_swap]: SemKChain's [wrapof_ccomp_runs_chain] at the full
      [chain_adm_b A globdef_b cq e], with its run premise moved from [mid (with_types cq e) e]
      to [main_swap (with_types cq e) e] (the end of [chain_adm_b]'s chain).
      [wrapof_ccomp_runs_swap_nv]: its premises hold together at the word 7, the table
      [FrontendTable.wrapof_A], no row, [e] the translation itself and
      [q1 = main_swap (with_types cq0 cq0) cq0] ([wrapof7_norm]: [mid_swap_self] at
      SemKChain's [wrapof7_names], then [check_norm_refl]).  This is the translation against
      itself, not ccomp's export.
    - Not lifted here: the main call ([TransportCheck.MainCheck]); Globals' [check_rn] is lifted
      in SemKRename.v; [lean_ccomp_runs_K] at ccomp's export stays OPEN. *)

From Stdlib Require Import String.
From Stdlib Require Wf_nat.
From compcert Require Import Coqlib Maps Errors Integers Values AST Memory Globalenvs Events Smallstep Ctypes Clight.
From LeanImport Require Lean.
Require Bridge.ImportStep.
Require Import Bridge.Types Bridge.Stmt Bridge.Function Bridge.Value Bridge.Program Bridge.EvalExpr Bridge.Memory
  Bridge.Statement Bridge.Layout Bridge.External Bridge.Initial Bridge.BackendCertificateSemantics
  Bridge.BridgeCheck Bridge.ShortPath Bridge.ContractEntry.
Require Bridge.ClightEq Bridge.Expr Bridge.KeepOpt Bridge.HelperAlloc Bridge.SemK Bridge.SemKSimpl Bridge.SemKWrapOf
  Bridge.SemKLean Bridge.SetterInject Bridge.FrontendTable.
Require Import Bridge.SemKFront Bridge.SemKChain.
From Frontend Require FrontendCompare Globals Temps Tags Transport Inject Cenv TransportCheck LeanSim.
From Frontend Require Import Skip.

Local Abbreviation norm_function := FrontendCompare.norm_function.

Module L := Bridge.ImportStep.

Local Abbreviation LZero := L.LeanCodegen_EmitC_EntryPointClight_zeroParameterProgram.

(** * A simulation in the star form at [sem_K] *)

Section SIM_K.

Variable KT : SemK.ktable.
Variables p tp : Clight.program.
Variable M : Clight.state -> Clight.state -> Prop.

Hypothesis INIT : forall s, Clight.initial_state p s -> exists ts, Clight.initial_state tp ts /\ M s ts.
Hypothesis FINAL : forall s ts r, M s ts -> Clight.final_state s r -> Clight.final_state ts r.
Hypothesis STEP : forall s t s', SemK.stepK KT function_entry1 (Clight.globalenv p) s t s' ->
  forall ts, M s ts ->
  exists ts', star (SemK.stepK KT function_entry1) (Clight.globalenv tp) ts t ts' /\ M s' ts'.

(** Every [n]-step run of [p] from a state related to a state of [tp] is a run of [tp] with the
    same trace, between related states. *)
Lemma sim_star_K : forall n s t s', starN (SemK.stepK KT function_entry1) (Clight.globalenv p) n s t s' ->
  forall ts, M s ts ->
  exists ts', star (SemK.stepK KT function_entry1) (Clight.globalenv tp) ts t ts' /\ M s' ts'.
Proof.
  induction 1 as [s | n s t t1 s' t2 s'' ST R IH E]; intros ts MS.
  - exists ts. split; [apply star_refl | exact MS].
  - destruct (STEP s t1 s' ST ts MS) as (ts1 & R1 & MS1).
    destruct (IH ts1 MS1) as (ts2 & R2 & MS2).
    exists ts2. split; [eapply star_trans; [exact R1 | exact R2 | exact E] | exact MS2].
Qed.

(** A SIMULATION AT [sem_K]: every terminating run of [p] in [SemK.sem_K KT function_entry1] is
    a run of [tp] with the same trace and word.  Every table, two programs and relation [M]
    that meet [INIT], [FINAL] and [STEP]. *)
Theorem sim_runs_K : runs_K KT p tp.
Proof.
  intros t r [s0 s1 n I0 R F].
  destruct (INIT s0 I0) as (ts0 & TI & MS0).
  destruct (sim_star_K n s0 t s1 R ts0 MS0) as (ts1 & R1 & MS1).
  destruct (star_starN R1) as [n1 R1'].
  exact (@Lean_terminates (SemK.sem_K KT function_entry1 tp) t r ts0 ts1 n1 TI R1' (FINAL s1 ts1 r MS1 F)).
Qed.

End SIM_K.

(** * A lock-step simulation at [sem_K] *)

Section LOCK_K.

Variable KT : SemK.ktable.
Variables p tp : Clight.program.
Variable M : Clight.state -> Clight.state -> Prop.

Hypothesis INIT : forall s, Clight.initial_state p s -> exists ts, Clight.initial_state tp ts /\ M s ts.
Hypothesis FINAL : forall s ts r, M s ts -> Clight.final_state s r -> Clight.final_state ts r.
Hypothesis STEP1 : forall s t s', SemK.stepK KT function_entry1 (Clight.globalenv p) s t s' ->
  forall ts, M s ts ->
  exists ts', SemK.stepK KT function_entry1 (Clight.globalenv tp) ts t ts' /\ M s' ts'.

(** A LOCK-STEP SIMULATION AT [sem_K]: the forward simulation diagram
    [BackendCertificateSemantics.lean_forward_simulation] from [SemK.sem_K KT function_entry1 p]
    to [SemK.sem_K KT function_entry1 tp], index [unit], the empty order (well founded), match
    [M], each step of [p] by exactly one step of [tp] ([STEP1]).  Every table, two programs and
    relation [M] that meet [INIT], [FINAL] and [STEP1]. *)
Theorem lock_sim_K :
  lean_forward_simulation (SemK.sem_K KT function_entry1 p) (SemK.sem_K KT function_entry1 tp).
Proof.
  apply (@Lean_forward_simulation (SemK.sem_K KT function_entry1 p) (SemK.sem_K KT function_entry1 tp)
    unit (fun _ _ => False) (fun (_ : unit) (s ts : Clight.state) => M s ts)).
  - intros i. constructor. intros j F. exact (False_ind _ F).
  - intros s0 I0. change (Clight.initial_state p s0) in I0.
    destruct (INIT s0 I0) as (ts0 & TI & MS). exists tt, ts0. split; [exact TI | exact MS].
  - intros i s ts r MS F. exact (FINAL s ts r MS F).
  - intros i s s' ts t H MS.
    change (SemK.stepK KT function_entry1 (Clight.globalenv p) s t s') in H.
    destruct (STEP1 s t s' H ts MS) as (ts' & ST & MS').
    exists tt, ts', 1%nat. split.
    + change (starN (SemK.stepK KT function_entry1) (Clight.globalenv tp) 1 ts t ts').
      eapply starN_step; [exact ST | apply starN_refl | symmetry; apply E0_right].
    + split; [left; exact (le_n 1) | exact MS'].
Qed.

End LOCK_K.

(** A call state is in [SemK.kfree] when one with the same callee is.  Every table, callee,
    arguments, continuations and memory. *)
Lemma kfree_call_same KT fd a k k' m : SemK.kfree KT (Callstate fd a k m) -> SemK.kfree KT (Callstate fd a k' m).
Proof.
  intros KF ef targs tres cc vargs k0 m0 E. injection E; intros; subst. exact (KF _ _ _ _ _ _ _ eq_refl).
Qed.

Local Ltac kf := let Ex := fresh "Ex" in intros ? ? ? ? ? ? ? Ex; discriminate Ex.

(** * Temps in the table's contracts *)

Section TEMPS_K.

Variable KT : SemK.ktable.
Variables p tp : Clight.program.
Hypothesis TR : Temps.match_prog p tp.

(** A step of [p] in [KT] from a state related by [Temps.match_states] is one step of [tp] in
    [KT] to a related state: a Clight step by [Temps.step_sim], a contract step at the same
    external, arguments and memory (one step). *)
Lemma temps_step_K : forall s t s', SemK.stepK KT function_entry1 (Clight.globalenv p) s t s' ->
  forall ts, Temps.match_states s ts ->
  exists ts', SemK.stepK KT function_entry1 (Clight.globalenv tp) ts t ts' /\ Temps.match_states s' ts'.
Proof.
  intros s t s' H ts MS. revert MS. rewrite (Temps.tge_eq _ _ _ TR).
  destruct H as [s0 t0 s0' KF H | ef targs tres cc vargs k m K t0 v m' E C]; intros MS.
  - destruct (Temps.step_sim p tp TR s0 t0 s0' H ts MS) as (ts' & ST & MS').
    exists ts'. split; [| exact MS']. apply SemK.stepK_clight; [| exact ST].
    inversion MS; subst; try kf.
    match goal with T : Temps.tr_fundef _ _ |- _ => inversion T; subst end; [kf |].
    exact (kfree_call_same _ _ _ _ _ _ KF).
  - inversion MS; subst.
    match goal with T : Temps.tr_fundef _ _ |- _ => inversion T; subst end.
    eexists; split; [eapply SemK.stepK_contract; eassumption |].
    constructor. assumption.
Qed.

(** TEMPS IN THE TABLE'S CONTRACTS, THE SIMULATION: the forward simulation
    diagram from [SemK.sem_K KT function_entry1 p] to [sem_K KT function_entry1 tp],
    [lock_sim_K] at [Temps.match_states] (initial and final states by
    [Temps.initial_states_sim] and [Temps.final_states_sim], each step by [temps_step_K]).
    Every [p], [tp] with [Temps.match_prog p tp] and every table. *)
Theorem temps_sim_K :
  lean_forward_simulation (SemK.sem_K KT function_entry1 p) (SemK.sem_K KT function_entry1 tp).
Proof.
  apply (lock_sim_K KT p tp Temps.match_states).
  - intros s I0. eapply Temps.initial_states_sim; eassumption.
  - intros s ts r MS F. eapply Temps.final_states_sim; eassumption.
  - exact temps_step_K.
Qed.

(** TEMPS IN THE TABLE'S CONTRACTS: every terminating run of [p] in [SemK.sem_K KT
    function_entry1] is a run of [tp] with the same trace and word.  Every [p], [tp] with
    [Temps.match_prog p tp] and every table.  The corollary of [temps_sim_K] by
    [lean_forward_simulation_preserves_termination]. *)
Corollary temps_runs_K : runs_K KT p tp.
Proof. intros t r. exact (lean_forward_simulation_preserves_termination _ _ temps_sim_K t r). Qed.

End TEMPS_K.

(** * Skip in the table's contracts *)

Section SKIP_K.

Variable KT : SemK.ktable.

(** [Skip.admin_star] in [SemK.stepK KT function_entry1]: the steps of [Ssequence], of [Sskip]
    before a statement and of [Sbreak] or [Scontinue] past a statement are Clight steps from
    statement states, in [SemK.kfree] at every table. *)
Lemma admin_star_K : forall g n f s k e le m, (ssize s + ksize k <= n)%nat ->
  exists s0 k0, star (SemK.stepK KT function_entry1) g (State f s k e le m) E0 (State f s0 k0 e le m) /\
    settled s0 k0 /\ key s0 k0 = key s k.
Proof.
  intros g n; induction n as [|n IH]; intros f s k e le m N.
  { pose proof (ssize_pos s). lia. }
  assert (STOP : settled s k -> exists s0 k0,
    star (SemK.stepK KT function_entry1) g (State f s k e le m) E0 (State f s0 k0 e le m) /\ settled s0 k0 /\
      key s0 k0 = key s k).
  { intros ST. exists s, k. split; [apply star_refl | split; [exact ST | reflexivity]]. }
  destruct s as [| | | | |s1 s2| | | | | | | |]; try (apply STOP; exact I).
  - destruct k as [|s2 k| | | |]; try (apply STOP; exact I).
    destruct (IH f s2 k e le m) as (s0 & k0 & A & B & C); [cbn [ssize ksize] in N; lia|].
    exists s0, k0. split; [eapply star_left; [apply SemK.stepK_clight; [kf | apply step_skip_seq] | exact A | reflexivity]|].
    split; [exact B|]. rewrite C. reflexivity.
  - destruct (IH f s1 (Kseq s2 k) e le m) as (s0 & k0 & A & B & C);
      [cbn [ssize ksize] in N |- *; lia|].
    exists s0, k0. split; [eapply star_left; [apply SemK.stepK_clight; [kf | apply step_seq] | exact A | reflexivity]|].
    split; [exact B|]. rewrite C. apply key_seq.
  - destruct k as [|s2 k| | | |]; try (apply STOP; exact I).
    destruct (IH f Sbreak k e le m) as (s0 & k0 & A & B & C); [cbn [ssize ksize] in N |- *; lia|].
    exists s0, k0. split; [eapply star_left; [apply SemK.stepK_clight; [kf | apply step_break_seq] | exact A | reflexivity]|].
    split; [exact B|]. rewrite C. symmetry. apply key_brk. auto.
  - destruct k as [|s2 k| | | |]; try (apply STOP; exact I).
    destruct (IH f Scontinue k e le m) as (s0 & k0 & A & B & C);
      [cbn [ssize ksize] in N |- *; lia|].
    exists s0, k0. split; [eapply star_left; [apply SemK.stepK_clight; [kf | apply step_continue_seq] | exact A | reflexivity]|].
    split; [exact B|]. rewrite C. symmetry. apply key_brk. auto.
Qed.

(** [Skip.lift] in [SemK.stepK KT function_entry1]: a step of the target from a settled
    statement state with the right head, preceded by the target's own steps
    ([admin_star_K]). *)
Lemma lift_K : forall g f' s k s' k' e le m t (P : state -> Prop),
  key s k = key s' k' -> settled s k ->
  (forall s0 k0, settled s0 k0 -> head_of s = head_of s0 -> nk k = nk k0 ->
     exists R, step1 g (State f' s0 k0 e le m) t R /\ P R) ->
  exists R, plus (SemK.stepK KT function_entry1) g (State f' s' k' e le m) t R /\ P R.
Proof.
  intros g f' s k s' k' e le m t P K ST H.
  destruct (admin_star_K g _ f' s' k' e le m (le_n _)) as (s0 & k0 & A & B & C).
  destruct (key_match s k s0 k0 ST B (eq_trans K (eq_sym C))) as [D E].
  destruct (H s0 k0 B D E) as (R & F & G).
  exists R. split; [| exact G].
  eapply star_plus_trans; [exact A | apply plus_one; apply SemK.stepK_clight; [kf | exact F] | reflexivity].
Qed.

Variables p tp : Clight.program.
Hypothesis TR : Skip.match_prog p tp.

Local Notation tge := (Build_genv (Genv.globalenv tp) (genv_cenv (globalenv p))).

Local Ltac stay := constructor; [assumption | apply key_eq; [reflexivity | assumption]].

(** [Skip.step_sim] in [SemK.stepK KT function_entry1]: a Clight step of [p] from a state in
    [SemK.kfree] is matched by a run of the target in [stepK] with at least one step (the call
    state of the target has the same callee), or by no step, with the empty trace and
    [Skip.measure] decreasing (the step form of the stuttering diagram). *)
Lemma skip_step_K : forall S1 t S2, step1 (globalenv p) S1 t S2 -> SemK.kfree KT S1 ->
  forall R1, Skip.match_states S1 R1 ->
  (exists R2, plus (SemK.stepK KT function_entry1) tge R1 t R2 /\ Skip.match_states S2 R2) \/
  ((Skip.measure S2 < Skip.measure S1)%nat /\ t = E0 /\ Skip.match_states S2 R1).
Proof.
  pose proof (eval_expr_tr p tp TR) as EE. pose proof (eval_lvalue_tr p tp TR) as EL.
  pose proof (eval_exprlist_tr p tp TR) as EX. pose proof (function_entry_sk p tp) as FE.
  pose proof (goto_sim p tp) as GS. cbv zeta in EE, EL, EX, FE, GS.
  induction 1; intros KF R1 MS; inv MS;
    try match goal with H : ?x = Sskip \/ ?x = _ |- _ => destruct H; subst end.
  - (* assign *)
    left; eapply lift_K; [eassumption | exact I | intros s0 k0 ST D E; shape].
    eexists; split; [eapply step_assign; eauto | stay].
  - (* set *)
    left; eapply lift_K; [eassumption | exact I | intros s0 k0 ST D E; shape].
    eexists; split; [eapply step_set; eauto | stay].
  - (* call *)
    left; eapply lift_K; [eassumption | exact I | intros s0 k0 ST D E; shape].
    exploit (Temps.functions_translated _ _ _ TR); eauto. intros (tfd & A & B).
    assert (TB : type_of_fundef tfd = type_of_fundef fd) by (eapply type_of_fundef_sk; eassumption).
    eexists; split.
    + eapply step_call; eauto. rewrite TB. eassumption.
    + constructor; [exact B | cbn [nk]; congruence | exact I | exact I].
  - (* builtin *)
    left; eapply lift_K; [eassumption | exact I | intros s0 k0 ST D E; shape].
    eexists; split.
    + eapply step_builtin; eauto.
      eapply (Temps.ext_match _ _ _ _ _ (proj1 TR)); eassumption.
    + stay.
  - (* seq *)
    right. split; [cbn [Skip.measure Skip.ssize Skip.ksize]; lia | split; [reflexivity|]].
    constructor; [assumption|]. rewrite key_seq. assumption.
  - (* skip_seq *)
    right. split; [cbn [Skip.measure Skip.ssize Skip.ksize]; lia | split; [reflexivity|]].
    constructor; [assumption|]. match goal with K : key _ _ = _ |- _ => exact K end.
  - (* continue_seq *)
    right. split; [cbn [Skip.measure Skip.ssize Skip.ksize]; lia | split; [reflexivity|]].
    constructor; [assumption|].
    match goal with K : key _ (Kseq _ _) = _ |- _ => rewrite key_brk in K by auto; exact K end.
  - (* break_seq *)
    right. split; [cbn [Skip.measure Skip.ssize Skip.ksize]; lia | split; [reflexivity|]].
    constructor; [assumption|].
    match goal with K : key _ (Kseq _ _) = _ |- _ => rewrite key_brk in K by auto; exact K end.
  - (* ifthenelse *)
    left; eapply lift_K; [eassumption | exact I | intros s0 k0 ST D E; shape].
    eexists; split; [eapply step_ifthenelse; eauto|].
    constructor; [assumption|]. destruct b; apply key_eq; auto using seq_eq.
  - (* loop *)
    left; eapply lift_K; [eassumption | exact I | intros s0 k0 ST D E; shape].
    eexists; split; [eapply step_loop|].
    constructor; [assumption | apply key_eq; [auto using seq_eq | cbn [nk]; congruence]].
  - (* skip_loop1 *)
    left; eapply lift_K; [eassumption | exact I | intros s0 k0 ST D E; shape; kshape].
    eexists; split; [eapply step_skip_or_continue_loop1; auto|].
    constructor; [assumption | apply key_eq; [auto using seq_eq | cbn [nk]; congruence]].
  - (* continue_loop1 *)
    left; eapply lift_K; [eassumption | exact I | intros s0 k0 ST D E; shape; kshape].
    eexists; split; [eapply step_skip_or_continue_loop1; auto|].
    constructor; [assumption | apply key_eq; [auto using seq_eq | cbn [nk]; congruence]].
  - (* break_loop1 *)
    left; eapply lift_K; [eassumption | exact I | intros s0 k0 ST D E; shape; kshape].
    eexists; split; [eapply step_break_loop1 | stay].
  - (* skip_loop2 *)
    left; eapply lift_K; [eassumption | exact I | intros s0 k0 ST D E; shape; kshape].
    eexists; split; [eapply step_skip_loop2|].
    constructor; [assumption | apply key_eq; [|assumption]].
    cbn [FrontendCompare.norm_list]. unfold FrontendCompare.norm_seq in *. congruence.
  - (* break_loop2 *)
    left; eapply lift_K; [eassumption | exact I | intros s0 k0 ST D E; shape; kshape].
    eexists; split; [eapply step_break_loop2 | stay].
  - (* return_0 *)
    left; eapply lift_K; [eassumption | exact I | intros s0 k0 ST D E; shape].
    eexists; split; [eapply step_return_0; eassumption|].
    constructor; [rewrite !nk_call; congruence | apply call_is_call | apply call_is_call].
  - (* return_1 *)
    left; eapply lift_K; [eassumption | exact I | intros s0 k0 ST D E; shape].
    match goal with N : norm_function _ = norm_function _ |- _ =>
      destruct (nf_fields _ _ N) as (Rt & _) end.
    eexists; split; [eapply step_return_1; eauto; rewrite Rt; eassumption|].
    constructor; [rewrite !nk_call; congruence | apply call_is_call | apply call_is_call].
  - (* skip_call *)
    left; eapply lift_K; [eassumption | apply call_noseq; assumption |
      intros s0 k0 ST D E; shape].
    assert (C : is_call_cont k0) by (eapply call_nk; [eassumption | eassumption | exact ST]).
    eexists; split; [eapply step_skip_call; [exact C | eassumption]|].
    constructor; assumption.
  - (* switch *)
    left; eapply lift_K; [eassumption | exact I | intros s0 k0 ST D E; shape].
    eexists; split; [eapply step_switch; eauto|].
    constructor; [assumption | apply key_eq; [apply switch_eq; assumption | cbn [nk]; congruence]].
  - (* skip_switch *)
    left; eapply lift_K; [eassumption | exact I | intros s0 k0 ST D E; shape; kshape].
    eexists; split; [eapply step_skip_break_switch; auto | stay].
  - (* break_switch *)
    left; eapply lift_K; [eassumption | exact I | intros s0 k0 ST D E; shape; kshape].
    eexists; split; [eapply step_skip_break_switch; auto | stay].
  - (* continue_switch *)
    left; eapply lift_K; [eassumption | exact I | intros s0 k0 ST D E; shape; kshape].
    eexists; split; [eapply step_continue_switch | stay].
  - (* label *)
    left; eapply lift_K; [eassumption | exact I | intros s0 k0 ST D E; shape].
    eexists; split; [eapply step_label|].
    constructor; [assumption | apply key_eq; [auto using seq_eq | assumption]].
  - (* goto *)
    left; eapply lift_K; [eassumption | exact I | intros s0 k0 ST D E; shape].
    eapply GS; eassumption.
  - (* internal function *)
    match goal with H : sk_fundef (Internal _) _ |- _ => inv H end.
    left. eexists; split; [apply plus_one; apply SemK.stepK_clight;
      [kf | eapply step_internal_function; eapply FE; eassumption]|].
    match goal with N : norm_function _ = norm_function _ |- _ =>
      destruct (nf_fields _ _ N) as (_ & _ & _ & _ & _ & B) end.
    constructor; [assumption | apply key_eq; [symmetry; exact B | assumption]].
  - (* external function *)
    match goal with H : sk_fundef (External _ _ _ _) _ |- _ => inv H end.
    left. eexists; split; [apply plus_one; apply SemK.stepK_clight;
      [exact (kfree_call_same _ _ _ _ _ _ KF) | eapply step_external_function]|].
    + eapply (Temps.ext_match _ _ _ _ _ (proj1 TR)); eassumption.
    + constructor; assumption.
  - (* returnstate *)
    match goal with
    | E : nk (Kcall _ _ _ _ _) = nk ?k', C : is_call_cont ?k' |- _ =>
        destruct k'; cbn [is_call_cont] in C; try contradiction; cbn [nk] in E;
        try discriminate; apply kcall_inj in E; destruct E as (? & ? & ? & ? & ?); subst
    end.
    left. eexists; split; [apply plus_one; apply SemK.stepK_clight; [kf | apply step_returnstate]|].
    constructor; [assumption | apply key_eq; [reflexivity | assumption]].
Qed.

(** The contract step at a related call state: the target calls the same external with the
    same arguments and memory, and returns by the same contract outcome. *)
Lemma skip_contract_K ef targs tres cc vargs k m K t v m' R1 :
  KT ef = Some K -> K vargs m t v m' -> Skip.match_states (Callstate (External ef targs tres cc) vargs k m) R1 ->
  exists R2, plus (SemK.stepK KT function_entry1) tge R1 t R2 /\ Skip.match_states (Returnstate v k m') R2.
Proof.
  intros E C MS. inv MS. match goal with H : sk_fundef (External _ _ _ _) _ |- _ => inv H end.
  eexists; split; [apply plus_one; eapply SemK.stepK_contract; eassumption | constructor; assumption].
Qed.

(** SKIP IN THE TABLE'S CONTRACTS, THE SIMULATION: the forward simulation
    diagram from [SemK.sem_K KT function_entry1 p] to [sem_K KT function_entry1 tp], index
    [Skip.measure] of the source state, order [lt]: a step of [p] is matched by at least one
    step of [tp] ([skip_step_K]'s first case, [skip_contract_K]) or by none with the measure
    decreasing ([skip_step_K]'s second case); initial and final states by
    [Skip.initial_states_sim] and [Skip.final_states_sim].  Every [p], [tp] with
    [Skip.match_prog p tp] and every table. *)
Theorem skip_sim_K :
  lean_forward_simulation (SemK.sem_K KT function_entry1 p) (SemK.sem_K KT function_entry1 tp).
Proof.
  apply (@Lean_forward_simulation (SemK.sem_K KT function_entry1 p) (SemK.sem_K KT function_entry1 tp)
    nat lt (fun (i : nat) (s ts : Clight.state) => i = Skip.measure s /\ Skip.match_states s ts)).
  - exact Wf_nat.lt_wf.
  - intros s0 I0. change (Clight.initial_state p s0) in I0.
    assert (IS : exists ts0, Clight.initial_state tp ts0 /\ Skip.match_states s0 ts0)
      by (eapply Skip.initial_states_sim; eassumption).
    destruct IS as (ts0 & TI & MS).
    exists (Skip.measure s0), ts0. split; [exact TI | split; [reflexivity | exact MS]].
  - intros i s ts r M F. destruct M as [_ MS].
    change (Clight.final_state s r) in F. change (Clight.final_state ts r).
    eapply Skip.final_states_sim; eassumption.
  - intros i s s' ts t H M. destruct M as [Ei MS]. subst i.
    change (SemK.stepK KT function_entry1 (Clight.globalenv p) s t s') in H.
    change (exists i' : nat, exists ts' : Clight.state, exists count : nat,
      starN (SemK.stepK KT function_entry1) (Clight.globalenv tp) count ts t ts' /\
      ((0 < count)%nat \/ (i' < Skip.measure s)%nat) /\ (i' = Skip.measure s' /\ Skip.match_states s' ts')).
    rewrite (Temps.tge_eq _ _ _ TR). revert MS.
    destruct H as [s0 t0 s0' KF H | ef targs tres cc vargs k m K t0 v m' E C]; intros MS.
    + destruct (skip_step_K s0 t0 s0' H KF ts MS) as [(ts' & P & MS') | (LT & T0 & MS')].
      * destruct (lean_plus_starN_positive _ _ _ _ _ _ _ P) as (n & N & R).
        exists (Skip.measure s0'), ts', n. split; [exact R |]. split; [left; exact N |].
        split; [reflexivity | exact MS'].
      * subst t0. exists (Skip.measure s0'), ts, O. split; [apply starN_refl |].
        split; [right; exact LT |]. split; [reflexivity | exact MS'].
    + destruct (skip_contract_K ef targs tres cc vargs k m K t0 v m' ts E C MS) as (ts' & P & MS').
      destruct (lean_plus_starN_positive _ _ _ _ _ _ _ P) as (n & N & R).
      exists (Skip.measure (Returnstate v k m')), ts', n. split; [exact R |]. split; [left; exact N |].
      split; [reflexivity | exact MS'].
Qed.

(** SKIP IN THE TABLE'S CONTRACTS: every terminating run of [p] in [SemK.sem_K KT
    function_entry1] is a run of [tp] with the same trace and word.  Every [p], [tp] with
    [Skip.match_prog p tp] and every table.  The corollary of [skip_sim_K] by
    [lean_forward_simulation_preserves_termination]. *)
Corollary skip_runs_K : runs_K KT p tp.
Proof. intros t r. exact (lean_forward_simulation_preserves_termination _ _ skip_sim_K t r). Qed.

End SKIP_K.

(** THE [Skip.check_norm] LINK IN THE TABLE'S CONTRACTS, THE SIMULATION:
    when [Skip.check_norm p tp] holds, the forward simulation diagram from [SemK.sem_K KT
    function_entry1 p] to [sem_K KT function_entry1 tp]: [skip_sim_K] to [norm_prog p]
    (index [nat], measure [Skip.measure]), [temps_sim_K] to [norm_prog tp] (lock step),
    [skip_sim_K] back to [tp], composed by [LeanSim.lean_compose] (index the pair, order
    lexicographic).  Every two programs and table. *)
Theorem norm_sim_K KT p tp : Skip.check_norm p tp = true ->
  lean_forward_simulation (SemK.sem_K KT function_entry1 p) (SemK.sem_K KT function_entry1 tp).
Proof.
  intros H. unfold Skip.check_norm in H.
  refine (LeanSim.lean_compose _ (SemK.sem_K KT function_entry1 (Skip.norm_prog p)) _
    (skip_sim_K KT _ _ (Skip.match_norm p)) _).
  refine (LeanSim.lean_compose _ (SemK.sem_K KT function_entry1 (Skip.norm_prog tp)) _
    (temps_sim_K KT _ _ (Temps.check_prog_sound _ _ H)) _).
  exact (skip_sim_K KT _ _ (Skip.match_norm_rev tp)).
Qed.

(** THE [Skip.check_norm] LINK IN THE TABLE'S CONTRACTS: every terminating run of [p] in
    [SemK.sem_K KT function_entry1] is a run of [tp] with the same trace and word when
    [Skip.check_norm p tp] holds.  Every two programs and table.  The corollary
    of [norm_sim_K] by [lean_forward_simulation_preserves_termination]. *)
Corollary norm_runs_K KT p tp : Skip.check_norm p tp = true -> runs_K KT p tp.
Proof. intros H t r. exact (lean_forward_simulation_preserves_termination _ _ (norm_sim_K KT p tp H) t r). Qed.

(** * [Skip.check_norm] of a program against itself, by one proof

    Each boolean equality that [Temps.check_prog] uses is reflexive, and [Temps.sw_temps f f]
    (the transpositions that send the temporaries of [f], in first-use order, to themselves)
    renames nothing; so [Skip.check_norm p p] holds at every program without evaluating the
    normalization ([check_norm_refl]). *)

(** [ClightEq.dec_b d x x] holds at every decision procedure and value. *)
Lemma dec_b_refl {A : Type} (d : forall x y : A, {x = y} + {x <> y}) x : Bridge.ClightEq.dec_b d x x = true.
Proof. unfold Bridge.ClightEq.dec_b. destruct (d x x) as [_ | N]; [reflexivity | exfalso; exact (N eq_refl)]. Qed.

(** [FrontendCompare.list_b f l l] holds at every list when [f a a] holds at every element. *)
Lemma list_b_refl {A : Type} (f : A -> A -> bool) (F : forall a, f a a = true) l : FrontendCompare.list_b f l l = true.
Proof. induction l as [|a l IH]; cbn [FrontendCompare.list_b]; [reflexivity | rewrite F, IH; reflexivity]. Qed.

(** [FrontendCompare.option_b f o o] holds at every option when [f a a] holds at every value. *)
Lemma option_b_refl {A : Type} (f : A -> A -> bool) (F : forall a, f a a = true) o : FrontendCompare.option_b f o o = true.
Proof. destruct o as [a |]; cbn [FrontendCompare.option_b]; [apply F | reflexivity]. Qed.

(** The boolean equalities of identifiers, types, calling conventions, externals and attributes
    are reflexive. *)
Lemma ident_b_refl x : FrontendCompare.ident_b x x = true.
Proof. apply Pos.eqb_refl. Qed.
Lemma type_b_refl t : FrontendCompare.type_b t t = true.
Proof. exact (dec_b_refl Ctypes.type_eq t). Qed.
Lemma cc_b_refl c : FrontendCompare.cc_b c c = true.
Proof. exact (dec_b_refl AST.calling_convention_eq c). Qed.
Lemma ef_b_refl e : FrontendCompare.ef_b e e = true.
Proof. exact (dec_b_refl AST.external_function_eq e). Qed.
Lemma attr_b_refl a : FrontendCompare.attr_b a a = true.
Proof. exact (dec_b_refl Ctypes.attr_eq a). Qed.

(** [FrontendCompare.vars_b l l] holds at every list of variables. *)
Lemma vars_b_refl l : FrontendCompare.vars_b l l = true.
Proof.
  apply list_b_refl. intros [x t]. unfold FrontendCompare.pair_b. cbn [fst snd].
  rewrite ident_b_refl, type_b_refl. reflexivity.
Qed.

(** [FrontendCompare.expr_b a a] holds at every expression. *)
Lemma expr_b_refl a : FrontendCompare.expr_b a a = true.
Proof.
  induction a; cbn [FrontendCompare.expr_b];
    repeat match goal with H : FrontendCompare.expr_b ?x ?x = true |- _ => rewrite H; clear H end;
    rewrite ?type_b_refl, ?ident_b_refl, ?dec_b_refl; reflexivity.
Qed.

(** [FrontendCompare.stmt_b s s] and [lstmt_b ls ls] hold at every statement and labeled
    statement list. *)
Lemma stmt_b_refl_both :
  (forall s, FrontendCompare.stmt_b s s = true) /\ (forall ls, FrontendCompare.lstmt_b ls ls = true).
Proof.
  pose proof (option_b_refl _ ident_b_refl) as O1. pose proof (option_b_refl _ expr_b_refl) as O2.
  pose proof (option_b_refl _ Z.eqb_refl) as O3. pose proof (list_b_refl _ expr_b_refl) as L1.
  pose proof (list_b_refl _ type_b_refl) as L2.
  apply (Temps.stmt_ls_ind (fun s => FrontendCompare.stmt_b s s = true)
    (fun ls => FrontendCompare.lstmt_b ls ls = true)); intros; cbv beta in *;
    cbn [FrontendCompare.stmt_b FrontendCompare.lstmt_b];
    repeat match goal with
      | H : FrontendCompare.stmt_b ?x ?x = true |- _ => rewrite H; clear H
      | H : FrontendCompare.lstmt_b ?x ?x = true |- _ => rewrite H; clear H end;
    rewrite ?expr_b_refl, ?ident_b_refl, ?O1, ?O2, ?O3, ?L1, ?L2, ?ef_b_refl; reflexivity.
Qed.

(** [FrontendCompare.composite_b c c] holds at every composite definition. *)
Lemma composite_b_refl c : FrontendCompare.composite_b c c = true.
Proof.
  destruct c as [i su m a]. cbn [FrontendCompare.composite_b].
  rewrite ident_b_refl, attr_b_refl, (list_b_refl _ (dec_b_refl Bridge.ClightEq.member_eq)),
    (dec_b_refl FrontendCompare.su_eq).
  reflexivity.
Qed.

(** [Temps.sw_app] of a list with one more transposition at its end. *)
Lemma sw_app_snoc l a b x : Temps.sw_app (l ++ (a, b) :: nil) x = Temps.swap a b (Temps.sw_app l x).
Proof. unfold Temps.sw_app. rewrite fold_left_app. reflexivity. Qed.

(** [Temps.sw_build] of the pairs [(x, x)] from a list that renames nothing renames nothing. *)
Lemma sw_build_diag l : forall acc, (forall x, Temps.sw_app acc x = x) ->
  forall x, Temps.sw_app (Temps.sw_build (combine l l) acc) x = x.
Proof.
  induction l as [|a l IH]; intros acc H; cbn [combine Temps.sw_build]; [exact H |].
  rewrite (H a). apply IH. intros x. rewrite sw_app_snoc, H. unfold Temps.swap.
  destruct (peq x a) as [<- | N]; reflexivity.
Qed.

(** [Temps.sw_temps f f] renames nothing, forward and back.  Every function. *)
Lemma sw_temps_id f x : Temps.sw_app (Temps.sw_temps f f) x = x.
Proof. unfold Temps.sw_temps. apply sw_build_diag. intros y. reflexivity. Qed.
Lemma sw_temps_inv f y : Temps.sw_inv (Temps.sw_temps f f) y = y.
Proof.
  transitivity (Temps.sw_inv (Temps.sw_temps f f) (Temps.sw_app (Temps.sw_temps f f) y));
    [rewrite sw_temps_id; reflexivity | apply Temps.sw_inv_app].
Qed.

(** [Temps.rn r] (an expression's temporaries renamed by [r]) is the identity when [r] is. *)
Lemma rn_ext_id r (R : forall x, r x = x) a : Temps.rn r a = a.
Proof. induction a; cbn [Temps.rn]; rewrite ?R; congruence. Qed.

(** [Temps.rn_stmt r] and [Temps.rn_ls r] are the identity when [r] is. *)
Lemma rn_stmt_ext_id r (R : forall x, r x = x) :
  (forall s, Temps.rn_stmt r s = s) /\ (forall ls, Temps.rn_ls r ls = ls).
Proof.
  assert (E := rn_ext_id r R).
  assert (ML : forall al, map (Temps.rn r) al = al)
    by (induction al as [|a al IH]; cbn [map]; [reflexivity | rewrite E, IH; reflexivity]).
  assert (O : forall o, option_map r o = o) by (intros [x |]; cbn [option_map]; [rewrite R |]; reflexivity).
  assert (OE : forall o, option_map (Temps.rn r) o = o)
    by (intros [x |]; cbn [option_map]; [rewrite E |]; reflexivity).
  apply (Temps.stmt_ls_ind (fun s => Temps.rn_stmt r s = s) (fun ls => Temps.rn_ls r ls = ls));
    intros; cbv beta in *; cbn [Temps.rn_stmt Temps.rn_ls]; rewrite ?ML, ?O, ?OE, ?E, ?R; congruence.
Qed.

(** [Temps.check_temps f f] holds at every function. *)
Lemma check_temps_refl f : Temps.check_temps f f = true.
Proof.
  assert (F1 : forallb (fun x => Bridge.ClightEq.in_b (Temps.sw_app (Temps.sw_temps f f) x) (var_names (fn_temps f)))
      (var_names (fn_temps f)) = true).
  { apply forallb_forall. intros x I. cbv beta. rewrite sw_temps_id. apply Bridge.ClightEq.in_b_iff. exact I. }
  assert (F2 : forallb (fun y => Bridge.ClightEq.in_b (Temps.sw_inv (Temps.sw_temps f f) y) (var_names (fn_temps f)))
      (var_names (fn_temps f)) = true).
  { apply forallb_forall. intros y I. cbv beta. rewrite sw_temps_inv. apply Bridge.ClightEq.in_b_iff. exact I. }
  unfold Temps.check_temps. cbv zeta.
  rewrite type_b_refl, cc_b_refl, !vars_b_refl, F1, F2, (proj1 (rn_stmt_ext_id _ (sw_temps_id f))),
    (proj1 stmt_b_refl_both).
  reflexivity.
Qed.

(** [Temps.check_def d d] holds at every named global definition. *)
Lemma check_def_refl d : Temps.check_def d d = true.
Proof.
  assert (BE : forall b, Bool.eqb b b = true) by (intros []; reflexivity).
  destruct d as [id [[f | ef targs tres cc] | v]]; unfold Temps.check_def; cbn [fst snd];
    rewrite ident_b_refl; cbn [andb].
  - apply check_temps_refl.
  - cbn [FrontendCompare.fundef_b].
    rewrite ef_b_refl, (list_b_refl _ type_b_refl), type_b_refl, cc_b_refl. reflexivity.
  - unfold FrontendCompare.globvar_b.
    rewrite type_b_refl, (list_b_refl _ (dec_b_refl FrontendCompare.init_data_eq)), !BE. reflexivity.
Qed.

(** [Temps.check_prog p p] holds at every program. *)
Lemma check_prog_refl p : Temps.check_prog p p = true.
Proof.
  unfold Temps.check_prog.
  rewrite (list_b_refl _ check_def_refl), (list_b_refl _ ident_b_refl), ident_b_refl,
    (list_b_refl _ composite_b_refl).
  reflexivity.
Qed.

(** [SKIP.CHECK_NORM] AGAINST ITSELF: [Skip.check_norm p p] holds at every program
    ([check_prog_refl] at [Skip.norm_prog p]). *)
Theorem check_norm_refl p : Skip.check_norm p p = true.
Proof. unfold Skip.check_norm. apply check_prog_refl. Qed.

(** At a program [p] whose definitions have distinct names, [TransportCheck.mid] and
    [TransportCheck.main_swap] of [with_types p p] against [p] are the same program: at each
    name both keep [p]'s own definition ([AST.prog_defmap_norepet]).  Every such program. *)
Lemma mid_swap_self (p : Clight.program) : list_norepet (prog_defs_names p) ->
  TransportCheck.mid (TransportCheck.with_types p p) p = TransportCheck.main_swap (TransportCheck.with_types p p) p.
Proof.
  intros NR.
  assert (E : TransportCheck.mid_defs (TransportCheck.with_types p p) p =
              TransportCheck.main_swap_defs (TransportCheck.with_types p p) p).
  { unfold TransportCheck.mid_defs, TransportCheck.main_swap_defs. cbv zeta.
    apply map_ext_in. intros [id d] I. cbv beta. cbn [fst].
    match goal with |- context [Pos.eqb id ?m] => destruct (Pos.eqb id m) end; [reflexivity |].
    match goal with |- context [Inject.mem_t ?m id] => destruct (Inject.mem_t m id) end; [| reflexivity].
    match goal with |- context [PTree.get id ?pm] =>
      assert (DM : PTree.get id pm = Some d) by (apply prog_defmap_norepet; [exact NR | exact I]);
      rewrite DM end.
    reflexivity. }
  unfold TransportCheck.mid, TransportCheck.main_swap. rewrite E. reflexivity.
Qed.

(** [TransportCheck.chain_adm_b A eqd p e] is SemKChain's [chain_head_b A eqd p e] and its last
    conjunct, [Skip.check_norm] from [mid (with_types p e) e] to [main_swap (with_types p e) e].
    Every table, comparison and two programs. *)
Lemma chain_adm_head A eqd p e : TransportCheck.chain_adm_b A eqd p e =
  chain_head_b A eqd p e &&
  Skip.check_norm (TransportCheck.mid (TransportCheck.with_types p e) e)
    (TransportCheck.main_swap (TransportCheck.with_types p e) e).
Proof. reflexivity. Qed.

(** * (c) at WrapOfWrap's table: the remaining obligation after the chain *)

(** [Skip.check_norm] from [mid] to [main_swap] at each translation [cq] of wrapOf's field main
    at the word 7 against itself: [mid_swap_self] (SemKChain's [wrapof7_names]: distinct
    names), then [check_norm_refl].  One program. *)
Lemma wrapof7_norm : forall cq, program_of_lean (LZero L.BridgeWrapOf_wrapOfInput L.BridgeShortPath_entryIdentifier
    (L.BridgeWrapOf_wrapOfFieldMain (Bridge.Expr.uint32_to_lean (Int.repr 7)))) = OK cq ->
  Skip.check_norm (TransportCheck.mid (TransportCheck.with_types cq cq) cq)
    (TransportCheck.main_swap (TransportCheck.with_types cq cq) cq) = true.
Proof. intros cq Q. rewrite (mid_swap_self cq (wrapof7_names cq Q)). apply check_norm_refl. Qed.

(** (c) AT WRAPOF'S FIELD ENTRY, THE REMAINING OBLIGATION AFTER [chain_adm_b]'S CHAIN:
    [lean_ccomp_runs_K] at wrapOf's field entry, the runtime's table [record_table ..] and
    WrapOfWrap's table [kt_of wrapof_h] (the five helpers, [lean_alloc_ctor] among them) holds
    at every [q1], [e], [A] and [rows] such that every translation [cq] passes
    [TransportCheck.chain_adm_b A FrontendCompare.globdef_b cq e], [rows] meets
    [Transport.row_ok] from [with_types cq e] to [mid (with_types cq e) e], and the runs of
    [main_swap (with_types cq e) e] in [kt_of wrapof_h] are runs of [q1] (the main call, Tags
    and the rename to the export), when [rows] lists the externals of [A] with no contract in
    [kt_of wrapof_h].  [SemKChain.wrapof_ccomp_runs_chain] (with its two
    [SetterInject.es_inject] premises) and [norm_runs_K] at [chain_adm_b]'s last conjunct
    ([chain_adm_head]).  Every word, module list, helper relation, semantics, [q1], [e], [A]
    and [rows]. *)
Theorem wrapof_ccomp_runs_swap w inits init_run mark_run io_error sem q1 A rows e :
  Bridge.SetterInject.es_inject external_functions_sem -> Bridge.SetterInject.es_inject inline_assembly_sem ->
  (forall ef, In ef A -> SemK.kt_of Bridge.SemKWrapOf.wrapof_h ef = None -> In ef (map fst rows)) ->
  (forall cq, program_of_lean (LZero L.BridgeWrapOf_wrapOfInput L.BridgeShortPath_entryIdentifier
    (L.BridgeWrapOf_wrapOfFieldMain w)) = OK cq ->
    TransportCheck.chain_adm_b A FrontendCompare.globdef_b cq e = true /\
    Forall (Transport.row_ok (TransportCheck.with_types cq e) (TransportCheck.mid (TransportCheck.with_types cq e) e)) rows /\
    runs_K (SemK.kt_of Bridge.SemKWrapOf.wrapof_h) (TransportCheck.main_swap (TransportCheck.with_types cq e) e) q1) ->
  Bridge.SemKLean.lean_ccomp_runs_K L.BridgeWrapOf_wrapOfInput L.BridgeShortPath_entryIdentifier
    (L.BridgeWrapOf_wrapOfFieldMain w) (Bridge.HelperAlloc.record_table inits init_run mark_run io_error sem)
    (SemK.kt_of Bridge.SemKWrapOf.wrapof_h) q1.
Proof.
  intros EXT ASM INC H. apply (wrapof_ccomp_runs_chain w inits init_run mark_run io_error sem q1 A rows e EXT ASM INC).
  intros cq Q. destruct (H cq Q) as (CH & ROWS & R). rewrite chain_adm_head in CH.
  apply andb_prop in CH as [HD NO]. split; [exact HD | split; [exact ROWS |]].
  exact (runs_K_trans _ _ _ _ (norm_runs_K _ _ _ NO) R).
Qed.

(** NON-VACUITY OF [wrapof_ccomp_runs_swap]'S PREMISES: at the word 7, the table
    [FrontendTable.wrapof_A] as [A], no row, the translation [cq0] itself as [e] and
    [q1 = main_swap (with_types cq0 cq0) cq0], the premises hold together: each external of
    [A] has a contract in [kt_of wrapof_h] (so no row is needed), the translation passes
    [chain_adm_b] ([chain_adm_head]: SemKChain's [wrapof_chain_self] and [wrapof7_norm]) and
    its [main_swap] runs into [q1] ([runs_K_refl]).  This is the translation against itself,
    not ccomp's export: the [e] of the release route is ccomp's Clight.  One program. *)
Lemma wrapof_ccomp_runs_swap_nv : exists A e q1,
  (forall ef, In ef A -> SemK.kt_of Bridge.SemKWrapOf.wrapof_h ef = None ->
     In ef (map fst (@nil (external_function * extcall_sem)))) /\
  (forall cq, program_of_lean (LZero L.BridgeWrapOf_wrapOfInput L.BridgeShortPath_entryIdentifier
      (L.BridgeWrapOf_wrapOfFieldMain (Bridge.Expr.uint32_to_lean (Int.repr 7)))) = OK cq ->
    TransportCheck.chain_adm_b A FrontendCompare.globdef_b cq e = true /\
    Forall (Transport.row_ok (TransportCheck.with_types cq e) (TransportCheck.mid (TransportCheck.with_types cq e) e))
      (@nil (external_function * extcall_sem)) /\
    runs_K (SemK.kt_of Bridge.SemKWrapOf.wrapof_h) (TransportCheck.main_swap (TransportCheck.with_types cq e) e) q1).
Proof.
  pose proof wrapof_chain_self as C. revert C.
  destruct (program_of_lean (LZero L.BridgeWrapOf_wrapOfInput L.BridgeShortPath_entryIdentifier
    (L.BridgeWrapOf_wrapOfFieldMain (Bridge.Expr.uint32_to_lean (Int.repr 7))))) as [cq0 |] eqn:Q0;
    intros C; [| discriminate C].
  change (chain_head_b Bridge.FrontendTable.wrapof_A FrontendCompare.globdef_b cq0 cq0 = true) in C.
  exists Bridge.FrontendTable.wrapof_A, cq0, (TransportCheck.main_swap (TransportCheck.with_types cq0 cq0) cq0). split.
  - intros ef I N. unfold Bridge.FrontendTable.wrapof_A in I.
    destruct I as [<- | [<- | [<- | []]]]; discriminate N.
  - intros cq Q. injection Q as <-. split; [| split; [constructor | apply runs_K_refl]].
    rewrite chain_adm_head, C, (wrapof7_norm _ Q0). reflexivity.
Qed.

(** * Tags in the table's contracts *)

(** A state in [SemK.kfree] is in [SemK.kfree] after [Tags.rst] (the retagging keeps the
    external of a call state).  Every table, renaming and state. *)
Lemma kfree_rst KT tg S : SemK.kfree KT S -> SemK.kfree KT (Tags.rst tg S).
Proof.
  intros KF. destruct S as [f s k e le m | fd args k m | v k m]; cbn [Tags.rst]; [kf | | kf].
  destruct fd as [f | ef targs tres cc]; cbn [Tags.rfd]; [kf |].
  intros ef' targs' tres' cc' vargs' k' m' E. injection E; intros; subst.
  exact (KF _ _ _ _ _ _ _ eq_refl).
Qed.

Section TAGS_K.

Variable KT : SemK.ktable.
Variable tg : ident -> ident.
Hypothesis INJ : forall x y, tg x = tg y -> x = y.
Variables p tp : Clight.program.
Hypothesis TR : Tags.match_tags tg p tp.

(** TAGS IN THE TABLE'S CONTRACTS, THE SIMULATION: the forward simulation
    diagram from [SemK.sem_K KT function_entry1 p] to [sem_K KT function_entry1 tp],
    [lock_sim_K] at the states [Tags.rst tg S] ([Tags.step_tags]; a contract step is one at
    the same external).  Every injective [tg], every [p], [tp] with [Tags.match_tags tg p tp]
    and every table. *)
Theorem tags_sim_K :
  lean_forward_simulation (SemK.sem_K KT function_entry1 p) (SemK.sem_K KT function_entry1 tp).
Proof.
  apply (lock_sim_K KT p tp (fun S S' => S' = Tags.rst tg S)).
  - intros s H. inv H.
    match goal with FP : Genv.find_funct_ptr _ _ = Some _ |- _ =>
      destruct (Genv.find_funct_ptr_match (proj1 TR) _ FP) as (cu & tf & A & B & _) end.
    subst. eexists; split; [| cbv beta; reflexivity]. cbn [Tags.rst Tags.rk].
    econstructor.
    + apply (Genv.init_mem_match (proj1 TR)). assumption.
    + rewrite (Genv.find_symbol_match (proj1 TR)).
      replace (prog_main tp) with (prog_main p) by (symmetry; exact (Linking.match_program_main (proj1 TR))).
      eassumption.
    + exact A.
    + rewrite Tags.type_of_rfd.
      match goal with T : type_of_fundef _ = Tfunction _ _ _ |- _ => rewrite T end. reflexivity.
  - intros s ts r MS F. cbv beta in MS. subst ts. inv F. cbn [Tags.rst Tags.rk]. constructor.
  - intros s tr s' H ts MS. cbv beta in MS. subst ts.
    destruct H as [s0 t0 s0' KF H | ef targs tres cc vargs k m K t0 v m' E C].
    + exists (Tags.rst tg s0'). split; [| cbv beta; reflexivity].
      apply SemK.stepK_clight; [exact (kfree_rst KT tg s0 KF) |].
      first [ exact (Tags.step_tags tg INJ p tp TR s0 t0 s0' H)
            | pose proof (Tags.step_tags tg) as STG; cbv zeta in STG; eapply STG; eassumption ].
    + exists (Tags.rst tg (Returnstate v k m')). split; [| cbv beta; reflexivity].
      cbn [Tags.rst Tags.rfd]. eapply SemK.stepK_contract; eassumption.
Qed.

(** TAGS IN THE TABLE'S CONTRACTS: every terminating run of [p] in [SemK.sem_K KT
    function_entry1] is a run of [tp] with the same trace and word, in lock step with the
    states [Tags.rst tg S].  Every injective [tg], every [p], [tp] with [Tags.match_tags tg p
    tp] and every table.  The corollary of [tags_sim_K] by
    [lean_forward_simulation_preserves_termination]. *)
Corollary tags_runs_K : runs_K KT p tp.
Proof. intros t r. exact (lean_forward_simulation_preserves_termination _ _ tags_sim_K t r). Qed.

End TAGS_K.

(** THE [Tags.check_tags] LINK IN THE TABLE'S CONTRACTS, THE SIMULATION:
    when [Tags.check_tags m p tp] holds, the forward simulation diagram from [SemK.sem_K KT
    function_entry1 p] to [sem_K KT function_entry1 tp]: [tags_sim_K] to [Tags.retag], then
    [norm_sim_K], composed by [LeanSim.lean_compose], as [Tags.check_tags_sim] composes
    [tags_sim] with [Skip.check_norm_sim].  Every table, map and two programs. *)
Theorem check_tags_sim_K KT m p tp : Tags.check_tags m p tp = true ->
  lean_forward_simulation (SemK.sem_K KT function_entry1 p) (SemK.sem_K KT function_entry1 tp).
Proof.
  intros H. apply andb_prop in H as [CC N].
  destruct (Tags.check_cenv_sound _ _ _ CC) as [IJ R].
  refine (LeanSim.lean_compose _
    (SemK.sem_K KT function_entry1 (Tags.retag (Tags.tmap m (Tags.bound m (prog_comp_env tp))) p tp)) _ _ _).
  - exact (tags_sim_K KT _ IJ p _ (conj (Tags.match_retag _ p tp) R)).
  - exact (norm_sim_K KT _ _ N).
Qed.

(** THE [Tags.check_tags] LINK IN THE TABLE'S CONTRACTS: every terminating run of [p] in
    [SemK.sem_K KT function_entry1] is a run of [tp] with the same trace and word when
    [Tags.check_tags m p tp] holds.  Every table, map and two programs.  The
    corollary of [check_tags_sim_K] by [lean_forward_simulation_preserves_termination]. *)
Corollary check_tags_runs_K KT m p tp : Tags.check_tags m p tp = true -> runs_K KT p tp.
Proof. intros H t r. exact (lean_forward_simulation_preserves_termination _ _ (check_tags_sim_K KT m p tp H) t r). Qed.
