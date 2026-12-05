(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** * Step 3 of the setters, (a): the run with the setters' contracts is a Lean-side run

  [SemK.sem_K KT function_entry1 cq] is Clight at [cq] in which a call of an external function
  with a contract in the table [KT] returns by the contract.  SemKLean.v proves the
  Lean run of a translation [cq] in [sem_K] at the table of a runtime's contracts, where the
  nine store setters of lean.h ([HelperSetters.lean_setters]) return by the Clight assignment
  ([ContractEntry.setter_table]).  This file proves that such a run is a real run of the program
  [cq'] in which the nine setters are internal functions, with no copy of a step lemma:

  - [setter_kv P tge cb]: the table that gives each setter [s] (by its name, [setter_of]) with
    [P s = true] the contract "a run of the body [cb s] in [tge] at every call continuation,
    with no event, returning [Vundef]", and no contract elsewhere ([P] selects the
    setters a run calls); [SemK.internalized_K function_entry1 (setter_kv P
    (globalenv cq') cb) cq cq'] says that [cq'] is [cq] with the selected setters' externals
    replaced by internal functions of their types that run as [cb s] does.  [kv_runs]: such a
    function runs as the setter ([HelperSetters1.setter_runs1]) when [cb s] does, by
    [Frontend.TransportCheck.Plug.starN_plug] (a run at [Kstop] is one at every call
    continuation).
  - [stepK_lean_step]: a step of [SemK.stepK KT] at [cq] is one or more [SetterRun.lean_step]s at
    [cq'], at [SemK.k_match] of the setter table, for every table [KT] that has a contract at
    each setter, whose outcomes at a setter are the setter's Clight assignment and elsewhere
    outcomes of the external call: Clight steps by [SemK.k_sim] at the setter table (no fourth
    copy of [Internalize.step_same]), a setter's contract by [SetterRun.lean_setter] at the body,
    another contract by the external call ([InternalizeOn.on_ext_pres]), from a state in an
    invariant [Inv] of the runs of [cq] ([INV_init], [INV_step]) at whose external call states
    every setter called is selected ([INV_call], the call graph of the run).
  - [stepK_run_terminates]: a run of [stepK KT] at [cq] from an initial state to a final state
    with word [r] is a real run of [cq'] ([Clight.step1]) from an initial state, with the same
    trace, to a final state with [r] ([SemK.k_init], [SemK.k_final] and
    [SetterStart.lean_run_terminates_inject]), at every [cq'] with no volatile global variable.

  Scope: every program pair, every selection [P] and invariant [Inv] as above, every family of
  bodies [cb] that run as the selected setters ([CB]), every table [KT] as above (its outcomes
  matter only at the selected setters and at the other externals, [KT_OUT]).  The instance is
  compose/SetterMain.v: [KT] is [SemKLean.kt_lean] of [ContractEntry.runtime_table]
  at [external_functions_sem] ([SetterMain.runtime_table_set], [SetterMain.runtime_table_out]),
  [Inv] is [SemKFront.run_inv cq] and [P] is any selection
  that holds at every setter the translation's [bridge_check] admits, and [cb], [CB] and [INT]
  come from [SetterMain.setters_internal P].
  [stepK_run_terminates] takes the premises [SetterInject.es_inject external_functions_sem]
  and [SetterInject.es_inject inline_assembly_sem] of [SetterStart.lean_run_terminates_inject]
  (ec_mem_inject and ec_valid_block, at [SetterInject.ext_sim_self];
  in place of CompCert's axioms [Events.external_functions_properties] and
  [Events.inline_assembly_properties]) and is checked against compose/trusted-assumptions.txt;
  [stepK_lean_step] does not take them. *)

From Stdlib Require Import String.
From compcert Require Import Coqlib Maps Errors AST Integers Values Memory Globalenvs.
From compcert Require Import Events Smallstep Ctypes Cop Clight.
Require Import Bridge.Internalize Bridge.InternalizeOn Bridge.SemK.
Require Import Bridge.HelperSetters Bridge.HelperSetters1 Bridge.SetterRun.
Require Bridge.ContractEntry Bridge.SetterStart.
From Frontend Require TransportCheck.

(** The setter of [lean_setters] that an external function names, the first one. *)
Definition setter_of (ef: external_function) : option setter :=
  match ef with
  | EF_external n _ => List.find (fun s => String.eqb (set_name s) n) lean_setters
  | _ => None
  end.

(** The table of the setters selected by [P] at the bodies [cb]: the contract of a setter [s]
    with [P s = true] is every outcome of a run of [cb s] in [tge] at every call continuation,
    with no event, returning [Vundef]; no other external has a contract. *)
Definition setter_kv (P: setter -> bool) (tge: genv) (cb: setter -> function) : ktable := fun ef =>
  match setter_of ef with
  | Some s => if P s then Some (fun vargs m t v m' => t = E0 /\ v = Vundef /\ forall k, is_call_cont k ->
      star step1 tge (Callstate (Internal (cb s)) vargs k m) E0 (Returnstate Vundef k m')) else None
  | None => None
  end.

Lemma setter_of_some: forall ef s, setter_of ef = Some s ->
  In s lean_setters /\ exists sg, ef = EF_external (set_name s) sg.
Proof.
  intros ef s. case ef; intros; try discriminate.
  match goal with SO: setter_of (EF_external ?n ?sg) = Some s |- _ =>
    unfold setter_of in SO; apply find_some in SO; destruct SO as [IN EQ]; cbv beta in EQ;
    apply String.eqb_eq in EQ; split; [exact IN | exists sg; rewrite EQ; reflexivity] end.
Qed.

(** A body that meets the setter table's contract of [s] runs as the setter when [cb s] does. *)
Lemma kv_runs: forall P tge cb s, setter_runs1 tge s (cb s) ->
  forall ef K f, setter_kv P tge cb ef = Some K -> body_meets function_entry1 K f tge ->
  setter_of ef = Some s -> setter_runs1 tge s f.
Proof.
  intros P tge cb s R ef K f KE BM SO.
  unfold setter_kv in KE. rewrite SO in KE. cbv beta iota in KE.
  destruct (P s); [injection KE as <- | discriminate KE].
  unfold setter_runs1 in R. unfold body_meets in BM.
  intros b ofs n x k m m' VC AL KC.
  destruct (R b ofs n x Kstop m m' VC AL I) as (m'' & RUN & UNCH).
  exists m''. split; [| exact UNCH].
  apply BM; [| exact KC].
  cbv beta. split; [reflexivity | split; [reflexivity |]].
  intros k' KC'. destruct (star_starN RUN) as (nn & RN).
  pose proof (TransportCheck.Plug.starN_plug tge k' KC' nn _ _ _ RN) as Q.
  cbn [TransportCheck.Plug.plug TransportCheck.Plug.capp] in Q.
  eapply starN_star. exact Q.
Qed.

(** Clight steps are Lean-side steps. *)
Lemma star_lean: forall q s t s', star (stepf function_entry1) (globalenv q) s t s' ->
  star (fun _ => lean_step q) (globalenv q) s t s'.
Proof.
  intros q s t s' S. induction S as [s0 | s1 t1 s2 t2 s3 t3 ST S IH TR].
  - apply star_refl.
  - eapply star_step; [cbv beta; apply lean_clight; exact ST | exact IH | exact TR].
Qed.

Lemma plus_lean: forall q s t s', plus (stepf function_entry1) (globalenv q) s t s' ->
  plus (fun _ => lean_step q) (globalenv q) s t s'.
Proof.
  intros q s t s' P. destruct P as [s1 t1 s2 t2 s3 t3 ST S TR].
  eapply plus_left; [cbv beta; apply lean_clight; exact ST | apply star_lean; exact S | exact TR].
Qed.

Section STEPK.

Variables cq cq': program.
Variable P: setter -> bool.
Variable cb: setter -> function.
Hypothesis CB: forall s, In s lean_setters -> P s = true -> setter_runs1 (globalenv cq') s (cb s).
Hypothesis INT: internalized_K function_entry1 (setter_kv P (globalenv cq') cb) cq cq'.
Variable KT: ktable.
Hypothesis KT_SET: forall ef s, setter_of ef = Some s -> KT ef <> None.
Hypothesis KT_OUT: forall ef K vargs m t v m', KT ef = Some K -> K vargs m t v m' ->
  match setter_of ef with
  | Some s => P s = true -> exists b o i x, vargs = set_args s (Vptr b o) i x /\ val_casted x (set_vty s) /\
      t = E0 /\ v = Vundef /\
      assign_loc (globalenv cq') (set_type s) m b (Ptrofs.add o (set_ofs s i)) (set_bf s) x m'
  | None => external_call ef (globalenv cq) vargs m t v m'
  end.
(** An invariant of the runs of [cq] in [stepK KT] at whose external call states every setter
    called is selected by [P] (the setters a run calls). *)
Variable Inv: state -> Prop.
Hypothesis INV_init: forall s, initial_state cq s -> Inv s.
Hypothesis INV_step: forall s t s', Inv s -> stepK KT function_entry1 (globalenv cq) s t s' -> Inv s'.
Hypothesis INV_call: forall ef targs tres cc vargs k m s,
  Inv (Callstate (External ef targs tres cc) vargs k m) -> setter_of ef = Some s -> P s = true.

Lemma kfree_kv: forall s, kfree KT s -> kfree (setter_kv P (globalenv cq') cb) s.
Proof.
  intros s KF ef targs tres cc vargs k m E. specialize (KF ef targs tres cc vargs k m E).
  unfold setter_kv. destruct (setter_of ef) as [s'|] eqn:SO; [|reflexivity].
  exfalso. exact (KT_SET ef s' SO KF).
Qed.

(** One step of [stepK KT] at [cq] is one or more Lean-side steps at [cq'] from a state related
    by [SemK.k_match] of the setter table. *)
Theorem stepK_lean_step: forall s1 t s1', stepK KT function_entry1 (globalenv cq) s1 t s1' ->
  Inv s1 -> forall s2, k_match function_entry1 (setter_kv P (globalenv cq') cb) cq' s1 s2 ->
  exists s2', plus (fun _ => lean_step cq') (globalenv cq') s2 t s2' /\
    k_match function_entry1 (setter_kv P (globalenv cq') cb) cq' s1' s2'.
Proof.
  intros s1 t s1' H IV s2 M. destruct H as [s t s' KF S | ef targs tres cc vargs k m K t v m' KE KV].
  - assert (SK: stepK (setter_kv P (globalenv cq') cb) function_entry1 (globalenv cq) s t s')
      by (apply stepK_clight; [apply kfree_kv; exact KF | exact S]).
    exploit SemK.k_sim; eauto using entry1_cenv. intros (s2' & PL & M').
    exists s2'. split; [apply plus_lean; exact PL | exact M'].
  - pose proof (KT_OUT ef K vargs m t v m' KE KV) as OUT.
    destruct (setter_of ef) as [s|] eqn:SO.
    + pose proof (INV_call ef targs tres cc vargs k m s IV SO) as PS.
      destruct (OUT PS) as (b & o & i & x & -> & VC & -> & -> & AL).
      destruct (setter_of_some ef s SO) as [IN _].
      inv M.
      * match goal with KF: kfree _ _ |- _ => pose proof (KF _ _ _ _ _ _ _ eq_refl) as N end.
        unfold setter_kv in N. rewrite SO in N. cbv beta iota in N. rewrite PS in N. discriminate N.
      * match goal with IZ: internalizes_K _ _ _ _ _ |- _ => inv IZ end.
        -- match goal with NK: forall _ _ _ _, _ -> setter_kv _ _ _ _ = None |- _ =>
             pose proof (NK _ _ _ _ eq_refl) as N end.
           unfold setter_kv in N. rewrite SO in N. cbv beta iota in N. rewrite PS in N. discriminate N.
        -- match goal with KE': setter_kv _ _ _ _ = Some _, BM: body_meets _ _ _ _ |- _ =>
             pose proof (kv_runs P (globalenv cq') cb s (CB s IN PS) _ _ _ KE' BM SO) as R end.
           exists (Returnstate Vundef k m'). split.
           ++ apply plus_one. cbv beta. eapply lean_setter; [exact IN | exact R | exact VC | exact AL].
           ++ apply SemK.k_match_same. intros ? ? ? ? ? ? ? EQ; discriminate.
    + assert (S2: s2 = Callstate (External ef targs tres cc) vargs k m).
      { inv M; [reflexivity|].
        match goal with IZ: internalizes_K _ _ _ _ _ |- _ => inv IZ end; [reflexivity|].
        match goal with KE': setter_kv _ _ _ _ = Some _ |- _ =>
          unfold setter_kv in KE'; rewrite SO in KE'; discriminate end. }
      subst s2.
      pose proof (SemK.internalized_K_on _ _ _ _ INT) as ION.
      pose proof (on_ext_pres _ _ _ _ ION) as P7. cbv zeta in P7.
      exists (Returnstate v k m'). split.
      * apply plus_one. cbv beta. apply lean_clight. unfold step1.
        eapply step_external_function. apply P7. exact OUT.
      * apply SemK.k_match_same. intros ? ? ? ? ? ? ? EQ; discriminate.
Qed.

(** THE RUN: a run of [stepK KT] at [cq] from an initial state to a final state with word [r]
    is a real run of [cq'] from an initial state, with the same trace, to a final state with
    [r] (the run stays in [Inv] by [INV_init] and [INV_step]), at every [cq'] with no volatile
    global variable, at the families
    [external_functions_sem] and [inline_assembly_sem] with the injection property
    ([SetterInject.es_inject]). *)
Theorem stepK_run_terminates:
  SetterInject.es_inject external_functions_sem -> SetterInject.es_inject inline_assembly_sem ->
  forallb ContractEntry.globdef_not_volatile (Ctypes.prog_defs cq') = true ->
  forall s0 t s' r, initial_state cq s0 -> star (stepK KT function_entry1) (globalenv cq) s0 t s' ->
  final_state s' r ->
  exists ts0 ts', initial_state cq' ts0 /\ star step1 (globalenv cq') ts0 t ts' /\ final_state ts' r.
Proof.
  intros EXT ASM NV s0 t s' r I0 RUN F.
  exploit SemK.k_init; eauto using entry1_cenv. intros (s2 & I2 & M2).
  assert (L: forall x t x', star (stepK KT function_entry1) (globalenv cq) x t x' ->
    Inv x -> forall y, k_match function_entry1 (setter_kv P (globalenv cq') cb) cq' x y ->
    exists y', star (fun _ => lean_step cq') (globalenv cq') y t y' /\
      k_match function_entry1 (setter_kv P (globalenv cq') cb) cq' x' y').
  { induction 1 as [x | x1 t1 x2 t2 x3 t3 ST S IH TR]; intros IV y M.
    - exists y. split; [apply star_refl | exact M].
    - destruct (stepK_lean_step _ _ _ ST IV _ M) as (y2 & PL & M2').
      destruct (IH (INV_step _ _ _ IV ST) _ M2') as (y3 & S3 & M3).
      exists y3. split; [eapply star_trans; [apply plus_star; exact PL | exact S3 | exact TR] | exact M3]. }
  destruct (L _ _ _ RUN (INV_init s0 I0) _ M2) as (s2' & RUN' & M').
  assert (F': final_state s2' r) by (eapply SemK.k_final; [exact M' | exact F]).
  exact (SetterStart.lean_run_terminates_inject cq' EXT ASM NV s2 t s2' r I2 RUN' F').
Qed.

End STEPK.
