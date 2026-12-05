(* Copyright (c) 2026 Robert Joseph George. All rights reserved.
   SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
   Authors: Robert Joseph George *)

(** * (c2) of the [SemK.sem_K] route, Globals' renaming ([Globals.check_rn]) of the entry
    chain in the table's contracts, at a general admission check [R]

    Scope: every two programs, renaming and table, except the non-vacuity lemmas (one program,
    wrapOf's field main at the word 7).

    - [rn_terminates_K] (Section [RN_K]): every terminating run of [p] in
      [SemK.sem_K KT function_entry1] is a run of [tp] with the trace renamed by [g]
      ([Globals.rtr g]) and the same word, in lock step with the states [Globals.rst g S]
      ([Globals.step_g_at]; a contract step is one at the same external), at every bijection
      [g] with [Globals.match_rn g p tp], every [P] under [Globals.ext_rename_at g P], every
      table [KT] whose contracts hold at the renamed trace, and every invariant [Inv] of the
      runs of [p] in [sem_K KT] that gives [Globals.ax P] at the states with no contract.
    - [check_rn_runs_K]: the same from [Globals.check_rn m p tp] (the bijection built from the
      pairs [m], [Globals.check_rn_sound]).
    - The step form: [rn_stepK] is the lock-step diagram (a step of [p] from
      [Inv] is one step of [tp] between the renamed states at the renamed trace), and
      [check_rn_step_K] is it at [Globals.check_rn m p tp].  Where the
      renaming keeps the trace of every step ([Globals.rtr g t = t]), [rn_sim_K] is the forward
      simulation diagram ([BackendCertificateSemantics.lean_forward_simulation], index [unit],
      empty order, one target step per step); [check_rn_sim_silent] is it at every silent
      table ([silent_step_E0]: every step of a [bridge_check]ed program from [run_inv] has the
      empty trace), and [check_rn_runs_silent_E0] is its corollary.
    - The renamed trace as a simulation: [rn_sim_rtr_K] is the
      forward simulation diagram from [SemK.sem_K KT function_entry1 p] to the front end's
      [Globals.rn_sem b (SemK.sem_K KT function_entry1 tp)] (each step's trace renamed by
      [Globals.rtr g], at the bijection [b] of [g] and its inverse) with no premise on the
      trace (index [unit], one target step per step), and [check_rn_sim_K] is it at
      [Globals.check_rn m p tp] (the bijection [Globals.sw_bij], as in
      [Globals.check_rn_sim]); [rn_terminates_K] and [check_rn_runs_K] are their one-line
      corollaries ([lean_forward_simulation_preserves_termination], [C5.rn_terminates]).
    - [check_rn_runs_silent]: the [check_rn_runs_wrapof] link below at
      every table [KT] whose contracts have the empty trace ([kt_silent]; [kt_krn]), with
      [check_rn_runs_silent_E0]; [kt_of_silent]: a list whose contracts have the empty trace
      gives such a table; [wrapof_silent] and [wrapof_hb_silent]: [kt_of wrapof_h] and the
      second table [kt_of SemKWrapOf.wrapof_hb] are two.
    - [check_rn_runs_wrapof] (the instance of [check_rn_runs_silent]): at
      WrapOfWrap's table [SemK.kt_of SemKWrapOf.wrapof_h], every [m], [p], [tp] with
      [Globals.check_rn m p tp] and every admission check [R] with [bridge_check p R] that admits only
      externals with a contract in the table ([kt_adm KT], the externals with a contract in [KT],
      admits [lean_ctor_get] and
      [lean_unbox], which [wrapof_field_adm] refuses): [P] empty, [Inv = run_inv p]
      (SemKFront.v); the table's contracts are silent ([wrapof_silent]), so they hold at every
      renamed trace, and [run_inv] excludes builtins and the externals with no contract
      ([ax_none_adm]).  [check_rn_runs_wrapof_E0]: at the empty trace the run is one of [tp]
      with the same trace and word.
    - [wrapof_ccomp_runs_rn]: [lean_ccomp_runs_K] at wrapOf's field entry, [record_table ..]
      and [kt_of wrapof_h] at every [q1] that [Globals.check_rn m q0 q1] gives from a [q0]
      meeting SemKLinks' [wrapof_ccomp_runs_swap] premises (the chain to [main_swap], then the
      runs of [main_swap] into [q0]: the main call and Tags), with [bridge_check q0 R] at such
      an [R].  The main call is not lifted to [sem_K] here; SemKExport.v applies this at
      ccomp's export.
    - Non-vacuity: [check_rn_self] ([Globals.check_rn nil p p] at every program, by one
      proof: the renaming [Temps.sw_app nil] is the identity, [match_rn_id], [rdef_id],
      [cenv_b_id]); [check_rn_runs_K_nv] and [check_rn_runs_wrapof_nv]: at the word 7, the
      translation [cq] (it exists, [wrapof7_exists]) against itself at [m = nil] meets the
      premises together ([wrapof_bridge]: [bridge_check cq wrapof_field_adm];
      [wrapof_field_adm_kt]);
      [wrapof_ccomp_runs_rn_nv]: at the word 7 with [e = q0 = q1 = cq] and [m = nil]
      ([main_swap_self]: [main_swap (with_types p p) p = p] at distinct names).  This is the
      translation against itself, not ccomp's export: [lean_ccomp_runs_K] at ccomp's export
      stays OPEN. *)

From Stdlib Require Import String.
From compcert Require Import Coqlib Maps Errors Integers Values AST Memory Globalenvs Events Smallstep Ctypes Clight.
From LeanImport Require Lean.
Require Bridge.ImportStep.
Require Import Bridge.Types Bridge.Stmt Bridge.Function Bridge.Value Bridge.Program Bridge.EvalExpr Bridge.Memory
  Bridge.Statement Bridge.Layout Bridge.External Bridge.Initial Bridge.BackendCertificateSemantics
  Bridge.BridgeCheck Bridge.ShortPath Bridge.ContractEntry.
Require Bridge.ClightEq Bridge.Expr Bridge.KeepOpt Bridge.EntryCheck Bridge.HelperAlloc Bridge.HelperBodies
  Bridge.LeanRuntimeContracts Bridge.SemK Bridge.SemKSimpl Bridge.SemKWrapOf Bridge.SemKLean Bridge.SetterInject
  Bridge.FrontendTable Bridge.SemKCallChain Bridge.CallChainImport.
Require Import Bridge.SemKFront Bridge.SemKChain Bridge.SemKLinks.
From Frontend Require FrontendCompare Globals Temps Transport TransportCheck C5.

Local Open Scope string_scope.

Module L := Bridge.ImportStep.

Local Abbreviation LZero := L.LeanCodegen_EmitC_EntryPointClight_zeroParameterProgram.

(** * Globals' renaming in the table's contracts *)

(** A state in [SemK.kfree] is in [SemK.kfree] after [Globals.rst] (the renaming keeps the
    external of a call state).  Every table, renaming and state. *)
Lemma kfree_rst_g KT g S : SemK.kfree KT S -> SemK.kfree KT (Globals.rst g S).
Proof.
  intros KF ef targs tres cc vargs k m E.
  destruct S as [f s k0 e le m0 | fd args k0 m0 | v k0 m0]; cbn [Globals.rst] in E; try discriminate E.
  destruct fd as [f | ef0 targs0 tres0 cc0]; cbn [Globals.rfd] in E; [discriminate E |].
  injection E; intros; subst. exact (KF _ _ _ _ _ _ _ eq_refl).
Qed.


(** One step of [L] at [Globals.rtr (Globals.fw b) t] is a counted run of length 1 of the
    front end's [Globals.rn_sem b L] (its steps at the renamed trace) at [t].  Every bijection and every
    semantics. *)
Lemma rn_sem_one b L s t s' :
  Smallstep.step L (Smallstep.globalenv L) s (Globals.rtr (Globals.fw b) t) s' ->
  Smallstep.starN (Smallstep.step (Globals.rn_sem b L)) (Smallstep.globalenv (Globals.rn_sem b L)) 1 s t s'.
Proof.
  intros ST. change (Smallstep.step (Globals.rn_sem b L) (Smallstep.globalenv (Globals.rn_sem b L)) s t s') in ST.
  eapply Smallstep.starN_step; [exact ST | apply Smallstep.starN_refl | symmetry; apply E0_right].
Qed.

Section RN_K.

Variable KT : SemK.ktable.
Variables g h : ident -> ident.
Hypothesis HG : forall x, h (g x) = x.
Hypothesis GH : forall y, g (h y) = y.
Variables p tp : Clight.program.
Hypothesis TR : Globals.match_rn g p tp.
Variable P : external_function -> Prop.
Hypothesis EXTP : Globals.ext_rename_at g P.
Hypothesis KRN : forall ef K, KT ef = Some K -> forall vargs m t v m', K vargs m t v m' ->
  K vargs m (Globals.rtr g t) v m'.
Variable Inv : Clight.state -> Prop.
Hypothesis INV0 : forall s, Clight.initial_state p s -> Inv s.
Hypothesis INVS : forall s t s', Inv s -> SemK.stepK KT function_entry1 (Clight.globalenv p) s t s' -> Inv s'.
Hypothesis INVX : forall s, Inv s -> SemK.kfree KT s -> Globals.ax P s.

(** One step of [SemK.stepK KT function_entry1] at [p] from a state in [Inv] is one at [tp]
    between the renamed states with the renamed trace: a Clight step by [Globals.step_g_at]
    ([Globals.ax P] by [INVX]), a contract step at the same external by [KRN]. *)
Lemma rn_stepK s t s' : Inv s -> SemK.stepK KT function_entry1 (Clight.globalenv p) s t s' ->
  SemK.stepK KT function_entry1 (Clight.globalenv tp) (Globals.rst g s) (Globals.rtr g t) (Globals.rst g s').
Proof.
  intros I ST. revert I. destruct ST as [s0 t0 s0' KF H | ef targs tres cc vargs k m K t0 v m' E1 C1]; intros I.
  - apply SemK.stepK_clight; [exact (kfree_rst_g KT g _ KF) |].
    exact (Globals.step_g_at g h HG GH p tp TR P EXTP _ _ _ H (INVX _ I KF)).
  - cbn [Globals.rst Globals.rfd]. eapply SemK.stepK_contract; [exact E1 | exact (KRN _ _ E1 _ _ _ _ _ C1)].
Qed.

(** GLOBALS' RENAMING AS A SIMULATION: when the renaming keeps the trace of
    every step of [p] from [Inv] ([Globals.rtr g t = t], at a silent table by
    [silent_step_E0]), [rn_stepK] is a forward simulation diagram from
    [SemK.sem_K KT function_entry1 p] to [sem_K KT function_entry1 tp]: index [unit], the empty
    order, the states related by [Inv s /\ ts = Globals.rst g s], one step of [tp] for each
    step of [p] ([TransportCheck.NoExtRn.rn_initial] and [rn_final] at the ends).  Every [g],
    [p], [tp], [P], table and invariant meeting the section's hypotheses. *)
Theorem rn_sim_K :
  (forall s t s', Inv s -> SemK.stepK KT function_entry1 (Clight.globalenv p) s t s' -> Globals.rtr g t = t) ->
  lean_forward_simulation (SemK.sem_K KT function_entry1 p) (SemK.sem_K KT function_entry1 tp).
Proof.
  intros RT.
  apply (@Lean_forward_simulation (SemK.sem_K KT function_entry1 p) (SemK.sem_K KT function_entry1 tp)
    unit (fun _ _ => False) (fun (_ : unit) (s ts : Clight.state) => Inv s /\ ts = Globals.rst g s)).
  - intros i. constructor. intros j F. destruct F.
  - intros s0 I0. change (Clight.initial_state p s0) in I0.
    exists tt, (Globals.rst g s0). split.
    + exact (TransportCheck.NoExtRn.rn_initial g h HG p tp s0 TR I0).
    + split; [exact (INV0 s0 I0) | reflexivity].
  - intros i s ts r M F. destruct M as [_ E]. subst ts. change (Clight.final_state s r) in F.
    exact (TransportCheck.NoExtRn.rn_final g s r F).
  - intros i s s' ts t ST M. destruct M as [IV E]. subst ts.
    change (SemK.stepK KT function_entry1 (Clight.globalenv p) s t s') in ST.
    pose proof (rn_stepK s t s' IV ST) as RS. rewrite (RT s t s' IV ST) in RS.
    exists tt, (Globals.rst g s'), 1%nat. split.
    + change (Smallstep.starN (SemK.stepK KT function_entry1) (Clight.globalenv tp) 1
        (Globals.rst g s) t (Globals.rst g s')).
      eapply Smallstep.starN_step; [exact RS | apply Smallstep.starN_refl | symmetry; apply E0_right].
    + split; [left; exact (le_n 1) |]. split; [exact (INVS s t s' IV ST) | reflexivity].
Qed.


(** GLOBALS' RENAMING AS A SIMULATION WITH THE RENAMED TRACE:
    [rn_stepK] is a forward simulation diagram from [SemK.sem_K KT function_entry1 p] to
    [Globals.rn_sem (Globals.mkbij g h HG GH) (SemK.sem_K KT function_entry1 tp)], the target's
    steps at the renamed trace: index
    [unit], the empty order, the states related by [Inv s /\ ts = Globals.rst g s], one step of
    [tp] for each step of [p] ([TransportCheck.NoExtRn.rn_initial] and [rn_final] at the ends).
    No premise on the trace ([rn_sim_K] takes [Globals.rtr g t = t]).  Every [g], [p], [tp],
    [P], table and invariant meeting the section's hypotheses. *)
Theorem rn_sim_rtr_K :
  lean_forward_simulation (SemK.sem_K KT function_entry1 p)
    (Globals.rn_sem (Globals.mkbij g h HG GH) (SemK.sem_K KT function_entry1 tp)).
Proof.
  apply (@Lean_forward_simulation (SemK.sem_K KT function_entry1 p)
    (Globals.rn_sem (Globals.mkbij g h HG GH) (SemK.sem_K KT function_entry1 tp))
    unit (fun _ _ => False) (fun (_ : unit) (s ts : Clight.state) => Inv s /\ ts = Globals.rst g s)).
  - intros i. constructor. intros j F. destruct F.
  - intros s0 I0. change (Clight.initial_state p s0) in I0.
    exists tt, (Globals.rst g s0). split.
    + exact (TransportCheck.NoExtRn.rn_initial g h HG p tp s0 TR I0).
    + split; [exact (INV0 s0 I0) | reflexivity].
  - intros i s ts r M F. destruct M as [_ E]. subst ts. change (Clight.final_state s r) in F.
    exact (TransportCheck.NoExtRn.rn_final g s r F).
  - intros i s s' ts t ST M. destruct M as [IV E]. subst ts.
    change (SemK.stepK KT function_entry1 (Clight.globalenv p) s t s') in ST.
    exists tt, (Globals.rst g s'), 1%nat. split.
    + exact (rn_sem_one (Globals.mkbij g h HG GH) (SemK.sem_K KT function_entry1 tp)
        (Globals.rst g s) t (Globals.rst g s') (rn_stepK s t s' IV ST)).
    + split; [left; exact (le_n 1) |]. split; [exact (INVS s t s' IV ST) | reflexivity].
Qed.

(** GLOBALS' RENAMING IN THE TABLE'S CONTRACTS: every terminating run of [p] in [SemK.sem_K KT
    function_entry1] is a run of [tp] with the trace renamed by [g] and the same word
    ([TransportCheck.NoExtRn.rn_initial] and [rn_final] at the ends).  Every bijection [g]
    ([h] its inverse), every [p], [tp] with [Globals.match_rn g p tp], every [P] under
    [Globals.ext_rename_at g P], every table [KT] whose contracts hold at the renamed trace
    ([KRN]) and every invariant [Inv] of the runs of [p] ([INV0], [INVS]) that gives
    [Globals.ax P] at the states with no contract ([INVX]).  The corollary of
    [rn_sim_rtr_K]. *)
Corollary rn_terminates_K t r : lean_terminates (SemK.sem_K KT function_entry1 p) t r ->
  lean_terminates (SemK.sem_K KT function_entry1 tp) (Globals.rtr g t) r.
Proof.
  intros T. exact (C5.rn_terminates _ _ t r (lean_forward_simulation_preserves_termination _ _ rn_sim_rtr_K t r T)).
Qed.

End RN_K.

(** THE [Globals.check_rn] LINK AS A SIMULATION WITH THE RENAMED TRACE:
    [rn_sim_rtr_K] at the bijection [Temps.sw_app (Temps.sw_build m nil)]
    ([Globals.check_rn_sound]; its inverse [Temps.sw_inv]), the target
    [Globals.rn_sem (Globals.sw_bij (Temps.sw_build m nil)) (SemK.sem_K KT function_entry1 tp)]
    (the bijection of [Globals.check_rn_sim]).  Every
    table, pairs [m], two programs, [P] and invariant meeting the premises; [check_rn_runs_K]
    is its corollary ([lean_forward_simulation_preserves_termination], [C5.rn_terminates]). *)
Theorem check_rn_sim_K KT m p tp P (Inv : Clight.state -> Prop) : Globals.check_rn m p tp = true ->
  Globals.ext_rename_at (Temps.sw_app (Temps.sw_build m nil)) P ->
  (forall ef K, KT ef = Some K -> forall vargs m0 t v m', K vargs m0 t v m' ->
     K vargs m0 (Globals.rtr (Temps.sw_app (Temps.sw_build m nil)) t) v m') ->
  (forall s, Clight.initial_state p s -> Inv s) ->
  (forall s t s', Inv s -> SemK.stepK KT function_entry1 (Clight.globalenv p) s t s' -> Inv s') ->
  (forall s, Inv s -> SemK.kfree KT s -> Globals.ax P s) ->
  lean_forward_simulation (SemK.sem_K KT function_entry1 p)
    (Globals.rn_sem (Globals.sw_bij (Temps.sw_build m nil)) (SemK.sem_K KT function_entry1 tp)).
Proof.
  intros C EX KR I0 IS IX.
  exact (rn_sim_rtr_K KT (Temps.sw_app (Temps.sw_build m nil)) (Temps.sw_inv (Temps.sw_build m nil))
    (Temps.sw_inv_app _) (Globals.sw_app_inv _) p tp (Globals.check_rn_sound m p tp C) P EX KR Inv I0 IS IX).
Qed.

(** THE [Globals.check_rn] LINK IN THE TABLE'S CONTRACTS: [rn_terminates_K] at the bijection
    [Temps.sw_app (Temps.sw_build m nil)] ([Globals.check_rn_sound]; its inverse
    [Temps.sw_inv]).  Every table, pairs [m], two programs, [P] and invariant meeting the
    premises.  The corollary of [check_rn_sim_K] (the renamed trace). *)
Corollary check_rn_runs_K KT m p tp P (Inv : Clight.state -> Prop) : Globals.check_rn m p tp = true ->
  Globals.ext_rename_at (Temps.sw_app (Temps.sw_build m nil)) P ->
  (forall ef K, KT ef = Some K -> forall vargs m0 t v m', K vargs m0 t v m' ->
     K vargs m0 (Globals.rtr (Temps.sw_app (Temps.sw_build m nil)) t) v m') ->
  (forall s, Clight.initial_state p s -> Inv s) ->
  (forall s t s', Inv s -> SemK.stepK KT function_entry1 (Clight.globalenv p) s t s' -> Inv s') ->
  (forall s, Inv s -> SemK.kfree KT s -> Globals.ax P s) ->
  forall t r, lean_terminates (SemK.sem_K KT function_entry1 p) t r ->
  lean_terminates (SemK.sem_K KT function_entry1 tp) (Globals.rtr (Temps.sw_app (Temps.sw_build m nil)) t) r.
Proof.
  intros C EX KR I0 IS IX t r T.
  exact (C5.rn_terminates _ _ t r (lean_forward_simulation_preserves_termination _ _ (check_rn_sim_K KT m p tp P Inv C EX KR I0 IS IX) t r T)).
Qed.

(** THE [Globals.check_rn] LINK, ONE STEP: [rn_stepK] at the bijection
    [Temps.sw_app (Temps.sw_build m nil)]: a step of [p] in [SemK.sem_K KT function_entry1]
    from a state in [Inv] is one step of [tp] between the renamed states at the renamed trace.
    Every table, pairs [m], two programs with [Globals.check_rn m p tp], [P] and invariant
    meeting the premises; [check_rn_runs_K] is the same diagram along a whole run. *)
Lemma check_rn_step_K KT m p tp P (Inv : Clight.state -> Prop) : Globals.check_rn m p tp = true ->
  Globals.ext_rename_at (Temps.sw_app (Temps.sw_build m nil)) P ->
  (forall ef K, KT ef = Some K -> forall vargs m0 t v m', K vargs m0 t v m' ->
     K vargs m0 (Globals.rtr (Temps.sw_app (Temps.sw_build m nil)) t) v m') ->
  (forall s, Inv s -> SemK.kfree KT s -> Globals.ax P s) ->
  forall s t s', Inv s -> SemK.stepK KT function_entry1 (Clight.globalenv p) s t s' ->
  SemK.stepK KT function_entry1 (Clight.globalenv tp) (Globals.rst (Temps.sw_app (Temps.sw_build m nil)) s)
    (Globals.rtr (Temps.sw_app (Temps.sw_build m nil)) t) (Globals.rst (Temps.sw_app (Temps.sw_build m nil)) s').
Proof.
  intros C EX KR IX s t s' I ST.
  eapply rn_stepK.
  all: first [ exact (Temps.sw_inv_app _) | exact (Globals.sw_app_inv _) | exact (Globals.check_rn_sound m p tp C)
             | exact KR | exact IX | exact ST | exact EX | exact I ].
Qed.

(** * At WrapOfWrap's table *)

(** Every contract of [KT] has the empty trace: the table property behind [wrapof_silent].  A
    definition. *)
Definition kt_silent (KT : SemK.ktable) : Prop :=
  forall ef K, KT ef = Some K -> forall vargs m t v m', K vargs m t v m' -> t = E0.

(** A list whose contracts all have the empty trace gives a silent table
    ([SemKWrapOf.kt_of_forall]).  Every list. *)
Lemma kt_of_silent (h : list (ident * String.string * Bridge.Internalize.contract)) :
  Forall (fun e : ident * String.string * Bridge.Internalize.contract =>
    forall vargs m t v m', snd e vargs m t v m' -> t = E0) h ->
  kt_silent (SemK.kt_of h).
Proof.
  intros F.
  exact (Bridge.SemKWrapOf.kt_of_forall
    (fun K : Bridge.Internalize.contract => forall vargs m t v m', K vargs m t v m' -> t = E0) h F).
Qed.

(** The five contracts of every table of the family [SemKCallChain.field_h] (the five helpers
    at any identifiers and symbol environment) have the empty trace.  Every member of the
    family. *)
Lemma field_h_silent_entries bu ac cs cg ub se :
  Forall (fun e : ident * String.string * Bridge.Internalize.contract =>
    forall vargs m t v m', snd e vargs m t v m' -> t = E0) (Bridge.SemKCallChain.field_h bu ac cs cg ub se).
Proof.
  assert (B1 : forall vargs m t v m', Bridge.HelperBodies.box_uint32_out vargs m t v m' -> t = E0)
    by (intros vargs m t v m' (n & _ & T & _); exact T).
  assert (B2 : forall se vargs m t v m',
    Bridge.LeanRuntimeContracts.alloc_init_sem Bridge.LeanRuntimeContracts.ctor_spec se vargs m t v m' -> t = E0)
    by (intros se' vargs m t v m' A; inversion A; subst; reflexivity).
  assert (B3 : forall vargs m t v m', Bridge.HelperBodies.ctor_set_out vargs m t v m' -> t = E0)
    by (intros vargs m t v m' (b & ofs & i & x & _ & _ & _ & T & _); exact T).
  assert (B4 : forall vargs m t v m', Bridge.HelperBodies.ctor_get_out vargs m t v m' -> t = E0)
    by (intros vargs m t v m' (b & ofs & i & _ & _ & _ & T & _); exact T).
  assert (B5 : forall vargs m t v m', Bridge.HelperBodies.unbox_out vargs m t v m' -> t = E0)
    by (intros vargs m t v m' (n & _ & T & _); exact T).
  unfold Bridge.SemKCallChain.field_h.
  apply Forall_cons; [exact B1 |]. apply Forall_cons; [exact (B2 _) |].
  apply Forall_cons; [exact B3 |]. apply Forall_cons; [exact B4 |].
  apply Forall_cons; [exact B5 |]. apply Forall_nil.
Qed.

(** The five contracts of WrapOfWrap's list have the empty trace: [field_h_silent_entries] at
    [SemKCallChain.wrapof_h_field].  One list. *)
Lemma wrapof_silent_entries :
  Forall (fun e : ident * String.string * Bridge.Internalize.contract =>
    forall vargs m t v m', snd e vargs m t v m' -> t = E0) Bridge.SemKWrapOf.wrapof_h.
Proof. rewrite Bridge.SemKCallChain.wrapof_h_field. exact (field_h_silent_entries _ _ _ _ _ _). Qed.

(** Every table of the family [SemKCallChain.field_h] is silent: [kt_of_silent] at
    [field_h_silent_entries].  Every member of the family. *)
Corollary field_h_silent bu ac cs cg ub se : kt_silent (SemK.kt_of (Bridge.SemKCallChain.field_h bu ac cs cg ub se)).
Proof. exact (kt_of_silent _ (field_h_silent_entries bu ac cs cg ub se)). Qed.

(** CallChainWrap's table [SemKCallChain.callchain_h] is silent: [field_h_silent] at its
    identifiers.  One table. *)
Corollary callchain_silent : kt_silent (SemK.kt_of Bridge.SemKCallChain.callchain_h).
Proof. exact (field_h_silent _ _ _ _ _ _). Qed.

(** The contracts of WrapOfWrap's table are silent: each has the empty trace.  One table:
    [kt_of_silent] at [wrapof_silent_entries]. *)
Lemma wrapof_silent : forall ef K, SemK.kt_of Bridge.SemKWrapOf.wrapof_h ef = Some K ->
  forall vargs m t v m', K vargs m t v m' -> t = E0.
Proof. exact (kt_of_silent Bridge.SemKWrapOf.wrapof_h wrapof_silent_entries). Qed.

(** The contracts of the second table [SemKWrapOf.wrapof_hb] are silent: [wrapof_h]'s and
    [HelperBodies.box_out].  One table. *)
Lemma wrapof_hb_silent : kt_silent (SemK.kt_of Bridge.SemKWrapOf.wrapof_hb).
Proof.
  apply kt_of_silent. unfold Bridge.SemKWrapOf.wrapof_hb. apply Forall_app. split; [exact wrapof_silent_entries |].
  apply Forall_cons; [| apply Forall_nil]. intros vargs m t v m' (n & _ & T & _). exact T.
Qed.

(** The contracts of a silent table hold at every renamed trace.  Every silent table and every
    renaming. *)
Lemma kt_krn KT g : kt_silent KT -> forall ef K, KT ef = Some K ->
  forall vargs m t v m', K vargs m t v m' -> K vargs m (Globals.rtr g t) v m'.
Proof.
  intros S ef K E vargs m t v m' C. pose proof (S ef K E _ _ _ _ _ C) as T. subst t. exact C.
Qed.

(** So the contracts of WrapOfWrap's table hold at every renamed trace.  Every renaming. *)
Lemma wrapof_krn g : forall ef K, SemK.kt_of Bridge.SemKWrapOf.wrapof_h ef = Some K ->
  forall vargs m t v m', K vargs m t v m' -> K vargs m (Globals.rtr g t) v m'.
Proof. exact (kt_krn (SemK.kt_of Bridge.SemKWrapOf.wrapof_h) g wrapof_silent). Qed.

(** No external is in the empty [P]: [Globals.ext_rename_at g] holds there.  Every renaming. *)
Lemma ext_rename_none g : Globals.ext_rename_at g (fun _ => False).
Proof. intros se se' SR ef F. destruct F. Qed.

(** The externals with a contract in [KT], as an admission check of [bridge_check]: it admits
    an external exactly when [SemK.sem_K KT] runs it by its contract (WrapOfWrap's
    [lean_ctor_get] and [lean_unbox] included at [kt_of wrapof_h], which [wrapof_field_adm]
    refuses).  Every table. *)
Definition kt_adm (KT : SemK.ktable) : external_check :=
  fun ef _ _ _ => match KT ef with Some _ => true | None => false end.

(** Every external that [kt_adm KT] admits has a contract in [KT].  Every table. *)
Lemma kt_adm_kt KT : forall ef tys ty cc, kt_adm KT ef tys ty cc = true -> KT ef <> None.
Proof. intros ef tys ty cc. unfold kt_adm. destruct (KT ef); intros E; [intros N; discriminate N | discriminate E]. Qed.

(** [run_inv cq] gives [Globals.ax] at the empty [P] at every state with no contract in [KT],
    when [cq] passes [bridge_check] at an admission check [R] that admits only externals with
    a contract in [KT]: a builtin is outside the fragment ([Layout.state_fragment]), and every
    external that [R] admits has a contract ([run_inv_call]).  Every table, check and
    program. *)
Lemma ax_none_adm KT R cq : (forall ef tys ty cc, R ef tys ty cc = true -> KT ef <> None) ->
  bridge_check cq R = true -> forall s, run_inv cq s -> SemK.kfree KT s -> Globals.ax (fun _ => False) s.
Proof.
  intros RK B s RI KF.
  destruct s as [f st k e le m | fd vargs k m | v k m]; cbn [Globals.ax]; try exact I.
  - destruct st; try exact I. destruct (proj1 RI) as [Z _]. destruct Z as (_ & Fs & _). exact (proj1 Fs k e le m).
  - destruct fd as [f | ef tys ty cc]; [exact I |].
    destruct (run_inv_call cq R ef tys ty cc vargs k m B RI) as [W _].
    exact (RK ef tys ty cc W (KF ef tys ty cc vargs k m eq_refl)).
Qed.

(** THE [Globals.check_rn] LINK AT A SILENT TABLE: [check_rn_runs_K] at a table [KT] whose
    contracts have the empty trace ([kt_silent]), the empty [P] ([ext_rename_none]), the
    renamed contracts ([kt_krn]) and [Inv = run_inv p] ([run_inv_initial], [run_inv_step],
    [ax_none_adm]).  Every silent table, pairs [m], two programs with
    [Globals.check_rn m p tp] and every admission check [R] with [bridge_check p R] that
    admits only externals with a contract in [KT]. *)
Theorem check_rn_runs_silent KT m p tp R : kt_silent KT ->
  Globals.check_rn m p tp = true -> bridge_check p R = true ->
  (forall ef tys ty cc, R ef tys ty cc = true -> KT ef <> None) ->
  forall t r, lean_terminates (SemK.sem_K KT function_entry1 p) t r ->
  lean_terminates (SemK.sem_K KT function_entry1 tp)
    (Globals.rtr (Temps.sw_app (Temps.sw_build m nil)) t) r.
Proof.
  intros KS C B RK.
  exact (check_rn_runs_K KT m p tp (fun _ => False) (run_inv p) C (ext_rename_none _) (kt_krn KT _ KS)
    (fun s I => run_inv_initial p R s B I)
    (fun s t s' I S => run_inv_step p R _ s t s' B I S) (ax_none_adm KT R p RK B)).
Qed.

(** At a silent table every step of a program that passes [bridge_check] at an admission
    check admitting only externals with a contract, from a state in [run_inv], has the empty
    trace: a contract step by [kt_silent], a Clight step because [ax_none_adm] rules out the
    builtins and the externals with no contract, the only Clight steps with an event.  Every
    silent table, check and program. *)
Lemma silent_step_E0 KT R p : kt_silent KT -> bridge_check p R = true ->
  (forall ef tys ty cc, R ef tys ty cc = true -> KT ef <> None) ->
  forall s t s', run_inv p s -> SemK.stepK KT function_entry1 (Clight.globalenv p) s t s' -> t = E0.
Proof.
  intros KS B RK s t s' I ST. revert I.
  destruct ST as [s0 t0 s0' KF H | ef targs tres cc vargs k m K t0 v m' E1 C1]; intros I.
  - pose proof (ax_none_adm KT R p RK B s0 I KF) as AX. hnf in H.
    inversion H; subst; try reflexivity; cbn [Globals.ax] in AX; contradiction.
  - exact (KS ef K E1 vargs m t0 v m' C1).
Qed.

(** THE [Globals.check_rn] LINK AT A SILENT TABLE AS A SIMULATION:
    [rn_sim_K] at the bijection [Temps.sw_app (Temps.sw_build m nil)], [P] empty and
    [Inv = run_inv p], its trace premise by [silent_step_E0] ([Globals.rtr_E0]): a forward
    simulation diagram from [SemK.sem_K KT function_entry1 p] to [sem_K KT function_entry1 tp],
    one step for each step.  Every silent table, pairs [m], two programs with
    [Globals.check_rn m p tp] and every admission check [R] with [bridge_check p R] that admits
    only externals with a contract in [KT]. *)
Theorem check_rn_sim_silent KT m p tp R : kt_silent KT ->
  Globals.check_rn m p tp = true -> bridge_check p R = true ->
  (forall ef tys ty cc, R ef tys ty cc = true -> KT ef <> None) ->
  lean_forward_simulation (SemK.sem_K KT function_entry1 p) (SemK.sem_K KT function_entry1 tp).
Proof.
  intros KS C B RK.
  apply (rn_sim_K KT (Temps.sw_app (Temps.sw_build m nil)) (Temps.sw_inv (Temps.sw_build m nil))
    (Temps.sw_inv_app _) (Globals.sw_app_inv _) p tp (Globals.check_rn_sound m p tp C) (fun _ => False)
    (ext_rename_none _) (kt_krn KT _ KS) (run_inv p) (fun s I => run_inv_initial p R s B I)
    (fun s t s' I S => run_inv_step p R _ s t s' B I S) (ax_none_adm KT R p RK B)).
  intros s t s' I ST. rewrite (silent_step_E0 KT R p KS B RK s t s' I ST). apply Globals.rtr_E0.
Qed.

(** [check_rn_runs_silent] at the empty trace: the run is one of [tp] with the same trace and
    word.  Every silent table, [m], [p], [tp] and [R] as there.  The corollary
    of [check_rn_sim_silent] by [lean_forward_simulation_preserves_termination]. *)
Corollary check_rn_runs_silent_E0 KT m p tp R r : kt_silent KT ->
  Globals.check_rn m p tp = true -> bridge_check p R = true ->
  (forall ef tys ty cc, R ef tys ty cc = true -> KT ef <> None) ->
  lean_terminates (SemK.sem_K KT function_entry1 p) E0 r ->
  lean_terminates (SemK.sem_K KT function_entry1 tp) E0 r.
Proof.
  intros KS C B RK. exact (lean_forward_simulation_preserves_termination _ _ (check_rn_sim_silent KT m p tp R KS C B RK) E0 r).
Qed.

(** THE [Globals.check_rn] LINK AT WRAPOFWRAP'S TABLE: [check_rn_runs_silent] at
    [kt_of wrapof_h] ([wrapof_silent]).  Every pairs [m], two programs with
    [Globals.check_rn m p tp] and every admission check [R] with [bridge_check p R] that
    admits only externals with a contract in [kt_of wrapof_h] ([wrapof_field_adm] by
    [wrapof_field_adm_kt]; [kt_adm (kt_of wrapof_h)], which also admits [lean_ctor_get] and
    [lean_unbox], by [kt_adm_kt]). *)
Theorem check_rn_runs_wrapof m p tp R : Globals.check_rn m p tp = true -> bridge_check p R = true ->
  (forall ef tys ty cc, R ef tys ty cc = true -> SemK.kt_of Bridge.SemKWrapOf.wrapof_h ef <> None) ->
  forall t r, lean_terminates (SemK.sem_K (SemK.kt_of Bridge.SemKWrapOf.wrapof_h) function_entry1 p) t r ->
  lean_terminates (SemK.sem_K (SemK.kt_of Bridge.SemKWrapOf.wrapof_h) function_entry1 tp)
    (Globals.rtr (Temps.sw_app (Temps.sw_build m nil)) t) r.
Proof. exact (check_rn_runs_silent (SemK.kt_of Bridge.SemKWrapOf.wrapof_h) m p tp R wrapof_silent). Qed.

(** [check_rn_runs_wrapof] at the empty trace: the run is one of [tp] with the same trace and
    word.  Every [m], [p], [tp] and [R] as there. *)
Corollary check_rn_runs_wrapof_E0 m p tp R r : Globals.check_rn m p tp = true -> bridge_check p R = true ->
  (forall ef tys ty cc, R ef tys ty cc = true -> SemK.kt_of Bridge.SemKWrapOf.wrapof_h ef <> None) ->
  lean_terminates (SemK.sem_K (SemK.kt_of Bridge.SemKWrapOf.wrapof_h) function_entry1 p) E0 r ->
  lean_terminates (SemK.sem_K (SemK.kt_of Bridge.SemKWrapOf.wrapof_h) function_entry1 tp) E0 r.
Proof. intros C B RK T. exact (check_rn_runs_wrapof m p tp R C B RK E0 r T). Qed.

(** * Non-vacuity *)

(** The renaming by an identity: [Globals.rtr], [Globals.rx], [Globals.rs], [Globals.rf] and
    [Globals.rdef] change nothing, and [Globals.match_rn g p p] holds at every program.  Every
    [g] with [g x = x] everywhere. *)
Lemma rtr_id g (G : forall x, g x = x) t : Globals.rtr g t = t.
Proof.
  assert (V : forall v, Globals.rev_ g v = v) by (intros []; cbn [Globals.rev_]; rewrite ?G; reflexivity).
  assert (VL : forall l, map (Globals.rev_ g) l = l)
    by (induction l as [|v l IH]; cbn [map]; [reflexivity | rewrite V, IH; reflexivity]).
  unfold Globals.rtr. induction t as [|ev t IH]; cbn [map]; [reflexivity |]. rewrite IH.
  destruct ev; cbn [Globals.rev_event]; rewrite ?VL, ?V, ?G; reflexivity.
Qed.

Lemma rx_id g (G : forall x, g x = x) a : Globals.rx g a = a.
Proof. induction a; cbn [Globals.rx]; rewrite ?G; congruence. Qed.

Lemma rs_id g (G : forall x, g x = x) :
  (forall s, Globals.rs g s = s) /\ (forall ls, Globals.rls g ls = ls).
Proof.
  assert (E := rx_id g G).
  assert (ML : forall al, map (Globals.rx g) al = al)
    by (induction al as [|a al IH]; cbn [map]; [reflexivity | rewrite E, IH; reflexivity]).
  assert (O : forall o, option_map g o = o) by (intros [x |]; cbn [option_map]; [rewrite G |]; reflexivity).
  assert (OE : forall o, option_map (Globals.rx g) o = o)
    by (intros [x |]; cbn [option_map]; [rewrite E |]; reflexivity).
  apply (Temps.stmt_ls_ind (fun s => Globals.rs g s = s) (fun ls => Globals.rls g ls = ls));
    intros; cbv beta in *; cbn [Globals.rs Globals.rls]; rewrite ?ML, ?O, ?OE, ?E, ?G; congruence.
Qed.

Lemma rf_id g (G : forall x, g x = x) f : Globals.rf g f = f.
Proof.
  assert (V : forall l, map (Globals.rv g) l = l).
  { induction l as [|[x ty] l IH]; [reflexivity |].
    change (map (Globals.rv g) ((x, ty) :: l)) with ((g x, ty) :: map (Globals.rv g) l).
    rewrite G, IH. reflexivity. }
  destruct f as [r c ps vs ts b]. unfold Globals.rf. cbn [fn_return fn_callconv fn_params fn_vars fn_temps fn_body].
  rewrite !V, (proj1 (rs_id g G)). reflexivity.
Qed.

Lemma rdef_id g (G : forall x, g x = x) d : Globals.rdef g d = d.
Proof.
  assert (RI : forall l, map (Globals.ri g) l = l).
  { induction l as [|a l IH]; cbn [map]; [reflexivity |]. rewrite IH. destruct a; cbn [Globals.ri]; rewrite ?G; reflexivity. }
  destruct d as [id gd]. unfold Globals.rdef. cbn [fst snd]. rewrite G. f_equal.
  destruct gd as [[f | ef targs tres cc] | v]; cbn [Globals.rgd Globals.rfd].
  - rewrite (rf_id g G f). reflexivity.
  - reflexivity.
  - destruct v as [i init ro vo]. unfold Globals.rvar. cbn [gvar_info gvar_init gvar_readonly gvar_volatile].
    rewrite RI. reflexivity.
Qed.

Lemma rm_list_id g (G : forall x, g x = x) l : map (Globals.rm g) l = l.
Proof.
  induction l as [|mb l IH]; cbn [map]; [reflexivity |]. rewrite IH.
  destruct mb; cbn [Globals.rm]; rewrite ?G; reflexivity.
Qed.

Lemma match_rn_id g (G : forall x, g x = x) p : Globals.match_rn g p p.
Proof.
  constructor.
  - symmetry. induction (prog_defs p) as [|d l IH]; cbn [map]; [reflexivity |]. rewrite (rdef_id g G d), IH. reflexivity.
  - symmetry. induction (prog_public p) as [|x l IH]; cbn [map]; [reflexivity |]. rewrite G, IH. reflexivity.
  - symmetry. apply G.
  - unfold Globals.cenv_rn. intros id. destruct ((prog_comp_env p) ! id) as [co |]; cbv beta iota; [| exact I].
    unfold Globals.co_rn. rewrite (rm_list_id g G). repeat split; reflexivity.
Qed.

(** [FrontendCompare.globdef_b d d] and [FrontendCompare.defs_b l l] hold at every definition and
    list (SemKLinks.v's reflexivity lemmas). *)
Lemma globdef_b_refl d : FrontendCompare.globdef_b d d = true.
Proof.
  assert (BE : forall b, Bool.eqb b b = true) by (intros []; reflexivity).
  destruct d as [[f | ef targs tres cc] | v]; cbn [FrontendCompare.globdef_b FrontendCompare.fundef_b].
  - unfold FrontendCompare.function_b.
    rewrite type_b_refl, cc_b_refl, !vars_b_refl, (proj1 stmt_b_refl_both). reflexivity.
  - rewrite ef_b_refl, (list_b_refl _ type_b_refl), type_b_refl, cc_b_refl. reflexivity.
  - unfold FrontendCompare.globvar_b.
    rewrite type_b_refl, (list_b_refl _ (dec_b_refl FrontendCompare.init_data_eq)), !BE. reflexivity.
Qed.

Lemma defs_b_refl l : FrontendCompare.defs_b l l = true.
Proof.
  unfold FrontendCompare.defs_b. apply list_b_refl. intros [id d]. unfold FrontendCompare.pair_b. cbn [fst snd].
  rewrite ident_b_refl, globdef_b_refl. reflexivity.
Qed.

(** [Globals.cenv_b g ce ce] holds at every composite table when [g] is an identity. *)
Lemma cenv_b_id g (G : forall x, g x = x) ce : Globals.cenv_b g ce ce = true.
Proof.
  unfold Globals.cenv_b. apply andb_true_intro.
  split; apply forallb_forall; intros [id co] Io; cbn [fst snd]; rewrite (Globals.get_of_elements ce id co Io).
  - cbv beta iota. unfold Globals.co_rn_b. rewrite (rm_list_id g G), (dec_b_refl FrontendCompare.su_eq),
      (list_b_refl _ (dec_b_refl Bridge.ClightEq.member_eq)), attr_b_refl, !Z.eqb_refl, Nat.eqb_refl.
    reflexivity.
  - reflexivity.
Qed.

(** [GLOBALS.CHECK_RN] AGAINST ITSELF: [Globals.check_rn nil p p] holds at every program, by one
    proof ([Temps.sw_app (Temps.sw_build nil nil)] is the identity by computation; [rdef_id],
    [defs_b_refl], [cenv_b_id]), not by evaluation. *)
Theorem check_rn_self p : Globals.check_rn nil p p = true.
Proof.
  assert (G : forall x, Temps.sw_app (Temps.sw_build nil nil) x = x) by (intros x; reflexivity).
  unfold Globals.check_rn. cbv zeta.
  assert (D : map (Globals.rdef (Temps.sw_app (Temps.sw_build nil nil))) (prog_defs p) = prog_defs p).
  { induction (prog_defs p) as [|d l IH]; cbn [map]; [reflexivity |]. rewrite (rdef_id _ G d), IH. reflexivity. }
  assert (Pu : map (Temps.sw_app (Temps.sw_build nil nil)) (prog_public p) = prog_public p).
  { induction (prog_public p) as [|x l IH]; cbn [map]; [reflexivity |]. rewrite G, IH. reflexivity. }
  rewrite D, Pu, G, (cenv_b_id _ G), (list_b_refl _ ident_b_refl), ident_b_refl, defs_b_refl. reflexivity.
Qed.

(** WrapOf's field main at the word 7: the program of the non-vacuity lemmas below. *)
Local Abbreviation wf7 := (LZero L.BridgeWrapOf_wrapOfInput L.BridgeShortPath_entryIdentifier
  (L.BridgeWrapOf_wrapOfFieldMain (Bridge.Expr.uint32_to_lean (Int.repr 7)))).

(** The translation of wrapOf's field main at the word 7 exists: [program_of_lean] succeeds
    since the input's composite table builds ([KeepOpt.composite_env_exists]).  One program. *)
Lemma wrapof7_exists : exists cq, program_of_lean wf7 = OK cq.
Proof.
  destruct (program_of_lean wf7) as [cq|msg] eqn:Q; [exists cq; reflexivity |].
  exfalso. apply make_program_error in Q. revert Q.
  match goal with |- build_composite_env ?l = _ -> False =>
    assert (CE : exists ce, build_composite_env l = OK ce) by Bridge.KeepOpt.composite_env_exists end.
  destruct CE as [ce CE]. rewrite CE. intros E; discriminate E.
Qed.

(** Each translation of wrapOf's field main passes [bridge_check] at [wrapof_field_adm]
    ([EntryCheck.entry_bridge_check], by evaluation, as in SemKFront's [wrapof_runs_h]).
    Every word. *)
Lemma wrapof_bridge x cq : program_of_lean (LZero L.BridgeWrapOf_wrapOfInput L.BridgeShortPath_entryIdentifier
    (L.BridgeWrapOf_wrapOfFieldMain x)) = OK cq -> bridge_check cq wrapof_field_adm = true.
Proof.
  intros Q.
  assert (C : exists ce, build_composite_env (list_of_lean composite_of_lean
    (L.LeanCodegen_CompCert_V318_Clight_ProgramInput_compositeTypes L.BridgeWrapOf_wrapOfInput)) = OK ce)
    by Bridge.KeepOpt.composite_env_exists.
  destruct (Bridge.KeepOpt.checked_program _ C) as [cp Pc].
  refine (Bridge.EntryCheck.entry_bridge_check (Bridge.KeepOpt.checked_of _ C) cp _
    L.BridgeShortPath_entryIdentifier (L.BridgeWrapOf_wrapOfFieldMain x) cq Pc _ Q).
  unfold Bridge.EntryCheck.entry_check. rewrite <- Bridge.EntryCheck.entry_check_at_erase.
  with_strategy transparent [Archi.ptr64] lazy. reflexivity.
Qed.

(** Each translation of CallChain's field main ([top]'s, CallChainTable.v's program) passes
    [bridge_check] at [wrapof_field_adm], as [wrapof_bridge] ([EntryCheck.entry_bridge_check],
    by evaluation; its two externals [lean_alloc_ctor] and [lean_ctor_set] are among the three
    that [wrapof_field_adm] admits).  Every byte. *)
Lemma callchain_bridge x cq : program_of_lean (LZero Bridge.CallChainImport.BridgeCallChain_callChainInput
    L.BridgeShortPath_entryIdentifier (Bridge.CallChainImport.BridgeCallChain_topFieldMain x)) = OK cq ->
  bridge_check cq wrapof_field_adm = true.
Proof.
  intros Q.
  assert (C : exists ce, build_composite_env (list_of_lean composite_of_lean
    (L.LeanCodegen_CompCert_V318_Clight_ProgramInput_compositeTypes Bridge.CallChainImport.BridgeCallChain_callChainInput))
    = OK ce) by Bridge.KeepOpt.composite_env_exists.
  destruct (Bridge.KeepOpt.checked_program _ C) as [cp Pc].
  refine (Bridge.EntryCheck.entry_bridge_check (Bridge.KeepOpt.checked_of _ C) cp _
    L.BridgeShortPath_entryIdentifier (Bridge.CallChainImport.BridgeCallChain_topFieldMain x) cq Pc _ Q).
  unfold Bridge.EntryCheck.entry_check. rewrite <- Bridge.EntryCheck.entry_check_at_erase.
  with_strategy transparent [Archi.ptr64] lazy. vm_compute. reflexivity.
Qed.

(** NON-VACUITY OF [check_rn_sim_K]'S PREMISES (also [check_rn_runs_K]'s, the same, and
    [rn_sim_rtr_K]'s and [rn_terminates_K]'s, through [Globals.check_rn_sound]): at the word
    7, the translation [cq] against itself at [m = nil], WrapOfWrap's table, the empty [P] and
    [Inv = run_inv cq] ([ax_none_adm] at [wrapof_field_adm]), the premises hold together.  This
    is the translation against itself, not ccomp's export.  One program. *)
Lemma check_rn_runs_K_nv : exists cq, program_of_lean wf7 = OK cq /\
  Globals.check_rn nil cq cq = true /\
  Globals.ext_rename_at (Temps.sw_app (Temps.sw_build nil nil)) (fun _ => False) /\
  (forall ef K, SemK.kt_of Bridge.SemKWrapOf.wrapof_h ef = Some K -> forall vargs m t v m', K vargs m t v m' ->
     K vargs m (Globals.rtr (Temps.sw_app (Temps.sw_build nil nil)) t) v m') /\
  (forall s, Clight.initial_state cq s -> run_inv cq s) /\
  (forall s t s', run_inv cq s ->
     SemK.stepK (SemK.kt_of Bridge.SemKWrapOf.wrapof_h) function_entry1 (Clight.globalenv cq) s t s' -> run_inv cq s') /\
  (forall s, run_inv cq s -> SemK.kfree (SemK.kt_of Bridge.SemKWrapOf.wrapof_h) s -> Globals.ax (fun _ => False) s).
Proof.
  destruct wrapof7_exists as [cq Q]. pose proof (wrapof_bridge _ cq Q) as B. exists cq.
  refine (conj Q (conj (check_rn_self cq) (conj (ext_rename_none _) (conj (wrapof_krn _) (conj _ (conj _ _)))))).
  - exact (fun s I => run_inv_initial cq wrapof_field_adm s B I).
  - exact (fun s t s' I S => run_inv_step cq wrapof_field_adm _ s t s' B I S).
  - exact (ax_none_adm _ wrapof_field_adm cq wrapof_field_adm_kt B).
Qed.

(** NON-VACUITY OF [check_rn_runs_wrapof]'S PREMISES: at the word 7 the translation [cq]
    passes [Globals.check_rn nil cq cq] ([check_rn_self]) and [bridge_check cq
    wrapof_field_adm] ([wrapof_bridge]), and [wrapof_field_adm] admits only externals with a
    contract ([wrapof_field_adm_kt]).  The translation against itself; SemKExport's
    [wrapof_rn_back] is the instance at ccomp's export.  One program. *)
Lemma check_rn_runs_wrapof_nv : exists cq R, program_of_lean wf7 = OK cq /\
  Globals.check_rn nil cq cq = true /\ bridge_check cq R = true /\
  (forall ef tys ty cc, R ef tys ty cc = true -> SemK.kt_of Bridge.SemKWrapOf.wrapof_h ef <> None).
Proof.
  destruct wrapof7_exists as [cq Q]. exists cq, wrapof_field_adm.
  exact (conj Q (conj (check_rn_self cq) (conj (wrapof_bridge _ cq Q) wrapof_field_adm_kt))).
Qed.

(** * The chain to a renamed program: [lean_ccomp_runs_K] after [check_rn] *)

(** [TransportCheck.main_swap] of [with_types p p] against [p] is [p] at a program whose
    definitions have distinct names: at [p]'s main it puts [p]'s own definition back
    ([AST.prog_defmap_norepet]).  Every such program. *)
Lemma main_swap_self (p : Clight.program) : list_norepet (prog_defs_names p) ->
  TransportCheck.main_swap (TransportCheck.with_types p p) p = p.
Proof.
  intros NR.
  assert (E : TransportCheck.main_swap_defs (TransportCheck.with_types p p) p = prog_defs p).
  { unfold TransportCheck.main_swap_defs. cbv zeta.
    transitivity (map (fun x => x) (prog_defs p)); [| apply map_id].
    apply map_ext_in. intros [id d] I. cbn [fst].
    destruct (Pos.eqb_spec id (prog_main p)) as [Em | _]; [subst id | reflexivity].
    match goal with |- context [PTree.get ?i ?pm] =>
      assert (DM : PTree.get i pm = Some d) by (apply prog_defmap_norepet; [exact NR | exact I]);
      rewrite DM end.
    reflexivity. }
  unfold TransportCheck.main_swap. rewrite E. destruct p. reflexivity.
Qed.

(** (c) AT WRAPOF'S FIELD ENTRY, TO A RENAMED PROGRAM: [lean_ccomp_runs_K] at wrapOf's field
    entry, the runtime's table [record_table ..] and WrapOfWrap's table [kt_of wrapof_h] holds
    at [q1] when SemKLinks' [wrapof_ccomp_runs_swap] premises hold at a program [q0] (the
    translation passes [chain_adm_b A globdef_b cq e], [rows] meets [Transport.row_ok] and the
    runs of [main_swap (with_types cq e) e] are runs of [q0]: the main call and Tags) and [q1]
    is Globals' renaming of [q0] ([Globals.check_rn m q0 q1]) with [bridge_check q0 R] at an
    admission check [R] that admits only externals with a contract in [kt_of wrapof_h]
    ([check_rn_runs_wrapof_E0]).  Every word, module list, helper relation, semantics, [q0],
    [q1], map [m], [A], [rows], [e] and [R]. *)
Theorem wrapof_ccomp_runs_rn w inits init_run mark_run io_error sem q0 q1 m A rows e R :
  Bridge.SetterInject.es_inject external_functions_sem -> Bridge.SetterInject.es_inject inline_assembly_sem ->
  (forall ef, In ef A -> SemK.kt_of Bridge.SemKWrapOf.wrapof_h ef = None -> In ef (map fst rows)) ->
  (forall cq, program_of_lean (LZero L.BridgeWrapOf_wrapOfInput L.BridgeShortPath_entryIdentifier
    (L.BridgeWrapOf_wrapOfFieldMain w)) = OK cq ->
    TransportCheck.chain_adm_b A FrontendCompare.globdef_b cq e = true /\
    Forall (Transport.row_ok (TransportCheck.with_types cq e) (TransportCheck.mid (TransportCheck.with_types cq e) e)) rows /\
    runs_K (SemK.kt_of Bridge.SemKWrapOf.wrapof_h) (TransportCheck.main_swap (TransportCheck.with_types cq e) e) q0) ->
  Globals.check_rn m q0 q1 = true -> bridge_check q0 R = true ->
  (forall ef tys ty cc, R ef tys ty cc = true -> SemK.kt_of Bridge.SemKWrapOf.wrapof_h ef <> None) ->
  Bridge.SemKLean.lean_ccomp_runs_K L.BridgeWrapOf_wrapOfInput L.BridgeShortPath_entryIdentifier
    (L.BridgeWrapOf_wrapOfFieldMain w) (Bridge.HelperAlloc.record_table inits init_run mark_run io_error sem)
    (SemK.kt_of Bridge.SemKWrapOf.wrapof_h) q1.
Proof.
  intros EXT ASM INC H C B RK cq r Q T.
  exact (check_rn_runs_wrapof_E0 m q0 q1 R r C B RK
    (wrapof_ccomp_runs_swap w inits init_run mark_run io_error sem q0 A rows e EXT ASM INC H cq r Q T)).
Qed.

(** NON-VACUITY OF [wrapof_ccomp_runs_rn]'S PREMISES: at the word 7, the table
    [FrontendTable.wrapof_A] as [A], no row, the translation [cq] itself as [e], [q0] and
    [q1] and the empty map, the premises hold together: SemKChain's [wrapof_chain_self] and
    SemKLinks' [wrapof7_norm] ([chain_adm_b]), [main_swap_self] ([main_swap (with_types cq cq)
    cq = cq], so the run premise is [runs_K_refl]), [check_rn_self], [wrapof_bridge] and
    [wrapof_field_adm_kt] at [R = wrapof_field_adm].  This is the translation against itself;
    SemKExport's [wrapof_export_runs_K] applies the theorem at ccomp's export.  One program. *)
Lemma wrapof_ccomp_runs_rn_nv : exists A e q0 m q1 R,
  (forall ef, In ef A -> SemK.kt_of Bridge.SemKWrapOf.wrapof_h ef = None ->
     In ef (map fst (@nil (external_function * extcall_sem)))) /\
  (forall cq, program_of_lean wf7 = OK cq ->
    TransportCheck.chain_adm_b A FrontendCompare.globdef_b cq e = true /\
    Forall (Transport.row_ok (TransportCheck.with_types cq e) (TransportCheck.mid (TransportCheck.with_types cq e) e))
      (@nil (external_function * extcall_sem)) /\
    runs_K (SemK.kt_of Bridge.SemKWrapOf.wrapof_h) (TransportCheck.main_swap (TransportCheck.with_types cq e) e) q0) /\
  Globals.check_rn m q0 q1 = true /\ bridge_check q0 R = true /\
  (forall ef tys ty cc, R ef tys ty cc = true -> SemK.kt_of Bridge.SemKWrapOf.wrapof_h ef <> None).
Proof.
  pose proof wrapof_chain_self as C. revert C.
  destruct (program_of_lean wf7) as [cq0 |] eqn:Q0; intros C; [| discriminate C].
  change (chain_head_b Bridge.FrontendTable.wrapof_A FrontendCompare.globdef_b cq0 cq0 = true) in C.
  exists Bridge.FrontendTable.wrapof_A, cq0, cq0, nil, cq0, wrapof_field_adm.
  refine (conj _ (conj _ (conj (check_rn_self cq0) (conj (wrapof_bridge _ cq0 Q0) wrapof_field_adm_kt)))).
  - intros ef I N. unfold Bridge.FrontendTable.wrapof_A in I.
    destruct I as [<- | [<- | [<- | []]]]; discriminate N.
  - intros cq Q. injection Q as <-. split; [| split; [constructor |]].
    + rewrite chain_adm_head, C, (wrapof7_norm _ Q0). reflexivity.
    + rewrite (main_swap_self _ (wrapof7_names _ Q0)). apply runs_K_refl.
Qed.
