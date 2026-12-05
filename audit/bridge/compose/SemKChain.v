(* Copyright (c) 2026 Robert Joseph George. All rights reserved.
   SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
   Authors: Robert Joseph George *)

(** * (c2) of the [SemK.sem_K] route, the front end's entry chain in the table's contracts


    [runs_K KT p q]: every terminating run of [p] in [SemK.sem_K KT function_entry1] is one of
    [q] with the same trace and word ([runs_K_refl], [runs_K_trans]).  SemKFront.v lifts T3
    ([Frontend.Transport]) to [sem_K]; this file lifts the head of
    [TransportCheck.chain_adm_b] and states the rest at wrapOf's field entry.

    - [cenv_runs_K]: the Cenv link ([Cenv.cenv_sim]) at [sem_K], at every two programs that
      meet [Cenv.match_cenv] and every table.  [cenv_defs_ok_same]: [Cenv.defs_ok_b] holds at
      one composite table on both sides, so [match_cenv p p] at every program.
    - [checked_runs_K]: T3 at the checker ([TransportCheck.checked_run_transport_adm]) at
      [sem_K], at every pair that passes [side_b] and [common_reach_b], every table [A] of
      admitted externals, every [rows] that meets [Transport.row_ok] and lists the externals
      of [A] with no contract, and every table [KT] whose contracts inject and that has no
      contract at a reachable builtin ([run_transport_K] at [KT1 = KT2 = KT]).
    - [chain_head_runs_K]: the two composed under [chain_head_b A eqd p e] (the conjuncts of
      [chain_adm_b A eqd p e] before its [Skip.check_norm]), from [p] to
      [mid (with_types p e) e], at every [p], [e], [A], [rows] and [KT] that meet the
      premises.  SemKLinks.v lifts [Skip.check_norm] to [main_swap] ([norm_runs_K]) and Tags;
      SemKRename.v lifts Globals' [check_rn]; SemKMain.v lifts the main call.
    - At wrapOf's field entry (one program, every word) and WrapOfWrap's table
      [SemK.kt_of SemKWrapOf.wrapof_h] (the five helpers, [lean_alloc_ctor] among them):
      [wrapof_ccomp_runs_K] reduces [SemKLean.lean_ccomp_runs_K] at the runtime's table
      [HelperAlloc.record_table ..] to one [runs_K] at [kt_of wrapof_h] from each translation
      to [q1] (SemKFront's [wrapof_runs_h] for the table); [wrapof_ccomp_runs_chain] states the
      remaining obligation as one premise: [chain_head_b A globdef_b cq e] at each translation
      [cq], the [rows], and a [runs_K] from [mid (with_types cq e) e] to [q1].
    - [wrapof_chain_self] and [wrapof_ccomp_runs_chain_nv]: the premise is satisfiable.  At the
      word 7, the table [FrontendTable.wrapof_A] ([lean_box_uint32], [lean_alloc_ctor],
      [lean_ctor_set]), no row, [e] the translation itself and [q1] its [mid], by evaluation;
      [wrapof_ccomp_runs_K_nv]: so is [wrapof_ccomp_runs_K]'s run premise, at that [q1].
      This is the translation against itself, not ccomp's export: [lean_ccomp_runs_K] at
      ccomp's export ([e] ccomp's Clight, [q1] the export with its helpers external) stays
      OPEN. *)

From Stdlib Require Import String.
From compcert Require Import Coqlib Maps Errors Integers Values AST Memory Ctypes Clight Globalenvs Events.
From compcert Require Smallstep Cop.
From LeanImport Require Lean.
Require Bridge.ImportStep.
Require Import Bridge.Types Bridge.Stmt Bridge.Function Bridge.Value Bridge.Program Bridge.EvalExpr Bridge.Memory
  Bridge.Statement Bridge.Layout Bridge.External Bridge.Initial Bridge.BackendCertificateSemantics
  Bridge.BridgeCheck Bridge.ShortPath Bridge.ContractEntry.
Require Bridge.ClightEq Bridge.Expr Bridge.KeepOpt Bridge.EntryCheck Bridge.ClightExec Bridge.LeanRuntimeContracts
  Bridge.HelperAlloc Bridge.HelperBodies Bridge.SemK Bridge.SemKSimpl Bridge.SemKWrapOf Bridge.SemKLean
  Bridge.SetterInject Bridge.SetterStart Bridge.FrontendTable Bridge.CallChainImport.
Require Import Bridge.SemKFront.
From Frontend Require FrontendCompare Globals Temps Skip Transport Inject Cenv TransportCheck LeanSim.

Module L := Bridge.ImportStep.

Local Abbreviation LZero := L.LeanCodegen_EmitC_EntryPointClight_zeroParameterProgram.

(** * (c2) The runs of one program in a table's contracts are runs of another *)

(** Every terminating run of [p] in [SemK.sem_K KT function_entry1] is a run of [q] with the
    same trace and word. *)
Definition runs_K (KT : SemK.ktable) (p q : Clight.program) : Prop :=
  forall t r, lean_terminates (SemK.sem_K KT function_entry1 p) t r ->
  lean_terminates (SemK.sem_K KT function_entry1 q) t r.

(** [runs_K] is reflexive (the vacuity check of a [runs_K] premise).  Every table and
    program. *)
Lemma runs_K_refl KT p : runs_K KT p p.
Proof. intros t r H. exact H. Qed.

(** [runs_K] composes.  Every table and three programs. *)
Lemma runs_K_trans KT p q u : runs_K KT p q -> runs_K KT q u -> runs_K KT p u.
Proof. intros A B t r H. exact (B t r (A t r H)). Qed.

(** * (c2) The Cenv link in the table's contracts *)

(** A step of [SemK.stepK KT function_entry1] in [ge] from a state in [Cenv.s_ok] is one in
    [tge] to a state in [Cenv.s_ok], for every two environments with the same globals whose
    functions pass [Cenv.fd_b]: a Clight step by [Cenv.step_c], a contract step is the same
    step ([Cenv.s_ok] at the return is the continuation's).  Every table and two
    environments. *)
Lemma cenv_step_K KT (ge tge : genv) : genv_genv tge = genv_genv ge ->
  (forall v fd, Genv.find_funct ge v = Some fd -> Cenv.fd_b ge tge fd = true) ->
  forall s t s', SemK.stepK KT function_entry1 ge s t s' -> Cenv.s_ok ge tge s ->
  SemK.stepK KT function_entry1 tge s t s' /\ Cenv.s_ok ge tge s'.
Proof.
  intros GG FD s t s' ST O.
  inversion ST as [s2 t3 s3 KF H | ef targs tres cc vargs k m K t3 v m' E1 C1]; subst.
  - destruct (Cenv.step_c _ _ GG FD _ _ _ H O) as [St O'].
    split; [exact (SemK.stepK_clight _ _ _ _ _ _ KF St) | exact O'].
  - split; [eapply SemK.stepK_contract; eassumption | exact (proj2 O)].
Qed.

(** THE CENV LINK IN THE TABLE'S CONTRACTS, THE SIMULATION: [Cenv.cenv_sim]
    with [step1] replaced by [SemK.stepK KT function_entry1], the forward simulation diagram
    [BackendCertificateSemantics.lean_forward_simulation] from [SemK.sem_K KT function_entry1 p]
    to [sem_K KT function_entry1 tp].  Lock step: index [unit], the empty order, the same state
    on both sides, in [Cenv.s_ok]; each step by [cenv_step_K], the initial state as in
    [Cenv.cenv_sim].  Every two programs that meet [Cenv.match_cenv] (the same definitions,
    public names and [main], [Cenv.defs_ok_b] at the two composite tables) and every table. *)
Theorem cenv_sim_K KT p tp : Cenv.match_cenv p tp ->
  lean_forward_simulation (SemK.sem_K KT function_entry1 p) (SemK.sem_K KT function_entry1 tp).
Proof.
  intros [D P M OK].
  assert (PP : program_of_program tp = program_of_program p)
    by (unfold program_of_program; rewrite D, P, M; reflexivity).
  assert (GG : genv_genv (globalenv tp) = genv_genv (globalenv p))
    by (change (Genv.globalenv (program_of_program tp) = Genv.globalenv (program_of_program p));
        rewrite PP; reflexivity).
  assert (FD : forall v fd, Genv.find_funct (globalenv p) v = Some fd ->
                            Cenv.fd_b (globalenv p) (globalenv tp) fd = true).
  { intros v fd Fd. apply Genv.find_funct_inversion in Fd as [id I].
    unfold Cenv.defs_ok_b in OK. rewrite forallb_forall in OK. exact (OK _ I). }
  apply (@Lean_forward_simulation (SemK.sem_K KT function_entry1 p) (SemK.sem_K KT function_entry1 tp)
    unit (fun _ _ => False)
    (fun (_ : unit) (s ts : Clight.state) => ts = s /\ Cenv.s_ok (globalenv p) (globalenv tp) s)).
  - intros i. constructor. intros j F. exact (False_ind _ F).
  - intros s0 I0. change (Clight.initial_state p s0) in I0.
    inversion I0 as [b f m0 ge0 IM FS FF TY]; subst.
    exists tt, (Callstate f nil Kstop m0). split.
    + change (Clight.initial_state tp (Callstate f nil Kstop m0)). apply (initial_state_intro tp b f m0).
      * rewrite PP. assumption.
      * rewrite M, PP. assumption.
      * rewrite PP. assumption.
      * assumption.
    + cbv beta. split; [reflexivity |]. split; [| exact I].
      apply (FD (Vptr b Ptrofs.zero)). rewrite Genv.find_funct_find_funct_ptr. assumption.
  - intros i s ts r MS F. cbv beta in MS. destruct MS as [E _]. subst ts. exact F.
  - intros i s s' ts t H MS. cbv beta in MS. destruct MS as [E O]. subst ts.
    change (SemK.stepK KT function_entry1 (Clight.globalenv p) s t s') in H.
    destruct (cenv_step_K KT _ _ GG FD s t s' H O) as [St O'].
    exists tt, s', 1%nat. split.
    + change (Smallstep.starN (SemK.stepK KT function_entry1) (Clight.globalenv tp) 1 s t s').
      eapply Smallstep.starN_step; [exact St | apply Smallstep.starN_refl | symmetry; apply E0_right].
    + split; [left; exact (le_n 1) |]. cbv beta. split; [reflexivity | exact O'].
Qed.

(** THE CENV LINK IN THE TABLE'S CONTRACTS: [Cenv.cenv_sim] with [step1] replaced by
    [SemK.stepK KT function_entry1], in the run form.  Every two programs that meet
    [Cenv.match_cenv] and every table.  The corollary of [cenv_sim_K] by
    [lean_forward_simulation_preserves_termination]. *)
Corollary cenv_runs_K KT p tp : Cenv.match_cenv p tp -> runs_K KT p tp.
Proof. intros MC t r. exact (lean_forward_simulation_preserves_termination _ _ (cenv_sim_K KT p tp MC) t r). Qed.

(** * (c2) T3 at the checker in the table's contracts *)

(** The builtins of the functions reachable from [main] ([Inject.reach]). *)
Definition reach_builtins (p : Clight.program) : list external_function :=
  flat_map (fun x => match (prog_defmap p) ! (fst x) with
                     | Some (Gfun (Internal f)) => TransportCheck.builtins (fn_body f)
                     | _ => nil
                     end)
    (PTree.elements (Inject.reach (prog_main p) (prog_defs p))).

(** T3 AT THE CHECKER IN THE TABLE'S CONTRACTS, THE SIMULATION:
    [TransportCheck.checked_run_transport_adm] with
    [step1] replaced by [SemK.stepK KT function_entry1] on both sides, at every pair [p], [q]
    that passes [side_b] and [common_reach_b], every table [A] that [p] passes, every [rows]
    that meets [Transport.row_ok] and lists each external of [A] with no contract in [KT], every
    table [KT] whose contracts inject and that has no contract at a builtin of a function
    reachable from [main], the forward simulation diagram from [sem_K KT function_entry1 p] to
    [sem_K KT function_entry1 q]: SemKFront's [sim_transport_K] (lock step, index [unit], the
    empty order, match [Transport.match_states]) at [KT1 = KT2 = KT], [Inv] every state, flags
    [In ef A /\ KT ef = None] (builtins) and [In ef A] (externals). *)
Theorem checked_sim_K eqd (EQD : forall d d', eqd d d' = true -> d = d') (p q : Clight.program) KT A rows :
  Inject.side_b p q = true -> TransportCheck.common_reach_b eqd p q = true ->
  TransportCheck.adm_ext_b A p = true -> Forall (Transport.row_ok p q) rows ->
  (forall ef, In ef A -> KT ef = None -> In ef (map fst rows)) ->
  (forall ef, In ef (reach_builtins p) -> KT ef = None) ->
  (forall ef K, KT ef = Some K -> Bridge.SemKSimpl.k_inject K) ->
  prog_comp_env q = prog_comp_env p -> (exists tm0, Genv.init_mem q = Some tm0) ->
  lean_forward_simulation (SemK.sem_K KT function_entry1 p) (SemK.sem_K KT function_entry1 q).
Proof.
  intros SD CM AD ROWS INC BK KINJ CENV TM.
  assert (SIM : forall ef, In ef A -> KT ef = None ->
    Transport.ext_sim (fun ef => In ef A /\ KT ef = None) (fun ef => In ef A) p q
      (Inject.mem_t (Inject.reach (prog_main p) (prog_defs p))) ef).
  { intros ef H N. eapply Transport.ext_sim_rows; try exact ROWS; try exact CENV; exact (INC ef H N). }
  assert (SF : forall id f, Inject.mem_t (Inject.reach (prog_main p) (prog_defs p)) id = true ->
    (prog_defmap p) ! id = Some (Gfun (Internal f)) ->
    Transport.fun_ok (fun ef => In ef A /\ KT ef = None) (Inject.mem_t (Inject.reach (prog_main p) (prog_defs p))) f).
  { intros id f Sid Df.
    assert (F0 : Transport.fun_ok (fun ef => In ef A) (Inject.mem_t (Inject.reach (prog_main p) (prog_defs p))) f)
      by (eapply TransportCheck.check_fun_adm; eassumption).
    assert (RB : forall ef, In ef (TransportCheck.builtins (fn_body f)) -> In ef (reach_builtins p)).
    { intros ef Ib. unfold reach_builtins. apply in_flat_map. exists (id, tt). split.
      - apply PTree.elements_correct. apply Inject.mem_t_true. exact Sid.
      - cbn [fst]. rewrite Df. exact Ib. }
    unfold Transport.fun_ok in *.
    exact (proj1 (TransportCheck.stmt_ok_builtins (fun ef => In ef A) (fun ef => In ef A /\ KT ef = None) _) _ F0
      (fun ef Ib => conj (proj2 (TransportCheck.adm_ext_sound A p id AD Sid) f Df ef Ib) (BK ef (RB ef Ib)))). }
  eapply (sim_transport_K (fun ef => In ef A /\ KT ef = None) (fun ef => In ef A) p q
    (Inject.mem_t (Inject.reach (prog_main p) (prog_defs p))) KT KT (fun _ => True)).
  all: first
    [ exact (fun _ _ => TM) | exact TM | exact CENV | exact KINJ | exact SF | exact SIM
    | exact (fun _ N => N)
    | exact (fun _ _ _ _ _ _ _ K1 _ _ _ _ E1 C1 => ex_intro _ K1 (conj E1 C1))
    | exact (fun ef H => SIM ef (proj1 H) (proj2 H))
    | exact (fun _ _ => I) | exact (fun _ _ _ _ _ => I)
    | (eapply TransportCheck.check_def; eassumption)
    | (eapply TransportCheck.check_ext_adm; eassumption)
    | (eapply TransportCheck.check_var; eassumption)
    | (eapply TransportCheck.check_main_eq; eassumption)
    | (eapply TransportCheck.check_main; eassumption) ].
Qed.

(** T3 AT THE CHECKER IN THE TABLE'S CONTRACTS: [TransportCheck.checked_run_transport_adm] with
    [step1] replaced by [SemK.stepK KT function_entry1] on both sides, at every pair [p], [q]
    that passes [side_b] and [common_reach_b], every table [A] that [p] passes, every [rows]
    that meets [Transport.row_ok] and lists each external of [A] with no contract in [KT], every
    table [KT] whose contracts inject and that has no contract at a builtin of a function
    reachable from [main].  [run_transport_K] at [KT1 = KT2 = KT], [Inv] every state, flags
    [In ef A /\ KT ef = None] (builtins) and [In ef A] (externals).  The run form
    of [checked_sim_K]. *)
Corollary checked_runs_K eqd (EQD : forall d d', eqd d d' = true -> d = d') (p q : Clight.program) KT A rows :
  Inject.side_b p q = true -> TransportCheck.common_reach_b eqd p q = true ->
  TransportCheck.adm_ext_b A p = true -> Forall (Transport.row_ok p q) rows ->
  (forall ef, In ef A -> KT ef = None -> In ef (map fst rows)) ->
  (forall ef, In ef (reach_builtins p) -> KT ef = None) ->
  (forall ef K, KT ef = Some K -> Bridge.SemKSimpl.k_inject K) ->
  prog_comp_env q = prog_comp_env p -> (exists tm0, Genv.init_mem q = Some tm0) ->
  runs_K KT p q.
Proof.
  intros SD CM AD ROWS INC BK KINJ CENV TM t r.
  exact (lean_forward_simulation_preserves_termination _ _
    (checked_sim_K eqd EQD p q KT A rows SD CM AD ROWS INC BK KINJ CENV TM) t r).
Qed.

(** The head of [TransportCheck.chain_adm_b A eqd p e]: its Cenv, admission ([adm_ext_b]),
    [Inject.side_b], [common_reach_b] and initial-memory ([init_ok_b]) checks, without its last
    conjunct [Skip.check_norm] (the next link). *)
Definition chain_head_b (A : list external_function) (eqd : globdef fundef type -> globdef fundef type -> bool)
    (p e : program) : bool :=
  let p' := TransportCheck.with_types p e in
  let q := TransportCheck.mid p' e in
  Cenv.defs_ok_b (prog_comp_env p) (prog_comp_env e) (prog_defs p) &&
  TransportCheck.adm_ext_b A p' && Inject.side_b p' q && TransportCheck.common_reach_b eqd p' q &&
  TransportCheck.init_ok_b q.

(** THE HEAD OF THE ENTRY CHAIN IN THE TABLE'S CONTRACTS, THE SIMULATION:
    under [chain_head_b A eqd p e], every [rows] as in [checked_sim_K] from [with_types p e] to
    [mid (with_types p e) e], and every table [KT] as there: the forward simulation diagram from
    [sem_K KT function_entry1 p] to [sem_K KT function_entry1 (mid (with_types p e) e)],
    [cenv_sim_K] to [with_types p e], then [checked_sim_K], composed by [LeanSim.lean_compose].
    Every [p], [e], [A], [rows] and [KT] that meet the premises. *)
Theorem chain_head_sim_K eqd (EQD : forall d d', eqd d d' = true -> d = d') KT A rows p e :
  chain_head_b A eqd p e = true ->
  Forall (Transport.row_ok (TransportCheck.with_types p e) (TransportCheck.mid (TransportCheck.with_types p e) e)) rows ->
  (forall ef, In ef A -> KT ef = None -> In ef (map fst rows)) ->
  (forall ef, In ef (reach_builtins p) -> KT ef = None) ->
  (forall ef K, KT ef = Some K -> Bridge.SemKSimpl.k_inject K) ->
  lean_forward_simulation (SemK.sem_K KT function_entry1 p)
    (SemK.sem_K KT function_entry1 (TransportCheck.mid (TransportCheck.with_types p e) e)).
Proof.
  intros CH ROWS INC BK KINJ. unfold chain_head_b in CH. cbv zeta in CH.
  apply andb_prop in CH as [CH I]. apply andb_prop in CH as [CH CM].
  apply andb_prop in CH as [CH SD]. apply andb_prop in CH as [OK AD].
  refine (LeanSim.lean_compose _ (SemK.sem_K KT function_entry1 (TransportCheck.with_types p e)) _ _ _).
  - apply cenv_sim_K. constructor; [reflexivity | reflexivity | reflexivity | exact OK].
  - exact (checked_sim_K eqd EQD _ _ KT A rows SD CM AD ROWS INC BK KINJ eq_refl (TransportCheck.init_ok_b_sound _ I)).
Qed.

(** THE HEAD OF THE ENTRY CHAIN IN THE TABLE'S CONTRACTS: under [chain_head_b A eqd p e], every [rows] as in [checked_runs_K] from
    [with_types p e] to [mid (with_types p e) e], and every table [KT] as there: the runs of
    [p] in [KT] are runs of [mid (with_types p e) e].  Every [p], [e], [A], [rows] and [KT]
    that meet the premises.  The corollary of [chain_head_sim_K] by
    [lean_forward_simulation_preserves_termination]. *)
Corollary chain_head_runs_K eqd (EQD : forall d d', eqd d d' = true -> d = d') KT A rows p e :
  chain_head_b A eqd p e = true ->
  Forall (Transport.row_ok (TransportCheck.with_types p e) (TransportCheck.mid (TransportCheck.with_types p e) e)) rows ->
  (forall ef, In ef A -> KT ef = None -> In ef (map fst rows)) ->
  (forall ef, In ef (reach_builtins p) -> KT ef = None) ->
  (forall ef K, KT ef = Some K -> Bridge.SemKSimpl.k_inject K) ->
  runs_K KT p (TransportCheck.mid (TransportCheck.with_types p e) e).
Proof.
  intros CH ROWS INC BK KINJ t r.
  exact (lean_forward_simulation_preserves_termination _ _ (chain_head_sim_K eqd EQD KT A rows p e CH ROWS INC BK KINJ) t r).
Qed.

(** * (c) at WrapOfWrap's table: the remaining obligation *)

(** (c) IN THE RUN FORM AT WRAPOF'S FIELD ENTRY, FROM (c2) AT ONE TABLE: [lean_ccomp_runs_K] at
    wrapOf's field entry, the runtime's table [record_table ..] and WrapOfWrap's table
    [kt_of wrapof_h] holds at every [q1] that each translation [cq] runs into at the one table
    [kt_of wrapof_h] ([runs_K]; (c1) by [wrapof_runs_h], at its two premises
    [SetterInject.es_inject external_functions_sem] and [es_inject inline_assembly_sem]).
    Every word, module list, helper relation, semantics and [q1]. *)
Theorem wrapof_ccomp_runs_K w inits init_run mark_run io_error sem q1 :
  Bridge.SetterInject.es_inject external_functions_sem -> Bridge.SetterInject.es_inject inline_assembly_sem ->
  (forall cq, program_of_lean (LZero L.BridgeWrapOf_wrapOfInput L.BridgeShortPath_entryIdentifier
    (L.BridgeWrapOf_wrapOfFieldMain w)) = OK cq -> runs_K (SemK.kt_of Bridge.SemKWrapOf.wrapof_h) cq q1) ->
  Bridge.SemKLean.lean_ccomp_runs_K L.BridgeWrapOf_wrapOfInput L.BridgeShortPath_entryIdentifier
    (L.BridgeWrapOf_wrapOfFieldMain w) (Bridge.HelperAlloc.record_table inits init_run mark_run io_error sem)
    (SemK.kt_of Bridge.SemKWrapOf.wrapof_h) q1.
Proof.
  intros EXT ASM H cq r Q T.
  exact (H cq Q E0 r (wrapof_runs_h w inits init_run mark_run io_error sem cq EXT ASM Q E0 r T)).
Qed.

(** Every external that [wrapof_field_adm] admits has a contract in WrapOfWrap's table.  Every
    external, parameter types, result type and convention. *)
Lemma wrapof_field_adm_kt ef tys ty cc : wrapof_field_adm ef tys ty cc = true ->
  SemK.kt_of Bridge.SemKWrapOf.wrapof_h ef <> None.
Proof.
  intros H. destruct ef; cbn [wrapof_field_adm] in H; try discriminate H.
  apply orb_true_iff in H as [H | H]; [apply orb_true_iff in H as [H | H] | apply andb_prop in H as [H _]];
    apply String.eqb_eq in H; subst; discriminate.
Qed.

(** The premise of [chain_head_runs_K] on the externals of [A] at WrapOfWrap's table, with no
    row: at every table [A] whose externals [wrapof_field_adm] admits, the empty [rows] lists each
    external of [A] that has no contract in [kt_of wrapof_h] (there is none).  Every [A]. *)
Lemma wrapof_field_rows_nil (A : list external_function) :
  (forall ef, In ef A -> exists tys ty cc, wrapof_field_adm ef tys ty cc = true) ->
  forall ef, In ef A -> SemK.kt_of Bridge.SemKWrapOf.wrapof_h ef = None ->
  In ef (map fst (@nil (external_function * extcall_sem))).
Proof.
  intros HA ef Ia N. destruct (HA ef Ia) as (tys & ty & cc & W). exfalso. exact (wrapof_field_adm_kt ef tys ty cc W N).
Qed.

(** The builtins of wrapOf's field entry: none.  Every word (by evaluation). *)
Lemma wrapof_reach_builtins x cq :
  program_of_lean (LZero L.BridgeWrapOf_wrapOfInput L.BridgeShortPath_entryIdentifier
    (L.BridgeWrapOf_wrapOfFieldMain x)) = OK cq -> reach_builtins cq = nil.
Proof.
  intros Q. destruct (program_of_lean_fields _ cq Q) as (_ & D & _ & M).
  unfold reach_builtins, prog_defmap. cbn [AST.prog_defs AST.prog_main Ctypes.program_of_program] in D, M |- *.
  rewrite D, M. with_strategy transparent [Archi.ptr64] lazy. reflexivity.
Qed.

(** The builtins of CallChain's field entry ([top]'s field main, CallChainTable.v's program):
    none, as [wrapof_reach_builtins].  Every byte (by evaluation). *)
Lemma callchain_reach_builtins x cq :
  program_of_lean (LZero Bridge.CallChainImport.BridgeCallChain_callChainInput L.BridgeShortPath_entryIdentifier
    (Bridge.CallChainImport.BridgeCallChain_topFieldMain x)) = OK cq -> reach_builtins cq = nil.
Proof.
  intros Q. destruct (program_of_lean_fields _ cq Q) as (_ & D & _ & M).
  unfold reach_builtins, prog_defmap. cbn [AST.prog_defs AST.prog_main Ctypes.program_of_program] in D, M |- *.
  rewrite D, M. with_strategy transparent [Archi.ptr64] lazy. vm_compute. reflexivity.
Qed.

(** (c) AT WRAPOF'S FIELD ENTRY, THE REMAINING OBLIGATION AS ONE PREMISE: [lean_ccomp_runs_K]
    at wrapOf's field entry, [record_table ..] and [kt_of wrapof_h] holds at every [q1], [e],
    [A] and [rows] such that every translation [cq] passes [chain_head_b A FrontendCompare.globdef_b
    cq e], [rows] meets [Transport.row_ok] from [with_types cq e] to
    [mid (with_types cq e) e], and the runs of [mid (with_types cq e) e] in [kt_of wrapof_h]
    are runs of [q1] (the chain's links after T3: Skip, the main call, Tags and the rename),
    when [rows] lists the externals of [A] with no contract in [kt_of wrapof_h]
    ([wrapof_field_rows_nil]: [rows = nil] at every [A] that [wrapof_field_adm] admits).
    [wrapof_ccomp_runs_K] (with its two [SetterInject.es_inject] premises),
    [chain_head_runs_K], [wrapof_reach_builtins] (no builtin) and [SemKWrapOf.wrapof_inject].
    Every word, module list, helper relation, semantics, [q1], [e], [A] and [rows]. *)
Theorem wrapof_ccomp_runs_chain w inits init_run mark_run io_error sem q1 A rows e :
  Bridge.SetterInject.es_inject external_functions_sem -> Bridge.SetterInject.es_inject inline_assembly_sem ->
  (forall ef, In ef A -> SemK.kt_of Bridge.SemKWrapOf.wrapof_h ef = None -> In ef (map fst rows)) ->
  (forall cq, program_of_lean (LZero L.BridgeWrapOf_wrapOfInput L.BridgeShortPath_entryIdentifier
    (L.BridgeWrapOf_wrapOfFieldMain w)) = OK cq ->
    chain_head_b A FrontendCompare.globdef_b cq e = true /\
    Forall (Transport.row_ok (TransportCheck.with_types cq e) (TransportCheck.mid (TransportCheck.with_types cq e) e)) rows /\
    runs_K (SemK.kt_of Bridge.SemKWrapOf.wrapof_h) (TransportCheck.mid (TransportCheck.with_types cq e) e) q1) ->
  Bridge.SemKLean.lean_ccomp_runs_K L.BridgeWrapOf_wrapOfInput L.BridgeShortPath_entryIdentifier
    (L.BridgeWrapOf_wrapOfFieldMain w) (Bridge.HelperAlloc.record_table inits init_run mark_run io_error sem)
    (SemK.kt_of Bridge.SemKWrapOf.wrapof_h) q1.
Proof.
  intros EXT ASM INC H. apply (wrapof_ccomp_runs_K _ _ _ _ _ _ _ EXT ASM). intros cq Q. destruct (H cq Q) as (CH & ROWS & R).
  refine (runs_K_trans _ _ _ _ (chain_head_runs_K _ Globals.globdef_b_eq _ A rows cq e CH ROWS INC _
    Bridge.SemKWrapOf.wrapof_inject) R).
  intros ef Bi. rewrite (wrapof_reach_builtins w cq Q) in Bi. destruct Bi.
Qed.

(** * Non-vacuity of the remaining obligation *)

(** [Cenv.defs_ok_b] holds at one composite table on both sides: each size, alignment and
    member list is compared with itself.  So [Cenv.match_cenv p p] holds at every program
    (the non-vacuity of [cenv_runs_K]'s premise).  Every table and definition list. *)
Lemma cenv_defs_ok_same ce l : Cenv.defs_ok_b ce ce l = true.
Proof.
  assert (SZ : forall ty, Cenv.sz_b ce ce ty = true)
    by (intros ty; cbv beta delta [Cenv.sz_b]; rewrite !Z.eqb_refl; reflexivity).
  assert (LB : forall ms : list member, FrontendCompare.list_b (ClightEq.dec_b ClightEq.member_eq) ms ms = true).
  { induction ms as [|m ms IH]; [reflexivity|]. cbn [FrontendCompare.list_b]. rewrite IH, andb_true_r.
    unfold ClightEq.dec_b. destruct (ClightEq.member_eq m m) as [_|N]; [reflexivity | exfalso; exact (N eq_refl)]. }
  assert (FL : forall t, Cenv.fld_b ce ce t = true).
  { intros t. destruct t; cbv beta iota delta [Cenv.fld_b]; try reflexivity;
      match goal with |- context [ce ! ?id] => destruct (ce ! id) as [co|] end; cbv beta iota; try reflexivity;
      rewrite LB; cbn [andb]; apply forallb_forall; intros; apply SZ. }
  assert (EX : forall a, Cenv.ex_b ce ce a = true).
  { induction a; cbn [Cenv.ex_b]; repeat match goal with H : _ = true |- _ => rewrite H end;
      rewrite ?SZ, ?FL; try reflexivity.
    match goal with |- context [Cenv.bin_b _ _ ?op] => destruct op end; cbv beta iota delta [Cenv.bin_b]; rewrite ?SZ; reflexivity. }
  assert (FA : forall al, forallb (Cenv.ex_b ce ce) al = true)
    by (intros al; apply forallb_forall; intros; apply EX).
  assert (ST : (forall s, Cenv.st_b ce ce s = true) /\ (forall ls, Cenv.ls_b ce ce ls = true)).
  { apply Frontend.Temps.stmt_ls_ind; intros; cbn [Cenv.st_b Cenv.ls_b] in *;
      repeat match goal with H : _ = true |- _ => rewrite H end; rewrite ?SZ, ?EX, ?FA; try reflexivity.
    destruct o; cbn [Cenv.st_b]; rewrite ?EX; reflexivity. }
  unfold Cenv.defs_ok_b. apply forallb_forall.
  intros [id [[f|ef tys ty cc]|v]] _; cbv beta iota delta [snd Cenv.fd_b Cenv.fn_b]; try reflexivity.
  rewrite (proj1 ST), andb_true_r. apply forallb_forall. intros; apply SZ.
Qed.

(** WrapOf's field main at the word 7: the program of the non-vacuity lemmas below. *)
Local Notation wf7 := (LZero L.BridgeWrapOf_wrapOfInput L.BridgeShortPath_entryIdentifier
  (L.BridgeWrapOf_wrapOfFieldMain (Bridge.Expr.uint32_to_lean (Int.repr 7)))).

(** At a translation [cq] of [wf7]: [cq] replaced by the record of the input's translated
    fields ([program_of_lean_fields]) with its composite table left abstract, then evaluation
    (no conjunct below reads the table). *)
Local Ltac wf7_eval tac :=
  let cq := fresh "cq" in let Q := fresh "Q" in intros cq Q;
  destruct (program_of_lean_fields _ cq Q) as (T & D & Pb & M); clear Q;
  destruct cq as [de pu ma ty ce ceq]; cbn [prog_types prog_defs prog_public prog_main] in T, D, Pb, M;
  subst de pu ma ty; tac.

(** The conjuncts of [chain_head_b] after the Cenv check at each translation [cq] of [wf7],
    against itself at [p' = with_types cq cq], [q = mid p' cq]: [adm_ext_b] at the table
    [FrontendTable.wrapof_A], [side_b], [common_reach_b] at [globdef_b] and
    [init_ok_b].  One program, by evaluation. *)
Lemma wrapof7_adm : forall cq, program_of_lean wf7 = OK cq ->
  TransportCheck.adm_ext_b Bridge.FrontendTable.wrapof_A (TransportCheck.with_types cq cq) = true.
Proof. wf7_eval ltac:(with_strategy transparent [Archi.ptr64 Integers.Int.repr Integers.Int64.repr Integers.Byte.repr Integers.Ptrofs.repr Ctypes.intsize_eq Ctypes.signedness_eq Ctypes.floatsize_eq Ctypes.attr_eq Ctypes.type_eq Ctypes.typelist_eq Ctypes.composite_def_eq peq option_eq typ_eq xtype_eq calling_convention_eq signature_eq chunk_eq external_function_eq] lazy; reflexivity). Qed.
Lemma wrapof7_side : forall cq, program_of_lean wf7 = OK cq ->
  Inject.side_b (TransportCheck.with_types cq cq) (TransportCheck.mid (TransportCheck.with_types cq cq) cq) = true.
Proof. wf7_eval ltac:(with_strategy transparent [Archi.ptr64 Integers.Int.repr Integers.Int64.repr Integers.Byte.repr Integers.Ptrofs.repr Ctypes.intsize_eq Ctypes.signedness_eq Ctypes.floatsize_eq Ctypes.attr_eq Ctypes.type_eq Ctypes.typelist_eq Ctypes.composite_def_eq peq option_eq typ_eq xtype_eq calling_convention_eq signature_eq chunk_eq external_function_eq] lazy; reflexivity). Qed.
Lemma wrapof7_reach : forall cq, program_of_lean wf7 = OK cq ->
  TransportCheck.common_reach_b FrontendCompare.globdef_b (TransportCheck.with_types cq cq)
    (TransportCheck.mid (TransportCheck.with_types cq cq) cq) = true.
Proof. wf7_eval ltac:(with_strategy transparent [Archi.ptr64 Integers.Int.repr Integers.Int64.repr Integers.Byte.repr Integers.Ptrofs.repr Ctypes.intsize_eq Ctypes.signedness_eq Ctypes.floatsize_eq Ctypes.attr_eq Ctypes.type_eq Ctypes.typelist_eq Ctypes.composite_def_eq peq option_eq typ_eq xtype_eq calling_convention_eq signature_eq chunk_eq external_function_eq] lazy; reflexivity). Qed.
Lemma wrapof7_init : forall cq, program_of_lean wf7 = OK cq ->
  TransportCheck.init_ok_b (TransportCheck.mid (TransportCheck.with_types cq cq) cq) = true.
Proof. wf7_eval ltac:(with_strategy transparent [Archi.ptr64 Integers.Int.repr Integers.Int64.repr Integers.Byte.repr Integers.Ptrofs.repr Ctypes.intsize_eq Ctypes.signedness_eq Ctypes.floatsize_eq Ctypes.attr_eq Ctypes.type_eq Ctypes.typelist_eq Ctypes.composite_def_eq peq option_eq typ_eq xtype_eq calling_convention_eq signature_eq chunk_eq external_function_eq] lazy; reflexivity). Qed.

(** The translation of wrapOf's field main at the word 7 exists and passes
    [chain_head_b] against itself at the table [FrontendTable.wrapof_A] (the
    three externals it reaches): the Cenv check by [cenv_defs_ok_same], the rest by the
    lemmas above; [program_of_lean] succeeds since the input's composite table builds
    ([KeepOpt.composite_env_exists]).  One program. *)
Lemma wrapof_chain_self :
  match program_of_lean wf7 with
  | OK cq => chain_head_b Bridge.FrontendTable.wrapof_A FrontendCompare.globdef_b cq cq
  | Error _ => false
  end = true.
Proof.
  destruct (program_of_lean wf7) as [cq|msg] eqn:Q.
  - cbv beta iota. unfold chain_head_b. cbv beta zeta.
    rewrite cenv_defs_ok_same, (wrapof7_adm _ Q), (wrapof7_side _ Q), (wrapof7_reach _ Q),
      (wrapof7_init _ Q). reflexivity.
  - exfalso. apply make_program_error in Q. revert Q.
    match goal with |- build_composite_env ?l = _ -> False =>
      assert (CE : exists ce, build_composite_env l = OK ce) by Bridge.KeepOpt.composite_env_exists end.
    destruct CE as [ce CE]. rewrite CE. intros E; discriminate E.
Qed.

(** NON-VACUITY OF [wrapof_ccomp_runs_chain]'S PREMISES: at the word 7, the table
    [FrontendTable.wrapof_A] as [A], no row, the translation [cq0] itself as [e] and
    [q1 = mid (with_types cq0 cq0) cq0], the premises hold together: each external of [A]
    has a contract in [kt_of wrapof_h] (so no row is needed), and the translation passes
    [chain_head_b] ([wrapof_chain_self]) and runs into [q1] ([runs_K_refl]).  This is the
    translation against itself, not ccomp's export: the [e] of the release route is
    ccomp's Clight.  One program. *)
Lemma wrapof_ccomp_runs_chain_nv : exists A e q1,
  (forall ef, In ef A -> SemK.kt_of Bridge.SemKWrapOf.wrapof_h ef = None ->
     In ef (map fst (@nil (external_function * extcall_sem)))) /\
  (forall cq, program_of_lean (LZero L.BridgeWrapOf_wrapOfInput L.BridgeShortPath_entryIdentifier
      (L.BridgeWrapOf_wrapOfFieldMain (Bridge.Expr.uint32_to_lean (Int.repr 7)))) = OK cq ->
    chain_head_b A FrontendCompare.globdef_b cq e = true /\
    Forall (Transport.row_ok (TransportCheck.with_types cq e) (TransportCheck.mid (TransportCheck.with_types cq e) e))
      (@nil (external_function * extcall_sem)) /\
    runs_K (SemK.kt_of Bridge.SemKWrapOf.wrapof_h) (TransportCheck.mid (TransportCheck.with_types cq e) e) q1).
Proof.
  pose proof wrapof_chain_self as C. revert C.
  destruct (program_of_lean (LZero L.BridgeWrapOf_wrapOfInput L.BridgeShortPath_entryIdentifier
    (L.BridgeWrapOf_wrapOfFieldMain (Bridge.Expr.uint32_to_lean (Int.repr 7))))) as [cq0 |] eqn:Q0;
    intros C; [| discriminate C].
  exists Bridge.FrontendTable.wrapof_A, cq0, (TransportCheck.mid (TransportCheck.with_types cq0 cq0) cq0). split.
  - intros ef I N. unfold Bridge.FrontendTable.wrapof_A in I.
    destruct I as [<- | [<- | [<- | []]]]; discriminate N.
  - intros cq Q. injection Q as <-. split; [exact C | split; [constructor | apply runs_K_refl]].
Qed.

(** NON-VACUITY OF [wrapof_ccomp_runs_K]'S RUN PREMISE: at the word 7 one [q1] is a program that
    every translation runs into in [kt_of wrapof_h]: [wrapof_ccomp_runs_chain_nv]'s instance
    through [chain_head_runs_K] ([q1 = mid (with_types cq0 cq0) cq0], [wrapof_reach_builtins]:
    no builtin).  This is the translation against itself, not ccomp's export.  One program. *)
Lemma wrapof_ccomp_runs_K_nv : exists q1, forall cq,
  program_of_lean (LZero L.BridgeWrapOf_wrapOfInput L.BridgeShortPath_entryIdentifier
    (L.BridgeWrapOf_wrapOfFieldMain (Bridge.Expr.uint32_to_lean (Int.repr 7)))) = OK cq ->
  runs_K (SemK.kt_of Bridge.SemKWrapOf.wrapof_h) cq q1.
Proof.
  destruct wrapof_ccomp_runs_chain_nv as (A & e & q1 & INC & H). exists q1. intros cq Q.
  destruct (H cq Q) as (CH & ROWS & R).
  refine (runs_K_trans _ _ _ _ (chain_head_runs_K _ Globals.globdef_b_eq _ A nil cq e CH ROWS INC _
    Bridge.SemKWrapOf.wrapof_inject) R).
  intros ef Bi. rewrite (wrapof_reach_builtins (Bridge.Expr.uint32_to_lean (Int.repr 7)) cq Q) in Bi. destruct Bi.
Qed.

(** The definitions of each translation [cq] of [wf7] have distinct names: CompCert's
    [list_norepet_dec] at the names of the translated fields, by evaluation.  One program. *)
Lemma wrapof7_names : forall cq, program_of_lean wf7 = OK cq -> list_norepet (prog_defs_names cq).
Proof.
  intros cq Q.
  assert (B : proj_sumbool (list_norepet_dec ident_eq (prog_defs_names cq)) = true).
  { revert cq Q. wf7_eval ltac:(with_strategy transparent [Archi.ptr64 Integers.Int.repr Integers.Int64.repr Integers.Byte.repr Integers.Ptrofs.repr Ctypes.intsize_eq Ctypes.signedness_eq Ctypes.floatsize_eq Ctypes.attr_eq Ctypes.type_eq Ctypes.typelist_eq Ctypes.composite_def_eq peq option_eq typ_eq xtype_eq calling_convention_eq signature_eq chunk_eq external_function_eq] lazy; reflexivity). }
  destruct (list_norepet_dec ident_eq (prog_defs_names cq)); [assumption | discriminate B].
Qed.
