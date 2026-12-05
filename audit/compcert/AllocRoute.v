(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** * The route at the link of the allocator model, without K48

  AllocInject.v's [export_simpl_runs_as_link] (K52 at both values of [Compopts.debug], no
  premise) starts at [export_simpl], SimplLocals' output of [export_named].  This file adds the
  SimplLocals step in front of it with the model's contracts, and the run of [export_simpl] at
  its end:
  - [model_kt_k_inject]: at every link [p] of the model with every program, each of the three
    contracts of [model_kt p] ([AllocLink.model_table]: [lean_alloc_small_object_core],
    [lean_inc_heartbeat], [mi_malloc]) injects ([SemKSimpl.k_inject]), from its specification
    (AllocInject.v's [model_K_core], [model_K_hb], [model_K_mi]) and that specification's
    [extcall_properties] ([SemKSimpl.k_inject_of]); no premise;
  - [model_simpl_K]: SemKSimpl.v's [simpl_K_inject] at [model_kt p]: at every link [p] of the
    model, SimplLocals is a forward simulation of every program and its output run with the
    model's contracts in the step (from [function_entry1] to [function_entry2]); no premise;
  - [simpl_source_runs_as_link] (every program [q] whose SimplLocals output [tp] meets K52's
    form [layout_lsim tp]) and [export_named_runs_as_link] (its instance at [export_named], no
    premise): [q] run with the model's contracts at [function_entry1] is simulated by the link
    ([Clight.semantics2 p]) as a [BackendCertificateSemantics.lean_forward_simulation];
  - [export_simpl_kt_none] and [export_simpl_terminates_K]: at every
    link [p] of the model with [export_simpl], no other external of [p] has a contract of
    [model_kt p], and [export_simpl] run in K52's source semantics terminates with trace [E0] and
    value 7 ([AllocLink.export_simpl_run] as a [BackendCertificateSemantics.lean_terminates]); no
    premise (AllocSep.v's [layout_separate_asm_behaves] takes both forms at every unit);
  - [export_simpl_link_terminates] and [export_simpl_link_behaves]: at every link [p] of the
    model with [export_simpl] (there is one, [AllocLink.simpl_link_exists]), [Clight.semantics2 p]
    terminates with trace [E0] and value 7 ([export_simpl_terminates_K] carried through
    [export_simpl_runs_as_link]); no premise.
  K48 and K38: no theorem of this file takes [alloc_ctor_externals_on external_functions_sem]
  (K48) or [alloc_ctor_externals external_functions_sem] (K38).  In the link the model's three
  functions are internal: [external_functions_sem] is not called at their names, and their
  contracts are proved to inject.  The scope is the link of the model with [export_simpl]
  (clightgen's identifiers, [AllocLink.export_named]) at the Clight level: nothing here is said
  of ccomp's export [E2] (at ccomp's identifiers; [AllocLink.simpl_E2_rn] relates it to
  [export_simpl] at [Compopts.debug tt = false] only) or of an assembly program.  The route's
  export theorems at [E2] keep K48, and K48 and K38 stay SATISFIABLE (OPEN at
  [external_functions_sem]). *)
From Stdlib Require Import String List ZArith.
From compcert Require Import Coqlib Maps Errors AST Linking Integers Values Memory Globalenvs.
From compcert Require Import Events Smallstep Ctypes Cop Clight.
From compcert Require SimplLocals Behaviors.
Require Bridge.AllocModelC Bridge.AllocModel Bridge.HelperCtor Bridge.LeanRuntimeContracts Bridge.LeanRuntimeHelpers.
Require Bridge.Internalize Bridge.SemK Bridge.SemKSimpl Bridge.BackendCertificateSemantics Frontend.LeanSim.
Require Bridge.EntryCompose.
Require Import Bridge.AllocLink Bridge.AllocInject.

(** [readonly_sem f] does not depend on the symbol environment.  Every [f]. *)
Lemma readonly_se: forall f se1 se2 vargs m t v m',
  Bridge.LeanRuntimeContracts.readonly_sem f se1 vargs m t v m' ->
  Bridge.LeanRuntimeContracts.readonly_sem f se2 vargs m t v m'.
Proof.
  intros f se1 se2 vargs m t v m' A. destruct A as [args m0 v0 E].
  econstructor. exact E.
Qed.

(** [SemKSimpl.k_inject] is closed under pointwise equivalence of contracts.  Every two
    contracts. *)
Lemma k_inject_iff: forall (K1 K2: Bridge.Internalize.contract),
  (forall vargs m t v m', K1 vargs m t v m' <-> K2 vargs m t v m') ->
  Bridge.SemKSimpl.k_inject K1 -> Bridge.SemKSimpl.k_inject K2.
Proof.
  intros K1 K2 E KI vargs m1 t vres m2 f m1' vargs' K MI VI.
  destruct (KI vargs m1 t vres m2 f m1' vargs' (proj2 (E _ _ _ _ _) K) MI VI) as (f' & vres' & m2' & K' & R).
  exists f', vres', m2'. split; [exact (proj1 (E _ _ _ _ _) K') | exact R].
Qed.

(** THE MODEL'S CONTRACTS INJECT: at every link [p] of the model with every program [tp], each
    contract of [model_kt p] meets [SemKSimpl.k_inject] (the clause [ec_mem_inject] of
    [extcall_properties]): [lean_alloc_small_object_core] and [mi_malloc] by their
    [alloc_init_sem] specifications ([malloc_at_link]), [lean_inc_heartbeat] by
    [readonly_sem (void_result 0)].  No premise. *)
Theorem model_kt_k_inject: forall tp p ef K, link Bridge.AllocModelC.prog tp = Some p -> model_kt p ef = Some K ->
  Bridge.SemKSimpl.k_inject K.
Proof.
  intros tp p ef K L E. pose proof (malloc_at_link tp p L) as MA.
  unfold model_kt, Bridge.SemK.kt_of in E.
  destruct ef as [name sg | | | | | | | | | | | ]; cbv beta iota in E; try discriminate E.
  unfold model_table in E. cbn [Bridge.SemK.kt_find] in E.
  destruct (String.string_dec name "lean_alloc_small_object_core"%string) as [_|_]; cbv beta iota in E.
  { injection E as E'. subst K.
    apply (k_inject_iff (Bridge.LeanRuntimeContracts.alloc_init_sem Bridge.AllocModel.core_model_spec
      Bridge.SemKSimpl.se0)).
    - exact (model_K_core (Clight.globalenv p) MA Bridge.SemKSimpl.se0).
    - exact (Bridge.SemKSimpl.k_inject_of
        (Bridge.LeanRuntimeContracts.alloc_init_sem Bridge.AllocModel.core_model_spec)
        Bridge.LeanRuntimeHelpers.sig_alloc_small_object_core Bridge.SemKSimpl.se0
        (Bridge.LeanRuntimeContracts.alloc_init_sem_ok Bridge.AllocModel.core_model_spec
           Bridge.AllocModel.core_model_spec_args Bridge.AllocModel.core_model_spec_stores
           Bridge.LeanRuntimeHelpers.sig_alloc_small_object_core eq_refl)
        (Bridge.HelperCtor.alloc_init_se Bridge.AllocModel.core_model_spec)). }
  destruct (String.string_dec name "lean_inc_heartbeat"%string) as [_|_]; cbv beta iota in E.
  { injection E as E'. subst K.
    apply (k_inject_iff (Bridge.LeanRuntimeContracts.readonly_sem (Bridge.LeanRuntimeHelpers.void_result 0)
      Bridge.SemKSimpl.se0)).
    - exact (model_K_hb (Clight.globalenv p) Bridge.SemKSimpl.se0).
    - exact (Bridge.SemKSimpl.k_inject_of
        (Bridge.LeanRuntimeContracts.readonly_sem (Bridge.LeanRuntimeHelpers.void_result 0))
        Bridge.LeanRuntimeContracts.sig_void Bridge.SemKSimpl.se0
        (Bridge.LeanRuntimeHelpers.void_result_ok 0 Bridge.LeanRuntimeContracts.sig_void eq_refl)
        (readonly_se (Bridge.LeanRuntimeHelpers.void_result 0))). }
  destruct (String.string_dec name "mi_malloc"%string) as [_|_]; cbv beta iota in E.
  { injection E as E'. subst K.
    apply (k_inject_iff (Bridge.LeanRuntimeContracts.alloc_init_sem Bridge.LeanRuntimeHelpers.alloc_object_spec
      Bridge.SemKSimpl.se0)).
    - exact (model_K_mi (Clight.globalenv p) MA Bridge.SemKSimpl.se0).
    - exact (Bridge.SemKSimpl.k_inject_of
        (Bridge.LeanRuntimeContracts.alloc_init_sem Bridge.LeanRuntimeHelpers.alloc_object_spec)
        Bridge.LeanRuntimeHelpers.sig_alloc_object Bridge.SemKSimpl.se0
        (Bridge.LeanRuntimeHelpers.alloc_object_ok Bridge.LeanRuntimeHelpers.sig_alloc_object eq_refl)
        (Bridge.HelperCtor.alloc_init_se Bridge.LeanRuntimeHelpers.alloc_object_spec)). }
  discriminate E.
Qed.

(** SIMPLLOCALS IN THE MODEL'S CONTRACTS: [SemKSimpl.simpl_K_inject] at [model_kt p]
    ([model_kt_k_inject]): at every link [p] of the model with every program [tp], every
    program and its SimplLocals output, run with [model_kt p] in the step at [function_entry1]
    and [function_entry2], are related by a CompCert [forward_simulation].  No premise. *)
Theorem model_simpl_K: forall tp p, link Bridge.AllocModelC.prog tp = Some p ->
  Bridge.SemKSimpl.simpl_K (model_kt p).
Proof.
  intros tp p L. apply Bridge.SemKSimpl.simpl_K_inject.
  intros ef K E. exact (model_kt_k_inject tp p ef K L E).
Qed.

(** A SOURCE PROGRAM RUNS AS THE LINK: at every program [q] with SimplLocals output [tp], every
    link [p] of the model with [tp] in which no other external has a contract of [model_kt p],
    and K52's form [layout_lsim tp] (PREMISES K52), [q] run with the model's contracts in the
    step at [function_entry1] is simulated by the link ([Clight.semantics2 p]) as a
    [lean_forward_simulation]: [model_simpl_K] composed with [AllocLink.link_lsim_of_layout].
    Every program; [export_named_runs_as_link] is its instance with no premise. *)
Theorem simpl_source_runs_as_link: forall q tp p, SimplLocals.transf_program q = OK tp -> layout_lsim tp ->
  link Bridge.AllocModelC.prog tp = Some p ->
  Bridge.SemK.kt_none (model_kt p) (prog_defs p) = true ->
  Bridge.BackendCertificateSemantics.lean_forward_simulation
    (Bridge.SemK.sem_K (model_kt p) function_entry1 q) (Clight.semantics2 p).
Proof.
  intros q tp p T LS L KN.
  exact (Frontend.LeanSim.lean_compose _ _ _
    (Bridge.BackendCertificateSemantics.lean_forward_simulation_of_compcert _ _ (model_simpl_K tp p L q tp T))
    (link_lsim_of_layout tp p LS L KN)).
Qed.

(** At every link [p] of the model with [export_simpl], no external of [p] other than the
    model's three functions has a contract of [model_kt p] ([AllocLink.simpl_kt_none] at the
    link's definitions, [AllocLink.link_defs_of]).  Every link of the model with
    [export_simpl]; no premise. *)
Lemma export_simpl_kt_none: forall p, link Bridge.AllocModelC.prog export_simpl = Some p ->
  Bridge.SemK.kt_none (model_kt p) (prog_defs p) = true.
Proof.
  intros p L.
  unfold model_kt. rewrite (link_defs_of export_simpl p L). exact (simpl_kt_none (Clight.globalenv p)).
Qed.

(** At every link [p] of the model with [export_simpl], [export_simpl] run in K52's source
    semantics ([SemK.sem_K (model_kt p) function_entry2 export_simpl]) terminates with trace [E0]
    and value 7 as a [BackendCertificateSemantics.lean_terminates]: [AllocLink.export_simpl_run]
    (an initial state, a [plus] of trace [E0], a final state of value 7).  Every link of the
    model with [export_simpl]; no premise. *)
Lemma export_simpl_terminates_K: forall p, link Bridge.AllocModelC.prog export_simpl = Some p ->
  Bridge.BackendCertificateSemantics.lean_terminates
    (Bridge.SemK.sem_K (model_kt p) function_entry2 export_simpl) E0 (Int.repr 7).
Proof.
  intros p L.
  destruct (export_simpl_run p L) as (s0 & s1 & I0 & P & F).
  destruct (star_starN (plus_star P)) as [n N].
  exact (@Bridge.BackendCertificateSemantics.Lean_terminates
    (Bridge.SemK.sem_K (model_kt p) function_entry2 export_simpl) E0 (Int.repr 7) s0 s1 n I0 N F).
Qed.

(** THE EXPORT BEFORE SIMPLLOCALS RUNS AS THE LINK, NO PREMISE: [export_named] (ccomp's export
    of WrapOfWrap.c before SimplLocals, at clightgen's identifiers) run with the model's
    contracts in the step at [function_entry1] is simulated by its SimplLocals output's link
    with the model ([Clight.semantics2 p]) as a [lean_forward_simulation]:
    [simpl_source_runs_as_link] at [export_named], [export_simpl] ([AllocLink.export_simpl_ok]),
    K52 ([export_simpl_layout_sim_holds]) and [AllocLink.simpl_link_exists].  One program. *)
Theorem export_named_runs_as_link:
  exists p, link Bridge.AllocModelC.prog export_simpl = Some p /\
  Bridge.BackendCertificateSemantics.lean_forward_simulation
    (Bridge.SemK.sem_K (model_kt p) function_entry1 export_named) (Clight.semantics2 p).
Proof.
  destruct simpl_link_exists as [p L]. exists p. split; [exact L|].
  exact (simpl_source_runs_as_link export_named export_simpl p export_simpl_ok export_simpl_layout_sim_holds L
    (export_simpl_kt_none p L)).
Qed.

(** THE LINK TERMINATES, NO PREMISE: at every link [p] of the model with [export_simpl],
    [Clight.semantics2 p] has an initial state, a run of trace [E0] and a final state of value 7
    ([BackendCertificateSemantics.lean_terminates]): [AllocLink.export_simpl_run] (the run of
    [export_simpl] in K52's source semantics, [export_simpl_terminates_K]) carried through
    [export_simpl_runs_as_link] ([lean_forward_simulation_preserves_termination]).  Every link
    of the model with [export_simpl]; it exists and is unique ([AllocLink.simpl_link_exists]). *)
Theorem export_simpl_link_terminates: forall p, link Bridge.AllocModelC.prog export_simpl = Some p ->
  Bridge.BackendCertificateSemantics.lean_terminates (Clight.semantics2 p) E0 (Int.repr 7).
Proof.
  intros p L. destruct export_simpl_runs_as_link as [_ [p' [L' S]]].
  pose proof (eq_trans (eq_sym L) L') as EP. injection EP as EP'. subst p'.
  exact (Bridge.BackendCertificateSemantics.lean_forward_simulation_preserves_termination _ _ S E0 (Int.repr 7)
    (export_simpl_terminates_K p L)).
Qed.

(** THE LINK'S BEHAVIOR, NO PREMISE: at every link [p] of the model with [export_simpl],
    [Clight.semantics2 p] has CompCert's behavior [Terminates E0 (Int.repr 7)]
    ([export_simpl_link_terminates] in [Behaviors.program_behaves], EntryCompose.v's
    [lean_terminates_behaves]).  Every link of the model with [export_simpl]; Clight level, not
    an assembly program. *)
Theorem export_simpl_link_behaves: forall p, link Bridge.AllocModelC.prog export_simpl = Some p ->
  Behaviors.program_behaves (Clight.semantics2 p) (Behaviors.Terminates E0 (Int.repr 7)).
Proof.
  intros p L. exact (Bridge.EntryCompose.lean_terminates_behaves _ _ _ (export_simpl_link_terminates p L)).
Qed.
