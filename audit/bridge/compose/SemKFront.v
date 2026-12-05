(* Copyright (c) 2026 Robert Joseph George. All rights reserved.
   SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
   Authors: Robert Joseph George *)

(** * Step (c) of the [SemK.sem_K] route, the front end's run transport in the table's contracts

    [SemKLean.lean_ccomp_runs_K] (OPEN) asks that a terminating run of the translation [cq] in
    [SemK.sem_K (SemKLean.kt_lean T (Clight.globalenv cq)) function_entry1 cq] be a run of the
    compiled [q1] in [SemK.sem_K KT function_entry1 q1] with the same word.  Two stages stand
    between the two: (c1) the table, the runtime's contracts at the externals the run calls
    against [KT]'s, and (c2) the program, the front end's chain from [cq] to [q1] lifted to
    [sem_K].  This file proves (c1) at WrapOfWrap's table and the first link of (c2).

    - (c1) THE RUN INVARIANT [run_inv cq]: the states of a run of [cq] are in [state_allowed] at
      [bridge_allowed cq] (Layout.v, BridgeCheck.v) and every external call state has arguments
      cast to the parameter types ([casted_call]).  [run_inv_initial], [run_inv_step]: every
      run of [cq] in [sem_K KT] at every table [KT], from [bridge_check cq R] (every program and
      check [R]).  [run_inv_call]: at an external call state of such a run, [R] holds at the
      external and its types, and the arguments are cast to the types.
    - (c1) THE TABLE INCLUSION at WrapOfWrap's table, restricted to [wrapof_field_adm] (the
      check that admits [lean_box_uint32], [lean_alloc_ctor] and [lean_ctor_set], the last with
      a pointer as third parameter type): [wrapof_record_incl], every outcome of
      [HelperAlloc.record_table]'s contract at an admitted call with cast arguments is an
      outcome of the contract [SemKWrapOf.wrapof_h] gives the external (every module list,
      helper relation, semantics and symbol environment).
    - (c2) THE FIRST LINK, T3 in the table's contracts: [run_transport_K], Frontend.Transport's
      [run_transport_adm] with [step1] replaced by [SemK.stepK KT1 function_entry1] on [p] and
      [SemK.stepK KT2 function_entry1] on [q]: at every [p], [q], [S], flags [BOK] [XOK],
      tables [KT1] [KT2] and invariant [Inv] of the runs of [p] in [KT1], where [KT2] has no
      contract where [KT1] has none ([KN]: [KT1 ef = None -> KT2 ef = None], the contracts of
      [KT2] are at externals that have one in [KT1]), [KT2]'s contracts inject ([KINJ]), every
      outcome of [KT1]'s contract at a call state in [Inv] is an outcome of a contract that
      [KT2] has at that external ([KINC], where [KT2]'s contracts at those calls come from),
      every builtin that meets [BOK] and every external that meets [XOK] and has no contract in
      [KT1] meets [Transport.ext_sim] ([ADB], [ADX]: T3's premise [AD] restricted to the
      steps that are Clight steps), and T3's premises at [S], every terminating run of [p] is
      a run of [q] with the same number of steps, the same trace and the same word.
      [terminates_transport_K]: the same at [lean_terminates].
    - [wrapof_runs_h]: THE INSTANCE (non-vacuity of [KN], [KINJ], [KINC], [ADB], [ADX],
      [Inv_init] and [Inv_step]): at wrapOf's field entry, every terminating run of the
      translation [cq] in [SemK.sem_K (kt_lean (record_table ..) (Clight.globalenv cq))
      function_entry1] is a run of [cq] in [SemK.sem_K (SemK.kt_of SemKWrapOf.wrapof_h)
      function_entry1] with the same trace and word: [terminates_transport_K] at [p = q = cq],
      every name in [S], flags [fun _ => True], [KT1 = kt_lean (record_table ..)
      (Clight.globalenv cq)], [KT2 = kt_of wrapof_h] and [Inv = run_inv cq] ([bridge_check cq
      wrapof_field_adm] by evaluation; [ADB], [ADX] by [SetterInject.ext_sim_self] at its two
      premises [SetterInject.es_inject external_functions_sem] and [es_inject
      inline_assembly_sem], which [wrapof_runs_h] takes (satisfiable:
      [SetterInject.es_inject_exists])).  [wrapof_field_terminates_h]: so [cq] terminates with
      [x] in the second, from the two [es_inject] premises and [Box FieldRunsOfRules]
      ([SemKLean.wrapof_field_terminates_K]).
    - THE TABLE PROPERTIES: [kt_external] (no contract outside
      [EF_external]; every table of [SemK.kt_of], [kt_of_external]) and [field_contracts] (the
      three contracts the record inclusion needs; [field_contracts_incl] carries it to a table
      that keeps them).  [record_incl_K]: the table inclusion at every table meeting
      [field_contracts]; [wrapof_record_incl] is its corollary at [wrapof_h];
      [wrapof_field_contracts] and [wrapof_hb_field_contracts]: two tables that meet it.
    - K4 AT THE TRANSLATION ITSELF: [sim_transport_K], the first link in
      the simulation form [lean_forward_simulation] (lock step: index [unit], empty order),
      at the section's hypotheses and initial states of [p] that give [q] an initial memory
      ([initial_init_mem] at [p = q]).  [field_sim_K]: at every program [cq] that passes
      [bridge_check] at [wrapof_field_adm] and has no volatile global and every table [KT]
      meeting [kt_external], [SemKWrapOf.kt_inject] and [field_contracts], under the two
      [es_inject] premises, the simulation from [cq] in [sem_K (kt_lean (record_table ..)
      (Clight.globalenv cq))] to [cq] in [sem_K KT].  [field_ccomp_K]: so
      [SemKLean.lean_ccomp_K] holds with [q1 = cq] at every Lean entry whose translation [cq]
      is such a program.  Not K4 at ccomp's export (SemKExport.v, last section).

    Scope: every program, table, check and invariant, except [wrapof_record_incl] (one table,
    [wrapof_h], every record) and [wrapof_runs_h], [wrapof_field_terminates_h] (one program,
    every word); [field_sim_K], [field_ccomp_K]: every program that passes the two checks and
    every table meeting the three properties.  Lifted to [sem_K]: [cenv_runs_K], [checked_runs_K], [chain_head_runs_K] (SemKChain.v),
    [temps_runs_K], [skip_runs_K], [norm_runs_K], [check_tags_runs_K] (SemKLinks.v), [check_rn_runs_K]
    (SemKRename.v); not lifted: the main call; [lean_ccomp_runs_K] at ccomp's export stays OPEN. *)

From Stdlib Require Import String.
From compcert Require Import Coqlib Maps Errors Integers Values AST Memory Ctypes Clight Globalenvs Events.
From compcert Require Smallstep Cop.
From LeanImport Require Lean.
Require Bridge.ImportStep.
Require Import Bridge.Types Bridge.Stmt Bridge.Function Bridge.Value Bridge.Program Bridge.EvalExpr Bridge.Memory
  Bridge.Statement Bridge.Layout Bridge.External Bridge.Initial Bridge.BackendCertificateSemantics
  Bridge.BridgeCheck Bridge.ShortPath Bridge.ContractEntry.
Require Bridge.Expr Bridge.KeepOpt Bridge.EntryCheck Bridge.ClightExec Bridge.LeanRuntimeContracts
  Bridge.HelperAlloc Bridge.HelperBodies Bridge.SemK Bridge.SemKSimpl Bridge.SemKWrapOf Bridge.SemKCallChain
  Bridge.SemKLean Bridge.HelperSetters Bridge.SetterInject Bridge.SetterStart.
From Frontend Require Globals Transport.

Module L := Bridge.ImportStep.

Local Abbreviation LZero := L.LeanCodegen_EmitC_EntryPointClight_zeroParameterProgram.

(** * (c1) The run invariant *)

(** At an external call state, the arguments are cast to the parameter types; every other
    state. *)
Definition casted_call (s : Clight.state) : Prop :=
  match s with
  | Callstate (External _ tys _ _) vargs _ _ => list_forall2 Cop.val_casted vargs tys
  | _ => True
  end.

(** Every Clight step at every function entry goes to a state in [casted_call]: a call
    casts its arguments to the parameter types of the callee's type
    ([HelperSetters.eval_exprlist_casted]). *)
Lemma step_casted (ge : Clight.genv) fe s t s' : Clight.step ge fe s t s' -> casted_call s'.
Proof.
  intros H. destruct H; try exact I.
  match goal with |- casted_call (Callstate ?fd _ _ _) => destruct fd as [f' | ef targs tres cc]; [exact I |] end.
  match goal with TY : type_of_fundef (External _ _ _ _) = _ |- _ =>
    cbn [type_of_fundef] in TY; injection TY as E _ _; subst end.
  unfold casted_call. eapply Bridge.HelperSetters.eval_exprlist_casted; eassumption.
Qed.

(** The initial state is in [casted_call]: [main] has no parameter.  Every program. *)
Lemma initial_casted (cq : Clight.program) s : Clight.initial_state cq s -> casted_call s.
Proof.
  intros I0. inversion I0 as [b f m0 ge0 IM FS FF TY]; subst.
  destruct f as [f | ef targs tres cc]; [exact I |].
  cbn [type_of_fundef] in TY. injection TY as E _ _. subst targs. constructor.
Qed.

(** A value cast to a pointer type is a pointer or a 64-bit word ([Archi.ptr64]). *)
Lemma ptr_val_of_casted x ty a : Cop.val_casted x (Tpointer ty a) -> Bridge.HelperBodies.ptr_val x.
Proof.
  intros H. assert (P : Archi.ptr64 = true) by (with_strategy transparent [Archi.ptr64] reflexivity).
  inversion H; subst; cbn; first [exact I | congruence].
Qed.

(** The third of three cast arguments is cast to the third type. *)
Lemma casted_third a1 a2 x t1 t2 t3 :
  list_forall2 Cop.val_casted (a1 :: a2 :: x :: nil) (t1 :: t2 :: t3 :: nil) -> Cop.val_casted x t3.
Proof.
  intros H.
  repeat match goal with K : list_forall2 _ (_ :: _) (_ :: _) |- _ => inversion K; subst; clear K end.
  assumption.
Qed.

(** THE RUN INVARIANT of [cq]: [state_allowed] at [bridge_allowed cq] and [env_in] (the
    functions that [bridge_check] checks and the calls of their bodies), and [casted_call]. *)
Definition run_inv (cq : Clight.program) (s : Clight.state) : Prop :=
  state_allowed (Clight.globalenv cq) (bridge_allowed cq) env_in s /\ casted_call s.

(** The initial state of a program that passes [bridge_check] at some [R] is in [run_inv].
    Every program and check. *)
Lemma run_inv_initial cq R s : bridge_check cq R = true -> Clight.initial_state cq s -> run_inv cq s.
Proof.
  intros B I0. destruct (bridge_check_sound cq R B) as (Pa & _ & _ & Pm & _). split.
  - refine (state_allowed_initial cq (bridge_allowed cq) env_in s (fun f Af => proj1 (Pa f Af)) _ I0).
    intros b fd Hb Hf. apply Pm. apply Genv.find_def_symbol. exists b. split; [exact Hb |].
    apply Genv.find_funct_ptr_iff. exact Hf.
  - exact (initial_casted cq s I0).
Qed.

(** Every step of [SemK.stepK KT function_entry1] of such a program preserves [run_inv]: a
    Clight step by [SemKLean.state_allowed_steps_or_returns] and [step_casted], a contract step
    since it returns.  Every program, check and table. *)
Lemma run_inv_step cq R KT s t s' : bridge_check cq R = true -> run_inv cq s ->
  SemK.stepK KT function_entry1 (Clight.globalenv cq) s t s' -> run_inv cq s'.
Proof.
  intros B [Z C] H. destruct (bridge_check_sound cq R B) as (Pa & Pe & _ & _ & _). split.
  - exact (Bridge.SemKLean.state_allowed_steps_or_returns _ _ _ _ s t s' Pa Pe
      (Bridge.SemKLean.stepK_steps_or_returns KT _) H Z).
  - destruct H as [s0 t0 s0' _ H | ef targs tres cc vargs k m K t0 v m' _ _];
      [exact (step_casted _ _ _ _ _ H) | exact I].
Qed.

(** At an external call state in [run_inv], the external and its types pass [R] and the
    arguments are cast to the types.  Every program and check. *)
Lemma run_inv_call cq R ef tys ty cc vargs k m : bridge_check cq R = true ->
  run_inv cq (Callstate (External ef tys ty cc) vargs k m) ->
  R ef tys ty cc = true /\ list_forall2 Cop.val_casted vargs tys.
Proof.
  intros B [Z C]. destruct (bridge_check_sound cq R B) as (_ & _ & Pr & _ & _).
  exact (conj (Pr ef tys ty cc (proj1 (proj2 Z))) C).
Qed.

(** * (c1) The table inclusion at WrapOfWrap's table *)

(** The check that admits the externals of wrapOf's field entry: [lean_box_uint32],
    [lean_alloc_ctor], and [lean_ctor_set] with a pointer as third parameter type. *)
Definition wrapof_field_adm (ef : external_function) (tys : list type) (ty : type) (cc : calling_convention) : bool :=
  match ef with
  | EF_external name _ =>
      String.eqb name "lean_box_uint32" || String.eqb name "lean_alloc_ctor" ||
      (String.eqb name "lean_ctor_set" && match tys with _ :: _ :: Tpointer _ _ :: nil => true | _ => false end)
  | _ => false
  end.

(** [kt_lean] has a contract only at [EF_external], the runtime's at its name and
    signature.  Every runtime table and symbol environment. *)
Lemma kt_lean_some T se ef K : Bridge.SemKLean.kt_lean T se ef = Some K ->
  exists name sg, ef = EF_external name sg /\ K = T name sg se.
Proof.
  destruct ef; intros E; unfold Bridge.SemKLean.kt_lean in E; try discriminate E. injection E as <-. do 2 eexists; split; reflexivity.
Qed.

(** Where [kt_lean] has no contract, no table of [SemK.kt_of] has one.  Every runtime table,
    symbol environment and list. *)
Lemma kt_lean_none T se h ef : Bridge.SemKLean.kt_lean T se ef = None -> SemK.kt_of h ef = None.
Proof. destruct ef; intros E; try discriminate E; reflexivity. Qed.

(** A table with no contract outside [EF_external]: the table property behind [kt_lean_none].
    A definition. *)
Definition kt_external (KT : SemK.ktable) : Prop :=
  forall ef, (forall name sg, ef <> EF_external name sg) -> KT ef = None.

(** Every table of [SemK.kt_of] has no contract outside [EF_external].  Every list. *)
Lemma kt_of_external h : kt_external (SemK.kt_of h).
Proof. intros ef N. destruct ef; try reflexivity. exfalso. exact (N _ _ eq_refl). Qed.

(** Where [kt_lean] has no contract, a table with no contract outside [EF_external] has none.
    Every runtime table, symbol environment and such table. *)
Lemma kt_lean_none_K T se KT : kt_external KT ->
  forall ef, Bridge.SemKLean.kt_lean T se ef = None -> KT ef = None.
Proof.
  intros X ef E. apply X. intros name sg ->. unfold Bridge.SemKLean.kt_lean in E. discriminate E.
Qed.

(** The three contracts the record inclusion needs, at every signature: at [lean_box_uint32]
    one with every outcome of [HelperBodies.box_uint32_out], at [lean_alloc_ctor] one with
    every outcome of [alloc_init_sem ctor_spec] at every symbol environment, at
    [lean_ctor_set] one with every outcome of [HelperBodies.ctor_set_out].  A definition;
    [wrapof_field_contracts] and [wrapof_hb_field_contracts] are two tables that meet it. *)
Definition field_contracts (KT : SemK.ktable) : Prop :=
  forall sg,
  (exists K, KT (EF_external "lean_box_uint32"%string sg) = Some K /\
    forall vargs m t v m', Bridge.HelperBodies.box_uint32_out vargs m t v m' -> K vargs m t v m') /\
  (exists K, KT (EF_external "lean_alloc_ctor"%string sg) = Some K /\
    forall se vargs m t v m',
      Bridge.LeanRuntimeContracts.alloc_init_sem Bridge.LeanRuntimeContracts.ctor_spec se vargs m t v m' ->
      K vargs m t v m') /\
  (exists K, KT (EF_external "lean_ctor_set"%string sg) = Some K /\
    forall vargs m t v m', Bridge.HelperBodies.ctor_set_out vargs m t v m' -> K vargs m t v m').

(** A table that keeps every contract of a table meeting [field_contracts] meets it.  Every two
    tables. *)
Lemma field_contracts_incl KT1 KT2 : (forall ef K, KT1 ef = Some K -> KT2 ef = Some K) ->
  field_contracts KT1 -> field_contracts KT2.
Proof.
  intros I FC sg. destruct (FC sg) as ((K1 & G1 & I1) & (K2 & G2 & I2) & (K3 & G3 & I3)).
  split; [| split].
  - exists K1. split; [exact (I _ _ G1) | exact I1].
  - exists K2. split; [exact (I _ _ G2) | exact I2].
  - exists K3. split; [exact (I _ _ G3) | exact I3].
Qed.

(** [HelperAlloc.helper_record_table] has no outcome at a name outside its seven. *)
Local Ltac helper_none A :=
  unfold Bridge.HelperAlloc.helper_record_table, Bridge.HelperAlloc.table_entry in A;
  cbn [String.eqb Ascii.eqb Bool.eqb] in A; exfalso; exact A.

(** The oracle's answer at a name of its chain that is not one of [uint_functions], at the
    signature of the entry (at any other signature it has none). *)
Local Ltac oracle_at A :=
  unfold Bridge.HelperAlloc.answer_out, Bridge.LeanRuntimeContracts.contract_answer,
    Bridge.LeanRuntimeContracts.uint_answer in A;
  match type of A with context [Bridge.LeanRuntimeContracts.uint_function_of ?n] =>
    let U := fresh "U" in
    assert (U : Bridge.LeanRuntimeContracts.uint_function_of n = None) by reflexivity;
    rewrite U in A; clear U end;
  unfold Bridge.LeanRuntimeContracts.oracle_entry in A; cbn [String.eqb Ascii.eqb Bool.eqb] in A;
  match type of A with context [signature_eq ?a ?b] =>
    destruct (signature_eq a b); [cbv beta iota in A | cbn in A; discriminate A] end.

(** (c1) THE TABLE INCLUSION, restricted to [wrapof_field_adm]: at an admitted external with
    arguments cast to its parameter types, every outcome of [HelperAlloc.record_table]'s
    contract is an outcome of the contract that a table [KT] meeting [field_contracts] gives the
    external.  At [lean_box_uint32] the oracle's [box_uint32_result] is
    [HelperBodies.box_uint32_out]; at [lean_alloc_ctor] its [answer_alloc_init ctor_spec] is
    [alloc_init_sem ctor_spec] (whose symbol environment is not used); at [lean_ctor_set] its
    [answer_ctor_set] is [HelperBodies.ctor_set_out] at a third argument cast to a pointer
    type ([ptr_val]); the helper table has no entry at the three names.  Every module list,
    helper relation, semantics and symbol environment; every table meeting
    [field_contracts]. *)
Lemma record_incl_K KT inits init_run mark_run io_error sem se name sg tys ty cc vargs m t v m' :
  field_contracts KT ->
  wrapof_field_adm (EF_external name sg) tys ty cc = true -> list_forall2 Cop.val_casted vargs tys ->
  Bridge.HelperAlloc.record_table inits init_run mark_run io_error sem name sg se vargs m t v m' ->
  exists K, KT (EF_external name sg) = Some K /\ K vargs m t v m'.
Proof.
  intros FC AD VC A. cbn [wrapof_field_adm] in AD.
  destruct (FC sg) as ((K1 & G1 & I1) & (K2 & G2 & I2) & (K3 & G3 & I3)).
  destruct (String.eqb name "lean_box_uint32") eqn:E1.
  { apply String.eqb_eq in E1. subst name. exists K1; split; [exact G1 |]. apply I1.
    destruct A as [A | A]; [| helper_none A].
    oracle_at A.
    destruct (Bridge.LeanRuntimeContracts.answer_readonly_inv _ _ _ _ _ _ A) as (R & -> & ->).
    unfold Bridge.LeanRuntimeContracts.box_uint32_result in R.
    destruct vargs as [| [| n | ? | ? | ? | ? ?] [|]]; cbv beta iota in R; try discriminate R.
    injection R as <-. exists n. repeat split. }
  destruct (String.eqb name "lean_alloc_ctor") eqn:E2.
  { apply String.eqb_eq in E2. subst name. exists K2; split; [exact G2 |]. apply (I2 se).
    destruct A as [A | A]; [| helper_none A].
    oracle_at A.
    destruct (Bridge.LeanRuntimeContracts.answer_alloc_init_inv _ _ _ _ _ _ A)
      as (sz & l & m1 & b & SP & AL & ST & -> & ->).
    eapply Bridge.LeanRuntimeContracts.alloc_init_sem_intro; eassumption. }
  destruct (String.eqb name "lean_ctor_set") eqn:E3.
  2: { rewrite ?E1, ?E2, ?E3 in AD. cbn [orb andb] in AD. discriminate AD. }
  apply String.eqb_eq in E3. subst name. rewrite ?E1, ?E2, ?String.eqb_refl in AD. cbn [orb andb] in AD.
  destruct tys as [| t1 [| t2 [| [] [|]]]]; cbv beta iota in AD; try discriminate AD.
  exists K3; split; [exact G3 |]. apply I3.
  destruct A as [A | A]; [| helper_none A].
  oracle_at A.
  unfold Bridge.LeanRuntimeContracts.answer_ctor_set in A.
  destruct vargs as [| [| ? | ? | ? | ? | b o] [| [| i | ? | ? | ? | ? ?] [| x [|]]]];
    cbv beta iota in A; try discriminate A.
  destruct (Senv.block_is_volatile se b); cbv beta iota in A; [discriminate A |].
  rewrite Bridge.ClightExec.storev_x_eq in A.
  match type of A with context [Mem.storev ?c ?mm ?ad ?xx] =>
    destruct (Mem.storev c mm ad xx) as [m2 |] eqn:SV end;
    cbv beta iota in A; [| discriminate A].
  injection A as <- <- <-.
  exists b, o, i, x. split; [reflexivity |]. split; [exact (ptr_val_of_casted _ _ _ (casted_third _ _ _ _ _ _ VC)) |].
  split; [exact SV |]. split; reflexivity.
Qed.

(** Every table of SemKCallChain's family [field_h] meets [field_contracts]: its contracts at the
    three names are the three ([HelperCtor.alloc_init_se] moves [alloc_init_sem] to its symbol
    environment; [SemK.kt_of] reads names only, so the identifiers do not matter).  Every
    identifiers and symbol environment. *)
Lemma field_h_field_contracts bu ac cs cg ub se :
  field_contracts (SemK.kt_of (Bridge.SemKCallChain.field_h bu ac cs cg ub se)).
Proof.
  intros sg. split; [| split].
  - eexists; split; [reflexivity |]. intros vargs m t v m' H. exact H.
  - eexists; split; [reflexivity |]. intros se' vargs m t v m' A.
    exact (Bridge.HelperCtor.alloc_init_se _ _ _ _ _ _ _ _ A).
  - eexists; split; [reflexivity |]. intros vargs m t v m' H. exact H.
Qed.

(** [SemKWrapOf.wrapof_h]'s table meets [field_contracts]: the member of the family at
    WrapOfWrap's identifiers ([SemKCallChain.wrapof_h_field], [field_h_field_contracts]).
    One table. *)
Lemma wrapof_field_contracts : field_contracts (SemK.kt_of Bridge.SemKWrapOf.wrapof_h).
Proof. rewrite Bridge.SemKCallChain.wrapof_h_field. exact (field_h_field_contracts _ _ _ _ _ _). Qed.

(** The second table [SemKWrapOf.wrapof_hb] meets [field_contracts]: it keeps every contract
    of [wrapof_h] ([SemKWrapOf.kt_of_app_some]).  One table. *)
Lemma wrapof_hb_field_contracts : field_contracts (SemK.kt_of Bridge.SemKWrapOf.wrapof_hb).
Proof.
  exact (field_contracts_incl _ _ (fun ef K => Bridge.SemKWrapOf.kt_of_app_some _ _ ef K)
    wrapof_field_contracts).
Qed.

(** CallChainWrap's table [SemKCallChain.callchain_h] meets [field_contracts]: the member of
    the family at the identifiers of ccomp's export of CallChainWrap.c
    ([field_h_field_contracts]).  One table. *)
Corollary callchain_field_contracts : field_contracts (SemK.kt_of Bridge.SemKCallChain.callchain_h).
Proof. exact (field_h_field_contracts _ _ _ _ _ _). Qed.

(** (c1) at [SemKWrapOf.wrapof_h]: [record_incl_K] at [wrapof_field_contracts].  Every module
    list, helper relation, semantics and symbol environment; one table. *)
Corollary wrapof_record_incl inits init_run mark_run io_error sem se name sg tys ty cc vargs m t v m' :
  wrapof_field_adm (EF_external name sg) tys ty cc = true -> list_forall2 Cop.val_casted vargs tys ->
  Bridge.HelperAlloc.record_table inits init_run mark_run io_error sem name sg se vargs m t v m' ->
  exists K, SemK.kt_of Bridge.SemKWrapOf.wrapof_h (EF_external name sg) = Some K /\ K vargs m t v m'.
Proof. exact (record_incl_K _ inits init_run mark_run io_error sem se name sg tys ty cc vargs m t v m' wrapof_field_contracts). Qed.

(** * (c2) The first link: T3 in the table's contracts *)

Section FRONT_K.

Variables BOK XOK : external_function -> Prop.
Variables p q : Clight.program.
Variable S : ident -> bool.
Variables KT1 KT2 : SemK.ktable.
Variable Inv : Clight.state -> Prop.

Hypothesis CENV : prog_comp_env q = prog_comp_env p.
Hypothesis KN : forall ef, KT1 ef = None -> KT2 ef = None.
Hypothesis KINJ : forall ef K, KT2 ef = Some K -> Bridge.SemKSimpl.k_inject K.
Hypothesis KINC : forall ef targs tres cc vargs k m K1 t v m',
  Inv (Callstate (External ef targs tres cc) vargs k m) -> KT1 ef = Some K1 -> K1 vargs m t v m' ->
  exists K2, KT2 ef = Some K2 /\ K2 vargs m t v m'.
Hypothesis ADB : forall ef, BOK ef -> Transport.ext_sim BOK XOK p q S ef.
Hypothesis ADX : forall ef, XOK ef -> KT1 ef = None -> Transport.ext_sim BOK XOK p q S ef.
Hypothesis Inv_init : forall s, Clight.initial_state p s -> Inv s.
Hypothesis Inv_step : forall s t s', Inv s ->
  SemK.stepK KT1 function_entry1 (Clight.globalenv p) s t s' -> Inv s'.
Hypothesis S_def : forall id g, S id = true -> (prog_defmap p) ! id = Some g -> (prog_defmap q) ! id = Some g.
Hypothesis S_fun : forall id f, S id = true -> (prog_defmap p) ! id = Some (Gfun (Internal f)) ->
  Transport.fun_ok BOK S f.
Hypothesis S_ext : forall id ef targs tres cc, S id = true ->
  (prog_defmap p) ! id = Some (Gfun (External ef targs tres cc)) -> XOK ef.
Hypothesis S_var : forall id v x o, S id = true -> (prog_defmap p) ! id = Some (Gvar v) ->
  In (Init_addrof x o) (gvar_init v) -> S x = true.
Hypothesis MAIN : prog_main q = prog_main p.
Hypothesis S_main : S (prog_main p) = true.

(** A state related to a state with no contract call in [KT1] has none in [KT2] ([KN]). *)
Lemma kfree_match s ts : Transport.match_states BOK XOK p q S s ts -> SemK.kfree KT1 s -> SemK.kfree KT2 ts.
Proof.
  intros MS KF ef targs tres cc vargs k m E. subst ts. inversion MS; subst. apply KN.
  exact (KF _ _ _ _ _ _ _ eq_refl).
Qed.

(** A related state with no contract call in [KT1] runs, if any, a builtin that meets
    [Transport.ext_sim] ([ADB], the builtin meets [BOK] by the match) or calls an external
    that does ([ADX]). *)
Lemma ax_match s ts : Transport.match_states BOK XOK p q S s ts -> SemK.kfree KT1 s ->
  Globals.ax (Transport.ext_sim BOK XOK p q S) s.
Proof.
  intros MS KF. revert KF.
  destruct MS as [j f st k e le m tk te tle tm GM MI NB EM TM OK OKF MC
    | j fd vargs k m tvargs tk tm e GM MI NB FD VL MC CC | j v k m tv tk tm e GM MI NB VI MC]; intros KF.
  - destruct st; try exact I. exact (ADB _ (proj1 OK)).
  - destruct fd as [f | ef targs tres cc]; [exact I |]. exact (ADX _ FD (KF _ _ _ _ _ _ _ eq_refl)).
  - exact I.
Qed.

(** A step of [p] in [KT1] from a state in [Inv] related to a state of [q] is a step of [q]
    in [KT2] to a related state: a Clight step by [Transport.step_adm], a contract step by
    [KINC] and [KINJ] (the new injection by [Transport.gmatch_new] and the separation). *)
Lemma stepK_match s ts : Transport.match_states BOK XOK p q S s ts -> Inv s ->
  forall t s', SemK.stepK KT1 function_entry1 (Clight.globalenv p) s t s' ->
  exists ts', SemK.stepK KT2 function_entry1 (Clight.globalenv q) ts t ts' /\
    Transport.match_states BOK XOK p q S s' ts'.
Proof.
  intros MS IV t s' H. revert MS IV.
  destruct H as [s0 t0 s0' KF H | ef targs tres cc vargs k m K1 t0 v m' E1 C1]; intros MS IV.
  - destruct (Transport.step_adm BOK XOK p q S CENV s0 ts MS t0 s0' H (ax_match _ _ MS KF)) as (ts' & ST & MS').
    exists ts'. split; [| exact MS']. apply SemK.stepK_clight; [exact (kfree_match _ _ MS KF) | exact ST].
  - destruct (KINC ef targs tres cc vargs k m K1 t0 v m' IV E1 C1) as (K2 & E2 & C2).
    inversion MS as [| j fd vargs0 k0 m0 tvargs tk tm e GM MI NB FD VL MC CC |]; subst.
    destruct (KINJ ef K2 E2 _ _ _ _ _ _ _ _ C2 MI VL) as (j' & tv & tm' & C2' & VI & MI' & UN & _ & INC & SEP).
    eexists; split; [eapply SemK.stepK_contract; [exact E2 | exact C2'] |].
    eapply Transport.ms_return.
    + eapply Transport.gmatch_new; [eassumption | eassumption | exact INC |].
      intros b b' d N J. exact (proj1 (SEP b b' d N J)).
    + exact MI'.
    + eapply Ple_trans; [eassumption | exact (Mem.unchanged_on_nextblock _ _ _ UN)].
    + exact VI.
    + eapply Transport.match_cont_incr; eassumption.
Qed.

(** Every [n]-step run of [p] in [KT1] from a state in [Inv] related to a state of [q] is an
    [n]-step run of [q] in [KT2] with the same trace, between related states. *)
Lemma starN_K : forall n s t s', Smallstep.starN (SemK.stepK KT1 function_entry1) (Clight.globalenv p) n s t s' ->
  forall ts, Transport.match_states BOK XOK p q S s ts -> Inv s ->
  exists ts', Smallstep.starN (SemK.stepK KT2 function_entry1) (Clight.globalenv q) n ts t ts' /\
    Transport.match_states BOK XOK p q S s' ts'.
Proof.
  induction 1 as [s | n s t t1 s' t2 s'' ST R IH E]; intros ts MS IV.
  - exists ts. split; [apply Smallstep.starN_refl | exact MS].
  - destruct (stepK_match s ts MS IV t1 s' ST) as (ts1 & ST1 & MS1).
    destruct (IH ts1 MS1 (Inv_step s t1 s' IV ST)) as (ts2 & R2 & MS2).
    exists ts2. split; [eapply Smallstep.starN_step; [exact ST1 | exact R2 | exact E] | exact MS2].
Qed.

(** (c2) THE FIRST LINK, T3 IN THE TABLE'S CONTRACTS: every terminating run of [p] in
    [SemK.sem_K KT1 function_entry1] is a run of [q] in [SemK.sem_K KT2 function_entry1] with
    the same number of steps, the same trace and the same word.  Every [p], [q], [S], flags,
    pair of tables and invariant that meet the section's hypotheses. *)
Theorem run_transport_K : forall n s0 t s1 r,
  (exists tm0, Genv.init_mem q = Some tm0) ->
  Clight.initial_state p s0 -> Smallstep.starN (SemK.stepK KT1 function_entry1) (Clight.globalenv p) n s0 t s1 ->
  Clight.final_state s1 r ->
  exists ts0 ts1, Clight.initial_state q ts0 /\
    Smallstep.starN (SemK.stepK KT2 function_entry1) (Clight.globalenv q) n ts0 t ts1 /\ Clight.final_state ts1 r.
Proof.
  intros n s0 t s1 r [tm0 TIM] I0 R F.
  assert (IM : exists ts0, Clight.initial_state q ts0 /\ Transport.match_states BOK XOK p q S s0 ts0)
    by (eapply Transport.initial_match; eassumption).
  destruct IM as (ts0 & TI & MS).
  destruct (starN_K _ _ _ _ R ts0 MS (Inv_init s0 I0)) as (ts1 & R1 & MS1).
  exists ts0, ts1. split; [exact TI |]. split; [exact R1 |]. eapply Transport.final_match; eassumption.
Qed.

(** [run_transport_K] at [lean_terminates]. *)
Corollary terminates_transport_K : (exists tm0, Genv.init_mem q = Some tm0) -> forall t r,
  lean_terminates (SemK.sem_K KT1 function_entry1 p) t r -> lean_terminates (SemK.sem_K KT2 function_entry1 q) t r.
Proof.
  intros TM t r [s0 s1 n I0 R F].
  destruct (run_transport_K n s0 t s1 r TM I0 R F) as (ts0 & ts1 & TI & R1 & F1).
  exact (@Lean_terminates (SemK.sem_K KT2 function_entry1 q) t r ts0 ts1 n TI R1 F1).
Qed.

(** EVERY PROGRAM PAIR, PAIR OF TABLES AND INVARIANT MEETING THE SECTION'S HYPOTHESES, K4'S
    FORM AT THE FIRST LINK: the project's simulation record
    [lean_forward_simulation] from [p] in [SemK.sem_K KT1 function_entry1] to [q] in
    [SemK.sem_K KT2 function_entry1], when every initial state of [p] gives [q] an initial
    memory (the premise; [initial_init_mem] proves it at [p = q]).  Lock step: index [unit],
    the empty order, match [Transport.match_states] together with [Inv]; the initial states
    by [Transport.initial_match], the final states by [Transport.final_match], each step of
    [p] by one step of [q] ([stepK_match]). *)
Theorem sim_transport_K :
  (forall s0, Clight.initial_state p s0 -> exists tm0, Genv.init_mem q = Some tm0) ->
  lean_forward_simulation (SemK.sem_K KT1 function_entry1 p) (SemK.sem_K KT2 function_entry1 q).
Proof.
  intros TM.
  apply (@Lean_forward_simulation (SemK.sem_K KT1 function_entry1 p) (SemK.sem_K KT2 function_entry1 q)
    unit (fun _ _ => False)
    (fun (_ : unit) (s ts : Clight.state) => Transport.match_states BOK XOK p q S s ts /\ Inv s)).
  - intros i. constructor. intros j F. exact (False_ind _ F).
  - intros s0 I0. change (Clight.initial_state p s0) in I0. destruct (TM s0 I0) as [tm0 TIM].
    assert (IM : exists ts0, Clight.initial_state q ts0 /\ Transport.match_states BOK XOK p q S s0 ts0)
      by (eapply Transport.initial_match; eassumption).
    destruct IM as (ts0 & TI & MS). exists tt, ts0. cbv beta.
    split; [exact TI | split; [exact MS | exact (Inv_init s0 I0)]].
  - intros i s ts r M F. cbv beta in M. destruct M as [MS _].
    change (Clight.final_state s r) in F. change (Clight.final_state ts r).
    eapply Transport.final_match; eassumption.
  - intros i s s' ts t H M. cbv beta in M. destruct M as [MS IV].
    change (SemK.stepK KT1 function_entry1 (Clight.globalenv p) s t s') in H.
    destruct (stepK_match s ts MS IV t s' H) as (ts' & ST & MS').
    exists tt, ts', 1%nat. split.
    + change (Smallstep.starN (SemK.stepK KT2 function_entry1) (Clight.globalenv q) 1 ts t ts').
      eapply Smallstep.starN_step; [exact ST | apply Smallstep.starN_refl | symmetry; apply E0_right].
    + split; [left; exact (le_n 1) |]. cbv beta. split; [exact MS' | exact (Inv_step s t s' IV H)].
Qed.

End FRONT_K.

(** * The instance at wrapOf's field entry *)

(** (c1) AND THE FIRST LINK AT WRAPOF'S FIELD ENTRY, WRAPOFWRAP'S TABLE: at every word [x]
    and every translation [cq] of wrapOf's field entry at [x], every terminating run of [cq] in
    [SemK.sem_K (kt_lean (record_table ..) (Clight.globalenv cq)) function_entry1] (every
    module list, helper relation and semantics) is a run of [cq] in [SemK.sem_K (SemK.kt_of
    SemKWrapOf.wrapof_h) function_entry1] with the same trace and word.
    [terminates_transport_K] at [p = q = cq], [S] every name, flags [fun _ => True], [KT1 =
    kt_lean (record_table ..) (Clight.globalenv cq)], [KT2 = kt_of wrapof_h], [Inv = run_inv
    cq]: [KN] by [kt_lean_none], [KINJ] by [SemKWrapOf.wrapof_inject], [KINC] by
    [run_inv_call] and [wrapof_record_incl] ([bridge_check cq wrapof_field_adm] by evaluation),
    [ADB] and [ADX] by [SetterInject.ext_sim_self] (no volatile definition, by evaluation) at
    the premises [SetterInject.es_inject external_functions_sem] and [es_inject
    inline_assembly_sem] (in place of CompCert's axioms; satisfiable:
    [SetterInject.es_inject_exists]).  One program, every word and run. *)
Theorem wrapof_runs_h x inits init_run mark_run io_error sem cq :
  Bridge.SetterInject.es_inject external_functions_sem -> Bridge.SetterInject.es_inject inline_assembly_sem ->
  program_of_lean (LZero L.BridgeWrapOf_wrapOfInput L.BridgeShortPath_entryIdentifier
    (L.BridgeWrapOf_wrapOfFieldMain x)) = OK cq ->
  forall t r,
  lean_terminates (SemK.sem_K (Bridge.SemKLean.kt_lean (Bridge.HelperAlloc.record_table inits init_run mark_run
    io_error sem) (Clight.globalenv cq)) function_entry1 cq) t r ->
  lean_terminates (SemK.sem_K (SemK.kt_of Bridge.SemKWrapOf.wrapof_h) function_entry1 cq) t r.
Proof.
  intros EXT ASM Q t r T.
  assert (C : exists ce, build_composite_env (list_of_lean composite_of_lean
    (L.LeanCodegen_CompCert_V318_Clight_ProgramInput_compositeTypes L.BridgeWrapOf_wrapOfInput)) = OK ce)
    by Bridge.KeepOpt.composite_env_exists.
  assert (B : bridge_check cq wrapof_field_adm = true).
  { destruct (Bridge.KeepOpt.checked_program _ C) as [cp P].
    refine (Bridge.EntryCheck.entry_bridge_check (Bridge.KeepOpt.checked_of _ C) cp _
      L.BridgeShortPath_entryIdentifier (L.BridgeWrapOf_wrapOfFieldMain x) cq P _ Q).
    unfold Bridge.EntryCheck.entry_check. rewrite <- Bridge.EntryCheck.entry_check_at_erase.
    with_strategy transparent [Archi.ptr64] lazy. reflexivity. }
  assert (NV : forallb globdef_not_volatile (Ctypes.prog_defs cq) = true).
  { destruct (program_of_lean_fields _ cq Q) as (_ & D & _).
    cbn [AST.prog_defs Ctypes.program_of_program] in D. rewrite D.
    with_strategy transparent [Archi.ptr64] lazy. reflexivity. }
  assert (TM : exists tm0, Genv.init_mem cq = Some tm0).
  { destruct T as [s0 s1 n I0 _ _]. change (Clight.initial_state cq s0) in I0.
    inversion I0 as [b f m0 ge0 IM _ _ _]. exists m0. exact IM. }
  assert (KINC : forall ef targs tres cc vargs k m K1 t v m',
    run_inv cq (Callstate (External ef targs tres cc) vargs k m) ->
    Bridge.SemKLean.kt_lean (Bridge.HelperAlloc.record_table inits init_run mark_run io_error sem)
      (Clight.globalenv cq) ef = Some K1 -> K1 vargs m t v m' ->
    exists K2, SemK.kt_of Bridge.SemKWrapOf.wrapof_h ef = Some K2 /\ K2 vargs m t v m').
  { intros ef targs tres cc vargs k m K1 t' v m' IV E1 C1.
    destruct (kt_lean_some _ _ _ _ E1) as (name & sg & -> & ->).
    destruct (run_inv_call cq wrapof_field_adm _ _ _ _ _ _ _ B IV) as (AD & VC).
    eapply wrapof_record_incl; eassumption. }
  eapply (terminates_transport_K (fun _ => True) (fun _ => True) cq cq (fun _ => true)
    (Bridge.SemKLean.kt_lean (Bridge.HelperAlloc.record_table inits init_run mark_run io_error sem) (Clight.globalenv cq))
    (SemK.kt_of Bridge.SemKWrapOf.wrapof_h) (run_inv cq)).
  all: first
    [ exact T | exact TM | exact KINC | exact eq_refl
    | exact (kt_lean_none _ _ _) | exact Bridge.SemKWrapOf.wrapof_inject
    | exact (fun ef _ => Bridge.SetterInject.ext_sim_self _ _ cq EXT ASM NV ef)
    | exact (fun ef _ _ => Bridge.SetterInject.ext_sim_self _ _ cq EXT ASM NV ef)
    | exact (fun s I0 => run_inv_initial cq wrapof_field_adm s B I0)
    | exact (fun s t' s' IV H => run_inv_step cq wrapof_field_adm _ s t' s' B IV H)
    | exact (fun _ _ _ D => D) | exact (fun _ f _ _ => Bridge.SetterStart.fun_ok_all f)
    | exact (fun _ _ _ _ _ _ _ => I) | exact (fun _ _ _ _ _ _ _ => eq_refl) ].
Qed.

(** [SemKLean.wrapof_field_terminates_K] AT WRAPOFWRAP'S TABLE, every word [x]: the
    translation [cq] of wrapOf's field entry terminates with [x] in [SemK.sem_K (SemK.kt_of
    SemKWrapOf.wrapof_h) function_entry1 cq], from [Box FieldRunsOfRules] and the two
    [SetterInject.es_inject] premises of [wrapof_runs_h] (the statement names no runtime
    table, the proof takes [record_table] at the empty module list and empty relations).  One
    program, every word. *)
Corollary wrapof_field_terminates_h x :
  Bridge.SetterInject.es_inject external_functions_sem -> Bridge.SetterInject.es_inject inline_assembly_sem ->
  Box L.BridgeWrapOf_FieldRunsOfRules ->
  exists cq, program_of_lean (LZero L.BridgeWrapOf_wrapOfInput L.BridgeShortPath_entryIdentifier
    (L.BridgeWrapOf_wrapOfFieldMain x)) = OK cq /\
  lean_terminates (SemK.sem_K (SemK.kt_of Bridge.SemKWrapOf.wrapof_h) function_entry1 cq) E0
    (Bridge.Expr.uint32_of_lean x).
Proof.
  intros EXT ASM F.
  pose (z := fun (_ : string) (_ : signature) (_ : Senv.t) (_ : list val) (_ : mem) (_ : trace) (_ : val) (_ : mem) => False).
  destruct (Bridge.SemKLean.wrapof_field_terminates_K x nil (fun _ _ _ _ => False) (fun _ _ _ => False)
    (fun _ _ => False) z F) as (cq & Q & T).
  exact (ex_intro _ cq (conj Q (wrapof_runs_h x _ _ _ _ _ cq EXT ASM Q _ _ T))).
Qed.

(** * K4 at the translation itself *)

(** EVERY PROGRAM AND STATE: an initial state of a program comes with an initial memory of it
    (the premise of [sim_transport_K] at [p = q]). *)
Lemma initial_init_mem (u : Clight.program) s0 :
  Clight.initial_state u s0 -> exists m0, Genv.init_mem u = Some m0.
Proof. intros I0. inversion I0 as [b f m0 ge0 IM _ _ _]. exists m0. exact IM. Qed.

(** EVERY TABLE MEETING K40'S [kt_external], [kt_inject] AND [field_contracts], AT AN UNCHANGED
    PROGRAM (K4's simulation at [q1 = cq]): at every program [cq] that passes [bridge_check] at
    [wrapof_field_adm] and has no volatile global, and every table [KT] with no contract
    outside [EF_external] ([kt_external]), whose contracts inject ([SemKWrapOf.kt_inject]) and
    that has the three contracts of [field_contracts] (K40's fourth property [kt_silent] is not
    needed: the simulation keeps the trace), under M6 ([SetterInject.es_inject
    external_functions_sem] and [es_inject inline_assembly_sem]), [lean_forward_simulation]
    from [cq] in [SemK.sem_K (kt_lean (record_table ..) (Clight.globalenv cq))
    function_entry1] to the same [cq] in [SemK.sem_K KT function_entry1].  [sim_transport_K]
    at [p = q = cq] with the premises of SemKExport's [field_runs_K] ([KINC] by
    [run_inv_call] and [record_incl_K]; [ADB], [ADX] by [SetterInject.ext_sim_self]) and the
    initial memory by [initial_init_mem].  Every module list, helper relation and semantics. *)
Theorem field_sim_K KT inits init_run mark_run io_error sem cq :
  kt_external KT -> Bridge.SemKWrapOf.kt_inject KT -> field_contracts KT ->
  Bridge.SetterInject.es_inject external_functions_sem -> Bridge.SetterInject.es_inject inline_assembly_sem ->
  bridge_check cq wrapof_field_adm = true ->
  forallb globdef_not_volatile (Ctypes.prog_defs cq) = true ->
  lean_forward_simulation (SemK.sem_K (Bridge.SemKLean.kt_lean (Bridge.HelperAlloc.record_table inits init_run
    mark_run io_error sem) (Clight.globalenv cq)) function_entry1 cq) (SemK.sem_K KT function_entry1 cq).
Proof.
  intros KX KI FC EXT ASM B NV.
  assert (KINC : forall ef targs tres cc vargs k m K1 t v m',
    run_inv cq (Callstate (External ef targs tres cc) vargs k m) ->
    Bridge.SemKLean.kt_lean (Bridge.HelperAlloc.record_table inits init_run mark_run io_error sem)
      (Clight.globalenv cq) ef = Some K1 -> K1 vargs m t v m' ->
    exists K2, KT ef = Some K2 /\ K2 vargs m t v m').
  { intros ef targs tres cc vargs k m K1 t' v m' IV E1 C1.
    destruct (kt_lean_some _ _ _ _ E1) as (name & sg & -> & ->).
    destruct (run_inv_call cq wrapof_field_adm _ _ _ _ _ _ _ B IV) as (AD & VC).
    eapply record_incl_K; eassumption. }
  eapply (sim_transport_K (fun _ => True) (fun _ => True) cq cq (fun _ => true)
    (Bridge.SemKLean.kt_lean (Bridge.HelperAlloc.record_table inits init_run mark_run io_error sem) (Clight.globalenv cq))
    KT (run_inv cq)).
  all: first
    [ exact (initial_init_mem cq) | exact KINC | exact eq_refl
    | exact (kt_lean_none_K _ _ _ KX) | exact KI
    | exact (fun ef _ => Bridge.SetterInject.ext_sim_self _ _ cq EXT ASM NV ef)
    | exact (fun ef _ _ => Bridge.SetterInject.ext_sim_self _ _ cq EXT ASM NV ef)
    | exact (fun s I0 => run_inv_initial cq wrapof_field_adm s B I0)
    | exact (fun s t' s' IV H => run_inv_step cq wrapof_field_adm _ s t' s' B IV H)
    | exact (fun _ _ _ D => D) | exact (fun _ f _ _ => Bridge.SetterStart.fun_ok_all f)
    | exact (fun _ _ _ _ _ _ _ => I) | exact (fun _ _ _ _ _ _ _ => eq_refl) ].
Qed.

(** EVERY TABLE MEETING K40'S THREE PROPERTIES OF [field_sim_K], AT AN UNCHANGED PROGRAM (K4,
    SemKLean's [lean_ccomp_K], at [q1 = cq]): at every Lean entry [LZero i x main] whose
    translation [cq] passes the two checks of [field_sim_K], under M6, [lean_ccomp_K i x main
    (record_table ..) KT cq] holds: [field_sim_K] at the translation (unique, as in
    [SemKLean.lean_ccomp_K_self]).  The translation against itself with the table changed,
    not ccomp's export (there the main call in simulation form is OPEN; SemKExport.v, last
    section).  Every entry, module list, helper relation and semantics. *)
Corollary field_ccomp_K KT i x main inits init_run mark_run io_error sem cq :
  kt_external KT -> Bridge.SemKWrapOf.kt_inject KT -> field_contracts KT ->
  Bridge.SetterInject.es_inject external_functions_sem -> Bridge.SetterInject.es_inject inline_assembly_sem ->
  program_of_lean (LZero i x main) = OK cq ->
  bridge_check cq wrapof_field_adm = true ->
  forallb globdef_not_volatile (Ctypes.prog_defs cq) = true ->
  Bridge.SemKLean.lean_ccomp_K i x main (Bridge.HelperAlloc.record_table inits init_run mark_run io_error sem) KT cq.
Proof.
  intros KX KI FC EXT ASM P B NV cq' P'. rewrite P in P'. injection P' as E. subst cq'.
  exact (field_sim_K KT inits init_run mark_run io_error sem cq KX KI FC EXT ASM B NV).
Qed.

