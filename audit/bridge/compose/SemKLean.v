(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** * The Lean run in the table's contracts ([SemK.sem_K]), and what stands between it and [SemK.route_K]

    [SemK.route_K] gives the assembly of every compilation of a program [p] as a simulation of
    [SemK.sem_K KT function_entry2 q] (Clight at [function_entry2], a call of an external with
    a contract [K = KT ef] returning by [K]).  [route_K] is not a completed route: it is one
    only when its internalization premise at a real program (SemKWrapOf.v's
    [wrapof_internalized_K], Qed) and the connection of the Lean run to [sem_K] (this
    file, with the step (b) proved in SemKSimpl.v (and at WrapOfWrap's table in SemKWrapOf.v)
    and the step (c) below open) are both proved.  This file proves the Lean side, uses (b)
    and states (c) as a definition, at every program and every table whose contracts are a
    runtime's ([kt_lean T se]: the contract of [EF_external name sg] is
    [T name sg se], the contract that [ContractEntry.contract_runtime T se] runs).

    - (a) THE STAR LIFTING, generalized over the step relation (proved).
      [step_lean_matched p r st cp S] is Layout.v's [step1_lean_matched] with [step1] replaced
      by a step relation [st] ([step1_lean_matched p r cp S] is [step_lean_matched p r step1 cp
      S] by definition).  [star_lean_of_calls_at] is Layout.v's [star_step1_lean_of_calls],
      [lean_terminates_of_calls_at] ShortPath.v's [lean_clight_terminates_of_calls] and
      [main_runs_terminates_at] ShortPath.v's [main_runs_terminates], each at every [st] that
      contains [step1] at the states of [step1_fragment] and whose steps are [step1] steps or
      returns from an external call state ([steps_or_returns]).  The three originals are these
      at [st := step1] (Layout.v and ShortPath.v are left unchanged: a change there
      recompiles most of compose/run.sh).
    - [kt_lean T se], [stepK_lean_matched_table]: at [SemK.stepK (kt_lean T (globalenv cp)) fe],
      every Lean step at [contract_runtime T (globalenv cp)] from an external call state is a
      contract step ([SemK.stepK_contract]), with no premise: no [table_allows], no record.
    - [main_runs_terminates_lean]: THE LEAN RUN IN THE TABLE'S CONTRACTS, every zero-parameter
      [main] and every table [T]: from [bridge_check] and the imported [MainRunsAt] at
      [contract_runtime T], the translation [cq] terminates in [SemK.sem_K (kt_lean T
      (globalenv cq)) function_entry1 cq].  No runtime record, no [Rc], no premise at the
      externals.  [wrapof_field_terminates_K]: its instance at wrapOf's field entry (one
      program, every word), from [Box FieldRunsOfRules] only.
    - [field_terminates_K]: [main_runs_terminates_lean] at every
      zero-parameter [main] whose translations pass [bridge_check] and have no volatile
      global, at the runtime's table [record_table ..], from the bound statement of the three
      rules alone; [wrapof_field_terminates_K] and SemKExport's [callchain_field_terminates_K]
      are its instances.  [field_export_behaves_back]:
      [lean_asm_behaves_back] at a table [kt_of h] and a program [p] whose helpers of
      [ext_table E2 h] are external, [E2] SimplLocals' output of [p];
      [wrapof_export_behaves_on_back] and SemKExport's [callchain_export_behaves_back_on]
      are its instances.
    - (b) SimplLocals in the table's contracts, proved in SemKSimpl.v: [SemKSimpl.simpl_K KT],
      CompCert's [SimplLocalsproof.transf_program_correct] shape at [sem_K] ([function_entry1]
      to [function_entry2]), holds at every table whose contracts inject
      ([SemKSimpl.simpl_K_inject], with CompCert's SimplLocals proof; [SemKSimpl.k_inject] is
      the clause [ec_mem_inject] of CompCert's [extcall_properties]), so at the five
      contracts of WrapOfWrap's table ([SemKWrapOf.wrapof_simpl_K]).
    - (c) OPEN, the front-end comparison in the table's contracts: [lean_ccomp_K], the
      project's record [lean_forward_simulation] from [sem_K (kt_lean T (globalenv cq))
      function_entry1 cq] to [sem_K KT function_entry1 q1] at every translation [cq] (the
      comparison; both sides take contract steps, so it needs no [Rc]), and its run form
      [lean_ccomp_runs_K] (a terminating run of [cq] is one of [q1] with the same word, the
      form of the front end's run transport, T3), which [lean_ccomp_runs_of_K] derives from
      it.  [lean_ccomp_K_self], [lean_ccomp_runs_K_self]: both hold at the translation itself.
    - [asm_behaves_of_runs_K]: termination in [sem_K KT function_entry1 q1], (b) and
      [route_K]'s premises give the assembly behaviour (every program);
      [asm_behaves_of_terminates_K] is it after (c) in the simulation form;
      [lean_asm_behaves_K] after the Lean run's termination and (c) in the run form, with (b)
      discharged by [SemKSimpl.simpl_K_inject] (every program and every table whose contracts
      inject).  [wrapof_export_behaves_K]: [lean_asm_behaves_K] at ccomp's export of
      WrapOfWrap.c at the word 7, with [SemKWrapOf.wrapof_inject] and
      [SemKWrapOf.wrapof_internalized_K]: premises the helper record at
      [external_functions_sem] (the true externals inside [lean_alloc_ctor]'s body), [Box
      FieldRunsOfRules] and (c) in the run form at the export; no runtime record
      [LeanRuntimeContracts], no [ModuleInitializerContracts].
    - The backend-simulation forms: [asm_behaves_of_runs_back],
      [lean_asm_behaves_back] and [wrapof_export_behaves_ext_back] take the simulation of
      SimplLocals' output by the assembly ([forward_simulation (Clight.semantics2 p2)
      (Asm.semantics tp)], from any compiler; [SemK.route_back]) in place of the compilation
      equation; [asm_behaves_of_runs_K], [lean_asm_behaves_K] and [wrapof_export_behaves_ext_K]
      are their corollaries at CompCert's compiler ([ClightBackendSemantics.back_correct]); a
      backend simulation at Make(P)'s compiler ([BackAt.back_correct_at]) meets the
      same premise (compose/SemKAt.v).
    - [wrapof_export_behaves_on_back]: [wrapof_export_behaves_ext_back]
      under K48 ([HelperCtor.alloc_ctor_externals_on]: [mi_malloc] only at the sizes
      [HelperCtor.mi_malloc_size_ok] accepts; [SemKWrapOf.wrapof_internalized_on]) in place of
      K38 ([HelperCtor.alloc_ctor_externals]); [wrapof_export_behaves_ext_back] is its corollary
      at [HelperCtor.alloc_ctor_externals_on_of].

    Scope: every program, table, step relation and runtime family, except
    [wrapof_field_terminates_K] (one program, every word) and [wrapof_export_behaves_K] (one
    program, every compilation of it); [field_terminates_K], [field_export_behaves_back]: every
    zero-parameter [main], table and program meeting the premises. *)

From Stdlib Require Import String.
From Stdlib Require StrictProp.
From compcert Require Import Coqlib Maps Errors Integers Values AST Memory Ctypes Clight Globalenvs Events.
From compcert Require Smallstep Behaviors Asm SimplLocals Compiler.
From LeanImport Require Lean.
Require Bridge.ImportStep.
Require Import Bridge.Types Bridge.Stmt Bridge.Function Bridge.Value Bridge.Program Bridge.EvalExpr Bridge.Memory
  Bridge.Statement Bridge.Layout Bridge.External Bridge.Initial Bridge.BackendCertificateSemantics
  Bridge.BridgeCheck Bridge.ShortPath Bridge.ContractEntry.
Require Bridge.Expr Bridge.KeepOpt Bridge.EntryCheck Bridge.Internalize Bridge.HelperAlloc Bridge.SemK
  Bridge.SemKSimpl Bridge.SemKWrapOf Bridge.CallsAdmitted Bridge.LeanRuntimeHelpers Bridge.HelperCtor.
Require HelperExports.ExportWrapOfWrap.

Module L := Bridge.ImportStep.

Local Abbreviation CM p r := (L.LeanCodegen_CompCert_V318_Concrete_clightModel p r).
Local Abbreviation LInput p := (L.LeanCodegen_CompCert_V318_Concrete_CheckedProgram_input p).
Local Abbreviation LState p r := (L.LeanCodegen_CompCert_V318_ClightSemantics_State (CM p r)).
Local Abbreviation LStep p r fe := (L.LeanCodegen_CompCert_V318_ClightSemantics_Step (CM p r) fe).
Local Abbreviation LEmpty p r := (L.LeanCodegen_CompCert_V318_ClightSemantics_Model_emptyTrace (CM p r)).
Local Abbreviation LFE1 p r :=
  (L.LeanCodegen_CompCert_V318_ClightSemantics_FunctionEntry1 (CM p r) (L.LeanCodegen_CompCert_V318_Concrete_allocator p r)).
Local Abbreviation LSteps p r := (L.LeanCodegen_CompCert_V318_ClightSemantics_Steps (CM p r) (LFE1 p r)).
Local Abbreviation LZero := L.LeanCodegen_EmitC_EntryPointClight_zeroParameterProgram.
Local Abbreviation LRuntime := L.LeanCodegen_CompCert_V318_Concrete_Runtime_Interface.

(** * (a) The star lifting at a step relation *)

(** The step correspondence at a CompCert state, from Lean to CompCert, at the step relation
    [st]: every Lean [Step] at [FunctionEntry1] with the model's [allocator] from a Lean state
    related to [S] has the empty trace, and [st] at [Clight.globalenv cp] goes from [S], with
    the empty trace, to a state related to the Lean target.  Layout.v's [step1_lean_matched p r
    cp S] is [step_lean_matched p r step1 cp S]. *)
Definition step_lean_matched p r (st : genv -> state -> trace -> state -> Prop) cp (S : state) : Prop :=
  forall (L : LState p r) E L', state_match p r L S -> Box (LStep p r (LFE1 p r) L E L') ->
    E = LEmpty p r /\ exists S', st (Clight.globalenv cp) S E0 S' /\ state_match p r L' S'.

(** Every step of [st] is a [step1] step at [ge], or goes from the call state of an external
    function to a return state with the same continuation. *)
Definition steps_or_returns (ge : genv) (st : state -> trace -> state -> Prop) : Prop :=
  forall S t S', st S t S' -> step1 ge S t S' \/
    exists ef tys ty cc vargs k m v m', S = Callstate (External ef tys ty cc) vargs k m /\ S' = Returnstate v k m'.

(** Clight's semantics of [cp] at the step relation [st]: [Clight.semantics1 cp] is [sem_at
    step1 cp] and [SemK.sem_K KT fe cp] is [sem_at (SemK.stepK KT fe) cp]. *)
Definition sem_at (st : genv -> state -> trace -> state -> Prop) (cp : Clight.program) : Smallstep.semantics :=
  Smallstep.Semantics_gen st (initial_state cp) final_state (Clight.globalenv cp) (Clight.globalenv cp).

(** A step of a relation with [steps_or_returns] preserves [state_allowed], under the
    hypotheses of Layout.v's [state_allowed_step]: a [step1] step by that lemma, a return from
    an external call state since the continuation is the same.  Every [ge], [A], [E] and
    [st]. *)
Lemma state_allowed_steps_or_returns (ge : genv) A E st S t S' :
  (forall f, A (Internal f) -> stmt_fragment f (fn_body f) /\ stmt_calls ge A E f (fn_body f)) ->
  (forall f vargs m e le m', function_entry1 ge f vargs m e le m' -> E f e) ->
  steps_or_returns ge st -> st S t S' -> state_allowed ge A E S -> state_allowed ge A E S'.
Proof.
  intros Pa Pe Or H Z.
  destruct (Or S t S' H) as [H1 | (ef & tys & ty & cc & vargs & k & m & v & m' & -> & ->)].
  - exact (state_allowed_step ge A E S t S' Pa Pe H1 Z).
  - destruct Z as [[_ Fk] [_ Ck]]. exact (conj Fk Ck).
Qed.

(** (a) THE STAR LIFTING AT A STEP RELATION: Layout.v's [star_step1_lean_of_calls] at every
    step relation [st] that contains [step1] at the states of [step1_fragment] and has
    [steps_or_returns], with [step_lean_matched] at [st] at the call state of every external
    function in [A].  Every Lean [Steps] from a state related to [S] in [state_allowed] has [n]
    empty traces for some [n], and [Smallstep.star st] goes from [S], with the empty trace, to
    a state related to the Lean target.  Every checked program, runtime, [A], [E] and [st]. *)
Theorem star_lean_of_calls_at p r cp A E st (L : LState p r) S Es L' :
  program_of_lean (LInput p) = OK cp ->
  (forall f, A (Internal f) -> stmt_fragment f (fn_body f) /\ stmt_calls (Clight.globalenv cp) A E f (fn_body f)) ->
  (forall f vargs m e le m', function_entry1 (Clight.globalenv cp) f vargs m e le m' -> E f e) ->
  (forall ef tys ty cc vargs k m, A (External ef tys ty cc) ->
     step_lean_matched p r st cp (Callstate (External ef tys ty cc) vargs k m)) ->
  (forall S t S', step1_fragment S -> step1 (Clight.globalenv cp) S t S' -> st (Clight.globalenv cp) S t S') ->
  steps_or_returns (Clight.globalenv cp) (st (Clight.globalenv cp)) ->
  state_allowed (Clight.globalenv cp) A E S -> state_match p r L S ->
  Box (LSteps p r L Es L') ->
  Box (StrictProp.Squash ((exists n, Es = empty_traces p r n) /\
    exists S', Smallstep.star st (Clight.globalenv cp) S E0 S' /\ state_match p r L' S')).
Proof.
  intros P Pa Pe Px Hs Or Z M [H]. apply box. revert S Z M.
  induction H as [L | L Ev L1 Es L' H1 H2 IH]; intros S Z M.
  - apply StrictProp.squash. split; [exists O; reflexivity|]. exists S. split; [apply Smallstep.star_refl | exact M].
  - assert (St : Ev = LEmpty p r /\ exists S1, st (Clight.globalenv cp) S E0 S1 /\ state_match p r L1 S1).
    { destruct (state_fragment_step1_fragment S (proj1 Z)) as [F | (ef & tys & ty & cc & vargs & k & m & ->)].
      - destruct (step1_lean_of_program p r cp L S Ev L1 P M F (box _ H1)) as (Ee & S1 & T1 & M1).
        exact (conj Ee (ex_intro _ S1 (conj (Hs S E0 S1 F T1) M1))).
      - exact (Px ef tys ty cc vargs k m (proj1 (proj2 Z)) L Ev L1 M (box _ H1)). }
    destruct St as (-> & S1 & T1 & M1).
    destruct (IH S1 (state_allowed_steps_or_returns _ A E _ S E0 S1 Pa Pe Or T1 Z) M1) as [[[n ->] [S' [T2 M']]]].
    apply StrictProp.squash. split; [exists (Datatypes.S n); reflexivity|]. exists S'. split; [|exact M'].
    eapply Smallstep.star_step; [exact T1 | exact T2 | reflexivity].
Qed.

(** ShortPath.v's [lean_clight_terminates_of_calls] at every step relation [st] with the
    hypotheses of [star_lean_of_calls_at]: [cp] terminates with [i] and the empty trace in
    [sem_at st cp].  Every checked program, runtime, [A], [E] and [st]. *)
Lemma lean_terminates_of_calls_at p r cp A E st i S0 :
  program_of_lean (LInput p) = OK cp ->
  (forall f, A (Internal f) -> stmt_fragment f (fn_body f) /\ stmt_calls (Clight.globalenv cp) A E f (fn_body f)) ->
  (forall f vargs m e le m', function_entry1 (Clight.globalenv cp) f vargs m e le m' -> E f e) ->
  (forall ef tys ty cc vargs k m, A (External ef tys ty cc) ->
     step_lean_matched p r st cp (Callstate (External ef tys ty cc) vargs k m)) ->
  (forall S t S', step1_fragment S -> step1 (Clight.globalenv cp) S t S' -> st (Clight.globalenv cp) S t S') ->
  steps_or_returns (Clight.globalenv cp) (st (Clight.globalenv cp)) ->
  (forall fd, (prog_defmap cp) ! (prog_main cp) = Some (Gfun fd) -> A fd) ->
  initial_state cp S0 ->
  lean_runs_to_return p r i ->
  lean_terminates (sem_at st cp) E0 i.
Proof.
  intros P Pa Pe Px Hs Or Pm I0 H.
  destruct (initial_state_match p r cp S0 P I0) as (L0 & B0 & M0).
  destruct (box_squash _ (H L0 B0)) as (Es & s & R).
  assert (Z : state_allowed (Clight.globalenv cp) A E S0).
  { refine (state_allowed_initial cp A E S0 (fun f Af => proj1 (Pa f Af)) _ I0).
    intros b fd Hb Hf. apply Pm. apply (proj2 (Genv.find_def_symbol cp (prog_main cp) (Gfun fd))).
    exists b. exact (conj Hb (proj1 (Genv.find_funct_ptr_iff _ b fd) Hf)). }
  pose proof (box_squash _ (star_lean_of_calls_at p r cp A E st L0 S0 Es _ P Pa Pe Px Hs Or Z M0 R)) as Q.
  destruct Q as [N (S' & St & Mf)].
  destruct S' as [f s1 k e le m | fd args k m | v' k' m']; cbn [state_match] in Mf; try contradiction.
  destruct Mf as (Ev & Ck & _).
  apply (f_equal val_of_lean) in Ev. rewrite !val_of_to in Ev. subst v'.
  destruct k'; cbn [cont_match] in Ck; try contradiction.
  destruct (Smallstep.star_starN St) as [n0 Sn].
  exact (@Lean_terminates (sem_at st cp) E0 i S0 (Returnstate (Vint i) Kstop m') n0 I0 Sn
    (final_state_intro i m')).
Qed.

(** ShortPath.v's [main_runs_terminates] at every family [st] of step relations (one per
    translation [cq]) that contain [step1] at the states of [step1_fragment] and have
    [steps_or_returns]: for every input [i], identifier [x], zero-parameter function [main],
    word [w], check [R] and runtime family [rt], from [bridge_check cq R], [step_lean_matched]
    at [st cq] at the call state of every external function that [R] admits and [MainRunsAt i
    x main w (rt cq)] at every translation [cq] of [LZero i x main], that program translates
    to a [cq] that terminates with [w] and the empty trace in [sem_at (st cq) cq]. *)
Theorem main_runs_terminates_at i x main w R (rt : Clight.program -> LRuntime)
  (st : Clight.program -> genv -> state -> trace -> state -> Prop)
  (C : exists ce, build_composite_env (list_of_lean composite_of_lean
    (L.LeanCodegen_CompCert_V318_Clight_ProgramInput_compositeTypes i)) = OK ce) :
  (forall cq ge S t S', step1_fragment S -> step1 ge S t S' -> st cq ge S t S') ->
  (forall cq ge, steps_or_returns ge (st cq ge)) ->
  (forall cq, program_of_lean (LZero i x main) = OK cq -> bridge_check cq R = true) ->
  (forall cq, program_of_lean (LZero i x main) = OK cq ->
   forall ef tys ty cc vargs k m, R ef tys ty cc = true ->
   step_lean_matched (Bridge.KeepOpt.checked_of (LZero i x main) C) (rt cq) (st cq) cq
     (Callstate (External ef tys ty cc) vargs k m)) ->
  (forall cq, program_of_lean (LZero i x main) = OK cq ->
   Box (L.BridgeGeneralEntry_MainRunsAt i x main w (rt cq))) ->
  exists cq, program_of_lean (LZero i x main) = OK cq /\
    lean_terminates (sem_at (st cq) cq) E0 (Bridge.Expr.uint32_of_lean w).
Proof.
  intros Hs Or B X H.
  set (q := Bridge.KeepOpt.checked_of (LZero i x main) C).
  destruct (Bridge.KeepOpt.checked_program (LZero i x main) C) as [cq P].
  destruct (H cq P) as [G].
  exists cq. split; [exact P|].
  destruct (bridge_check_sound cq R (B cq P)) as (Pa & Pe & Pr & Pm & [S0 I0]).
  exact (lean_terminates_of_calls_at q (rt cq) cq _ env_in (st cq) _ S0 P Pa Pe
    (fun ef tys ty cc vargs k m Af => X cq P ef tys ty cc vargs k m (Pr ef tys ty cc Af))
    (Hs cq (Clight.globalenv cq)) (Or cq (Clight.globalenv cq)) Pm I0
    (lean_runs_to_return_of_final q _ _ (box _ (G q (Lean.eq_refl _))))).
Qed.

(** * The table of a runtime's contracts *)

(** The table of [T] in [se]: the external function [EF_external name sg] has the contract
    [T name sg se] (the one [contract_runtime T se] runs at that name and signature); every
    other external function has none. *)
Definition kt_lean (T : contract_table) (se : Senv.t) : SemK.ktable :=
  fun ef => match ef with EF_external name sg => Some (T name sg se) | _ => None end.

(** FROM LEAN TO THE TABLE'S CONTRACTS AT AN EXTERNAL CALL: [step_lean_matched] at
    [SemK.stepK (kt_lean T (Clight.globalenv cp)) fe] at the call state of every external
    function [ef], at [contract_runtime T (Clight.globalenv cp)].  A Lean step there is a call
    of the runtime's [externalCall], which gives an outcome of [table_at T] at [ef] with the
    empty trace; at [EF_external name sg] that is an outcome of the contract [kt_lean] gives
    [ef], so [SemK.stepK_contract] takes the step (at any other [ef], [table_at] has no
    outcome).  No premise: compare [step1_lean_matched_table] (ContractEntry.v), which needs
    [table_allows T ef] since [step1] calls [external_functions_sem].  Every program, table,
    entry and external function. *)
Theorem stepK_lean_matched_table p cp T fe ef tys ty cc vargs k m :
  step_lean_matched p (contract_runtime T (Clight.globalenv cp))
    (SemK.stepK (kt_lean T (Clight.globalenv cp)) fe) cp (Callstate (External ef tys ty cc) vargs k m).
Proof.
  intros L Ev L' M [H].
  destruct L as [fl sl kl locals temps s | fdl args kl s | v kl s]; cbn [state_match] in M; try contradiction.
  destruct M as (Ef & Ea & Kc & Mm).
  destruct fdl as [fi | efl tysl tyl ccl]; cbn [fundef_of_lean] in Ef; [discriminate Ef|].
  injection Ef as Ee _ _ _. subst ef args.
  pose proof (external_function_inv _ _ _ _ _ _ H) as I. cbn beta iota in I.
  destruct L' as [fl' sl' kl' lc tp s' | fd2 args2 kl' s' | v kl' s']; try (destruct I; fail).
  destruct (box_sand _ _ (box _ I)) as [[Ek] [X]]. apply L.leq_to_eq in Ek. subst kl'.
  pose proof (box _ X : Box (L.LeanCodegen_CompCert_V318_Concrete_Runtime_Interface_externalCall
    (contract_runtime T (Clight.globalenv cp)) efl (list_to_lean val_to_lean vargs) s Ev v s')) as X'.
  destruct (box_squash _ X' m vargs Mm eq_refl) as (vres & m' & Tb & -> & Mm').
  split; [destruct Ev; reflexivity|].
  exists (Returnstate vres k m'). split; [| exact (conj eq_refl (conj Kc Mm'))].
  unfold table_at in Tb. destruct (ef_of_lean efl); try contradiction.
  eapply SemK.stepK_contract; [reflexivity | exact Tb].
Qed.

(** At the states of [step1_fragment] (not the call state of an external function), a [step1]
    step is a step of [SemK.stepK KT function_entry1] ([SemK.stepK_clight]).  Every table. *)
Lemma step1_stepK KT (ge : genv) S t S' :
  step1_fragment S -> step1 ge S t S' -> SemK.stepK KT function_entry1 ge S t S'.
Proof.
  intros F H. apply SemK.stepK_clight; [|exact H].
  intros ef targs tres cc vargs k m E. subst S. exact (False_ind _ F).
Qed.

(** [SemK.stepK KT function_entry1] has [steps_or_returns]: a Clight step at [function_entry1]
    is [step1], and a contract step goes from an external call state to a return state with
    the same continuation.  Every table. *)
Lemma stepK_steps_or_returns KT (ge : genv) : steps_or_returns ge (SemK.stepK KT function_entry1 ge).
Proof.
  intros S t S' [s t0 s' _ H | ef targs tres cc vargs k m K t0 v m' _ _].
  - left. exact H.
  - right. exists ef, targs, tres, cc, vargs, k, m, v, m'. split; reflexivity.
Qed.

(** THE LEAN RUN IN THE TABLE'S CONTRACTS, at every input [i], identifier [x], zero-parameter
    function [main], word [w], check [R] and table [T] (all instances) whose input has
    CompCert's composite environment: from [bridge_check cq R] and the imported statement
    [MainRunsAt i x main w (contract_runtime T (Clight.globalenv cq))] at every translation
    [cq] of [LZero i x main], that program translates to a [cq] that terminates with [w] and
    the empty trace in [SemK.sem_K (kt_lean T (Clight.globalenv cq)) function_entry1 cq].  No
    premise at the external functions, no runtime record and no [Rc]: [main_runs_terminates_at]
    at [SemK.stepK], with [stepK_lean_matched_table].  The Lean side of [SemK.route_K]: the
    route is completed only with (b) [SemKSimpl.simpl_K] (proved at every table whose contracts
    inject) and (c) [lean_ccomp_runs_K] below (open). *)
Corollary main_runs_terminates_lean i x main w R T
  (C : exists ce, build_composite_env (list_of_lean composite_of_lean
    (L.LeanCodegen_CompCert_V318_Clight_ProgramInput_compositeTypes i)) = OK ce) :
  (forall cq, program_of_lean (LZero i x main) = OK cq -> bridge_check cq R = true) ->
  (forall cq, program_of_lean (LZero i x main) = OK cq ->
   Box (L.BridgeGeneralEntry_MainRunsAt i x main w (contract_runtime T (Clight.globalenv cq)))) ->
  exists cq, program_of_lean (LZero i x main) = OK cq /\
    lean_terminates (SemK.sem_K (kt_lean T (Clight.globalenv cq)) function_entry1 cq) E0
      (Bridge.Expr.uint32_of_lean w).
Proof.
  intros B H.
  exact (main_runs_terminates_at i x main w R (fun cq => contract_runtime T (Clight.globalenv cq))
    (fun cq => SemK.stepK (kt_lean T (Clight.globalenv cq)) function_entry1) C
    (fun cq => step1_stepK (kt_lean T (Clight.globalenv cq)))
    (fun cq => stepK_steps_or_returns (kt_lean T (Clight.globalenv cq))) B
    (fun cq _ ef tys ty cc vargs k m _ => stepK_lean_matched_table _ cq T function_entry1 ef tys ty cc vargs k m)
    H).
Qed.

(** THE FAMILY OF FIELD ENTRIES: [main_runs_terminates_lean] at the
    runtime's table [record_table inits init_run mark_run io_error sem], every zero-parameter
    [main] [LZero i x main], word [w] and admissibility [R]: if every translation [cq] passes
    [bridge_check] at [R] and has no volatile global, then from the bound statement of the
    three rules ([Box (forall rt, BoxRule rt -> AllocRule rt -> SetRule rt -> MainRunsAt i x
    main w rt)], the form of [FieldRunsOfRules] at one entry) the translation terminates with
    [w] in [SemK.sem_K (kt_lean (record_table ..) (Clight.globalenv cq)) function_entry1 cq].
    The rules at [contract_runtime (record_table ..)] by [ContractEntry.contract_box_rule],
    [contract_alloc_rule] and [contract_set_rule].  Every entry, word and runtime family. *)
Theorem field_terminates_K i x main w R inits init_run mark_run io_error sem
  (C : exists ce, build_composite_env (list_of_lean composite_of_lean
    (L.LeanCodegen_CompCert_V318_Clight_ProgramInput_compositeTypes i)) = OK ce) :
  (forall cq, program_of_lean (LZero i x main) = OK cq -> bridge_check cq R = true) ->
  (forall cq, program_of_lean (LZero i x main) = OK cq ->
    forall b, Senv.block_is_volatile (Clight.globalenv cq) b = false) ->
  Box (forall rt, L.BridgeWrapOf_BoxRule rt -> L.BridgeWrapOf_AllocRule rt -> L.BridgeWrapOf_SetRule rt ->
    L.BridgeGeneralEntry_MainRunsAt i x main w rt) ->
  exists cq, program_of_lean (LZero i x main) = OK cq /\
  lean_terminates (SemK.sem_K (kt_lean (Bridge.HelperAlloc.record_table inits init_run mark_run io_error sem)
    (Clight.globalenv cq)) function_entry1 cq) E0 (Bridge.Expr.uint32_of_lean w).
Proof.
  intros B NV [F].
  refine (main_runs_terminates_lean i x main w R _ C B _).
  intros cq Q.
  destruct (contract_box_rule inits init_run mark_run io_error sem (Clight.globalenv cq)) as [Bx].
  destruct (contract_alloc_rule inits init_run mark_run io_error sem (Clight.globalenv cq)) as [Al].
  destruct (contract_set_rule inits init_run mark_run io_error sem (Clight.globalenv cq) (NV cq Q)) as [St].
  exact (box _ (F _ Bx Al St)).
Qed.

(** [main_runs_terminates_lean] AT WRAPOF'S FIELD ENTRY, every word [x], list of module
    initializers [inits], helper relations and semantics [sem] of the external functions: the
    translation [cq] of [ContractEntry.wrapof_field_behaves]'s program terminates with [x] in
    [SemK.sem_K (kt_lean (record_table inits init_run mark_run io_error sem) (Clight.globalenv
    cq)) function_entry1 cq], from the bound statement [Box FieldRunsOfRules] alone (no
    record).  [bridge_check] and the Lean premise as in [wrapof_field_behaves]: [entry_check]
    by evaluation, and [FieldRunsOfRules] at [ContractEntry.contract_box_rule],
    [contract_alloc_rule] and [contract_set_rule].  One program, every word.  The
    instance of [field_terminates_K] at wrapOf's field entry. *)
Corollary wrapof_field_terminates_K x inits init_run mark_run io_error sem :
  Box L.BridgeWrapOf_FieldRunsOfRules ->
  exists cq, program_of_lean (LZero L.BridgeWrapOf_wrapOfInput L.BridgeShortPath_entryIdentifier
    (L.BridgeWrapOf_wrapOfFieldMain x)) = OK cq /\
  lean_terminates (SemK.sem_K (kt_lean (Bridge.HelperAlloc.record_table inits init_run mark_run io_error sem)
    (Clight.globalenv cq)) function_entry1 cq) E0 (Bridge.Expr.uint32_of_lean x).
Proof.
  intros [F].
  assert (C : exists ce, build_composite_env (list_of_lean composite_of_lean
    (L.LeanCodegen_CompCert_V318_Clight_ProgramInput_compositeTypes L.BridgeWrapOf_wrapOfInput)) = OK ce)
    by Bridge.KeepOpt.composite_env_exists.
  refine (field_terminates_K L.BridgeWrapOf_wrapOfInput L.BridgeShortPath_entryIdentifier
    (L.BridgeWrapOf_wrapOfFieldMain x) x (fun _ _ _ _ => true) inits init_run mark_run io_error sem C _ _
    (box _ (fun rt Bx Al St => F rt Bx Al St x))).
  - intros cq Q. destruct (Bridge.KeepOpt.checked_program _ C) as [cp P].
    refine (Bridge.EntryCheck.entry_bridge_check (Bridge.KeepOpt.checked_of _ C) cp _
      L.BridgeShortPath_entryIdentifier (L.BridgeWrapOf_wrapOfFieldMain x) cq P _ Q).
    unfold Bridge.EntryCheck.entry_check. rewrite <- Bridge.EntryCheck.entry_check_at_erase.
    with_strategy transparent [Archi.ptr64] lazy. reflexivity.
  - intros cq Q.
    exact (program_of_lean_not_volatile _ _ Q ltac:(with_strategy transparent [Archi.ptr64] lazy; reflexivity)).
Qed.

(** * (c) The front-end comparison in the table's contracts: open *)

(** (c) OPEN: at every translation [cq] of [LZero i x main], the project's record
    [lean_forward_simulation] (no public-symbol equation) from [SemK.sem_K (kt_lean T
    (Clight.globalenv cq)) function_entry1 cq] to [SemK.sem_K KT function_entry1 q1].  At
    wrapOf's field entry [q1] is ccomp's export with the helpers replaced by externals; both
    sides call the externals by contracts, so the comparison needs no record. *)
Definition lean_ccomp_K i x main (T : contract_table) (KT : SemK.ktable) (q1 : Clight.program) : Prop :=
  forall cq, program_of_lean (LZero i x main) = OK cq ->
  lean_forward_simulation (SemK.sem_K (kt_lean T (Clight.globalenv cq)) function_entry1 cq)
    (SemK.sem_K KT function_entry1 q1).

(** The vacuity check of (c): [lean_ccomp_K] holds at the translation [cq] itself with its own
    table (the identity simulation, through [lean_forward_simulation_of_compcert]).  Every
    input, identifier, [main] and table. *)
Lemma lean_ccomp_K_self i x main T cq :
  program_of_lean (LZero i x main) = OK cq ->
  lean_ccomp_K i x main T (kt_lean T (Clight.globalenv cq)) cq.
Proof.
  intros P cq' P'. rewrite P in P'. injection P' as E. subst cq'.
  apply lean_forward_simulation_of_compcert.
  refine (@Smallstep.forward_simulation_step (SemK.sem_K (kt_lean T (Clight.globalenv cq)) function_entry1 cq)
    (SemK.sem_K (kt_lean T (Clight.globalenv cq)) function_entry1 cq) _ (fun s1 s2 => s1 = s2) _ _ _).
  - intros id. reflexivity.
  - intros s1 I. exists s1. split; [exact I | exact eq_refl].
  - intros s1 s2 r Q F. cbv beta in Q. subst s2. exact F.
  - intros s1 t s1' H s2 Q. cbv beta in Q. subst s2. exists s1'. split; [exact H | exact eq_refl].
Qed.

(** (c) IN THE RUN FORM, OPEN: at every translation [cq] of [LZero i x main] and every word [r],
    if [cq] terminates with [r] and the empty trace in [SemK.sem_K (kt_lean T (Clight.globalenv
    cq)) function_entry1 cq], then [q1] terminates with [r] and the empty trace in [SemK.sem_K KT
    function_entry1 q1].  It is the form of the front end's run transport (frontend/rocq/
    Transport.v, T3: one terminating run of a program becomes a run of another), and all that
    [asm_behaves_of_runs_K] needs of (c).  [lean_ccomp_runs_of_K]: the simulation form
    [lean_ccomp_K] gives it. *)
Definition lean_ccomp_runs_K i x main (T : contract_table) (KT : SemK.ktable) (q1 : Clight.program) : Prop :=
  forall cq r, program_of_lean (LZero i x main) = OK cq ->
  lean_terminates (SemK.sem_K (kt_lean T (Clight.globalenv cq)) function_entry1 cq) E0 r ->
  lean_terminates (SemK.sem_K KT function_entry1 q1) E0 r.

(** The simulation form of (c) gives the run form
    ([lean_forward_simulation_preserves_termination]).  Every input, identifier, [main], pair
    of tables and [q1]. *)
Lemma lean_ccomp_runs_of_K i x main T KT q1 :
  lean_ccomp_K i x main T KT q1 -> lean_ccomp_runs_K i x main T KT q1.
Proof.
  intros C cq r P Tm. exact (lean_forward_simulation_preserves_termination _ _ (C cq P) E0 r Tm).
Qed.

(** The vacuity check of the run form of (c): it holds at the translation [cq] itself with its
    own table ([lean_ccomp_K_self], [lean_ccomp_runs_of_K]).  Every input, identifier, [main]
    and table. *)
Corollary lean_ccomp_runs_K_self i x main T cq :
  program_of_lean (LZero i x main) = OK cq ->
  lean_ccomp_runs_K i x main T (kt_lean T (Clight.globalenv cq)) cq.
Proof. intros P. exact (lean_ccomp_runs_of_K _ _ _ _ _ _ (lean_ccomp_K_self i x main T cq P)). Qed.

(** * The assembly behaviour along [SemK.route_K] *)

(** THE ASSEMBLY BEHAVIOUR FROM A RUN IN THE CONTRACTS AND A BACKEND SIMULATION, every
    program [q1] and table [KT]: if [q1] terminates with [r] and the empty
    trace in [SemK.sem_K KT function_entry1 q1], [SemKSimpl.simpl_K KT] holds ((b)),
    SimplLocals translates [q1] to [q], [q] is internalized into [p2] at [KT]
    ([SemK.internalized_K]) and the assembly [tp] simulates [p2] ([B], from any compiler),
    then [Terminates E0 r] is a behaviour of [Asm.semantics tp] and its only behaviour.  (b)
    and [SemK.route_back] by CompCert's [compose_forward_simulations], then
    [lean_forward_simulation_of_compcert], [lean_forward_simulation_preserves_termination] and
    [terminates_behaves_unique] with [Asm.semantics_determinate].  No compiler equation:
    [asm_behaves_of_runs_K] is the corollary at CompCert's compiler. *)
Theorem asm_behaves_of_runs_back KT (q1 q p2 : Clight.program) (tp : Asm.program) r :
  lean_terminates (SemK.sem_K KT function_entry1 q1) E0 r ->
  SemKSimpl.simpl_K KT ->
  SimplLocals.transf_program q1 = OK q ->
  SemK.internalized_K function_entry2 KT q p2 ->
  Smallstep.forward_simulation (Clight.semantics2 p2) (Asm.semantics tp) ->
  Behaviors.program_behaves (Asm.semantics tp) (Behaviors.Terminates E0 r) /\
  (forall beh, Behaviors.program_behaves (Asm.semantics tp) beh -> beh = Behaviors.Terminates E0 r).
Proof.
  intros Tm SK Q IK B.
  pose proof (lean_forward_simulation_of_compcert _ _
    (Smallstep.compose_forward_simulations (SK q1 q Q) (SemK.route_back KT p2 q tp IK B))) as F.
  exact (terminates_behaves_unique _ E0 r (lean_forward_simulation_preserves_termination _ _ F E0 r Tm) I
    (Asm.semantics_determinate tp)).
Qed.

(** THE ASSEMBLY BEHAVIOUR FROM A RUN IN THE CONTRACTS, every program [q1] and table [KT]: if
    [q1] terminates with [r] and the empty trace in [SemK.sem_K KT function_entry1 q1],
    [SemKSimpl.simpl_K KT] holds ((b)), SimplLocals translates [q1] to [q] and [p] to [p2], [q]
    is internalized into [p2] at [KT] ([SemK.internalized_K]) and CompCert's compiler compiles
    [p] to [tp], then [Terminates E0 r] is a behaviour of [Asm.semantics tp] and its only
    behaviour.  (b) and [SemK.route_K] by CompCert's [compose_forward_simulations], then
    [lean_forward_simulation_of_compcert], [lean_forward_simulation_preserves_termination] and
    [terminates_behaves_unique] with [Asm.semantics_determinate].  The corollary
    of [asm_behaves_of_runs_back] at [ClightBackendSemantics.back_correct]. *)
Corollary asm_behaves_of_runs_K KT (q1 q p p2 : Clight.program) (tp : Asm.program) r :
  lean_terminates (SemK.sem_K KT function_entry1 q1) E0 r ->
  SemKSimpl.simpl_K KT ->
  SimplLocals.transf_program q1 = OK q ->
  SimplLocals.transf_program p = OK p2 ->
  SemK.internalized_K function_entry2 KT q p2 ->
  Compiler.transf_clight_program p = OK tp ->
  Behaviors.program_behaves (Asm.semantics tp) (Behaviors.Terminates E0 r) /\
  (forall beh, Behaviors.program_behaves (Asm.semantics tp) beh -> beh = Behaviors.Terminates E0 r).
Proof.
  intros Tm SK Q P2 IK Cc.
  exact (asm_behaves_of_runs_back KT q1 q p2 tp r Tm SK Q IK (Bridge.ClightBackendSemantics.back_correct p p2 tp P2 Cc)).
Qed.

(** THE ASSEMBLY BEHAVIOUR FROM TERMINATION IN THE CONTRACTS, every program: if [cq]
    terminates with [r] and the empty trace in [SemK.sem_K KT1 function_entry1 cq], that
    semantics is simulated (the project's record) by [SemK.sem_K KT function_entry1 q1] ((c)),
    [SemKSimpl.simpl_K KT] holds ((b)), SimplLocals translates [q1] to [q] and [p] to [p2], [q] is
    internalized into [p2] at [KT] ([SemK.internalized_K]) and CompCert's compiler compiles [p]
    to [tp], then [Terminates E0 r] is a behaviour of [Asm.semantics tp] and its only
    behaviour.  [asm_behaves_of_runs_K] at the run of [q1] that (c) gives
    ([lean_forward_simulation_preserves_termination]). *)
Theorem asm_behaves_of_terminates_K cq KT1 KT (q1 q p p2 : Clight.program) (tp : Asm.program) r :
  lean_terminates (SemK.sem_K KT1 function_entry1 cq) E0 r ->
  lean_forward_simulation (SemK.sem_K KT1 function_entry1 cq) (SemK.sem_K KT function_entry1 q1) ->
  SemKSimpl.simpl_K KT ->
  SimplLocals.transf_program q1 = OK q ->
  SimplLocals.transf_program p = OK p2 ->
  SemK.internalized_K function_entry2 KT q p2 ->
  Compiler.transf_clight_program p = OK tp ->
  Behaviors.program_behaves (Asm.semantics tp) (Behaviors.Terminates E0 r) /\
  (forall beh, Behaviors.program_behaves (Asm.semantics tp) beh -> beh = Behaviors.Terminates E0 r).
Proof.
  intros Tm FC.
  exact (asm_behaves_of_runs_K KT q1 q p p2 tp r (lean_forward_simulation_preserves_termination _ _ FC E0 r Tm)).
Qed.

(** [lean_asm_behaves_K] WITH A BACKEND SIMULATION: the same conclusion with
    the simulation of SimplLocals' output [p2] by the assembly [tp] in place of the compilation
    equation ([asm_behaves_of_runs_back]).  Every zero-parameter [main], table [T], table [KT]
    whose contracts inject, program pair and assembly program meeting the premises. *)
Theorem lean_asm_behaves_back i x main T KT cq (q1 q p2 : Clight.program) (tp : Asm.program) r :
  program_of_lean (LZero i x main) = OK cq ->
  lean_terminates (SemK.sem_K (kt_lean T (Clight.globalenv cq)) function_entry1 cq) E0 r ->
  lean_ccomp_runs_K i x main T KT q1 ->
  (forall ef K, KT ef = Some K -> SemKSimpl.k_inject K) ->
  SimplLocals.transf_program q1 = OK q ->
  SemK.internalized_K function_entry2 KT q p2 ->
  Smallstep.forward_simulation (Clight.semantics2 p2) (Asm.semantics tp) ->
  Behaviors.program_behaves (Asm.semantics tp) (Behaviors.Terminates E0 r) /\
  (forall beh, Behaviors.program_behaves (Asm.semantics tp) beh -> beh = Behaviors.Terminates E0 r).
Proof.
  intros P Tm C KI.
  exact (asm_behaves_of_runs_back KT q1 q p2 tp r (C cq r P Tm) (SemKSimpl.simpl_K_inject KT KI)).
Qed.

(** THE ROUTE FROM THE LEAN RUN WITH (b) DISCHARGED ([SemKSimpl.simpl_K_inject]), every
    zero-parameter [main], table [T] and table [KT] whose contracts inject ([SemKSimpl.k_inject],
    the clause [ec_mem_inject] of CompCert's [extcall_properties] with no symbol environment and
    no signature): if the translation [cq] of [LZero i x main] terminates with [r] and the empty
    trace in [SemK.sem_K (kt_lean T (Clight.globalenv cq)) function_entry1 cq] (from the Lean
    run: [main_runs_terminates_lean]), (c) holds in the run form from [LZero i x main] to [q1]
    ([lean_ccomp_runs_K]), SimplLocals translates [q1] to [q] and [p] to [p2], [q] is
    internalized into [p2] at [KT] and CompCert's compiler compiles [p] to [tp], then [tp]
    behaves as [Terminates E0 r] and has no other behaviour.  [asm_behaves_of_runs_K];
    the corollary of [lean_asm_behaves_back] at [ClightBackendSemantics.back_correct]. *)
Corollary lean_asm_behaves_K i x main T KT cq (q1 q p p2 : Clight.program) (tp : Asm.program) r :
  program_of_lean (LZero i x main) = OK cq ->
  lean_terminates (SemK.sem_K (kt_lean T (Clight.globalenv cq)) function_entry1 cq) E0 r ->
  lean_ccomp_runs_K i x main T KT q1 ->
  (forall ef K, KT ef = Some K -> SemKSimpl.k_inject K) ->
  SimplLocals.transf_program q1 = OK q ->
  SimplLocals.transf_program p = OK p2 ->
  SemK.internalized_K function_entry2 KT q p2 ->
  Compiler.transf_clight_program p = OK tp ->
  Behaviors.program_behaves (Asm.semantics tp) (Behaviors.Terminates E0 r) /\
  (forall beh, Behaviors.program_behaves (Asm.semantics tp) beh -> beh = Behaviors.Terminates E0 r).
Proof.
  intros P Tm C KI Q P2 IK Cc.
  exact (lean_asm_behaves_back i x main T KT cq q1 q p2 tp r P Tm C KI Q IK
    (Bridge.ClightBackendSemantics.back_correct p p2 tp P2 Cc)).
Qed.

(** THE FAMILY AT AN EXPORT FROM A BACKEND SIMULATION:
    [lean_asm_behaves_back] at a table [kt_of h] whose contracts inject and a program [p] (ccomp's
    export of a field entry's C) with the helpers of [SemK.ext_table E2 h] external, [E2]
    SimplLocals' output of [p] ([CallsAdmitted.simpl_ext_prog] at [SemK.ext_table_only]): if
    the translation of [LZero i x main] terminates with [r] in [sem_K (kt_lean T ..)], (c) holds
    in the run form from it to [p] with those helpers external, the same program with them
    external after SimplLocals is internalized into [E2] at [kt_of h], and [tp] simulates [E2],
    then [tp] behaves as [Terminates E0 r] and has no other behaviour.  Every zero-parameter
    [main], table, program and assembly program meeting the premises;
    [wrapof_export_behaves_on_back] below and SemKExport's [callchain_export_behaves_back_on]
    are its instances. *)
Theorem field_export_behaves_back i x main T h (p E2 : Clight.program) (tp : Asm.program) r :
  (exists cq, program_of_lean (LZero i x main) = OK cq /\
    lean_terminates (SemK.sem_K (kt_lean T (Clight.globalenv cq)) function_entry1 cq) E0 r) ->
  SemKWrapOf.kt_inject (SemK.kt_of h) ->
  SimplLocals.transf_program p = OK E2 ->
  SemK.internalized_K function_entry2 (SemK.kt_of h) (CallsAdmitted.ext_prog (SemK.ext_table E2 h) E2) E2 ->
  lean_ccomp_runs_K i x main T (SemK.kt_of h) (CallsAdmitted.ext_prog (SemK.ext_table E2 h) p) ->
  Smallstep.forward_simulation (Clight.semantics2 E2) (Asm.semantics tp) ->
  Behaviors.program_behaves (Asm.semantics tp) (Behaviors.Terminates E0 r) /\
  (forall beh, Behaviors.program_behaves (Asm.semantics tp) beh -> beh = Behaviors.Terminates E0 r).
Proof.
  intros (cq & P & Tm) KI S IK FC B.
  exact (lean_asm_behaves_back i x main T (SemK.kt_of h) cq _ _ E2 tp r P Tm FC KI
    (CallsAdmitted.simpl_ext_prog _ _ _ (SemK.ext_table_only E2 h) S) IK B).
Qed.

(** [wrapof_export_behaves_ext_back] UNDER K48: the same
    conclusion with the three true externals inside [lean_alloc_ctor]'s body at
    [external_functions_sem] and [mi_malloc] only at the sizes [HelperCtor.mi_malloc_size_ok]
    accepts, the sizes the body passes it ([HelperCtor.alloc_ctor_externals_on];
    [SemKWrapOf.wrapof_internalized_on]).  One program, every assembly program that simulates
    [E2].  The instance of [field_export_behaves_back] at
    WrapOfWrap's table [wrapof_h] and export. *)
Theorem wrapof_export_behaves_on_back inits init_run mark_run io_error sem :
  Bridge.HelperCtor.alloc_ctor_externals_on external_functions_sem ->
  Box L.BridgeWrapOf_FieldRunsOfRules ->
  forall E2, SimplLocals.transf_program HelperExports.ExportWrapOfWrap.prog = OK E2 ->
  lean_ccomp_runs_K L.BridgeWrapOf_wrapOfInput L.BridgeShortPath_entryIdentifier
    (L.BridgeWrapOf_wrapOfFieldMain (Bridge.Expr.uint32_to_lean (Int.repr 7)))
    (Bridge.HelperAlloc.record_table inits init_run mark_run io_error sem) (SemK.kt_of SemKWrapOf.wrapof_h)
    (CallsAdmitted.ext_prog (SemK.ext_table E2 SemKWrapOf.wrapof_h) HelperExports.ExportWrapOfWrap.prog) ->
  forall tp, Smallstep.forward_simulation (Clight.semantics2 E2) (Asm.semantics tp) ->
  Behaviors.program_behaves (Asm.semantics tp) (Behaviors.Terminates E0 (Int.repr 7)) /\
  (forall beh, Behaviors.program_behaves (Asm.semantics tp) beh -> beh = Behaviors.Terminates E0 (Int.repr 7)).
Proof.
  intros R3 F E2 T FC tp B.
  destruct (wrapof_field_terminates_K (Bridge.Expr.uint32_to_lean (Int.repr 7)) inits init_run mark_run io_error sem F)
    as (cq & P & Tm).
  rewrite Bridge.Expr.uint32_of_to in Tm.
  exact (field_export_behaves_back L.BridgeWrapOf_wrapOfInput L.BridgeShortPath_entryIdentifier
    (L.BridgeWrapOf_wrapOfFieldMain (Bridge.Expr.uint32_to_lean (Int.repr 7)))
    (Bridge.HelperAlloc.record_table inits init_run mark_run io_error sem) SemKWrapOf.wrapof_h
    HelperExports.ExportWrapOfWrap.prog E2 tp (Int.repr 7) (ex_intro _ cq (conj P Tm)) SemKWrapOf.wrapof_inject T
    (SemKWrapOf.wrapof_internalized_on E2 T R3) FC B).
Qed.

(** [wrapof_export_behaves_ext_K] WITH A BACKEND SIMULATION: the same
    conclusion with the simulation of SimplLocals' output [E2] of the export by the assembly
    [tp] in place of the compilation equation ([lean_asm_behaves_back]);
    [wrapof_export_behaves_ext_K] is its corollary at [ClightBackendSemantics.back_correct].
    The corollary of [wrapof_export_behaves_on_back] at
    [HelperCtor.alloc_ctor_externals_on_of].  One program, every assembly program that simulates
    [E2]. *)
Theorem wrapof_export_behaves_ext_back inits init_run mark_run io_error sem :
  Bridge.HelperCtor.alloc_ctor_externals external_functions_sem ->
  Box L.BridgeWrapOf_FieldRunsOfRules ->
  forall E2, SimplLocals.transf_program HelperExports.ExportWrapOfWrap.prog = OK E2 ->
  lean_ccomp_runs_K L.BridgeWrapOf_wrapOfInput L.BridgeShortPath_entryIdentifier
    (L.BridgeWrapOf_wrapOfFieldMain (Bridge.Expr.uint32_to_lean (Int.repr 7)))
    (Bridge.HelperAlloc.record_table inits init_run mark_run io_error sem) (SemK.kt_of SemKWrapOf.wrapof_h)
    (CallsAdmitted.ext_prog (SemK.ext_table E2 SemKWrapOf.wrapof_h) HelperExports.ExportWrapOfWrap.prog) ->
  forall tp, Smallstep.forward_simulation (Clight.semantics2 E2) (Asm.semantics tp) ->
  Behaviors.program_behaves (Asm.semantics tp) (Behaviors.Terminates E0 (Int.repr 7)) /\
  (forall beh, Behaviors.program_behaves (Asm.semantics tp) beh -> beh = Behaviors.Terminates E0 (Int.repr 7)).
Proof.
  intros R3. exact (wrapof_export_behaves_on_back inits init_run mark_run io_error sem
    (Bridge.HelperCtor.alloc_ctor_externals_on_of _ R3)).
Qed.

(** [lean_asm_behaves_K] AT CCOMP'S EXPORT OF WRAPOFWRAP.C, the word 7: let
    SimplLocals translate the export [ExportWrapOfWrap.prog] to [E2].  With the three true
    externals inside [lean_alloc_ctor]'s body at [external_functions_sem]
    ([HelperCtor.alloc_ctor_externals], three fields of the helper record;
    [SemKWrapOf.wrapof_internalized_ext]), [Box FieldRunsOfRules] ([wrapof_field_terminates_K] at the word
    7 and any [inits] and [sem]) and (c) in the run form from wrapOf's field entry at 7 to the
    export with its five helpers replaced by externals ([q1 := ext_prog (ext_table E2 wrapof_h)
    prog], which SimplLocals translates to [ext_prog (ext_table E2 wrapof_h) E2] by
    [CallsAdmitted.simpl_ext_prog]; [lean_ccomp_runs_of_K] gives it from the simulation form),
    with (b) at [SemK.kt_of wrapof_h] discharged ([SemKWrapOf.wrapof_inject]: the five
    contracts inject), the assembly [tp] of every compilation of the export
    behaves as [Terminates E0 (Int.repr 7)] and has no other behaviour.  No runtime record
    [LeanRuntimeContracts], no [ModuleInitializerContracts]; (c) is open, so [SemK.route_K] is
    not a completed route here.  One program, every compilation of it.  The
    corollary of [wrapof_export_behaves_ext_back] at [ClightBackendSemantics.back_correct]. *)
Corollary wrapof_export_behaves_ext_K inits init_run mark_run io_error sem :
  Bridge.HelperCtor.alloc_ctor_externals external_functions_sem ->
  Box L.BridgeWrapOf_FieldRunsOfRules ->
  forall E2, SimplLocals.transf_program HelperExports.ExportWrapOfWrap.prog = OK E2 ->
  lean_ccomp_runs_K L.BridgeWrapOf_wrapOfInput L.BridgeShortPath_entryIdentifier
    (L.BridgeWrapOf_wrapOfFieldMain (Bridge.Expr.uint32_to_lean (Int.repr 7)))
    (Bridge.HelperAlloc.record_table inits init_run mark_run io_error sem) (SemK.kt_of SemKWrapOf.wrapof_h)
    (CallsAdmitted.ext_prog (SemK.ext_table E2 SemKWrapOf.wrapof_h) HelperExports.ExportWrapOfWrap.prog) ->
  forall tp, Compiler.transf_clight_program HelperExports.ExportWrapOfWrap.prog = OK tp ->
  Behaviors.program_behaves (Asm.semantics tp) (Behaviors.Terminates E0 (Int.repr 7)) /\
  (forall beh, Behaviors.program_behaves (Asm.semantics tp) beh -> beh = Behaviors.Terminates E0 (Int.repr 7)).
Proof.
  intros R3 F E2 T FC tp Cc.
  exact (wrapof_export_behaves_ext_back inits init_run mark_run io_error sem R3 F E2 T FC tp
    (Bridge.ClightBackendSemantics.back_correct _ E2 tp T Cc)).
Qed.

(** [wrapof_export_behaves_ext_K] under the helper record at [external_functions_sem]
    ([HelperCtor.alloc_ctor_externals_of]).  One program, every compilation of it. *)
Corollary wrapof_export_behaves_K inits init_run mark_run io_error sem :
  Bridge.LeanRuntimeHelpers.LeanRuntimeHelperContracts init_run mark_run io_error external_functions_sem ->
  Box L.BridgeWrapOf_FieldRunsOfRules ->
  forall E2, SimplLocals.transf_program HelperExports.ExportWrapOfWrap.prog = OK E2 ->
  lean_ccomp_runs_K L.BridgeWrapOf_wrapOfInput L.BridgeShortPath_entryIdentifier
    (L.BridgeWrapOf_wrapOfFieldMain (Bridge.Expr.uint32_to_lean (Int.repr 7)))
    (Bridge.HelperAlloc.record_table inits init_run mark_run io_error sem) (SemK.kt_of SemKWrapOf.wrapof_h)
    (CallsAdmitted.ext_prog (SemK.ext_table E2 SemKWrapOf.wrapof_h) HelperExports.ExportWrapOfWrap.prog) ->
  forall tp, Compiler.transf_clight_program HelperExports.ExportWrapOfWrap.prog = OK tp ->
  Behaviors.program_behaves (Asm.semantics tp) (Behaviors.Terminates E0 (Int.repr 7)) /\
  (forall beh, Behaviors.program_behaves (Asm.semantics tp) beh -> beh = Behaviors.Terminates E0 (Int.repr 7)).
Proof.
  intros Rh. exact (wrapof_export_behaves_ext_K inits init_run mark_run io_error sem
    (Bridge.HelperCtor.alloc_ctor_externals_of _ _ _ _ Rh)).
Qed.
