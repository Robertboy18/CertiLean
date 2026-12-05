(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** Lean to Asm (README.md, S7): [star_step1_lean_of_calls] (Layout.v)
    at the initial states of [initial_state_match] (Initial.v), composed
    with CompCert's backend through [lean_transf_clight_program_certificate]
    and [lean_forward_simulation_preserves_termination]
    (audit/compcert/BackendCertificateSemantics.v, compiled here as
    [Bridge.BackendCertificateSemantics]).

    - [lean_asm_terminates_of_calls]: for every checked program [p] whose
      input translates to a Clight program [cp] that
      [Compiler.transf_clight_program] compiles to an Asm program [tp],
      every predicate [A] on the functions a run may call and every
      invariant [E] on the local environments of a function, if the body
      of every internal function in [A] is in [stmt_fragment] and in
      [stmt_calls] (every function that one of its calls designates is in
      [A], at every environment in [E]), [function_entry1] establishes
      [E], [step1_lean_matched] holds at the [Callstate] of every external
      function in [A], and the function that [prog_defmap cp] maps
      [prog_main cp] to is in [A], then every CompCert [initial_state]
      [S0] of [cp] is related by [state_match] to a Lean [InitialState]
      [L0], and for every Lean [Steps] at [FunctionEntry1] with the
      model's [allocator] from [L0] to the Lean state that returns the
      value of [Vint i] to [stop] in some memory: its traces are [n] empty
      traces for some [n], and [Asm.semantics tp] terminates with the
      empty trace and the result [i] ([lean_terminates]: an initial state,
      a counted run, a final state).  The functions of [cp] outside [A],
      external functions among them, are not constrained: the hypotheses
      concern only the functions that the calls of a run from [S0] reach.
      The conclusion is under [StrictProp.Squash], as in
      [star_step1_lean_of_calls]: the imported [Steps] eliminates only
      into [SProp].  The returning state is stated directly; Lean's
      [FinalState] is not in the export.
    - [lean_asm_terminates]: its corollary when every function that
      [Genv.find_funct] finds in [cp] is internal with a body in
      [stmt_fragment] ([fundef_internal], Layout.v), at
      [A := fundef_internal], which admits no external function, and
      [E] the trivial invariant.
    - [return_zero_asm_terminates]: the instance of [lean_asm_terminates]
      at [return_zero_program] (Layout.v), a program written in Rocq.

    The file ends with the [Print Assumptions] of its three theorems. *)
From compcert Require Import Coqlib Maps Errors Integers Values AST Ctypes Clight Globalenvs Events.
From compcert Require Smallstep Compiler Asm.
From Stdlib Require StrictProp.
From LeanImport Require Lean.
Require Bridge.ImportStep Bridge.KeepOpt.
Require Import Bridge.Types Bridge.Stmt Bridge.Value Bridge.Program Bridge.EvalExpr Bridge.Statement Bridge.Layout
  Bridge.Initial Bridge.BackendCertificateSemantics.

Module L := Bridge.ImportStep.

Local Abbreviation CM p r := (L.LeanCodegen_CompCert_V318_Concrete_clightModel p r).
Local Abbreviation LInput p := (L.LeanCodegen_CompCert_V318_Concrete_CheckedProgram_input p).
Local Abbreviation LReturning p r := (L.LeanCodegen_CompCert_V318_ClightSemantics_State_returning (CM p r)).
Local Abbreviation LStop p r := (L.LeanCodegen_CompCert_V318_ClightSemantics_Continuation_stop (CM p r)).
Local Abbreviation LInitial p r :=
  (L.LeanCodegen_CompCert_V318_ClightSemantics_InitialState (CM p r) (LInput p)).
Local Abbreviation LFE1 p r :=
  (L.LeanCodegen_CompCert_V318_ClightSemantics_FunctionEntry1 (CM p r) (L.LeanCodegen_CompCert_V318_Concrete_allocator p r)).
Local Abbreviation LSteps p r :=
  (L.LeanCodegen_CompCert_V318_ClightSemantics_Steps (CM p r) (LFE1 p r)).

(** S7 from Lean to Asm at programs with external functions
    ([star_step1_lean_of_calls]): the hypotheses restrict the functions
    that the calls of a run reach ([A]), not the functions of the global
    environment; [state_allowed] at [S0] comes from [initial_state cp S0]
    and [A] at the definition of [prog_main cp]
    ([state_allowed_initial]). *)
Theorem lean_asm_terminates_of_calls p r cp tp A E S0 :
  program_of_lean (LInput p) = OK cp ->
  Compiler.transf_clight_program cp = OK tp ->
  (forall f, A (Internal f) -> stmt_fragment f (fn_body f) /\ stmt_calls (Clight.globalenv cp) A E f (fn_body f)) ->
  (forall f vargs m e le m', function_entry1 (Clight.globalenv cp) f vargs m e le m' -> E f e) ->
  (forall ef tys ty cc vargs k m, A (External ef tys ty cc) ->
     step1_lean_matched p r cp (Callstate (External ef tys ty cc) vargs k m)) ->
  (forall fd, (prog_defmap cp) ! (prog_main cp) = Some (Gfun fd) -> A fd) ->
  initial_state cp S0 ->
  exists L0, Box (LInitial p r L0) /\ state_match p r L0 S0 /\
    forall Es i s,
      Box (LSteps p r L0 Es (LReturning p r (val_to_lean (Vint i)) (LStop p r) s)) ->
      Box (StrictProp.Squash ((exists n, Es = empty_traces p r n) /\
        lean_terminates (Asm.semantics tp) E0 i)).
Proof.
  intros P C Pa Pe Px Pm I0.
  destruct (initial_state_match p r cp S0 P I0) as (L0 & B0 & M0).
  exists L0. refine (conj B0 (conj M0 _)).
  intros Es i s H.
  assert (Z : state_allowed (Clight.globalenv cp) A E S0).
  { refine (state_allowed_initial cp A E S0 (fun f Af => proj1 (Pa f Af)) _ I0).
    intros b fd Hb Hf. apply Pm. apply (proj2 (Genv.find_def_symbol cp (prog_main cp) (Gfun fd))).
    exists b. exact (conj Hb (proj1 (Genv.find_funct_ptr_iff _ b fd) Hf)). }
  destruct (star_step1_lean_of_calls p r cp A E L0 S0 Es _ P Pa Pe Px Z M0 H) as [Q].
  apply box. destruct Q as [Q]. apply StrictProp.squash.
  destruct Q as [N (S' & St & Mf)]. split; [exact N|].
  destruct S' as [f s1 k e le m | fd args k m | v' k' m']; cbn [state_match] in Mf; try contradiction.
  destruct Mf as (Ev & Ck & _).
  apply (f_equal val_of_lean) in Ev. rewrite !val_of_to in Ev. subst v'.
  destruct k'; cbn [cont_match] in Ck; try contradiction.
  destruct (Smallstep.star_starN St) as [n0 Sn].
  apply (lean_forward_simulation_preserves_termination _ _ (lean_transf_clight_program_certificate cp tp C)).
  exact (@Lean_terminates (Clight.semantics1 cp) E0 i S0 (Returnstate (Vint i) Kstop m') n0 I0 Sn
    (final_state_intro i m')).
Qed.

(** The corollary of [lean_asm_terminates_of_calls] when every function
    that [Genv.find_funct (Clight.globalenv cp)] finds is internal with a
    body in [stmt_fragment] ([fundef_internal]), at [A := fundef_internal]
    and the trivial invariant on environments: no external function is
    admitted, so no program that declares one meets the hypothesis. *)
Theorem lean_asm_terminates p r cp tp S0 :
  program_of_lean (LInput p) = OK cp ->
  Compiler.transf_clight_program cp = OK tp ->
  (forall v fd, Genv.find_funct (Clight.globalenv cp) v = Some fd -> fundef_internal fd) ->
  initial_state cp S0 ->
  exists L0, Box (LInitial p r L0) /\ state_match p r L0 S0 /\
    forall Es i s,
      Box (LSteps p r L0 Es (LReturning p r (val_to_lean (Vint i)) (LStop p r) s)) ->
      Box (StrictProp.Squash ((exists n, Es = empty_traces p r n) /\
        lean_terminates (Asm.semantics tp) E0 i)).
Proof.
  intros P C Fi I0.
  refine (lean_asm_terminates_of_calls p r cp tp fundef_internal (fun _ _ => True) S0 P C _ _ _ _ I0).
  - intros f Ff. exact (conj Ff (proj1 (calls_of_funct _ fundef_internal (fun _ _ => True) f Fi) _)).
  - intros; exact I.
  - intros ef tys ty cc vargs k m [].
  - intros fd D. destruct (proj1 (Genv.find_def_symbol cp (prog_main cp) (Gfun fd)) D) as (b & _ & F).
    apply (Fi (Vptr b Ptrofs.zero) fd). rewrite Genv.find_funct_find_funct_ptr.
    exact (proj2 (Genv.find_funct_ptr_iff _ b fd) F).
Qed.

(** An instance of [lean_asm_terminates]: [return_zero_program] (Layout.v),
    whose one function [main] of type [int (void)] returns the [int] 0, is
    the program of the Lean checked program [p] of an input [u]
    ([program_of_lean_surjective], and [checked_of] of KeepOpt.v).  For every
    runtime [r] and every Asm program [tp] that
    [Compiler.transf_clight_program] gives for it, its initial state [S0] is
    related to a Lean [InitialState] [L0], there is a Lean [Steps] from [L0]
    to the Lean state that returns the value of [Vint Int.zero] to [stop]
    (from CompCert's run, by [star_step1_match_of_program]), and
    [Asm.semantics tp] terminates with the empty trace and the result 0,
    under [StrictProp.Squash] ([lean_asm_terminates]). *)
Corollary return_zero_asm_terminates r tp :
  Compiler.transf_clight_program return_zero_program = OK tp ->
  exists p S0 L0 Es s,
    program_of_lean (LInput p) = OK return_zero_program /\
    initial_state return_zero_program S0 /\ Box (LInitial p r L0) /\ state_match p r L0 S0 /\
    Box (LSteps p r L0 Es (LReturning p r (val_to_lean (Vint Int.zero)) (LStop p r) s)) /\
    Box (StrictProp.Squash (lean_terminates (Asm.semantics tp) E0 Int.zero)).
Proof.
  intros C.
  assert (F : Forall (fun e => globdef_from_lean (snd e)) (prog_defs return_zero_program)).
  { constructor; [exact I | constructor]. }
  destruct (program_of_lean_surjective return_zero_program F) as (u & _ & Pu).
  assert (Hc : exists ce, build_composite_env (list_of_lean composite_of_lean
                 (L.LeanCodegen_CompCert_V318_Clight_ProgramInput_compositeTypes u)) = OK ce).
  { pose proof Pu as Q. unfold program_of_lean in Q. apply make_program_fields in Q.
    destruct Q as (_ & _ & _ & _ & B). exists (prog_comp_env return_zero_program). exact B. }
  set (p := Bridge.KeepOpt.checked_of u Hc).
  assert (P : program_of_lean (LInput p) = OK return_zero_program) by exact Pu.
  pose proof return_zero_program_internal as Fi.
  destruct (Genv.init_mem_exists return_zero_program) as [m0 M].
  { intros id v [E | []]. discriminate E. }
  set (S0 := Callstate (Internal main_return_zero) nil Kstop m0).
  assert (I0 : initial_state return_zero_program S0).
  { apply (initial_state_intro return_zero_program 1%positive); [exact M | reflexivity | reflexivity | reflexivity]. }
  assert (St : Smallstep.star step1 (Clight.globalenv return_zero_program) S0 E0
                 (Returnstate (Vint Int.zero) Kstop m0)).
  { eapply Smallstep.star_two.
    - apply step_internal_function. econstructor; [constructor | constructor | constructor | reflexivity].
    - eapply step_return_1; [constructor | reflexivity | reflexivity].
    - reflexivity. }
  destruct (lean_asm_terminates p r return_zero_program tp S0 P C Fi I0) as (L0 & B0 & M0 & T).
  destruct (star_step1_match_of_program p r return_zero_program L0 S0 E0 _ P Fi
    (state_internal_initial return_zero_program S0 Fi I0) M0 St) as (_ & n & L' & BS & ML).
  destruct L' as [fl s1 kl locals temps sm | fdl args kl sm | v kl sm]; cbn [state_match] in ML;
    try contradiction.
  destruct ML as (Ev & Ck & _). subst v.
  destruct kl; cbn [cont_match] in Ck; try contradiction.
  exists p, S0, L0, (empty_traces p r n), sm.
  refine (conj P (conj I0 (conj B0 (conj M0 (conj BS _))))).
  destruct (T _ Int.zero sm BS) as [Q]. apply box. destruct Q as [Q]. apply StrictProp.squash. exact (proj2 Q).
Qed.

Print Assumptions Bridge.Compose.lean_asm_terminates_of_calls.
Print Assumptions Bridge.Compose.lean_asm_terminates.
Print Assumptions Bridge.Compose.return_zero_asm_terminates.
