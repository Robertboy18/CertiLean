(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** The short path to one end-to-end theorem, Rocq side.

    Trust: Lean's kernel checks the premise, Rocq checks the rest, the
    compilation from Clight to Asm is a premise.

    Each result is proved once at the Clight level, as the termination
    of the Clight program with the result [i] and the empty trace
    ([lean_terminates], audit/compcert/BackendCertificateSemantics.v), and
    composed with a simulation once ([asm_behaves_of_terminates]).

    - [box_squash]: the imported Lean [Steps] eliminates only into [SProp],
      so the Lean side reaches Rocq under [Box (StrictProp.Squash _)].  Lean's
      own [Classical.choice] (imported as [ImportStep.Classical_choice], one
      of Lean's three axioms) takes the squash off: [Box (Squash P) -> P].
    - [lean_clight_terminates_of_calls]: for a checked program [p] whose
      input translates to [cp], under the hypotheses of
      [lean_asm_terminates_of_calls] (audit/bridge/rocq/Compose.v) on the
      functions a run may call, if [S0] is an initial state of [cp] and
      every Lean [InitialState] of [p] at the runtime [r] has a Lean
      [Steps] run (at [FunctionEntry1] with the model's [allocator]) to the
      state that returns [Vint i] to [stop] ([lean_runs_to_return], the
      Lean premise), then [lean_terminates (Clight.semantics1 cp) E0 i].
    - [terminates_behaves_unique], at every determinate semantics:
      termination with an output trace [t] and [i] gives [Terminates t
      i] as its one behaviour.
    - [asm_behaves_of_terminates], the assembly step, at every Clight
      program [cp], Asm program [tp] and [i]: from [lean_terminates
      (Clight.semantics1 cp) E0 i], the project's simulation record
      [lean_forward_simulation (Clight.semantics1 cp) (Asm.semantics tp)]
      (the fields of CompCert's [forward_simulation] without its
      public-symbol field; CompCert's record gives it by
      [lean_forward_simulation_of_compcert]) and [determinate
      (Asm.semantics tp)], [Terminates E0 i] is a behaviour of
      [Asm.semantics tp] and its only behaviour ([terminates_unique],
      audit/compcert/DeterminateTermination.v).  No proof of CompCert is
      applied: the simulation is a premise, not CompCert's proof.
    - [lean_asm_behaves_unique_of_calls]: the two composed, at every [tp].
    - [lean_asm_behaves_unique_of_premises]: the same at the program
      premises as one hypothesis [bridge_premises cp R A]
      (rocq/BridgeCheck.v), at every [A]; [lean_asm_behaves_unique_of_check]
      is its corollary at [bridge_check cp R = true], and
      [lean_clight_terminates_of_check] its Clight-level form.
    - [lean_runs_to_return_of_final], at every checked program [p] and
      runtime [r]: a Lean run from every initial state to a [FinalState]
      with the word [word] (the conclusion of Lean's run statements) is
      the Lean premise [lean_runs_to_return] at [uint32_of_lean word].
    - [entry_terminates e] and [entry_behaves e]: the Clight and the Asm
      conclusion at an imported entry [e : BridgeGeneralEntry.Entry]
      (compose/GeneralEntryStatement.lean); [entry_behaves_of_terminates]
      gives the second from the first.
    - [main_runs_terminates], the run theorem at every
      zero-parameter main and runtime: at every input [i], identifier
      [x], function [main], word [w], external check [R] and family [rt]
      of Lean runtimes (one at each Clight program), the program [i] with
      [main] appended translates to a [cq] that terminates with [w], from
      [bridge_check _ R] there, the Lean step at [rt cq] of each external
      function that [R] admits (at the checked program and each
      translation [cq]), and [MainRunsAt i x main w (rt cq)].
    - [entry_runs_terminates], the entry theorem at every
      runtime: [main_runs_terminates] at the C0 wrapper of an entry [e],
      [entry_terminates e] from [Entry.RunsAt e (rt cq)].
    - [entry_runs_behaves]: its corollary at the empty runtime
      [no_runtime], [entry_behaves e] from the imported statement
      [Entry.Runs e] (the run of the entry program of [e] to its word at
      every runtime; Lean proves it from [Entry.RunsAt e] at every
      runtime as [Entry.runs_of_at]) and the boolean [bridge_check] at
      the entry program, every external admitted by [R].
      compose/ContractEntry.v states the corollary at the runtime of every
      table of CompCert contracts ([entry_runs_behaves_at]).
    - [entry_runs_instance]: [entry_runs_behaves] with
      [entry_check] at the input of [e] in place of [bridge_check] at the
      entry program ([entry_bridge_check], rocq/EntryCheck.v), a boolean
      that evaluation decides at an exported [e].  compose/ToneEntry.v
      proves the tone theorem (premise [ToneEntryRuns]) and the flipLoop
      instance as its corollaries.
    - [entry_runs_arguments], from one argument list to all:
      [entry_check] at [e] gives [entry_behaves e'] at every entry [e']
      with the input, callee, temporary and function of [e] and arguments
      of the same Clight types ([entry_check_arguments], EntryCheck.v),
      under the imported statement [Entry.Runs e'] at [e']'s own argument
      list.  The Lean side gives [Entry.Runs e'] at every argument from a
      scalar total: certify --bridge proves it by
      LeanCodegenCertify.entry_runs_of_total
      (LeanCodegenCertify/EntryRuns.lean:124) from f.codegen.total, with
      no Returns premise.

    Open: a checked boundary identifying [cq] with the
    Clight that CompCert's front end produces from Lean's emitted C file:
    [cq] is our Clight program of the emitted C, not the
    output of CompCert's parser.
    compose/run.sh checks the [Print Assumptions] of each theorem here
    against compose/trusted-assumptions.txt (Lean's three axioms as
    imported, CompCert's parameters, Rocq's real-number axioms, the import
    flags) in fail mode.  The compilation from Clight to Asm stays a
    premise of every Asm theorem here ([lean_forward_simulation
    (Clight.semantics1 cq) (Asm.semantics tp)]); none applies CompCert's
    proof.  The file ends with the [Print Assumptions] of the theorems. *)
From compcert Require Import Coqlib Maps Errors Integers Values AST Ctypes Clight Globalenvs Events.
From compcert Require Smallstep Behaviors Asm.
From Stdlib Require StrictProp.
From LeanImport Require Lean.
Require Bridge.ImportStep.
Require Import Bridge.Types Bridge.Stmt Bridge.Value Bridge.Program Bridge.EvalExpr Bridge.Statement Bridge.Layout
  Bridge.Initial Bridge.BackendCertificateSemantics Bridge.Compose Bridge.BridgeCheck Bridge.EntryCheck.
Require Bridge.DeterminateTermination Bridge.EntryCompose Bridge.External Bridge.KeepOpt.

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

(** The squash of a [Prop] comes off with Lean's [Classical.choice]. *)
Lemma box_squash (P : Prop) : Box (StrictProp.Squash P) -> P.
Proof.
  intros [H]. apply (L.Classical_choice P). destruct H as [Hp]. exact (L.Nonempty_intro P Hp).
Qed.

(** The Lean premise: from every Lean initial state of [p] at the runtime
    [r], a run to the state that returns [Vint i] to [stop]. *)
Definition lean_runs_to_return p r i : Prop :=
  forall L0, Box (LInitial p r L0) ->
    Box (StrictProp.Squash (exists Es s, Box (LSteps p r L0 Es (LReturning p r (val_to_lean (Vint i)) (LStop p r) s)))).

(** [lean_asm_terminates_of_calls] (rocq/Compose.v) at the Clight level,
    with the Lean run from the premise and no squash: at every checked
    program [p], runtime [r], allowed functions [A] with environments [E]
    and initial state [S0] of [cp], under the hypotheses of
    [lean_asm_behaves_unique_of_calls] below, [cp] terminates with [i] and
    the empty trace ([lean_terminates], BackendCertificateSemantics.v). *)
Lemma lean_clight_terminates_of_calls p r cp A E i S0 :
  program_of_lean (LInput p) = OK cp ->
  (forall f, A (Internal f) -> stmt_fragment f (fn_body f) /\ stmt_calls (Clight.globalenv cp) A E f (fn_body f)) ->
  (forall f vargs m e le m', function_entry1 (Clight.globalenv cp) f vargs m e le m' -> E f e) ->
  (forall ef tys ty cc vargs k m, A (External ef tys ty cc) ->
     step1_lean_matched p r cp (Callstate (External ef tys ty cc) vargs k m)) ->
  (forall fd, (prog_defmap cp) ! (prog_main cp) = Some (Gfun fd) -> A fd) ->
  initial_state cp S0 ->
  lean_runs_to_return p r i ->
  lean_terminates (Clight.semantics1 cp) E0 i.
Proof.
  intros P Pa Pe Px Pm I0 H.
  destruct (initial_state_match p r cp S0 P I0) as (L0 & B0 & M0).
  destruct (box_squash _ (H L0 B0)) as (Es & s & R).
  assert (Z : state_allowed (Clight.globalenv cp) A E S0).
  { refine (state_allowed_initial cp A E S0 (fun f Af => proj1 (Pa f Af)) _ I0).
    intros b fd Hb Hf. apply Pm. apply (proj2 (Genv.find_def_symbol cp (prog_main cp) (Gfun fd))).
    exists b. exact (conj Hb (proj1 (Genv.find_funct_ptr_iff _ b fd) Hf)). }
  pose proof (box_squash _ (star_step1_lean_of_calls p r cp A E L0 S0 Es _ P Pa Pe Px Z M0 R)) as Q.
  destruct Q as [N (S' & St & Mf)].
  destruct S' as [f s1 k e le m | fd args k m | v' k' m']; cbn [state_match] in Mf; try contradiction.
  destruct Mf as (Ev & Ck & _).
  apply (f_equal val_of_lean) in Ev. rewrite !val_of_to in Ev. subst v'.
  destruct k'; cbn [cont_match] in Ck; try contradiction.
  destruct (Smallstep.star_starN St) as [n0 Sn].
  exact (@Lean_terminates (Clight.semantics1 cp) E0 i S0 (Returnstate (Vint i) Kstop m') n0 I0 Sn
    (final_state_intro i m')).
Qed.

(** At every determinate semantics [L], trace [t] with [output_trace t]
    and result [i]: if [L] terminates with [t] and [i] ([lean_terminates]),
    [Terminates t i] is a behaviour of [L] and its only behaviour
    ([lean_terminates_behaves], EntryCompose.v; [terminates_unique],
    audit/compcert/DeterminateTermination.v). *)
Lemma terminates_behaves_unique L t i :
  lean_terminates L t i -> Events.output_trace t -> Smallstep.determinate L ->
  Behaviors.program_behaves L (Behaviors.Terminates t i) /\
  (forall beh, Behaviors.program_behaves L beh -> beh = Behaviors.Terminates t i).
Proof.
  intros T O D. pose proof (Bridge.EntryCompose.lean_terminates_behaves _ _ _ T) as Bh.
  exact (conj Bh (Bridge.DeterminateTermination.terminates_unique _ D t i Bh O)).
Qed.

(** THE ASSEMBLY STEP, once, at every Clight program [cp], Asm program
    [tp] and word [i]: if [cp] terminates with [i] and the empty trace,
    then under the project's simulation record [lean_forward_simulation
    (Clight.semantics1 cp) (Asm.semantics tp)] (BackendCertificateSemantics.v:
    the fields of CompCert's [forward_simulation] without its public-symbol
    equation, which [Public.pub_diff_no_sim], frontend/rocq/Public.v, shows
    false between our program and ccomp's assembly; CompCert's
    [forward_simulation] gives it by [lean_forward_simulation_of_compcert])
    and [determinate (Asm.semantics tp)], [Terminates E0 i] is a behaviour of
    [Asm.semantics tp] and its only behaviour: [terminates_behaves_unique]
    after the simulation ([lean_forward_simulation_preserves_termination]). *)
Theorem asm_behaves_of_terminates cp tp i :
  lean_terminates (Clight.semantics1 cp) E0 i ->
  lean_forward_simulation (Clight.semantics1 cp) (Asm.semantics tp) ->
  Smallstep.determinate (Asm.semantics tp) ->
  Behaviors.program_behaves (Asm.semantics tp) (Behaviors.Terminates E0 i) /\
  (forall beh, Behaviors.program_behaves (Asm.semantics tp) beh -> beh = Behaviors.Terminates E0 i).
Proof.
  intros T Fs Dt.
  exact (terminates_behaves_unique _ E0 i (lean_forward_simulation_preserves_termination _ _ Fs E0 i T) I Dt).
Qed.

Theorem lean_asm_behaves_unique_of_calls p r cp A E i :
  program_of_lean (LInput p) = OK cp ->
  (forall f, A (Internal f) -> stmt_fragment f (fn_body f) /\ stmt_calls (Clight.globalenv cp) A E f (fn_body f)) ->
  (forall f vargs m e le m', function_entry1 (Clight.globalenv cp) f vargs m e le m' -> E f e) ->
  (forall ef tys ty cc vargs k m, A (External ef tys ty cc) ->
     step1_lean_matched p r cp (Callstate (External ef tys ty cc) vargs k m)) ->
  (forall fd, (prog_defmap cp) ! (prog_main cp) = Some (Gfun fd) -> A fd) ->
  (exists S0, initial_state cp S0) ->
  lean_runs_to_return p r i ->
  forall tp,
  lean_forward_simulation (Clight.semantics1 cp) (Asm.semantics tp) ->
  Smallstep.determinate (Asm.semantics tp) ->
  Behaviors.program_behaves (Asm.semantics tp) (Behaviors.Terminates E0 i) /\
  (forall beh, Behaviors.program_behaves (Asm.semantics tp) beh -> beh = Behaviors.Terminates E0 i).
Proof.
  intros P Pa Pe Px Pm [S0 I0] H tp.
  exact (asm_behaves_of_terminates cp tp i (lean_clight_terminates_of_calls p r cp A E i S0 P Pa Pe Px Pm I0 H)).
Qed.

(** The short path from the program premises ([bridge_premises],
    rocq/BridgeCheck.v) at the allowed functions [A] and [E := env_in],
    with the externals in [A] restricted to [R].  What stays a premise:
    the step of each external function that [R] admits
    ([step1_lean_matched], a statement on the Lean runtime's semantics of
    the call, not a boolean; at [R := fun _ _ _ _ => false] it holds
    vacuously, and at the runtime [no_runtime] at every [R],
    [step1_lean_matched_no_runtime]) and the Lean premise. *)
Theorem lean_asm_behaves_unique_of_premises p r cp R A i :
  program_of_lean (LInput p) = OK cp ->
  bridge_premises cp R A ->
  (forall ef tys ty cc vargs k m, R ef tys ty cc = true ->
     step1_lean_matched p r cp (Callstate (External ef tys ty cc) vargs k m)) ->
  lean_runs_to_return p r i ->
  forall tp,
  lean_forward_simulation (Clight.semantics1 cp) (Asm.semantics tp) ->
  Smallstep.determinate (Asm.semantics tp) ->
  Behaviors.program_behaves (Asm.semantics tp) (Behaviors.Terminates E0 i) /\
  (forall beh, Behaviors.program_behaves (Asm.semantics tp) beh -> beh = Behaviors.Terminates E0 i).
Proof.
  intros P (Pa & Pe & Pr & Pm & I0) Px H.
  exact (lean_asm_behaves_unique_of_calls p r cp A env_in i P Pa Pe
    (fun ef tys ty cc vargs k m Af => Px ef tys ty cc vargs k m (Pr ef tys ty cc Af)) Pm I0 H).
Qed.

(** The short path from the check (R3): one computation [bridge_check cp
    R = true] gives the program premises at [A := bridge_allowed cp] (the
    functions reachable from [prog_main], [bridge_check_sound]). *)
Corollary lean_asm_behaves_unique_of_check p r cp R i :
  program_of_lean (LInput p) = OK cp ->
  bridge_check cp R = true ->
  (forall ef tys ty cc vargs k m, R ef tys ty cc = true ->
     step1_lean_matched p r cp (Callstate (External ef tys ty cc) vargs k m)) ->
  lean_runs_to_return p r i ->
  forall tp,
  lean_forward_simulation (Clight.semantics1 cp) (Asm.semantics tp) ->
  Smallstep.determinate (Asm.semantics tp) ->
  Behaviors.program_behaves (Asm.semantics tp) (Behaviors.Terminates E0 i) /\
  (forall beh, Behaviors.program_behaves (Asm.semantics tp) beh -> beh = Behaviors.Terminates E0 i).
Proof.
  intros P C. exact (lean_asm_behaves_unique_of_premises p r cp R _ i P (bridge_check_sound cp R C)).
Qed.

(** The check at the Clight level, every checked program [p], runtime [r]
    and external check [R]: [bridge_check cp R = true], the Lean step of
    each external function that [R] admits and the Lean premise give that
    [cp] terminates with [i] and the empty trace.  The statement that
    composes with a simulation of [cp] other than the backend's
    ([c5_terminates], frontend/rocq/C5.v). *)
Theorem lean_clight_terminates_of_check p r cp R i :
  program_of_lean (LInput p) = OK cp ->
  bridge_check cp R = true ->
  (forall ef tys ty cc vargs k m, R ef tys ty cc = true ->
     step1_lean_matched p r cp (Callstate (External ef tys ty cc) vargs k m)) ->
  lean_runs_to_return p r i ->
  lean_terminates (Clight.semantics1 cp) E0 i.
Proof.
  intros P C Px H. destruct (bridge_check_sound cp R C) as (Pa & Pe & Pr & Pm & [S0 I0]).
  exact (lean_clight_terminates_of_calls p r cp _ env_in i S0 P Pa Pe
    (fun ef tys ty cc vargs k m Af => Px ef tys ty cc vargs k m (Pr ef tys ty cc Af)) Pm I0 H).
Qed.

(** * R4: the Lean premise from a run to a final state *)

Local Abbreviation LFinal p r := (L.LeanCodegen_CompCert_V318_ClightSemantics_FinalState (CM p r)).

(** The Lean premise from the conclusion of Lean's run statements, at
    every checked program [p], runtime [r] and word [word]: if every Lean
    initial state of [p] at [r] has a Lean [Steps] run (at [FunctionEntry1]
    with the model's [allocator]) to a state that [FinalState] accepts
    with the result [word], then [lean_runs_to_return p r (uint32_of_lean
    word)].  [FinalState] holds only at the state that returns [int word]
    to [stop]. *)
Lemma lean_runs_to_return_of_final p r word :
  Box (forall L0, LInitial p r L0 ->
    L.Exists _ (fun Es => L.Exists _ (fun s => Lean.And (LSteps p r L0 Es s) (LFinal p r s word)))) ->
  lean_runs_to_return p r (Bridge.Expr.uint32_of_lean word).
Proof.
  intros [G] L0 [B0]. rewrite val_int_lean. constructor.
  destruct (G L0 B0) as [Es X]. destruct X as [s X]. destruct X as [St F].
  refine (match F in L.LeanCodegen_CompCert_V318_ClightSemantics_FinalState _ s' b
    return (Lean.eq b word -> LSteps p r L0 Es s' ->
      StrictProp.Squash (exists Es s, Box (LSteps p r L0 Es
        (LReturning p r (L.LeanCodegen_CompCert_V318_Concrete_Value_int word) (LStop p r) s)))) with
    | L.LeanCodegen_CompCert_V318_ClightSemantics_FinalState_main _ bits m => fun Eb St' => _
    end (Lean.eq_refl _) St).
  destruct Eb. exact (StrictProp.squash (ex_intro _ Es (ex_intro _ m (box _ St')))).
Qed.

Local Abbreviation LCType := L.LeanCodegen_CompCert_V318_Clight_CType.
(** * The conclusions at an imported entry *)

Local Abbreviation LEntry := L.BridgeGeneralEntry_Entry.
Local Abbreviation LRuntime := L.LeanCodegen_CompCert_V318_Concrete_Runtime_Interface.
Local Abbreviation LEInput := L.BridgeGeneralEntry_Entry_input.

(** The entry [int entry(void) { temp = callee(args); return temp; }] of [e]. *)
Definition entry_function (e : LEntry) : L.LeanCodegen_CompCert_V318_Clight_Function :=
  L.LeanCodegen_EmitC_EntryPointClight_callEntry (L.BridgeGeneralEntry_Entry_callee e)
    (L.BridgeGeneralEntry_Entry_temp e) (L.BridgeGeneralEntry_Entry_fn e) (L.BridgeGeneralEntry_Entry_arguments e).

(** The Clight conclusion at [e]: the input of [e] with the entry appended
    as [main] translates to a [cq] (our Clight program of the emitted C of
    the entry program), and [cq] terminates with the word of [e] and the
    empty trace.  It composes with every simulation of [Clight.semantics1
    cq] that keeps termination: the backend's ([entry_behaves_of_terminates])
    and C5's front end ([c5_terminates], frontend/rocq/C5.v). *)
Definition entry_terminates (e : LEntry) : Prop :=
  exists cq, program_of_lean (L.LeanCodegen_EmitC_EntryPointClight_zeroParameterProgram (LEInput e)
    (L.BridgeGeneralEntry_Entry_entry e) (entry_function e)) = OK cq /\
  lean_terminates (Clight.semantics1 cq) E0 (Bridge.Expr.uint32_of_lean (L.BridgeGeneralEntry_Entry_word e)).

(** The conclusion at [e]: the input of [e] with the entry appended as
    [main] translates to a [cq] (our Clight program of the emitted C of
    the entry program), and for every Asm program [tp] with the project's
    simulation record [lean_forward_simulation (Clight.semantics1 cq)
    (Asm.semantics tp)] and [determinate (Asm.semantics tp)] as premises,
    [Terminates E0 (uint32_of_lean (word e))] is a behaviour of
    [Asm.semantics tp] and its only behaviour. *)
Definition entry_behaves (e : LEntry) : Prop :=
  exists cq, program_of_lean (L.LeanCodegen_EmitC_EntryPointClight_zeroParameterProgram (LEInput e)
    (L.BridgeGeneralEntry_Entry_entry e) (entry_function e)) = OK cq /\
  forall tp,
  lean_forward_simulation (Clight.semantics1 cq) (Asm.semantics tp) ->
  Smallstep.determinate (Asm.semantics tp) ->
  Behaviors.program_behaves (Asm.semantics tp)
    (Behaviors.Terminates E0 (Bridge.Expr.uint32_of_lean (L.BridgeGeneralEntry_Entry_word e))) /\
  (forall beh, Behaviors.program_behaves (Asm.semantics tp) beh ->
     beh = Behaviors.Terminates E0 (Bridge.Expr.uint32_of_lean (L.BridgeGeneralEntry_Entry_word e))).

(** [asm_behaves_of_terminates] at every entry [e]. *)
Corollary entry_behaves_of_terminates e : entry_terminates e -> entry_behaves e.
Proof. intros (cq & P & T). exists cq. split; [exact P|]. intros tp. exact (asm_behaves_of_terminates cq tp _ T). Qed.

(** * The run statement of an entry, with the boolean check at the entry program *)

Local Abbreviation LZero := L.LeanCodegen_EmitC_EntryPointClight_zeroParameterProgram.

(** THE RUN THEOREM AT EVERY ZERO-PARAMETER MAIN AND RUNTIME, at every
    imported input [i], identifier [x], function [main], word [w], check
    [R] and runtime family [rt] (all instances, not one example): if [i]
    has CompCert's composite environment [C], every translation [cq] of
    the program [LZero i x main] ([i] with [main] appended as its [main])
    passes [bridge_check cq R], each external function that [R] admits
    takes its Lean step ([step1_lean_matched] at [rt cq], from every call
    state) at [checked_of (LZero i x main) C] (rocq/KeepOpt.v) and [cq],
    and [MainRunsAt i x main w (rt cq)] holds
    (compose/GeneralEntryStatement.lean: every initial state of every
    checked program with that input runs at [rt cq] to a [FinalState]
    with the word [w]), then that program translates to a [cq] that
    terminates with [w] and the empty trace.  [entry_runs_terminates] is
    it at the C0 wrapper [callEntry]; an entry that reads a field of the
    object its call returns is it at its own [main]. *)
Theorem main_runs_terminates i x main w R (rt : Clight.program -> LRuntime)
  (C : exists ce, build_composite_env (list_of_lean composite_of_lean
    (L.LeanCodegen_CompCert_V318_Clight_ProgramInput_compositeTypes i)) = OK ce) :
  (forall cq, program_of_lean (LZero i x main) = OK cq -> bridge_check cq R = true) ->
  (forall cq, program_of_lean (LZero i x main) = OK cq ->
   forall ef tys ty cc vargs k m, R ef tys ty cc = true ->
   step1_lean_matched (Bridge.KeepOpt.checked_of (LZero i x main) C) (rt cq) cq
     (Callstate (External ef tys ty cc) vargs k m)) ->
  (forall cq, program_of_lean (LZero i x main) = OK cq ->
   Box (L.BridgeGeneralEntry_MainRunsAt i x main w (rt cq))) ->
  exists cq, program_of_lean (LZero i x main) = OK cq /\
    lean_terminates (Clight.semantics1 cq) E0 (Bridge.Expr.uint32_of_lean w).
Proof.
  intros B X H.
  set (q := Bridge.KeepOpt.checked_of (LZero i x main) C).
  destruct (Bridge.KeepOpt.checked_program (LZero i x main) C) as [cq P].
  destruct (H cq P) as [G].
  exists cq. split; [exact P|].
  exact (lean_clight_terminates_of_check q (rt cq) cq R _ P (B cq P) (X cq P)
    (lean_runs_to_return_of_final q _ _ (box _ (G q (Lean.eq_refl _))))).
Qed.

(** THE ENTRY THEOREM AT EVERY RUNTIME, at every imported entry [e],
    check [R] and runtime family [rt] (all instances, not one example):
    [main_runs_terminates] at the input, entry identifier and word of [e]
    and its C0 wrapper [entry_function e], from [Entry.RunsAt e (rt cq)]
    (compose/GeneralEntryStatement.lean: [MainRunsAt] there).
    [entry_runs_behaves] (at [no_runtime]) and [entry_runs_behaves_at]
    (compose/ContractEntry.v, at the contract runtime of every table) are
    its corollaries. *)
Corollary entry_runs_terminates e R (rt : Clight.program -> LRuntime)
  (C : exists ce, build_composite_env (list_of_lean composite_of_lean
    (L.LeanCodegen_CompCert_V318_Clight_ProgramInput_compositeTypes (LEInput e))) = OK ce) :
  (forall cq, program_of_lean (LZero (LEInput e)
     (L.BridgeGeneralEntry_Entry_entry e) (entry_function e)) = OK cq -> bridge_check cq R = true) ->
  (forall cq, program_of_lean (LZero (LEInput e)
     (L.BridgeGeneralEntry_Entry_entry e) (entry_function e)) = OK cq ->
   forall ef tys ty cc vargs k m, R ef tys ty cc = true ->
   step1_lean_matched (Bridge.KeepOpt.checked_of (LZero
     (LEInput e) (L.BridgeGeneralEntry_Entry_entry e) (entry_function e)) C) (rt cq) cq
     (Callstate (External ef tys ty cc) vargs k m)) ->
  (forall cq, program_of_lean (LZero (LEInput e)
     (L.BridgeGeneralEntry_Entry_entry e) (entry_function e)) = OK cq ->
   Box (L.BridgeGeneralEntry_Entry_RunsAt e (rt cq))) ->
  entry_terminates e.
Proof. exact (main_runs_terminates _ _ _ _ R rt C). Qed.

(** [entry_behaves e] at every imported [e] and every external check [R]
    (all instances, not one example) whose input has CompCert's composite
    environment and whose entry program passes [bridge_check _ R]
    (rocq/BridgeCheck.v, at every [cq] of the entry program), from the
    imported statement [Entry.Runs e] (compose/GeneralEntryStatement.lean:
    every initial state of every checked program with the entry
    program's input runs, at every runtime, to a [FinalState] with the
    word of [e]; Lean's kernel proves it from [Entry.RunsAt e] at every
    runtime as [Entry.runs_of_at], which is not exported).
    [entry_runs_terminates] at the runtime [no_runtime] (External.v),
    whose run calls no runtime function, so every external function is
    admitted ([step1_lean_matched_no_runtime]). *)
Theorem entry_runs_behaves e R
  (C : exists ce, build_composite_env (list_of_lean composite_of_lean
    (L.LeanCodegen_CompCert_V318_Clight_ProgramInput_compositeTypes (LEInput e))) = OK ce) :
  (forall cq, program_of_lean (L.LeanCodegen_EmitC_EntryPointClight_zeroParameterProgram (LEInput e)
     (L.BridgeGeneralEntry_Entry_entry e) (entry_function e)) = OK cq -> bridge_check cq R = true) ->
  Box (L.BridgeGeneralEntry_Entry_Runs e) -> entry_behaves e.
Proof.
  intros B [H]. apply entry_behaves_of_terminates.
  exact (entry_runs_terminates e R (fun _ => Bridge.External.no_runtime) C B
    (fun cq _ ef tys ty cc vargs k m _ => Bridge.External.step1_lean_matched_no_runtime _ cq ef tys ty cc vargs k m)
    (fun _ _ => box _ (fun q E => H q E Bridge.External.no_runtime))).
Qed.

(** [entry_runs_behaves] at every [e] and [R] (all instances, not one
    example) with the check at the input of [e]: [entry_check R] there
    gives [bridge_check _ R] at every translation of the entry program
    ([entry_bridge_check], rocq/EntryCheck.v), a boolean that evaluation
    decides at an exported [e] (compose/ToneEntry.v). *)
Theorem entry_runs_instance e R
  (C : exists ce, build_composite_env (list_of_lean composite_of_lean
    (L.LeanCodegen_CompCert_V318_Clight_ProgramInput_compositeTypes (LEInput e))) = OK ce) :
  entry_check R (LEInput e) (entry_function e) = true ->
  Box (L.BridgeGeneralEntry_Entry_Runs e) -> entry_behaves e.
Proof.
  intros E. apply (entry_runs_behaves e R C). intros cq Q.
  destruct (Bridge.KeepOpt.checked_program _ C) as [cp P].
  exact (entry_bridge_check (Bridge.KeepOpt.checked_of _ C) cp R (L.BridgeGeneralEntry_Entry_entry e)
    (entry_function e) cq P E Q).
Qed.

(** FROM ONE ARGUMENT LIST TO ALL, at every [e] and [R]: if [entry_check
    R] passes at [e], then every entry [e'] with the input, callee,
    temporary and function of [e] and arguments of the same Clight types
    ([arguments.map scalarCType]) has [entry_behaves e'], under the
    imported statement [Entry.Runs e'] at [e']'s own argument list
    ([entry_check_arguments], rocq/EntryCheck.v: the check reads the
    constants of the C0 wrapper [callEntry] only through their types).
    The Lean side gives [Entry.Runs e'] at every argument from a scalar
    total: certify --bridge proves it by
    LeanCodegenCertify.entry_runs_of_total
    (LeanCodegenCertify/EntryRuns.lean:124) from f.codegen.total, with no
    Returns premise. *)
Theorem entry_runs_arguments e R
  (C : exists ce, build_composite_env (list_of_lean composite_of_lean
    (L.LeanCodegen_CompCert_V318_Clight_ProgramInput_compositeTypes (LEInput e))) = OK ce) :
  entry_check R (LEInput e) (entry_function e) = true ->
  forall e', LEInput e' = LEInput e ->
  L.BridgeGeneralEntry_Entry_callee e' = L.BridgeGeneralEntry_Entry_callee e ->
  L.BridgeGeneralEntry_Entry_temp e' = L.BridgeGeneralEntry_Entry_temp e ->
  L.BridgeGeneralEntry_Entry_fn e' = L.BridgeGeneralEntry_Entry_fn e ->
  L.List_map_inst3 L.LeanCodegen_Runtime_Scalar LCType L.LeanCodegen_EmitC_EntryPointClight_scalarCType
    (L.BridgeGeneralEntry_Entry_arguments e') =
  L.List_map_inst3 L.LeanCodegen_Runtime_Scalar LCType L.LeanCodegen_EmitC_EntryPointClight_scalarCType
    (L.BridgeGeneralEntry_Entry_arguments e) ->
  Box (L.BridgeGeneralEntry_Entry_Runs e') -> entry_behaves e'.
Proof.
  intros E e' Hi Hc Ht Hf Ha. apply (entry_runs_instance e' R).
  - rewrite Hi. exact C.
  - unfold entry_function. rewrite Hi, Hc, Ht, Hf, (entry_check_arguments R _ _ _ _ _ _ Ha). exact E.
Qed.

Check box_squash.
Check lean_asm_behaves_unique_of_calls.
Check lean_asm_behaves_unique_of_premises.
Check lean_asm_behaves_unique_of_check.
Check lean_runs_to_return_of_final.
Check entry_runs_behaves.
Print Assumptions box_squash.
Print Assumptions lean_asm_behaves_unique_of_calls.
Print Assumptions lean_asm_behaves_unique_of_premises.
Print Assumptions lean_asm_behaves_unique_of_check.
Print Assumptions lean_runs_to_return_of_final.
Print Assumptions entry_runs_behaves.
Check entry_runs_instance.
Check entry_runs_arguments.
Print Assumptions entry_runs_instance.
Print Assumptions entry_runs_arguments.
Check terminates_behaves_unique.
Check asm_behaves_of_terminates.
Check lean_clight_terminates_of_check.
Check entry_behaves_of_terminates.
Check main_runs_terminates.
Check entry_runs_terminates.
Print Assumptions terminates_behaves_unique.
Print Assumptions asm_behaves_of_terminates.
Print Assumptions lean_clight_terminates_of_check.
Print Assumptions entry_behaves_of_terminates.
Print Assumptions entry_runs_terminates.
