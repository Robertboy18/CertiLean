(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(*
  Exact Rocq-side mirror of LeanCodegen's CompCert backend certificate.

  This file is tested against:

    tag:    v3.18
    commit: 14d616046360a0b2611ebdfc2f98368af402e1f7
    Rocq:   9.2.0
*)

From Coq Require Import Lia.
Require Import Coqlib.
Require Import Errors.
Require Import AST.
Require Import Events.
Require Import Integers.
Require Import Smallstep.
Require Import Ctypes.
Require Import Clight.
Require Import Asm.
Require Import Compiler.
Require Import ClightBackendSemantics.

Open Scope smallstep_scope.

(**
  A positive CompCert path has a counted [starN] witness. This is the exact
  progress fact used by the Lean certificate's [0 < count] branch.
*)
Lemma lean_plus_starN_positive:
  forall
    (genv state: Type)
    (step: genv -> state -> trace -> state -> Prop)
    (ge: genv)
    (source target: state)
    (t: trace),
  plus step ge source t target ->
  exists count,
    (0 < count)%nat /\
    starN step ge count source t target.
Proof.
  intros genv state step ge source target t Hplus.
  inversion Hplus as
    [source0 headTrace middle tailTrace target0 totalTrace
      Hhead Htail Htrace].
  subst source0 target0 totalTrace.
  destruct (star_starN Htail) as [tailCount HtailCounted].
  exists (S tailCount).
  split.
  - lia.
  - econstructor; eauto.
Qed.

(** Counted target executions compose while preserving trace concatenation. *)
Lemma lean_starN_trans:
  forall
    (genv state: Type)
    (step: genv -> state -> trace -> state -> Prop)
    (ge: genv)
    (leftCount: nat)
    (source middle: state)
    (leftTrace: trace),
  starN step ge leftCount source leftTrace middle ->
  forall
    (rightCount: nat)
    (rightTrace: trace)
    (target: state),
  starN step ge rightCount middle rightTrace target ->
  starN step ge (leftCount + rightCount) source
    (leftTrace ** rightTrace) target.
Proof.
  intros genv state step ge leftCount source middle leftTrace Hleft.
  induction Hleft as
    [state0
    | count source0 totalTrace headTrace middle0 tailTrace target0
        Hhead Htail IH Htrace];
    intros rightCount rightTrace finalTarget Hright.
  - simpl. exact Hright.
  - subst totalTrace.
    simpl.
    econstructor.
    + exact Hhead.
    + exact (IH rightCount rightTrace finalTarget Hright).
    + traceEq.
Qed.

(**
  This proposition has the same logical fields as
  [LeanCodegen.CompCert.V318.BackendBridge.ForwardSimulation]. Like CompCert's
  native [forward_simulation], its constructor existentially packages the
  informative index type inside [Prop]. CompCert traces specialize the Lean
  trace algebra to event lists, [E0], and [(**)].
*)
Inductive lean_forward_simulation
    (source target: Smallstep.semantics) : Prop :=
  | Lean_forward_simulation
      (index: Type)
      (order: index -> index -> Prop)
      (matchState:
        index -> Smallstep.state source -> Smallstep.state target -> Prop)
      (orderWellFounded: well_founded order)
      (matchInitial:
        forall sourceState,
          Smallstep.initial_state source sourceState ->
          exists currentIndex, exists targetState,
            Smallstep.initial_state target targetState /\
            matchState currentIndex sourceState targetState)
      (matchFinal:
        forall currentIndex sourceState targetState result,
          matchState currentIndex sourceState targetState ->
          Smallstep.final_state source sourceState result ->
          Smallstep.final_state target targetState result)
      (simulateStep:
        forall currentIndex sourceState sourceState' targetState t,
          Step source sourceState t sourceState' ->
          matchState currentIndex sourceState targetState ->
          exists nextIndex, exists targetState', exists count,
            starN (Smallstep.step target) (Smallstep.globalenv target)
              count targetState t targetState' /\
            ((0 < count)%nat \/ order nextIndex currentIndex) /\
            matchState nextIndex sourceState' targetState') :
      lean_forward_simulation source target.

(** Every native CompCert forward simulation yields the exact mirror record. *)
Theorem lean_forward_simulation_of_compcert:
  forall source target,
  forward_simulation source target ->
  lean_forward_simulation source target.
Proof.
  intros source target Hsimulation.
  destruct Hsimulation as [index order matchState properties].
  refine
    (@Lean_forward_simulation source target index order matchState
      (fsim_order_wf properties)
      (fsim_match_initial_states properties)
      (fsim_match_final_states properties) _).
  intros currentIndex sourceState sourceState' targetState t Hstep Hmatched.
  destruct
    (fsim_simulation properties
      sourceState t sourceState' Hstep
      currentIndex targetState Hmatched)
    as [nextIndex [nextTarget [[Hplus | [Hstar Horder]] Hnext]]].
  - destruct (lean_plus_starN_positive _ _ _ _ _ _ _ Hplus)
      as [count [Hpositive Hcounted]].
    exists nextIndex, nextTarget, count.
    repeat split; auto.
  - destruct (star_starN Hstar) as [count Hcounted].
    exists nextIndex, nextTarget, count.
    repeat split; auto.
Qed.

(** A complete counted terminating behavior, matching Lean's [Terminates]. *)
Inductive lean_terminates
    (sem: Smallstep.semantics)
    (t: trace)
    (result: Int.int) : Prop :=
  | Lean_terminates
      (initialState finalState: Smallstep.state sem)
      (stepCount: nat)
      (initial:
        Smallstep.initial_state sem initialState)
      (execution:
        starN (Smallstep.step sem) (Smallstep.globalenv sem)
          stepCount initialState t finalState)
      (final:
        Smallstep.final_state sem finalState result) :
      lean_terminates sem t result.

(** Transport one counted finite execution through the mirrored simulation. *)
Lemma lean_fsim_transport_starN:
  forall
    (source target: Smallstep.semantics)
    (index: Type)
    (order: index -> index -> Prop)
    (matchState:
      index -> Smallstep.state source -> Smallstep.state target -> Prop)
    (simulateStep:
      forall currentIndex sourceState sourceState' targetState t,
        Step source sourceState t sourceState' ->
        matchState currentIndex sourceState targetState ->
        exists nextIndex, exists targetState', exists count,
          starN (Smallstep.step target) (Smallstep.globalenv target)
            count targetState t targetState' /\
          ((0 < count)%nat \/ order nextIndex currentIndex) /\
          matchState nextIndex sourceState' targetState')
    (sourceCount: nat)
    (sourceState sourceState': Smallstep.state source)
    (t: trace),
  starN (Smallstep.step source) (Smallstep.globalenv source)
    sourceCount sourceState t sourceState' ->
  forall
    (targetState: Smallstep.state target)
    (currentIndex: index),
  matchState currentIndex sourceState targetState ->
  exists finalIndex, exists targetState', exists targetCount,
    starN (Smallstep.step target) (Smallstep.globalenv target)
      targetCount targetState t targetState' /\
    matchState finalIndex sourceState' targetState'.
Proof.
  intros source target index order matchState simulateStep sourceCount
    sourceState sourceState' t Hexecution.
  induction Hexecution as
    [state0
    | count source0 totalTrace headTrace middle tailTrace finalSource
        Hhead Htail IH Htrace];
    intros targetState currentIndex Hmatched.
  - exists currentIndex, targetState, O.
    split.
    + constructor.
    + exact Hmatched.
  - destruct
      (simulateStep currentIndex source0 middle targetState headTrace
        Hhead Hmatched)
      as
        [middleIndex [middleTarget [headCount
          [HheadExecution [_ HmiddleMatched]]]]].
    destruct (IH middleTarget middleIndex HmiddleMatched)
      as
        [finalIndex [finalTarget [tailCount
          [HtailExecution HfinalMatched]]]].
    exists finalIndex, finalTarget, (headCount + tailCount)%nat.
    split.
    + subst totalTrace.
      eapply lean_starN_trans; eauto.
    + exact HfinalMatched.
Qed.

(** The exact mirrored certificate preserves terminating trace and result. *)
Theorem lean_forward_simulation_preserves_termination:
  forall
    (source target: Smallstep.semantics)
    (simulation: lean_forward_simulation source target)
    (t: trace)
    (result: Int.int),
  lean_terminates source t result ->
  lean_terminates target t result.
Proof.
  intros source target simulation t result Htermination.
  destruct simulation as
    [index order matchState orderWellFounded
      matchInitial matchFinal simulateStep].
  destruct Htermination as
    [sourceInitial sourceFinal sourceCount
      Hinitial Hexecution Hfinal].
  destruct (matchInitial sourceInitial Hinitial)
    as [initialIndex [targetInitial [HtargetInitial HinitialMatched]]].
  destruct
    (lean_fsim_transport_starN
      source target index order matchState simulateStep
      sourceCount sourceInitial sourceFinal t Hexecution
      targetInitial initialIndex HinitialMatched)
    as
      [finalIndex [targetFinal [targetCount
        [HtargetExecution HfinalMatched]]]].
  exact
    (@Lean_terminates target t result targetInitial targetFinal targetCount
      HtargetInitial HtargetExecution
      (matchFinal finalIndex sourceFinal targetFinal result
        HfinalMatched Hfinal)).
Qed.

(** Successful Clight compilation constructs the exact mirrored certificate. *)
Theorem lean_transf_clight_program_certificate:
  forall (p: Clight.program) (tp: Asm.program),
  Compiler.transf_clight_program p = OK tp ->
  lean_forward_simulation
    (Clight.semantics1 p)
    (Asm.semantics tp).
Proof.
  intros p tp Hcompile.
  apply lean_forward_simulation_of_compcert.
  exact (lean_transf_clight_program_correct p tp Hcompile).
Qed.

(**
  The same certificate starts from the four exact [Ctypes.make_program]
  arguments mirrored by Lean's [Clight.ProgramInput].
*)
Theorem lean_make_program_transf_clight_program_certificate:
  forall
    (types: list composite_definition)
    (defs:
      list
        (ident *
          globdef (Ctypes.fundef Clight.function) type))
    (public: list ident)
    (main: ident)
    (p: Clight.program)
    (tp: Asm.program),
  Ctypes.make_program types defs public main = OK p ->
  Compiler.transf_clight_program p = OK tp ->
  lean_forward_simulation
    (Clight.semantics1 p)
    (Asm.semantics tp).
Proof.
  intros types defs public main p tp Hmake Hcompile.
  exact (lean_transf_clight_program_certificate p tp Hcompile).
Qed.
