(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** * Unique behaviour of a determinate semantics with an output-only run

  CompCert's [Determinism.program_behaves_deterministic] needs the strong
  [sem_deterministic]; [Asm.semantics] is only [determinate] (its steps are
  deterministic up to [match_traces], which lets input events such as
  [Event_syscall] and [Event_vload] take any valid result).  This file
  proves, for every [determinate] semantics, that a terminating behaviour
  whose trace is an [output_trace] (only [Event_vstore] and [Event_annot]
  events; the empty trace [E0] is one) is the only behaviour of the program
  ([terminates_unique]).

  [clight_asm_terminates] then transports a terminating behaviour of
  [Clight.semantics1 p] to [Asm.semantics tp] through the forward simulation
  [lean_transf_clight_program_correct] (audit/compcert/ClightBackendSemantics.v)
  of CompCert's [transf_clight_program], and with [Asm.semantics_determinate]
  shows that it is the only behaviour of [tp], for any program; it applies to the run of
  audit/compcert/ClightExec.v. *)

Require Import Coqlib Errors Events Smallstep Behaviors.
Require Import Ctypes Clight Asm.
Require Import ClightBackendSemantics.

Section DETERMINATE.

Variable L: Smallstep.semantics.
Hypothesis DET: determinate L.

Lemma output_trace_app_inv:
  forall t1 t2, output_trace (t1 ** t2) -> output_trace t1 /\ output_trace t2.
Proof.
  induction t1 as [|ev t1 IH]; simpl; intros t2 H.
  - split; auto.
  - destruct H as [H1 H2]. destruct (IH t2 H2). split; auto.
Qed.

Lemma match_traces_output:
  forall ge t1 t2, match_traces ge t1 t2 -> output_trace t1 -> t1 = t2.
Proof.
  intros ge t1 t2 M O. inv M; simpl in O; try tauto; auto.
Qed.

(** A step with an output trace is the only step of its state. *)
Lemma step_output_unique:
  forall s t1 s1 t2 s2,
  Step L s t1 s1 -> output_trace t1 -> Step L s t2 s2 -> t2 = t1 /\ s2 = s1.
Proof.
  intros s t1 s1 t2 s2 S1 O S2.
  destruct (sd_determ DET _ _ _ _ _ S1 S2) as [M E].
  assert (t1 = t2) by (eapply match_traces_output; eauto).
  subst t2. split; auto. symmetry. auto.
Qed.

Lemma final_no_star:
  forall s r t s', Smallstep.final_state L s r -> Star L s t s' -> t = E0 /\ s' = s.
Proof.
  intros s r t s' F S. inv S.
  - auto.
  - elim (sd_final_nostep DET _ _ F _ _ H).
Qed.

(** Every behaviour of a state that reaches a final state with result [r]
  by an output trace [t] is [Terminates t r]. *)
Lemma state_terminates_unique:
  forall s t s' r,
  Star L s t s' -> output_trace t -> Smallstep.final_state L s' r ->
  forall b, state_behaves L s b -> b = Terminates t r.
Proof.
  induction 1 as [s | s1 t1 s2 t2 s3 t S12 S23 IH ->]; intros O F b B.
  - (* s is final *)
    inv B.
    + destruct (final_no_star _ _ _ _ F H) as [-> ->].
      f_equal. eapply sd_final_determ; eauto.
    + destruct (final_no_star _ _ _ _ F H) as [-> ->].
      inv H0. elim (sd_final_nostep DET _ _ F _ _ H1).
    + inv H. destruct (final_no_star _ _ _ _ F H0) as [-> ->]. congruence.
    + destruct (final_no_star _ _ _ _ F H) as [-> ->].
      elim (H1 r); auto.
  - apply output_trace_app_inv in O. destruct O as [O1 O2].
    inv B.
    + inv H.
      * elim (sd_final_nostep DET _ _ H0 _ _ S12).
      * destruct (step_output_unique _ _ _ _ _ S12 O1 H1) as [-> ->].
        assert (Terminates t3 r0 = Terminates t2 r)
          by (apply IH; auto; econstructor; eauto).
        congruence.
    + inv H.
      * inv H0. destruct (step_output_unique _ _ _ _ _ S12 O1 H) as [-> ->].
        assert (Diverges E0 = Terminates t2 r)
          by (apply IH; auto; econstructor; [apply star_refl | eauto]).
        discriminate.
      * destruct (step_output_unique _ _ _ _ _ S12 O1 H1) as [-> ->].
        assert (Diverges t3 = Terminates t2 r)
          by (apply IH; auto; econstructor; eauto).
        discriminate.
    + inv H. inv H0.
      * congruence.
      * match goal with
        | Hs: Step L s1 _ ?sa, Hst: Star L ?sa ?tb ?sc,
          Hf: Forever_reactive L ?sc ?T |- _ =>
            destruct (step_output_unique _ _ _ _ _ S12 O1 Hs) as [_ ->];
            assert (Reacts (tb *** T) = Terminates t2 r)
              by (apply IH; auto; apply state_reacts;
                  eapply star_forever_reactive; eauto)
        end.
        discriminate.
    + inv H.
      * elim (H0 _ _ S12).
      * destruct (step_output_unique _ _ _ _ _ S12 O1 H2) as [-> ->].
        assert (Goes_wrong t3 = Terminates t2 r)
          by (apply IH; auto; econstructor; eauto).
        discriminate.
Qed.

(** A terminating behaviour with an output trace is the only behaviour of
  a determinate semantics. *)
Theorem terminates_unique:
  forall t r,
  program_behaves L (Terminates t r) -> output_trace t ->
  forall b, program_behaves L b -> b = Terminates t r.
Proof.
  intros t r P O b B. inv P.
  - inv H0.
    inv B.
    + assert (s0 = s) by (eapply sd_initial_determ; eauto). subst s0.
      eapply state_terminates_unique; eauto.
    + elim (H0 s); auto.
Qed.

End DETERMINATE.

(** Unique behaviour for any program: if CompCert compiles [p] to [tp] and
  [Terminates t r] with an output trace [t] is a behaviour of
  [Clight.semantics1 p], then it is a behaviour of [Asm.semantics tp] and
  every behaviour of [Asm.semantics tp] is [Terminates t r]. *)
Theorem clight_asm_terminates:
  forall (p: Clight.program) (tp: Asm.program) t r,
  Compiler.transf_clight_program p = OK tp ->
  program_behaves (Clight.semantics1 p) (Terminates t r) ->
  output_trace t ->
  program_behaves (Asm.semantics tp) (Terminates t r) /\
  (forall b, program_behaves (Asm.semantics tp) b -> b = Terminates t r).
Proof.
  intros p tp t r T P O.
  assert (A: program_behaves (Asm.semantics tp) (Terminates t r)).
  { eapply forward_simulation_same_safe_behavior; eauto.
    - apply lean_transf_clight_program_correct; auto.
    - simpl; auto. }
  split; auto.
  apply terminates_unique; auto. apply Asm.semantics_determinate.
Qed.
