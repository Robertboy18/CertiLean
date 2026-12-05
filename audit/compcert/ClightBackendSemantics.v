(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(*
  CompCert 3.18 audit theorem for the verified Clight-to-assembly pipeline.

  This file is tested against:

    tag:    v3.18
    commit: 14d616046360a0b2611ebdfc2f98368af402e1f7
    Rocq:   9.2.0
*)

Require Import Coqlib.
Require Import Errors.
Require Import AST.
Require Import Smallstep.
Require Import Behaviors.
Require Import Ctypes.
Require Import Clight.
Require Import Asm.
Require Import Compiler.

(**
  CompCert 3.18's [SimplLocals] pass, for every Clight program [p] and every
  [p2] it compiles to: the pass's relational certificate
  ([SimplLocalsproof.match_transf_program]) and its semantic preservation
  theorem ([SimplLocalsproof.transf_program_correct]), from the pre-pass
  Clight semantics to the post-pass one.
*)
Lemma simpl_correct (p p2: Clight.program) :
  SimplLocals.transf_program p = OK p2 ->
  forward_simulation (Clight.semantics1 p) (Clight.semantics2 p2).
Proof.
  intros P2.
  exact (SimplLocalsproof.transf_program_correct p p2
           (SimplLocalsproof.match_transf_program p p2 P2)).
Qed.

(**
  CompCert 3.18's Clight compiler after [SimplLocals], once, as a function and
  in CompCert's relational form, for every Clight program [p2]: no hypothesis
  that [p2] is [SimplLocals]' output of some program.  (There is none in
  general: at [Compopts.debug tt = true] SimplLocals puts a debug builtin in
  front of the body of every function with a parameter, so a program with such
  a function and no such builtin is the output of no program.)
  - [back_program]: [Cshmgen.transl_program], [Cminorgen.transl_program] and
    [Compiler.transf_cminor_program];
  - [back_of_clight]: when SimplLocals gives [p2] from [p] and [Compiler.transf_clight_program p
    = OK tp], [back_program p2 = OK tp]; both ways: [back_iff_clight], at the end of the file;
  - [back_passes], [match_back]: the passes from [Cshmgen] on in relational
    style, [Compiler.CompCert's_passes] without SimplExpr and SimplLocals, word
    for word; each pass commutes with linking (CompCert's [TransfLink]
    instances; AllocSep.v's [back_separate_list] uses them);
  - [back_program_match]: [back_program p2 = OK tp] gives [match_back p2 tp];
  - [match_back_correct]: [match_back p2 tp] gives CompCert's forward
    simulation from [Clight.semantics2 p2] to [Asm.semantics tp];
  - [back_program_correct]: [back_program p2 = OK tp] gives that simulation.
  [back_correct] is their instance at a [SimplLocals] output.
*)
Require Import Linking.
Local Open Scope linking_scope.

(** CompCert 3.18's Clight compiler after SimplLocals: [Compiler.transf_clight_program] without
    its first pass.  Every Clight program. *)
Definition back_program (p2: Clight.program) : res Asm.program :=
  match Cshmgen.transl_program p2 with
  | OK p3 =>
      match Cminorgen.transl_program p3 with
      | OK p4 => Compiler.transf_cminor_program p4
      | Error e => Error e
      end
  | Error e => Error e
  end.

(** [back_program] is the rest of ccomp's Clight compiler: when SimplLocals gives [p2] from [p]
    and CompCert compiles [p] to [tp], [back_program p2] is [OK tp].  Every program. *)
Lemma back_of_clight (p p2: Clight.program) (tp: Asm.program) :
  SimplLocals.transf_program p = OK p2 ->
  Compiler.transf_clight_program p = OK tp -> back_program p2 = OK tp.
Proof.
  intros P2 T.
  unfold Compiler.transf_clight_program, Compiler.time in T.
  rewrite ! Compiler.compose_print_identity in T.
  simpl in T.
  rewrite P2 in T.
  simpl in T.
  destruct (Cshmgen.transl_program p2) as [p3|e] eqn:P3; simpl in T; try discriminate.
  destruct (Cminorgen.transl_program p3) as [p4|e] eqn:P4; simpl in T; try discriminate.
  unfold back_program. rewrite P3. cbv beta iota. rewrite P4. cbv beta iota.
  exact T.
Qed.

(** CompCert 3.18's passes from Cshmgen on, each with its [match_prog] relation:
    [Compiler.CompCert's_passes] without its first two (SimplExpr and SimplLocals), word for
    word. *)
Definition back_passes :=
      mkpass Cshmgenproof.match_prog
  ::: mkpass Cminorgenproof.match_prog
  ::: mkpass Selectionproof.match_prog
  ::: mkpass RTLgenproof.match_prog
  ::: mkpass (Compiler.match_if Compopts.optim_tailcalls Tailcallproof.match_prog)
  ::: mkpass Inliningproof.match_prog
  ::: mkpass Renumberproof.match_prog
  ::: mkpass (Compiler.match_if Compopts.optim_constprop Constpropproof.match_prog)
  ::: mkpass (Compiler.match_if Compopts.optim_constprop Renumberproof.match_prog)
  ::: mkpass (Compiler.match_if Compopts.optim_CSE CSEproof.match_prog)
  ::: mkpass (Compiler.match_if Compopts.optim_redundancy Deadcodeproof.match_prog)
  ::: mkpass Unusedglobproof.match_prog
  ::: mkpass Allocproof.match_prog
  ::: mkpass Tunnelingproof.match_prog
  ::: mkpass Linearizeproof.match_prog
  ::: mkpass CleanupLabelsproof.match_prog
  ::: mkpass (Compiler.match_if Compopts.debug Debugvarproof.match_prog)
  ::: mkpass Stackingproof.match_prog
  ::: mkpass Asmgenproof.match_prog
  ::: pass_nil _.

(** Their composition, the relation between a Clight program after SimplLocals and its
    assembly program ([Compiler.match_prog] from Cshmgen on). *)
Definition match_back : Clight.program -> Asm.program -> Prop :=
  pass_match (compose_passes back_passes).

(** [back_program p2 = OK tp] gives [match_back p2 tp].  Every Clight program; the proof is
    [Compiler.transf_c_program_match] from Cshmgen on: it expands [back_program] and gives the
    relational certificate of every pass from [Cshmgen] to [Asmgen], so it covers the exact
    optimization flags selected by the pinned compiler configuration. *)
Lemma back_program_match (p2: Clight.program) (tp: Asm.program) :
  back_program p2 = OK tp -> match_back p2 tp.
Proof.
  intros T.
  unfold back_program in T.
  destruct (Cshmgen.transl_program p2) as [p3|e] eqn:P3; simpl in T; try discriminate.
  destruct (Cminorgen.transl_program p3) as [p4|e] eqn:P4; simpl in T; try discriminate.
  unfold Compiler.transf_cminor_program, Compiler.time in T.
  rewrite ! Compiler.compose_print_identity in T.
  simpl in T.
  destruct (Selection.sel_program p4) as [p5|e] eqn:P5; simpl in T; try discriminate.
  destruct (RTLgen.transl_program p5) as [p6|e] eqn:P6; simpl in T; try discriminate.
  unfold Compiler.transf_rtl_program, Compiler.time in T.
  rewrite ! Compiler.compose_print_identity in T.
  simpl in T.
  set (p7 := Compiler.total_if Compopts.optim_tailcalls Tailcall.transf_program p6) in *.
  destruct (Inlining.transf_program p7) as [p8|e] eqn:P8; simpl in T; try discriminate.
  set (p9 := Renumber.transf_program p8) in *.
  set (p10 := Compiler.total_if Compopts.optim_constprop Constprop.transf_program p9) in *.
  set (p11 := Compiler.total_if Compopts.optim_constprop Renumber.transf_program p10) in *.
  destruct (Compiler.partial_if Compopts.optim_CSE CSE.transf_program p11)
    as [p12|e] eqn:P12; simpl in T; try discriminate.
  destruct (Compiler.partial_if Compopts.optim_redundancy Deadcode.transf_program p12)
    as [p13|e] eqn:P13; simpl in T; try discriminate.
  destruct (Unusedglob.transform_program p13) as [p14|e] eqn:P14; simpl in T; try discriminate.
  destruct (Allocation.transf_program p14) as [p15|e] eqn:P15; simpl in T; try discriminate.
  set (p16 := Tunneling.tunnel_program p15) in *.
  destruct (Linearize.transf_program p16) as [p17|e] eqn:P17; simpl in T; try discriminate.
  set (p18 := CleanupLabels.transf_program p17) in *.
  destruct (Compiler.partial_if Compopts.debug Debugvar.transf_program p18)
    as [p19|e] eqn:P19; simpl in T; try discriminate.
  destruct (Stacking.transf_program p19) as [p20|e] eqn:P20; simpl in T; try discriminate.
  assert (M3: Cshmgenproof.match_prog p2 p3).
  { apply Cshmgenproof.transf_program_match. exact P3. }
  assert (M4: Cminorgenproof.match_prog p3 p4).
  { apply Cminorgenproof.transf_program_match. exact P4. }
  assert (M5: Selectionproof.match_prog p4 p5).
  { apply Selectionproof.transf_program_match. exact P5. }
  assert (M6: RTLgenproof.match_prog p5 p6).
  { apply RTLgenproof.transf_program_match. exact P6. }
  assert (M7: Compiler.match_if Compopts.optim_tailcalls Tailcallproof.match_prog p6 p7).
  { subst p7. apply Compiler.total_if_match. apply Tailcallproof.transf_program_match. }
  assert (M8: Inliningproof.match_prog p7 p8).
  { apply Inliningproof.transf_program_match. exact P8. }
  assert (M9: Renumberproof.match_prog p8 p9).
  { subst p9. apply Renumberproof.transf_program_match. }
  assert (M10: Compiler.match_if Compopts.optim_constprop Constpropproof.match_prog p9 p10).
  { subst p10. apply Compiler.total_if_match. apply Constpropproof.transf_program_match. }
  assert (M11: Compiler.match_if Compopts.optim_constprop Renumberproof.match_prog p10 p11).
  { subst p11. apply Compiler.total_if_match. apply Renumberproof.transf_program_match. }
  assert (M12: Compiler.match_if Compopts.optim_CSE CSEproof.match_prog p11 p12).
  { eapply Compiler.partial_if_match. apply CSEproof.transf_program_match. exact P12. }
  assert (M13: Compiler.match_if Compopts.optim_redundancy Deadcodeproof.match_prog p12 p13).
  { eapply Compiler.partial_if_match. apply Deadcodeproof.transf_program_match. exact P13. }
  assert (M14: Unusedglobproof.match_prog p13 p14).
  { apply Unusedglobproof.transf_program_match. exact P14. }
  assert (M15: Allocproof.match_prog p14 p15).
  { apply Allocproof.transf_program_match. exact P15. }
  assert (M16: Tunnelingproof.match_prog p15 p16).
  { subst p16. apply Tunnelingproof.transf_program_match. }
  assert (M17: Linearizeproof.match_prog p16 p17).
  { apply Linearizeproof.transf_program_match. exact P17. }
  assert (M18: CleanupLabelsproof.match_prog p17 p18).
  { subst p18. apply CleanupLabelsproof.transf_program_match. }
  assert (M19: Compiler.match_if Compopts.debug Debugvarproof.match_prog p18 p19).
  { eapply Compiler.partial_if_match. apply Debugvarproof.transf_program_match. exact P19. }
  assert (M20: Stackingproof.match_prog p19 p20).
  { apply Stackingproof.transf_program_match. exact P20. }
  unfold match_back; simpl.
  exists p3; split; [exact M3|]. exists p4; split; [exact M4|].
  exists p5; split; [exact M5|]. exists p6; split; [exact M6|].
  exists p7; split; [exact M7|]. exists p8; split; [exact M8|].
  exists p9; split; [exact M9|]. exists p10; split; [exact M10|].
  exists p11; split; [exact M11|]. exists p12; split; [exact M12|].
  exists p13; split; [exact M13|]. exists p14; split; [exact M14|].
  exists p15; split; [exact M15|]. exists p16; split; [exact M16|].
  exists p17; split; [exact M17|]. exists p18; split; [exact M18|].
  exists p19; split; [exact M19|]. exists p20; split; [exact M20|].
  exists tp; split; [apply Asmgenproof.transf_program_match; exact T|].
  reflexivity.
Qed.

(** CompCert's semantic preservation from Cshmgen on, at the relation: [match_back p2 tp] gives
    a forward simulation from [Clight.semantics2 p2] to [Asm.semantics tp].  Every Clight
    program; the proof is [Compiler.cstrategy_semantic_preservation]'s forward part from
    Cshmgen on, the composition of the passes' semantic preservation theorems. *)
Theorem match_back_correct (p2: Clight.program) (tp: Asm.program) :
  match_back p2 tp -> forward_simulation (Clight.semantics2 p2) (Asm.semantics tp).
Proof.
  intros M. unfold match_back, pass_match in M; simpl in M.
  repeat match goal with
  | [ H: exists q, _ /\ _ |- _ ] =>
      let q := fresh "q" in let MQ := fresh "MQ" in let MR := fresh "MR" in
      destruct H as (q & MQ & MR)
  end.
  subst tp.
  eapply compose_forward_simulations. eapply Cshmgenproof.transl_program_correct; eassumption.
  eapply compose_forward_simulations. eapply Cminorgenproof.transl_program_correct; eassumption.
  eapply compose_forward_simulations. eapply Selectionproof.transf_program_correct; eassumption.
  eapply compose_forward_simulations. eapply RTLgenproof.transf_program_correct; eassumption.
  eapply compose_forward_simulations.
    eapply Compiler.match_if_simulation. eassumption. exact Tailcallproof.transf_program_correct.
  eapply compose_forward_simulations. eapply Inliningproof.transf_program_correct; eassumption.
  eapply compose_forward_simulations. eapply Renumberproof.transf_program_correct; eassumption.
  eapply compose_forward_simulations.
    eapply Compiler.match_if_simulation. eassumption. exact Constpropproof.transf_program_correct.
  eapply compose_forward_simulations.
    eapply Compiler.match_if_simulation. eassumption. exact Renumberproof.transf_program_correct.
  eapply compose_forward_simulations.
    eapply Compiler.match_if_simulation. eassumption. exact CSEproof.transf_program_correct.
  eapply compose_forward_simulations.
    eapply Compiler.match_if_simulation. eassumption. exact Deadcodeproof.transf_program_correct.
  eapply compose_forward_simulations. eapply Unusedglobproof.transf_program_correct; eassumption.
  eapply compose_forward_simulations. eapply Allocproof.transf_program_correct; eassumption.
  eapply compose_forward_simulations. eapply Tunnelingproof.transf_program_correct; eassumption.
  eapply compose_forward_simulations. eapply Linearizeproof.transf_program_correct; eassumption.
  eapply compose_forward_simulations.
    eapply CleanupLabelsproof.transf_program_correct; eassumption.
  eapply compose_forward_simulations.
    eapply Compiler.match_if_simulation. eassumption. exact Debugvarproof.transf_program_correct.
  eapply compose_forward_simulations.
    eapply Stackingproof.transf_program_correct
      with (return_address_offset := Asmgenproof0.return_address_offset).
    exact Asmgenproof.return_address_exists.
    eassumption.
  eapply Asmgenproof.transf_program_correct; eassumption.
Qed.

(** CompCert's semantic preservation from Cshmgen on: [back_program p2 = OK tp] gives a forward
    simulation from [Clight.semantics2 p2] to [Asm.semantics tp].  Every Clight program;
    [back_program_match], then [match_back_correct]. *)
Theorem back_program_correct (p2: Clight.program) (tp: Asm.program) :
  back_program p2 = OK tp ->
  forward_simulation (Clight.semantics2 p2) (Asm.semantics tp).
Proof.
  intros T. exact (match_back_correct p2 tp (back_program_match p2 tp T)).
Qed.

(**
  CompCert 3.18 from [Cshmgen] on, for every Clight program [p] that
  [Compiler.transf_clight_program] compiles to [tp]: from the output [p2] of
  [SimplLocals] to assembly: [back_program_correct] at a [SimplLocals] output
  ([back_of_clight] gives [back_program p2 = OK tp]), whatever values the
  optimization flags ([Compopts]) take.
*)
Theorem back_correct (p p2: Clight.program) (tp: Asm.program) :
  SimplLocals.transf_program p = OK p2 ->
  Compiler.transf_clight_program p = OK tp ->
  forward_simulation (Clight.semantics2 p2) (Asm.semantics tp).
Proof.
  intros P2 T.
  exact (back_program_correct p2 tp (back_of_clight p p2 tp P2 T)).
Qed.

(**
  Successful execution of CompCert's actual Clight compiler establishes a
  forward simulation from the pre-[SimplLocals] Clight semantics to assembly.

  The proof composes [simpl_correct] (the [SimplLocals] pass) with
  [back_correct] (the passes from [Cshmgen] on), for every program.
*)
Theorem lean_transf_clight_program_correct:
  forall (p: Clight.program) (tp: Asm.program),
  Compiler.transf_clight_program p = OK tp ->
  forward_simulation (Clight.semantics1 p) (Asm.semantics tp).
Proof.
  intros p tp T.
  destruct (SimplLocals.transf_program p) as [p2|e] eqn:P2.
  - exact (compose_forward_simulations (simpl_correct p p2 P2)
             (back_correct p p2 tp P2 T)).
  - unfold Compiler.transf_clight_program, Compiler.time in T.
    rewrite ! Compiler.compose_print_identity in T.
    simpl in T.
    rewrite P2 in T.
    simpl in T.
    discriminate.
Qed.

(**
  The four fields mirrored by Lean's [Clight.ProgramInput] first pass through
  CompCert's actual [Ctypes.make_program]. A successful construction therefore
  retains the checked composite environment and can be fed directly to the
  verified Clight backend.
*)
Theorem lean_make_program_transf_clight_program_correct:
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
  forward_simulation (Clight.semantics1 p) (Asm.semantics tp).
Proof.
  intros types defs public main p tp Hmake Hcompile.
  exact (lean_transf_clight_program_correct p tp Hcompile).
Qed.

(**
  Observable behavior consequence of the complete checked construction and
  compilation path. CompCert may improve a source behavior by replacing a
  source-level stuck execution with a more defined target behavior; all
  already-defined terminating, diverging, and reactive behaviors are
  preserved.
*)
Theorem lean_make_program_transf_clight_program_behavior:
  forall
    (types: list composite_definition)
    (defs:
      list
        (ident *
          globdef (Ctypes.fundef Clight.function) type))
    (public: list ident)
    (main: ident)
    (p: Clight.program)
    (tp: Asm.program)
    (behavior: program_behavior),
  Ctypes.make_program types defs public main = OK p ->
  Compiler.transf_clight_program p = OK tp ->
  program_behaves (Clight.semantics1 p) behavior ->
  exists target_behavior,
    program_behaves (Asm.semantics tp) target_behavior /\
    behavior_improves behavior target_behavior.
Proof.
  intros types defs public main p tp behavior Hmake Hcompile Hbehavior.
  eapply forward_simulation_behavior_improves.
  - eapply lean_make_program_transf_clight_program_correct; eauto.
  - exact Hbehavior.
Qed.

(** K59 IS R2 AFTER SIMPLLOCALS: when SimplLocals gives [p2] from [p], CompCert 3.18's Clight
    compiler after SimplLocals ([back_program]) compiles [p2] to [tp] exactly when ccomp's Clight
    compiler [Compiler.transf_clight_program] compiles [p] to [tp].  From right to left this is
    [back_of_clight]; from left to right, [Compiler.transf_clight_program p] is SimplLocals' result
    at [p] followed by [back_program]'s three passes.  Every program.  It stands at the end of the file and
    uses qualified names. *)
Lemma back_iff_clight (p p2 : Clight.program) (tp : Asm.program) :
  SimplLocals.transf_program p = Errors.OK p2 ->
  (ClightBackendSemantics.back_program p2 = Errors.OK tp <->
   Compiler.transf_clight_program p = Errors.OK tp).
Proof.
  intros P2. split; [|exact (back_of_clight p p2 tp P2)].
  intros B.
  change (Compiler.apply_partial _ _ (Compiler.apply_partial _ _ (Compiler.apply_partial _ _
    (SimplLocals.transf_program p) Cshmgen.transl_program) Cminorgen.transl_program)
    Compiler.transf_cminor_program = Errors.OK tp).
  rewrite P2.
  change (Compiler.apply_partial _ _ (Compiler.apply_partial _ _ (Cshmgen.transl_program p2)
    Cminorgen.transl_program) Compiler.transf_cminor_program = Errors.OK tp).
  unfold back_program in B. revert B.
  destruct (Cshmgen.transl_program p2) as [p3|e]; exact (fun B => B).
Qed.
