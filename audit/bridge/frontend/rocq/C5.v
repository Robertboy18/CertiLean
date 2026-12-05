(* Copyright (c) 2026 Robert Joseph George. All rights reserved.
   SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
   Authors: Robert Joseph George *)

(** * C5, composed: from our program to the assembly that ccomp compiles from its own Clight

  For every program [cp] of ours, every renamed export [Eall], [Ern] and export [E] (ccomp's own
  Clight program, the input of [Compiler.transf_clight_program]; c5.sh checks the bytes), and
  every [tp] with CompCert's simulation of [E] by [tp]'s assembly as a premise (CompCert's
  [transf_clight_program_correct] when [Compiler.transf_clight_program E = OK tp]; a premise, as
  in compose/ShortPath.v, so that nothing of CompCert's proof is assumed here):

  - [lean_rn]: [Globals.rn_sem b] (the steps of a semantics with the identifiers of the traces
    renamed by [fw b]) keeps a [lean_forward_simulation], for every bijection [b];
  - [rn_terminates]: a run of [rn_sem b L] of trace [t] is a run of [L] of trace [rtr (fw b) t];
  - [c5_compose]: the front-end premise [lean_forward_simulation (semantics1 cp) (semantics1
    Eall)], C4's renaming checkers from [Eall] to [E] ([Tags.check_tags], [Globals.check_rn])
    with [Globals.ext_rename], and CompCert's simulation of [E] by [tp] give a
    [lean_forward_simulation] from [cp] to [tp]'s assembly seen through the bijection;
  - [c5_terminates]: so a terminating run of [cp] of trace [t] is one of [tp]'s assembly, of
    trace [t] renamed ([E0] stays [E0]).

  What stays a premise: the front-end premise (the classes that change the public symbols or
  the block numbering: the 36 builtins, the external functions declared by one program only,
  the order of the globals, and [main]; the classes with a checker, C4's lines, discharge the
  rest of it), [Globals.ext_rename], and the boolean checks, which are computed for each module
  (c4.sh). *)

From compcert Require Import Coqlib Errors AST Globalenvs Smallstep.
From compcert Require Clight Asm.
From Bridge Require BackendCertificateSemantics.
From Frontend Require Temps Tags Globals LeanSim.
Import ListNotations.

Notation lean_fsim := BackendCertificateSemantics.lean_forward_simulation.

Section RN.
Variable b : Globals.bij.
Let f := Globals.fw b.
Let g := Globals.bw b.

Lemma rev_inv (h h' : ident -> ident) : (forall x, h' (h x) = x) ->
  forall t, Globals.rtr h' (Globals.rtr h t) = t.
Proof.
  intros H. assert (V : forall v, Globals.rev_ h' (Globals.rev_ h v) = v)
    by (intros []; cbn; rewrite ?H; reflexivity).
  assert (L : forall l, map (Globals.rev_ h') (map (Globals.rev_ h) l) = l)
    by (induction l; cbn; f_equal; auto).
  induction t as [|e t IH]; [reflexivity|].
  cbn. f_equal; [|exact IH]. destruct e; cbn; rewrite ?H, ?V, ?L; reflexivity.
Qed.

Lemma starN_to_rn (L : semantics) n s u s' :
  starN (step L) (globalenv L) n s u s' ->
  starN (step (Globals.rn_sem b L)) (globalenv (Globals.rn_sem b L)) n s (Globals.rtr g u) s'.
Proof.
  induction 1 as [s|n s t t1 s1 t2 s2 A B IH T]; [constructor|].
  econstructor; [|exact IH|subst t; apply Globals.rtr_app].
  cbn. rewrite (rev_inv g f (Globals.fw_bw b)). exact A.
Qed.

Lemma starN_of_rn (L : semantics) n s t s' :
  starN (step (Globals.rn_sem b L)) (globalenv (Globals.rn_sem b L)) n s t s' ->
  starN (step L) (globalenv L) n s (Globals.rtr f t) s'.
Proof.
  induction 1 as [s|n s t t1 s1 t2 s2 A B IH T]; [constructor|].
  econstructor; [exact A|exact IH|subst t; apply Globals.rtr_app].
Qed.

Theorem lean_rn L1 L2 : lean_fsim L1 L2 -> lean_fsim (Globals.rn_sem b L1) (Globals.rn_sem b L2).
Proof.
  intros [idx ord ms wf init fin sim].
  apply (@BackendCertificateSemantics.Lean_forward_simulation (Globals.rn_sem b L1) (Globals.rn_sem b L2)
    idx ord ms wf init fin).
  intros i s1 s1' s2 t S M.
  destruct (sim i s1 s1' s2 _ S M) as (i' & s2' & n & N & O & M').
  exists i', s2', n. split; [|exact (conj O M')].
  rewrite <- (rev_inv f g (Globals.bw_fw b) t). exact (starN_to_rn L2 _ _ _ _ N).
Qed.

Theorem rn_terminates L t i :
  BackendCertificateSemantics.lean_terminates (Globals.rn_sem b L) t i ->
  BackendCertificateSemantics.lean_terminates L (Globals.rtr f t) i.
Proof.
  intros [s0 s1 n I N F].
  exact (BackendCertificateSemantics.Lean_terminates L _ i s0 s1 n I (starN_of_rn L _ _ _ _ N) F).
Qed.
End RN.

Section C5.
Variables (cp Eall Ern E : Clight.program) (tp : Asm.program) (mt m : list (ident * ident)).
Let b := Globals.sw_bij (Temps.sw_build m []).

Theorem c5_compose :
  lean_fsim (Clight.semantics1 cp) (Clight.semantics1 Eall) ->
  Tags.check_tags mt Eall Ern = true -> Globals.check_rn m Ern E = true ->
  Globals.ext_rename (Temps.sw_app (Temps.sw_build m [])) ->
  forward_simulation (Clight.semantics1 E) (Asm.semantics tp) ->
  lean_fsim (Clight.semantics1 cp) (Globals.rn_sem b (Asm.semantics tp)).
Proof.
  intros F T R X C.
  exact (LeanSim.lean_compose _ _ _ F (LeanSim.lean_compose _ _ _
    (BackendCertificateSemantics.lean_forward_simulation_of_compcert _ _
      (Globals.tags_globals_sim mt m Eall Ern E T R X))
    (lean_rn b _ _ (BackendCertificateSemantics.lean_forward_simulation_of_compcert _ _ C)))).
Qed.

Corollary c5_terminates t i :
  lean_fsim (Clight.semantics1 cp) (Clight.semantics1 Eall) ->
  Tags.check_tags mt Eall Ern = true -> Globals.check_rn m Ern E = true ->
  Globals.ext_rename (Temps.sw_app (Temps.sw_build m [])) ->
  forward_simulation (Clight.semantics1 E) (Asm.semantics tp) ->
  BackendCertificateSemantics.lean_terminates (Clight.semantics1 cp) t i ->
  BackendCertificateSemantics.lean_terminates (Asm.semantics tp) (Globals.rtr (Globals.fw b) t) i.
Proof.
  intros F T R X C H. apply rn_terminates.
  exact (BackendCertificateSemantics.lean_forward_simulation_preserves_termination _ _
    (c5_compose F T R X C) t i H).
Qed.
End C5.

Print Assumptions c5_terminates.
