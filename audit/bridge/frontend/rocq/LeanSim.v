(* Copyright (c) 2026 Robert Joseph George. All rights reserved.
   SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
   Authors: Robert Joseph George *)

(** * C5, the first step: simulations without the public-symbol condition

  [Public.pub_diff_no_sim]: while ours and the export differ in their public symbols (the 36
  builtins and the external functions of one side, c4's PUBSYM line), no CompCert
  [forward_simulation] of ours by the export, or by ccomp's assembly, exists.  What
  ShortPath.v uses of its premise [forward_simulation (Clight.semantics1 cp) (Asm.semantics
  tp)] is [lean_forward_simulation] (BackendCertificateSemantics.v, by
  [lean_forward_simulation_of_compcert]): CompCert's record without
  [fsim_public_preserved].  So C5's composed statement is a [lean_forward_simulation], and its
  steps are CompCert simulations (the C4 classes) and [lean_forward_simulation]s (the classes
  that change the public symbols).  This file composes them, for every three semantics:

  - [with_senv L se]: [L] with the symbol environment [se] (the same states, steps, initial and
    final states and global environment);
  - [lean_with_senv], [lean_target_senv]: a [lean_forward_simulation] does not depend on the
    symbol environments;
  - [fsim_of_lean]: a [lean_forward_simulation L1 L2] is a CompCert [forward_simulation] of
    [L1] by [with_senv L2 (symbolenv L1)];
  - [lean_compose]: two [lean_forward_simulation]s compose (by CompCert's
    [compose_forward_simulations], common/Smallstep.v:1003, at the symbol environment of the
    first semantics);
  - [lean_compose_fsim]: a [lean_forward_simulation] then a CompCert [forward_simulation]
    (such as CompCert's correctness from the export to ccomp's assembly). *)

From compcert Require Import Coqlib Events Globalenvs Smallstep.
From Bridge Require BackendCertificateSemantics.

Notation lean_fsim := BackendCertificateSemantics.lean_forward_simulation.

Definition with_senv (L : semantics) (se : Senv.t) : semantics :=
  Semantics_gen (step L) (initial_state L) (final_state L) (globalenv L) se.

Lemma lean_with_senv L1 L2 se1 se2 : lean_fsim L1 L2 -> lean_fsim (with_senv L1 se1) (with_senv L2 se2).
Proof.
  intros [idx ord ms wf init fin sim].
  exact (@BackendCertificateSemantics.Lean_forward_simulation (with_senv L1 se1) (with_senv L2 se2)
    idx ord ms wf init fin sim).
Qed.

Lemma lean_target_senv L1 L2 se : lean_fsim L1 (with_senv L2 se) -> lean_fsim L1 L2.
Proof.
  intros [idx ord ms wf init fin sim].
  exact (@BackendCertificateSemantics.Lean_forward_simulation L1 L2 idx ord ms wf init fin sim).
Qed.

Lemma fsim_of_lean L1 L2 : lean_fsim L1 L2 -> forward_simulation L1 (with_senv L2 (symbolenv L1)).
Proof.
  intros [idx ord ms wf init fin sim].
  apply (@Forward_simulation L1 (with_senv L2 (symbolenv L1)) idx ord ms).
  constructor.
  - exact wf.
  - exact init.
  - exact fin.
  - intros s1 t s1' S i s2 M.
    destruct (sim i s1 s1' s2 t S M) as (i' & s2' & n & N & O & M').
    exists i', s2'. split; [|exact M'].
    destruct O as [P|O].
    + left. revert P. destruct N as [x0|k x0 t0 u1 x1 u2 x3 A B T]; intros P; [inversion P|].
      eapply plus_left; [exact A | eapply starN_star; exact B | exact T].
    + right. split; [eapply starN_star; exact N | exact O].
  - intros id. reflexivity.
Qed.

Theorem lean_compose L1 L2 L3 : lean_fsim L1 L2 -> lean_fsim L2 L3 -> lean_fsim L1 L3.
Proof.
  intros A B.
  pose proof (fsim_of_lean _ _ A) as A'.
  pose proof (fsim_of_lean _ _ (lean_with_senv L2 L3 (symbolenv L1) (symbolenv L1) B)) as B'.
  pose proof (BackendCertificateSemantics.lean_forward_simulation_of_compcert _ _
    (compose_forward_simulations A' B')) as C.
  exact (lean_target_senv _ _ _ (lean_target_senv _ _ _ C)).
Qed.

Corollary lean_compose_fsim L1 L2 L3 : lean_fsim L1 L2 -> forward_simulation L2 L3 -> lean_fsim L1 L3.
Proof.
  intros A B. exact (lean_compose _ _ _ A (BackendCertificateSemantics.lean_forward_simulation_of_compcert _ _ B)).
Qed.

Print Assumptions lean_compose_fsim.
