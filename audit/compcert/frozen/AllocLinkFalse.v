(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** * The first form of K52 is false

  compose/alloc-link.sh compiles this file in its own directory (logical name Bridge), next to
  the fixed copies of the first form of the model and link files (frozen/alloc_model.c
  through clightgen without lean.h, frozen/AllocModel.v, frozen/AllocLink.v), so
  [Frozen] below is that AllocLink.v with every name at its meaning there: [export_named] is
  the export renamed to clightgen's identifiers with its own tag of lean.h's [lean_object], and
  the model's [lean_alloc_small_object_core] is [unsigned -> void *].
  [export_layout_false]: [Frozen.export_layout_sim], K52 in that form (at every link [p] of
  the model with [export_named], a CompCert [forward_simulation] from [export_named] to
  [unlinked p], both run with the model's contracts in the step), is false.  The link exists
  ([Frozen.alloc_link_exists]), [_malloc] is public and defined in the model and not in
  [export_named] (both computed), so [LinkPublic.link_no_fsim] (every link of every program with
  every program) refutes the simulation at that link.  It says nothing about
  [AllocLink.layout_lsim export_named] in audit/compcert/AllocLink.v (a
  [BackendCertificateSemantics.lean_forward_simulation], no public-symbol field), which is not
  K52's open form: it holds there vacuously ([AllocLink.export_layout_vacuous]: [export_named]
  is stuck at [function_entry2]).  K52's open form is [AllocLink.export_simpl_layout_sim]
  ([layout_lsim export_simpl], at SimplLocals' output of [export_named]). *)
From compcert Require Import Coqlib AST Linking Smallstep Ctypes Clight.
Require Bridge.AllocModelC Bridge.AllocLink Bridge.LinkPublic Frontend.Public.

Module Frozen := Bridge.AllocLink.

Corollary export_layout_false: ~ Frozen.export_layout_sim.
Proof.
  intros LS. destruct Frozen.alloc_link_exists as [p L].
  pose proof (LS p L) as F. unfold Frozen.unlinked in F.
  exact (Bridge.LinkPublic.link_no_fsim _ _ _ Bridge.AllocModelC._malloc _ _ _ _ _ L
    ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) F).
Qed.
