(* Copyright (c) 2026 Robert Joseph George. All rights reserved.
   SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
   Authors: Robert Joseph George *)

(** * The [main] class under C0: a program whose [main] is not [int (void)] has no run

  CompCert's [Clight.initial_state] (cfrontend/Clight.v:684) calls the function at [prog_main]
  with no arguments and asks its type to be [Tfunction nil type_int32s cc_default].  Lean's
  emitted [main] is [int main(int argc, char ** argv)], so ccomp's Clight program of an emitted
  file with a [main] (ExitSeven) has no initial state, and neither has the program of a file
  without one (ToneOf, EmptyByte).  Under C0 the intended target is
  [ccomp wrapper.c], whose [main] is [int (void)] (README, section C0).  For every program and
  every pair of semantics (not one example):

  - [main_void_b p]: the definition at [prog_main p] is a function of type [int (void)];
  - [initial_main_void]: an initial state of [Clight.semantics1 p] (or of [semantics2 p], the
    same predicate) gives [main_void_b p = true];
  - [fsim_initial]: a [lean_forward_simulation] carries an initial state of its source to one
    of its target;
  - [main_vacuous]: if [main_void_b E = false], the front-end premise of C5
    ([lean_forward_simulation (Clight.semantics1 cp) (Clight.semantics1 E)]) gives [cp] no
    initial state, so C5 says nothing about a run at such an [E]; c5.sh proves
    [main_void_b E_all = false] by [vm_compute] where it holds and states [<x>_vacuous]. *)

From compcert Require Import Coqlib Maps AST Ctypes Globalenvs Smallstep.
From compcert Require Clight.
From Bridge Require BackendCertificateSemantics.

Definition main_void_b (p : Clight.program) : bool :=
  match (prog_defmap p) ! (prog_main p) with
  | Some (Gfun fd) =>
      if type_eq (Clight.type_of_fundef fd) (Tfunction nil type_int32s cc_default) then true else false
  | _ => false
  end.

Lemma initial_main_void p s : Clight.initial_state p s -> main_void_b p = true.
Proof.
  intros I. inversion I as [b f m0 ge Hm Hs Hf Ht]; subst.
  unfold main_void_b.
  rewrite (proj2 (Genv.find_def_symbol p (prog_main p) (Gfun f))
    (ex_intro _ b (conj Hs (proj1 (Genv.find_funct_ptr_iff _ b f) Hf)))).
  rewrite Ht. destruct type_eq; congruence.
Qed.

Lemma fsim_initial L1 L2 : BackendCertificateSemantics.lean_forward_simulation L1 L2 ->
  forall s1, initial_state L1 s1 -> exists s2, initial_state L2 s2.
Proof.
  intros [idx ord ms wf init fin sim] s1 I. destruct (init s1 I) as (i & s2 & I2 & _). exists s2. exact I2.
Qed.

Theorem main_vacuous cp E : main_void_b E = false ->
  BackendCertificateSemantics.lean_forward_simulation (Clight.semantics1 cp) (Clight.semantics1 E) ->
  forall s, ~ initial_state (Clight.semantics1 cp) s.
Proof.
  intros M F s I. destruct (fsim_initial _ _ F s I) as [s2 I2].
  rewrite (initial_main_void E s2 I2) in M. discriminate.
Qed.

Print Assumptions main_vacuous.
