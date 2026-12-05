(* Copyright (c) 2026 Robert Joseph George. All rights reserved.
   SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
   Authors: Robert Joseph George *)

(** * A [Function ... {measure ...}] computed at a closed argument (../README.md,
    "The compilation equation: the method")

    Rocq's Recdef defines such a function [f] from [f_terminate], whose statement is
    [forall x, {v | exists p, forall k, p < k -> forall def, Recdef.iter _ k f_F def x = v}]
    ([f_F]: the body, with the recursive call as an argument), and [f x] is that [v]. CompCert
    closes [f_terminate] with [Qed], so [vm_compute] stops at [f x]: CompCert's
    [Cminortyping.type_function] calls [Cminortyping.S.solve_constraints]
    ([common/Unityping.v:161]), and Selection calls [type_function] for every function.

    [wf_value]: if [Recdef.iter _ k f_F def x] computes to [w] for a variable [def] (so the
    [k]-th unfolding never reaches [def]), then [f x = w]. It holds for every [f], [k], [x], from
    Recdef's own statement; nothing of a function's text is repeated here.
    [wf_unstick] uses it inside a [vm_compute]d goal: at each closed [f_terminate e] left in
    the goal it proves [f e = w] that way and rewrites. *)

From Stdlib Require Import Recdef Lia.
From compcert Require Cminortyping RTLtyping.

Section WF.

Variables A B : Type.
Variable F : (A -> B) -> A -> B.
Variable f : A -> B.

(** What Recdef's [f_terminate] gives, with [f x] for its value. *)
Hypothesis TERM :
  forall x, exists p, forall k, p < k -> forall def, Recdef.iter (A -> B) k F def x = f x.

Lemma wf_iter_add : forall n m (g : A -> B),
  Recdef.iter (A -> B) (n + m) F g = Recdef.iter (A -> B) n F (Recdef.iter (A -> B) m F g).
Proof.
  induction n; intros m g; simpl. reflexivity. rewrite IHn. reflexivity.
Qed.

Theorem wf_value : forall k x w, (forall def, Recdef.iter (A -> B) k F def x = w) -> f x = w.
Proof.
  intros k x w H. destruct (TERM x) as [p Hp].
  assert (LT : p < k + S p) by lia.
  rewrite <- (Hp (k + S p) LT f). rewrite wf_iter_add. apply H.
Qed.

End WF.

(** In a goal normalized by [vm_compute], every closed [t e] ([t]: the termination lemma of
    [f], whose body is [F]): [f e = w] by [wf_value] at fuel [K], then rewritten, then the goal
    is normalized again. A [K] that is too small leaves [def] in [w], and [reflexivity] fails. *)
Ltac wf_unstick f F T t K :=
  repeat match goal with
  | |- context [t ?e] =>
      let w := eval vm_compute in (Recdef.iter _ K F f e) in
      let H := fresh "WF" in
      assert (H : f e = w) by (apply (wf_value _ _ F f T K e w); intro; vm_compute; reflexivity);
      vm_compute in H; rewrite H; clear H; vm_compute
  end.

(** The two such functions of CompCert's backend that the compiler calls on every function:
    [Cminortyping.S.solve_constraints] (Selection) and [RTLtyping.S.solve_constraints]
    (Allocation's [RTLtyping.type_function]). *)
Lemma cminortyping_solve_constraints_term :
  forall x, exists p, forall k, p < k -> forall def,
    Recdef.iter _ k Cminortyping.S.solve_constraints_F def x = Cminortyping.S.solve_constraints x.
Proof.
  intro x. unfold Cminortyping.S.solve_constraints.
  destruct (Cminortyping.S.solve_constraints_terminate x) as [v [p Hp]]. exists p. exact Hp.
Qed.

Lemma rtltyping_solve_constraints_term :
  forall x, exists p, forall k, p < k -> forall def,
    Recdef.iter _ k RTLtyping.S.solve_constraints_F def x = RTLtyping.S.solve_constraints x.
Proof.
  intro x. unfold RTLtyping.S.solve_constraints.
  destruct (RTLtyping.S.solve_constraints_terminate x) as [v [p Hp]]. exists p. exact Hp.
Qed.

Ltac cminortyping_unstick :=
  wf_unstick Cminortyping.S.solve_constraints Cminortyping.S.solve_constraints_F
             cminortyping_solve_constraints_term Cminortyping.S.solve_constraints_terminate 1000.

Ltac rtltyping_unstick :=
  wf_unstick RTLtyping.S.solve_constraints RTLtyping.S.solve_constraints_F
             rtltyping_solve_constraints_term RTLtyping.S.solve_constraints_terminate 1000.

Print Assumptions wf_value.
Print Assumptions cminortyping_solve_constraints_term.
Print Assumptions rtltyping_solve_constraints_term.
