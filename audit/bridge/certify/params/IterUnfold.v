(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* audit/bridge/certify/params/IterUnfold.v: two facts for rewriting a
   CompCert definition into a form that vm_compute evaluates, inside a proof.
   [iter_unfold]: a [Function ... {measure ...}] [f] with body [F] ([f_F]) satisfies its equation
   [f_equation] ([forall x, f x = F f x]), so [f] equals its own [k]-th unfolding
   [Recdef.iter _ k F f] at every [k], as functions (functional extensionality). Rewriting [f] to
   [Recdef.iter _ 1000 F f] before vm_compute lets the VM run [F] 1000 times before it would reach
   [f]'s opaque termination proof. This stands in for WfFunction.wf_value (which proves [f x = w] at
   one closed [x] after the VM has stopped at [f_terminate x]): here the step comes before vm_compute,
   so no stuck term is ever built.
   [Acc_irrel], [well_founded_irrel]: two proofs of [Acc R x] (of [well_founded R]) are equal
   (functional extensionality on the Acc_intro argument, by induction on the first proof). So a record
   that holds a well-foundedness proof (TUnionFind's [unionfind]) equals the same record with its proof
   replaced by [Acc_intro_generator n] of it, whose first 2^n - 1 Acc_intro layers the VM unfolds.
   [rtltyping_solve_constraints_eqn]:
   CompCert's RTLtyping.S.solve_constraints (a Function by measure, common/Unityping.v:161) satisfies
   [iter_unfold]'s hypothesis with its body [solve_constraints_F]; RowCPass7_M.v rewrites with it. *)
From Stdlib Require Import Recdef FunctionalExtensionality.
From compcert Require RTLtyping.

Section ITER.
Variables A B : Type.
Variable F : (A -> B) -> A -> B.
Variable f : A -> B.
Hypothesis EQN : forall x, f x = F f x.

Lemma iter_unfold : forall k, Recdef.iter (A -> B) k F f = f.
Proof.
  induction k as [|k IH]; simpl.
  - reflexivity.
  - rewrite IH. apply functional_extensionality. intro x. symmetry. apply EQN.
Qed.
End ITER.

(** The equation of RTLtyping's solve_constraints, with its body as [solve_constraints_F]. *)
Lemma rtltyping_solve_constraints_eqn : forall e,
  compcert.backend.RTLtyping.S.solve_constraints e =
  compcert.backend.RTLtyping.S.solve_constraints_F compcert.backend.RTLtyping.S.solve_constraints e.
Proof.
  intro e.
  first [ exact (compcert.backend.RTLtyping.S.solve_constraints_equation e)
        | (rewrite compcert.backend.RTLtyping.S.solve_constraints_equation; reflexivity) ].
Qed.

Lemma Acc_irrel (T : Type) (R : T -> T -> Prop) : forall x (a1 a2 : Acc R x), a1 = a2.
Proof.
  fix IH 2. intros x [f1] [f2].
  assert (E : f1 = f2).
  { apply functional_extensionality_dep; intro y.
    apply functional_extensionality_dep; intro H.
    apply IH. }
  rewrite E. reflexivity.
Qed.

Lemma well_founded_irrel (T : Type) (R : T -> T -> Prop) (w1 w2 : well_founded R) : w1 = w2.
Proof.
  unfold well_founded in w1, w2 |- *.
  apply functional_extensionality_dep; intro x. apply Acc_irrel.
Qed.

(** A satisfiable instance of [iter_unfold]'s hypothesis (no premise of a release theorem: a check
    that the statement is not vacuous): the identity function and the body that ignores its
    recursive argument. *)
Lemma iter_unfold_instance : Recdef.iter (nat -> nat) 3 (fun _ x => x) (fun x => x) = (fun x => x).
Proof. apply (iter_unfold nat nat (fun _ x => x) (fun x => x)). intro x. reflexivity. Qed.

Print Assumptions iter_unfold.
Print Assumptions well_founded_irrel.
Print Assumptions rtltyping_solve_constraints_eqn.
