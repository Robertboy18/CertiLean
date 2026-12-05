(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
From Coq Require Import List.
Require Import Coqlib Iteration.

Inductive prim_iter_finishes
    {state result : Type}
    (step : state -> result + state) :
    positive -> state -> result -> Prop :=
  | prim_iter_finishes_done:
      forall fuel current final,
        fuel <> 1%positive ->
        step current = inl final ->
        prim_iter_finishes step fuel current final
  | prim_iter_finishes_next:
      forall fuel current next final,
        fuel <> 1%positive ->
        step current = inr next ->
        prim_iter_finishes step (Pos.pred fuel) next final ->
        prim_iter_finishes step fuel current final.

(** CompCert 3.18's [PrimIter.iter] recurses structurally on an [Acc Plt]
    argument, so the trace law holds for every accessibility proof. *)
Theorem prim_iter_eq_of_finishes:
  forall
    (state result : Type)
    (step : state -> result + state)
    fuel current final,
    prim_iter_finishes step fuel current final ->
    forall accessible : Acc Plt fuel,
      @PrimIter.iter state result step fuel current accessible = Some final.
Proof.
  intros state result step fuel current final Hfinishes.
  induction Hfinishes as
    [fuel current final Hfuel Hstep
    | fuel current next final Hfuel Hstep Hfinishes IHHfinishes];
    intros [accessible]; simpl;
    destruct (peq fuel 1%positive) as [Hequal | Hdifferent];
    try contradiction;
    rewrite Hstep.
  - reflexivity.
  - apply IHHfinishes.
Qed.

Theorem prim_iterate_eq_of_finishes:
  forall
    (state result : Type)
    (step : state -> result + state)
    current final,
    prim_iter_finishes
        step
        PrimIter.num_iterations
        current
        final ->
    @PrimIter.iterate state result step current = Some final.
Proof.
  intros state result step current final Hfinishes.
  exact
    (prim_iter_eq_of_finishes
      state
      result
      step
      PrimIter.num_iterations
      current
      final
      Hfinishes
      (Plt_wf PrimIter.num_iterations)).
Qed.
