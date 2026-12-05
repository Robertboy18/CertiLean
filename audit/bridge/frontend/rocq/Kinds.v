(* Copyright (c) 2026 Robert Joseph George. All rights reserved.
   SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
   Authors: Robert Joseph George *)

(** * C4, the kinds class: an external function of ours that the export defines

  ccomp's export of the C of a module contains the [static inline] lean.h helpers that the C
  calls (lean_dec_ref, lean_alloc_ctor, ...) as internal functions; the program of ours
  declares them as external functions.  audit/compcert/Internalize.v proves, for
  every two programs with [Internalize.internalized fe p tp] (the definitions match one to
  one: equal, or an external function of [p] and an internal one of [tp] of the same type
  whose body meets a contract that the external's semantics meets; equal composite types),
  [Internalize.internalize]: [forward_simulation (sem fe p) (sem fe tp)].  This file is its
  checker:

  - [kind_b]: the part of [Internalize.internalizes] that does not mention a contract: equal
    definitions ([FrontendCompare.globdef_b]), or [External ef targs tres cc] in [p] and
    [Internal f] in [tp] with [type_of_function f = Tfunction targs tres cc];
  - [check_kinds p tp]: [kind_b] with equal identifiers at every place of the two lists of
    definitions, equal public names, main and composite types;
  - [replaced p tp]: the pairs (external function of [p], internal function of [tp]) at the
    same place, the helpers whose contracts stay premises ([contracts]);
  - [check_kinds_sound]: [check_kinds p tp = true] and [contracts fe p tp] give
    [Internalize.internalized fe p tp], for every [fe], [p] and [tp];
  - [check_kinds_sim]: then [forward_simulation (Internalize.sem fe p) (Internalize.sem fe tp)]
    for every [fe] with [Internalize.fe_cenv fe] ([Internalize.entry1_cenv],
    [Internalize.entry2_cenv]: Clight's two function entries);
  - [check_kinds_sim1]: [check_kinds_sim] at [semantics1] ([function_entry1]);
  - [check_kinds_simpl]: the join at [semantics2] of [Internalize.internalize_simpl], where the
    contracts of the lean.h scalar helpers can hold (Internalize.v, "Memory").

  What stays a premise: [contracts], for each pair of [replaced] one outcome relation [K]
  that the external meets in [p] and the body meets in [tp].  This file proves it for no
  helper; audit/compcert/HelperCtor.v proves the body half for [lean_alloc_ctor]
  ([alloc_ctor_chain]) and the external half only at the arguments the field admits
  ([alloc_ctor_ext_meets_on]), so every theorem here takes [contracts] as a premise. *)

From compcert Require Import Coqlib Maps Errors AST Linking Integers Values Memory Globalenvs.
From compcert Require Import Smallstep Ctypes Cop Clight.
From Frontend Require FrontendCompare Temps Globals Internalize.

Definition kind_b (d e : globdef fundef type) : bool :=
  match d, e with
  | Gfun (External ef targs tres cc), Gfun (Internal f) =>
      FrontendCompare.type_b (type_of_function f) (Tfunction targs tres cc)
  | _, _ => FrontendCompare.globdef_b d e
  end.

Definition check_kinds (p tp : program) : bool :=
  FrontendCompare.list_b (FrontendCompare.pair_b FrontendCompare.ident_b kind_b)
    (prog_defs p) (prog_defs tp) &&
  FrontendCompare.list_b FrontendCompare.ident_b (prog_public p) (prog_public tp) &&
  FrontendCompare.ident_b (prog_main p) (prog_main tp) &&
  FrontendCompare.list_b FrontendCompare.composite_b (prog_types p) (prog_types tp).

Fixpoint replaced (l l' : list (ident * globdef fundef type)) : list (external_function * function) :=
  match l, l' with
  | (_, Gfun (External ef _ _ _)) :: l, (_, Gfun (Internal f)) :: l' => (ef, f) :: replaced l l'
  | _ :: l, _ :: l' => replaced l l'
  | _, _ => nil
  end.

(** The premise: for each replaced helper, a contract that the external's semantics in [p]
    meets and the body in [tp] meets. *)
Definition contracts (fe : Internalize.entry) (p tp : program) : Prop :=
  forall ef f, In (ef, f) (replaced (prog_defs p) (prog_defs tp)) ->
  exists K, Internalize.ext_meets K ef (globalenv p) /\ Internalize.body_meets fe K f (globalenv tp).

Section SOUND.

Variable fe : Internalize.entry.
Variables ge tge : genv.
Variable ctx : AST.program fundef type.

Lemma kind_b_sound d e : kind_b d e = true ->
  (forall ef targs tres cc f, d = Gfun (External ef targs tres cc) -> e = Gfun (Internal f) ->
     exists K, Internalize.ext_meets K ef ge /\ Internalize.body_meets fe K f tge) ->
  match_globdef (fun _ : AST.program fundef type => Internalize.internalizes fe ge tge) (@eq type) ctx d e.
Proof.
  intros H C.
  assert (Eq : FrontendCompare.globdef_b d e = true ->
    match_globdef (fun _ : AST.program fundef type => Internalize.internalizes fe ge tge) (@eq type) ctx d e).
  { intros G. apply Globals.globdef_b_eq in G. subst e. destruct d as [fd|[i init ro vo]].
    - eapply match_globdef_fun; [apply linkorder_refl | apply Internalize.int_same].
    - constructor. constructor. reflexivity. }
  destruct d as [[f|ef targs tres cc]|v]; destruct e as [[f'|ef' targs' tres' cc']|w];
    try (apply Eq; exact H).
  apply Temps.type_b_eq in H.
  destruct (C ef targs tres cc f' eq_refl eq_refl) as (K & M & B).
  eapply match_globdef_fun; [apply linkorder_refl | eapply Internalize.int_body; eauto].
Qed.

Lemma defs_sound : forall l l',
  FrontendCompare.list_b (FrontendCompare.pair_b FrontendCompare.ident_b kind_b) l l' = true ->
  (forall ef f, In (ef, f) (replaced l l') ->
     exists K, Internalize.ext_meets K ef ge /\ Internalize.body_meets fe K f tge) ->
  list_forall2 (match_ident_globdef (fun _ : AST.program fundef type => Internalize.internalizes fe ge tge)
    (@eq type) ctx) l l'.
Proof.
  induction l as [|[id d] l IH]; intros [|[id' e] l'] D C; simpl in D; try discriminate.
  - constructor.
  - apply andb_prop in D; destruct D as [D1 D2]. unfold FrontendCompare.pair_b in D1; simpl in D1.
    apply andb_prop in D1; destruct D1 as [I K]. apply Temps.ident_b_eq in I; subst id'.
    constructor.
    + split; [reflexivity|]. simpl. apply kind_b_sound; [exact K|].
      intros ef targs tres cc f E1 E2. subst d e. apply C. simpl. left. reflexivity.
    + apply IH; [exact D2|]. intros ef f Hin. apply C.
      destruct d as [[|]|], e as [[|]|]; simpl; auto.
Qed.

End SOUND.

Theorem check_kinds_sound fe p tp :
  check_kinds p tp = true -> contracts fe p tp -> Internalize.internalized fe p tp.
Proof.
  unfold check_kinds, contracts. intros H C.
  repeat (apply andb_prop in H; destruct H as [H ?]).
  rename H into D.
  split; [split; [|split]|].
  - apply defs_sound; assumption.
  - simpl. symmetry. apply Temps.ident_b_eq. assumption.
  - simpl. symmetry. eapply Temps.list_b_eq; [exact Temps.ident_b_eq | eassumption].
  - symmetry. eapply Temps.list_b_eq; [|eassumption].
    intros [i su m a] [j sv n b]; simpl; intros Cm; Temps.to_eq; reflexivity.
Qed.

Theorem check_kinds_sim fe p tp : Internalize.fe_cenv fe ->
  check_kinds p tp = true -> contracts fe p tp ->
  forward_simulation (Internalize.sem fe p) (Internalize.sem fe tp).
Proof. intros F H C. exact (Internalize.internalize fe F p tp (check_kinds_sound fe p tp H C)). Qed.

(** At [semantics1] ([Internalize.sem_clight]: [sem function_entry1 p] is [semantics1 p]). *)
Corollary check_kinds_sim1 p tp : check_kinds p tp = true -> contracts function_entry1 p tp ->
  forward_simulation (semantics1 p) (semantics1 tp).
Proof. exact (check_kinds_sim function_entry1 p tp Internalize.entry1_cenv). Qed.

(** The join at [semantics2] ([Internalize.internalize_simpl]): [S] CompCert's SimplLocals for
    [p], [B] the rest of a compilation from [q'] (SimplLocals of the export, then CompCert's
    backend). *)
Corollary check_kinds_simpl p q q' L :
  forward_simulation (semantics1 p) (semantics2 q) ->
  check_kinds q q' = true -> contracts function_entry2 q q' ->
  forward_simulation (semantics2 q') L -> forward_simulation (semantics1 p) L.
Proof.
  intros S H C B. exact (Internalize.internalize_simpl p q q' L S (check_kinds_sound _ q q' H C) B).
Qed.

Print Assumptions check_kinds_simpl.
