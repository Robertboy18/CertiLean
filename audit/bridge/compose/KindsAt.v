(* Copyright (c) 2026 Robert Joseph George. All rights reserved.
   SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
   Authors: Robert Joseph George *)

(** * D1 at one program: [Kinds.contracts] over a semantics, and its instance

    PREMISES.md row D1: [Frontend.Kinds.contracts fe p tp] (audit/bridge/frontend/rocq/Kinds.v),
    the premise of [check_kinds_sound], [check_kinds_sim], [check_kinds_sim1] and
    [check_kinds_simpl].  For each pair of [Kinds.replaced] (an external function of [p] and the
    internal function of [tp] at the same place) it asks for one outcome relation [K] that the
    external meets ([Internalize.ext_meets], at the Parameter [external_functions_sem] through
    [external_call]) and that the body meets ([Internalize.body_meets]).  The upper bound at the
    Parameter cannot be proved, so the row is witnessed restated over a semantics, as the other
    external-semantics rows are (Satisfiable.v).
    - [contracts_at sem fe p tp]: [Kinds.contracts] with [Satisfiable.meets_at sem] in place of
      [Internalize.ext_meets]; the body half is unchanged (CompCert's Clight semantics).
    - [contracts_at_use]: at [sem := external_functions_sem] it is [Kinds.contracts]
      ([Satisfiable.meets_at_use]), every [fe], [p] and [tp].
    - [replaced_ext_prog]: each pair of [Kinds.replaced] between [map (CallsAdmitted.ext_def t) l]
      and [l] is a definition [Internal f] of [l] at an identifier where the table [t] has an
      [External ef ..]; every table and list of definitions.
    - [box_h], [box_prog E2]: the one-entry table of [lean_box_uint32] at the contract its body
      meets ([HelperBodies.box_uint32_out]), and ccomp's export of WrapOfWrap.c after
      SimplLocals ([E2]) with that helper external at its type ([SemK.ext_table],
      [CallsAdmitted.ext_prog]).
    - [box_meets_at]: [ES inits]'s row of [lean_box_uint32] ([readonly_sem box_uint32_result],
      [Satisfiable.es_box_uint32]) meets [box_uint32_out], every [inits] and environment.
    - [box_contracts_at]: [contracts_at (ES inits) function_entry2 (box_prog E2) E2], every
      [inits].  The upper bound is [box_meets_at].  The body is HelperBodies.v's
      [box_uint32_meets], with [box_meets] at its callee [lean_box]; it calls no external
      function, so it holds at every value of the Parameter.
    - [kinds_contracts_satisfiable]: the joint instance of [check_kinds_simpl]'s premises on the
      internalization, at [q := box_prog E2] and [q' := E2]: one replaced helper
      ([lean_box_uint32] at ES's row signature [sig_box_uint32], computed),
      [check_kinds q q' = true] (computed at both values of [Compopts.debug tt]) and
      [contracts_at (ES inits) function_entry2 q q'], every [inits].
    [ES inits] meets CompCert's [extcall_properties] at every name and signature
    ([Satisfiable.es_properties]), the property that Events.v's axiom
    [external_functions_properties] asserts of the Parameter.  This is a satisfiability
    instance at one program (non-vacuity), not a discharge.  Not covered: [lean_ctor_set]
    (ES's row [ctor_set_sem] stores every value and emits an event at a volatile block,
    outcomes its body does not have), [lean_ctor_get] and [lean_unbox] (ES has no row for them,
    so the upper bound would hold only because the semantics never returns), and
    [lean_alloc_ctor] (its body calls true externals: K10).  Not on the compose route: no file
    but Kinds.v and this one names [Kinds.contracts].
    Scope: one program, one helper; [contracts_at_use] and [replaced_ext_prog]: every program. *)

From compcert Require Import Coqlib Maps Errors AST Integers Values Memory Globalenvs Events Smallstep Ctypes Clight.
From compcert Require SimplLocals.
Require Import Bridge.HelperBodies Bridge.HelperCtor.
Require Bridge.Internalize Bridge.LeanRuntimeContracts Bridge.SemK Bridge.SemKWrapOf Bridge.CallsAdmitted Bridge.Satisfiable.
Require Import HelperExports.HelperExports HelperExports.ExportWrapOfWrap HelperExports.CheckWrapOfWrap.
From Frontend Require Internalize Kinds.
Local Open Scope string_scope.

(** [Kinds.contracts] with the upper bound over [sem] ([Satisfiable.meets_at]). *)
Definition contracts_at (sem : string -> signature -> extcall_sem) (fe : Frontend.Internalize.entry)
    (p tp : program) : Prop :=
  forall ef f, In (ef, f) (Frontend.Kinds.replaced (prog_defs p) (prog_defs tp)) ->
  exists K, Bridge.Satisfiable.meets_at sem K ef (globalenv p) /\
    Frontend.Internalize.body_meets fe K f (globalenv tp).

(** At CompCert's Parameter it is [Kinds.contracts].  Every [fe], [p] and [tp]. *)
Lemma contracts_at_use : forall fe p tp,
  contracts_at external_functions_sem fe p tp <-> Frontend.Kinds.contracts fe p tp.
Proof.
  intros fe p tp. unfold contracts_at, Frontend.Kinds.contracts.
  split; intros H ef f I; destruct (H ef f I) as (K & M & B); exists K;
    (split; [apply Bridge.Satisfiable.meets_at_use; exact M | exact B]).
Qed.

(** Each replaced pair between a list of definitions with the functions of a table [t] put in
    ([CallsAdmitted.ext_def]) and the list is a body [Internal f] of the list at an identifier
    where [t] has an external function.  Every table and list. *)
Lemma replaced_ext_prog : forall t l ef f,
  In (ef, f) (Frontend.Kinds.replaced (map (CallsAdmitted.ext_def t) l) l) ->
  exists id targs tres cc, In (id, Gfun (Internal f)) l /\
    CallsAdmitted.ext_find t id = Some (External ef targs tres cc).
Proof.
  intros t l. induction l as [|[id d] l IH]; intros ef f I; [destruct I|].
  cbn [map] in I. rewrite CallsAdmitted.ext_def_eq in I.
  assert (W: In (ef, f) (Frontend.Kinds.replaced (map (CallsAdmitted.ext_def t) l) l) ->
    exists id' targs tres cc, In (id', Gfun (Internal f)) ((id, d) :: l) /\
      CallsAdmitted.ext_find t id' = Some (External ef targs tres cc)).
  { intros I'. destruct (IH ef f I') as (id' & targs & tres & cc & J & E).
    exists id', targs, tres, cc. split; [apply in_cons; exact J | exact E]. }
  destruct (CallsAdmitted.ext_find t id) as [[g|ef' targs tres cc]|] eqn:E;
    destruct d as [[g'|ef'' targs' tres' cc']|v]; cbn [Frontend.Kinds.replaced] in I;
    try exact (W I).
  destruct I as [Q|I]; [|exact (W I)].
  injection Q as <- <-. exists id, targs, tres, cc. split; [apply in_eq | exact E].
Qed.

(** The one helper: [lean_box_uint32] at the contract its body meets. *)
Definition box_h : list (ident * string * Bridge.Internalize.contract) :=
  (_lean_box_uint32, "lean_box_uint32", box_uint32_out) :: nil.

(** [E2] with [lean_box_uint32] external at its type. *)
Definition box_prog (E2 : program) : program :=
  CallsAdmitted.ext_prog (SemK.ext_table E2 box_h) E2.

(** ES's row of [lean_box_uint32] meets [box_uint32_out].  Every [inits] and environment. *)
Lemma box_meets_at : forall inits ge,
  Bridge.Satisfiable.meets_at (Bridge.Satisfiable.ES inits) box_uint32_out
    (EF_external "lean_box_uint32" Bridge.LeanRuntimeContracts.sig_box_uint32) ge.
Proof.
  intros inits ge vargs m t v m' H. cbn [Bridge.Satisfiable.ext_sem] in H.
  rewrite Bridge.Satisfiable.es_box_uint32 in H. destruct H as [args m0 v0 F].
  destruct args as [|a [|a' l]]; cbn [Bridge.LeanRuntimeContracts.box_uint32_result] in F;
    [discriminate F | | destruct a; discriminate F].
  destruct a; cbn [Bridge.LeanRuntimeContracts.box_uint32_result] in F; try discriminate F.
  injection F as <-. exists i. repeat split.
Qed.

(** THE INSTANCE: at ccomp's export of WrapOfWrap.c after SimplLocals, with [lean_box_uint32]
    external, the replaced helper meets [box_uint32_out] at [ES inits] (upper bound) and in its
    body ([function_entry2]).  Every [inits], given that the exported program's SimplLocals
    transformation succeeds ([SimplLocals.transf_program prog = OK E2], the premise below;
    [kinds_contracts_satisfiable] shows that it does, computed).  One program. *)
Theorem box_contracts_at : forall E2, SimplLocals.transf_program prog = OK E2 -> forall inits,
  contracts_at (Bridge.Satisfiable.ES inits) function_entry2 (box_prog E2) E2.
Proof.
  intros E2 T inits.
  assert (C: proj_sumbool (list_norepet_dec ident_eq (prog_defs_names E2)) = true).
  { clear - T. vm_compute in T. injection T as <-.
    first [vm_compute; reflexivity
      | match goal with |- context [?d tt] => destruct (d tt); vm_compute; reflexivity end]. }
  assert (NR: list_norepet (prog_defs_names E2))
    by (destruct (list_norepet_dec ident_eq (prog_defs_names E2)); [assumption | discriminate C]).
  pose proof (found_simpl _ _ _ _ T export_lean_box_uint32 _lean_box_uint32 ltac:(found_src)) as F_bu.
  pose proof (found_simpl _ _ _ _ T export_lean_box _lean_box ltac:(found_src)) as F_b.
  intros ef f I. unfold box_prog, CallsAdmitted.ext_prog in I. cbn [prog_defs] in I.
  destruct (replaced_ext_prog _ _ _ _ I) as (id & targs & tres & cc & J & E).
  destruct (SemK.ext_table_find _ _ _ _ E) as (n & K & f' & IN & DM & EQ).
  destruct IN as [Q|[]].
  apply pair_equal_spec in Q. destruct Q as [Q EK]. apply pair_equal_spec in Q.
  destruct Q as [Ei En]. subst id n K.
  rewrite (SemKWrapOf.found_defmap _ _ _ F_bu) in DM. injection DM as <-.
  unfold CallsAdmitted.ext_fd in EQ. injection EQ as Eef _ _ _. subst ef.
  apply (prog_defmap_norepet _ _ _ NR) in J.
  rewrite (SemKWrapOf.found_defmap _ _ _ F_bu) in J. injection J as <-.
  exists box_uint32_out. split.
  - match goal with |- Bridge.Satisfiable.meets_at _ _ ?e _ =>
      replace e with (EF_external "lean_box_uint32" Bridge.LeanRuntimeContracts.sig_box_uint32) by reflexivity end.
    apply box_meets_at.
  - match goal with |- Frontend.Internalize.body_meets ?fe ?K ?g ?ge =>
      change (Bridge.Internalize.body_meets fe K g ge) end.
    destruct F_b as (bb & Sb & Pb).
    apply (box_uint32_meets _ _ (debug_ok_simpl _) _ _ _ _ _ _ _ _ _ bb
      (box_fn SimplLocals.add_debug_params _n __884));
      [discriminate | discriminate | discriminate | exact Sb | exact Pb | reflexivity
      | exact (box_meets _ _ (debug_ok_simpl _) _ _)].
Qed.

(** THE JOINT INSTANCE of [Kinds.check_kinds_simpl]'s premises on the internalization, at
    [q := box_prog E2] and [q' := E2] (ccomp's export of WrapOfWrap.c after SimplLocals): the
    replaced helpers are [lean_box_uint32] alone, at ES's row signature (computed),
    [check_kinds q q' = true] (computed at both values of [Compopts.debug tt], the Parameter
    that SimplLocals' debug statements test), and [contracts_at (ES inits) function_entry2 q q']
    at every [inits] ([box_contracts_at]).  No premise.  One program, one helper. *)
Theorem kinds_contracts_satisfiable :
  exists E2, SimplLocals.transf_program prog = OK E2 /\
  map fst (Frontend.Kinds.replaced (prog_defs (box_prog E2)) (prog_defs E2)) =
    EF_external "lean_box_uint32" Bridge.LeanRuntimeContracts.sig_box_uint32 :: nil /\
  Frontend.Kinds.check_kinds (box_prog E2) E2 = true /\
  forall inits, contracts_at (Bridge.Satisfiable.ES inits) function_entry2 (box_prog E2) E2.
Proof.
  destruct (SimplLocals.transf_program prog) as [E2|msg] eqn:T;
    [| exfalso; clear - T; vm_compute in T; discriminate T].
  exists E2. split; [reflexivity|].
  assert (R: map fst (Frontend.Kinds.replaced (prog_defs (box_prog E2)) (prog_defs E2)) =
      EF_external "lean_box_uint32" Bridge.LeanRuntimeContracts.sig_box_uint32 :: nil).
  { clear - T. vm_compute in T. injection T as <-.
    first [vm_compute; reflexivity
      | match goal with |- context [?d tt] => destruct (d tt); vm_compute; reflexivity end]. }
  (* The function bodies hold [if Compopts.debug tt then .. else ..] (a Parameter): split it
     first, else vm_compute stops at it and the ?d tt search above does not end (kd1). *)
  assert (KC: Frontend.Kinds.check_kinds (box_prog E2) E2 = true).
  { clear - T. vm_compute in T. injection T as <-.
    destruct (Compopts.debug tt); vm_compute; reflexivity. }
  split; [exact R|]. split; [exact KC|].
  exact (box_contracts_at E2 T).
Qed.
