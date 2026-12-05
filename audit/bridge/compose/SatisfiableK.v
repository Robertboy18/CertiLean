(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** * The premise [SemK.internalized_K] at a real program, with no premise

    PREMISES.md row K8: [SemKLean.asm_behaves_of_terminates_K] (and [asm_behaves_of_runs_K] and
    [lean_asm_behaves_K]) take [SemK.internalized_K function_entry2 KT q p2].  The instance
    [SemKWrapOf.wrapof_internalized_K] (five helpers) takes the helper record at
    [external_functions_sem] for the true externals that [lean_alloc_ctor]'s body calls
    ([mi_malloc], [lean_alloc_small_object_core], [lean_inc_heartbeat]).  This file gives the
    premise an instance with no premise: the same program (ccomp's export of WrapOfWrap.c,
    [ExportWrapOfWrap.prog], after SimplLocals: [E2]) at the four helpers that [main] calls
    whose bodies call no external function ([lean_box_uint32], [lean_ctor_set],
    [lean_ctor_get], [lean_unbox]); [lean_alloc_ctor] stays a body.
    - [pure_h]: the four entries, at the contracts of [SemKWrapOf.wrapof_h] ([box_uint32_out],
      [ctor_set_out], [ctor_get_out], [unbox_out]); the table is [SemK.kt_of pure_h].
    - [pure_table]: [SemK.ext_table E2 pure_h] replaces those four helpers.
    - [pure_internalized_K]: [SemK.internalized_K function_entry2 (SemK.kt_of pure_h) q E2] at
      [q := CallsAdmitted.ext_prog (SemK.ext_table E2 pure_h) E2], by
      [SemK.table_internalized_K] with HelperBodies.v's [box_uint32_meets], [ctor_set_meets],
      [ctor_get_meets] and [unbox_meets] (with [box_meets], [obj_cptr_meets] and
      [to_ctor_meets] at their callees) at CheckWrapOfWrap's equations: the four cases of
      [SemKWrapOf.wrapof_internalized_K] without its [lean_alloc_ctor] case, so without its
      premise.  It holds at every value of CompCert's Parameter [external_functions_sem].
    - [pure_inject], [pure_simpl_K]: the four contracts inject ([SemKSimpl.k_inject], by
      SemKWrapOf's lemmas), so step (b), [SemKSimpl.simpl_K (SemK.kt_of pure_h)], holds at
      every Clight program ([SemKSimpl.simpl_K_inject]).
    - [semk_premises_satisfiable]: the rows K5, K7, K8 and K22 (K16) at once, at one instance
      whose values are the program's: [KT := SemK.kt_of pure_h], [p := ExportWrapOfWrap.prog],
      [p2 := E2] (its SimplLocals output), [q1 := CallsAdmitted.ext_prog (SemK.ext_table E2
      pure_h) prog] (the export with the four helpers as the externals [EF_external "<name>"
      sg] at their types) and [q := CallsAdmitted.ext_prog (SemK.ext_table E2 pure_h) E2]
      (SimplLocals' output of [q1], [CallsAdmitted.simpl_ext_prog]).
    Not covered here: K3 (a terminating run of [q1] in [SemK.sem_K]), K4, K13 and K21 (step
    (c), open; at the identity only, [SemKLean.lean_ccomp_K_self]), K9 and K15 (the
    compilation equation, which only a run of ccomp establishes: no instance is given), and
    [lean_alloc_ctor] in the table (its body calls true externals: K10, the helper record).
    Scope: one program, one table of four contracts; [pure_simpl_K]: one table, every program. *)

From compcert Require Import Coqlib Maps Errors AST Integers Values Memory Globalenvs Events Smallstep Ctypes Clight.
From compcert Require Import Clightdefs.
From compcert Require SimplLocals.
Require Import Bridge.Internalize Bridge.HelperBodies Bridge.HelperCtor.
Require Bridge.SemK Bridge.SemKSimpl Bridge.SemKWrapOf Bridge.CallsAdmitted.
Require Import HelperExports.HelperExports HelperExports.ExportWrapOfWrap HelperExports.CheckWrapOfWrap.
Local Open Scope string_scope.

(** The four helpers of [main] whose bodies call no external function, at the contracts
    their bodies meet (those of [SemKWrapOf.wrapof_h]). *)
Definition pure_h : list (ident * string * contract) :=
  (_lean_box_uint32, "lean_box_uint32", box_uint32_out) ::
  (_lean_ctor_set, "lean_ctor_set", ctor_set_out) ::
  (_lean_ctor_get, "lean_ctor_get", ctor_get_out) ::
  (_lean_unbox, "lean_unbox", unbox_out) :: nil.

(** The table replaces the four helpers of the export after SimplLocals.  One program. *)
Lemma pure_table: forall E2, SimplLocals.transf_program prog = OK E2 ->
  map fst (SemK.ext_table E2 pure_h) = _lean_box_uint32 :: _lean_ctor_set :: _lean_ctor_get :: _lean_unbox :: nil.
Proof.
  intros E2 T.
  unfold pure_h. cbn [SemK.ext_table].
  rewrite (SemKWrapOf.found_defmap _ _ _ (found_simpl _ _ _ _ T export_lean_box_uint32 _lean_box_uint32 ltac:(found_src))),
    (SemKWrapOf.found_defmap _ _ _ (found_simpl _ _ _ _ T export_lean_ctor_set _lean_ctor_set ltac:(found_src))),
    (SemKWrapOf.found_defmap _ _ _ (found_simpl _ _ _ _ T export_lean_ctor_get _lean_ctor_get ltac:(found_src))),
    (SemKWrapOf.found_defmap _ _ _ (found_simpl _ _ _ _ T export_lean_unbox _lean_unbox ltac:(found_src))).
  reflexivity.
Qed.

(** THE INSTANCE OF K8: ccomp's export of WrapOfWrap.c after SimplLocals with the four helpers
    as externals is internalized into the export after SimplLocals at [SemK.kt_of pure_h], at
    [function_entry2].  No premise.  One program. *)
Theorem pure_internalized_K: forall E2, SimplLocals.transf_program prog = OK E2 ->
  SemK.internalized_K function_entry2 (SemK.kt_of pure_h)
    (CallsAdmitted.ext_prog (SemK.ext_table E2 pure_h) E2) E2.
Proof.
  intros E2 T.
  assert (C: proj_sumbool (list_norepet_dec ident_eq (prog_defs_names E2)) &&
    SemK.kt_none (SemK.kt_of pure_h) (prog_defs E2) = true).
  { clear - T. vm_compute in T. injection T as <-.
    first [vm_compute; reflexivity
      | match goal with |- context [?d tt] => destruct (d tt); vm_compute; reflexivity end]. }
  apply andb_prop in C. destruct C as [NR KN].
  pose proof (found_simpl _ _ _ _ T export_lean_box_uint32 _lean_box_uint32 ltac:(found_src)) as F_bu.
  pose proof (found_simpl _ _ _ _ T export_lean_box _lean_box ltac:(found_src)) as F_b.
  pose proof (found_simpl _ _ _ _ T export_lean_ctor_set _lean_ctor_set ltac:(found_src)) as F_cs.
  pose proof (found_simpl _ _ _ _ T export_lean_ctor_get _lean_ctor_get ltac:(found_src)) as F_cg.
  pose proof (found_simpl _ _ _ _ T export_lean_ctor_obj_cptr _lean_ctor_obj_cptr ltac:(found_src)) as F_oc.
  pose proof (found_simpl _ _ _ _ T export_lean_to_ctor _lean_to_ctor ltac:(found_src)) as F_tc.
  pose proof (found_simpl _ _ _ _ T export_lean_unbox _lean_unbox ltac:(found_src)) as F_ub.
  (* [lean_ctor_obj_cptr], the callee of [lean_ctor_set] and [lean_ctor_get]. *)
  assert (OC: body_meets function_entry2 objs_out
    (obj_cptr_fn SimplLocals.add_debug_params _o _t'1 __884 __891 _m_objs _lean_to_ctor) (globalenv E2)).
  { destruct F_tc as (btc & Stc & Ptc).
    apply (obj_cptr_meets _ _ (debug_ok_simpl _) _ _ _ _ _m_header _ _ btc
      (to_ctor_fn SimplLocals.add_debug_params _o __884 __891));
      [discriminate | discriminate | | exact Stc | exact Ptc | reflexivity
      | exact (to_ctor_meets _ _ (debug_ok_simpl _) _ _ _)].
    unfold ctor_layout. rewrite (cenv_simpl _ _ T). exact export_ctor_layout. }
  apply SemK.table_internalized_K; [| | |exact KN].
  - destruct (list_norepet_dec ident_eq (prog_defs_names E2)); [assumption | discriminate NR].
  - unfold pure_h. cbn [map fst snd]. repeat constructor; cbn [In]; intuition discriminate.
  - intros id n K f IN DM.
    destruct IN as [E|[E|[E|[E|[]]]]];
      apply pair_equal_spec in E; destruct E as [E EK]; apply pair_equal_spec in E;
      destruct E as [Ei En]; subst id n K.
    + rewrite (SemKWrapOf.found_defmap _ _ _ F_bu) in DM. injection DM as <-.
      destruct F_b as (bb & Sb & Pb).
      apply (box_uint32_meets _ _ (debug_ok_simpl _) _ _ _ _ _ _ _ _ _ bb
        (box_fn SimplLocals.add_debug_params _n __884));
        [discriminate | discriminate | discriminate | exact Sb | exact Pb | reflexivity
        | exact (box_meets _ _ (debug_ok_simpl _) _ _)].
    + rewrite (SemKWrapOf.found_defmap _ _ _ F_cs) in DM. injection DM as <-.
      destruct F_oc as (boc & Soc & Poc).
      apply (ctor_set_meets _ _ (debug_ok_simpl _) _ _ _ _ _ _ boc
        (obj_cptr_fn SimplLocals.add_debug_params _o _t'1 __884 __891 _m_objs _lean_to_ctor));
        [discriminate | discriminate | discriminate | discriminate | discriminate | discriminate
        | exact Soc | exact Poc | reflexivity | exact OC].
    + rewrite (SemKWrapOf.found_defmap _ _ _ F_cg) in DM. injection DM as <-.
      destruct F_oc as (boc & Soc & Poc).
      apply (ctor_get_meets _ _ (debug_ok_simpl _) _ _ _ _ _ boc
        (obj_cptr_fn SimplLocals.add_debug_params _o _t'1 __884 __891 _m_objs _lean_to_ctor));
        [discriminate | discriminate | discriminate | exact Soc | exact Poc | reflexivity | exact OC].
    + rewrite (SemKWrapOf.found_defmap _ _ _ F_ub) in DM. injection DM as <-.
      exact (unbox_meets _ _ (debug_ok_simpl _) _ _).
Qed.

(** Every contract of the table injects ([SemKSimpl.k_inject]): SemKWrapOf's lemmas.  One
    table. *)
Lemma pure_inject: forall ef K, SemK.kt_of pure_h ef = Some K -> SemKSimpl.k_inject K.
Proof.
  assert (SI: forall K1 K2, SemKSimpl.k_inject K1 -> Some K1 = Some K2 -> SemKSimpl.k_inject K2)
    by (intros K1 K2 H E; injection E as <-; exact H).
  intros ef K. unfold SemK.kt_of. destruct ef; cbn [SemK.kt_find pure_h]; try (intros E; discriminate E).
  match goal with |- context [String.string_dec ?n _] => rename n into nm end.
  destruct (String.string_dec nm "lean_box_uint32"); [exact (SI _ _ SemKWrapOf.box_uint32_inject)|].
  destruct (String.string_dec nm "lean_ctor_set"); [exact (SI _ _ SemKWrapOf.ctor_set_inject)|].
  destruct (String.string_dec nm "lean_ctor_get"); [exact (SI _ _ SemKWrapOf.ctor_get_inject)|].
  destruct (String.string_dec nm "lean_unbox"); [exact (SI _ _ SemKWrapOf.unbox_inject)|].
  intros E; discriminate E.
Qed.

(** Step (b) at the table: [SemKSimpl.simpl_K (SemK.kt_of pure_h)], every Clight program and
    every SimplLocals output of it ([SemKSimpl.simpl_K_inject]).  One table. *)
Corollary pure_simpl_K: SemKSimpl.simpl_K (SemK.kt_of pure_h).
Proof. exact (SemKSimpl.simpl_K_inject _ pure_inject). Qed.

(** THE JOINT INSTANCE of the rows K5 ([SemKSimpl.simpl_K KT]), K7 (SimplLocals translates [q1]
    to [q] and [p] to [p2]), K8 ([SemK.internalized_K function_entry2 KT q p2]) and K22/K16
    (every contract of [KT] injects) of [SemKLean.asm_behaves_of_terminates_K] and
    [SemKLean.lean_asm_behaves_K], at [KT := SemK.kt_of pure_h], [p := ExportWrapOfWrap.prog],
    its SimplLocals output [p2 := E2], [q1 := CallsAdmitted.ext_prog (SemK.ext_table E2 pure_h)
    prog] and [q := CallsAdmitted.ext_prog (SemK.ext_table E2 pure_h) E2], with the table's four
    helpers named ([pure_table]): the replaced definitions are four of the five helpers that
    the export's [main] calls.  No premise.  One program, one table. *)
Theorem semk_premises_satisfiable:
  exists E2, SimplLocals.transf_program prog = OK E2 /\
  map fst (SemK.ext_table E2 pure_h) = _lean_box_uint32 :: _lean_ctor_set :: _lean_ctor_get :: _lean_unbox :: nil /\
  SemKSimpl.simpl_K (SemK.kt_of pure_h) /\
  (forall ef K, SemK.kt_of pure_h ef = Some K -> SemKSimpl.k_inject K) /\
  SimplLocals.transf_program (CallsAdmitted.ext_prog (SemK.ext_table E2 pure_h) prog) =
    OK (CallsAdmitted.ext_prog (SemK.ext_table E2 pure_h) E2) /\
  SemK.internalized_K function_entry2 (SemK.kt_of pure_h)
    (CallsAdmitted.ext_prog (SemK.ext_table E2 pure_h) E2) E2.
Proof.
  destruct (SimplLocals.transf_program prog) as [E2|msg] eqn:T;
    [| exfalso; clear - T; vm_compute in T; discriminate T].
  exists E2. split; [reflexivity|].
  split; [exact (pure_table E2 T)|]. split; [exact pure_simpl_K|]. split; [exact pure_inject|].
  split; [exact (CallsAdmitted.simpl_ext_prog _ _ _ (SemK.ext_table_only E2 pure_h) T)|].
  exact (pure_internalized_K E2 T).
Qed.
