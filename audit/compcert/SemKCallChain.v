(* Copyright (c) 2026 Robert Joseph George. All rights reserved.
   SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
   Authors: Robert Joseph George *)

(** * The table of contracts at ccomp's export of CallChainWrap.c, and the family of tables it shares with WrapOfWrap's

  The program is ccomp's export of CallChainWrap.c (helper_exports.sh's
  [ExportCallChainWrap.prog]: CallChain.c's [leaf], [mid] and [top] with lean.h's helpers and the
  [main] [lean_unbox (lean_ctor_get (top 7, 0))]).  Its [main] calls four helpers, each with a
  body in the export: [lean_alloc_ctor] and [lean_ctor_set] (through [top], [mid] and [leaf]),
  [lean_ctor_get] and [lean_unbox].  It has no [lean_box_uint32]: [leaf] boxes its [uint8_t]
  with [lean_box].
  - [field_h bu ac cs cg ub se]: THE FAMILY, the five entries [lean_box_uint32],
    [lean_alloc_ctor], [lean_ctor_set], [lean_ctor_get] and [lean_unbox] at the identifiers
    [bu], [ac], [cs], [cg] and [ub], with the contracts their bodies meet in HelperBodies.v and
    HelperAlloc.v ([box_uint32_out], [alloc_init_sem ctor_spec se], [ctor_set_out],
    [ctor_get_out], [unbox_out]).  [field_h_inject_entries] and [field_h_inject]: every
    contract of every table of the family injects ([SemKSimpl.k_inject]; [field_alloc_inject]
    at every symbol environment).  [wrapof_h_field]: SemKWrapOf's [wrapof_h] is the member at
    WrapOfWrap's identifiers and global environment.  SemKFront's [field_h_field_contracts]:
    every member meets [SemKFront.field_contracts].
  - [callchain_h]: the member at CallChainWrap's identifiers and global environment, with the
    [lean_box_uint32] entry at [fresh_ident ExportCallChainWrap.prog], an identifier the export
    does not define ([fresh_ident_none], every program): [SemK.ext_table] skips it
    ([callchain_table]: the table replaces exactly the four helpers), and [SemK.kt_of] reads
    names only, so the table still has the [lean_box_uint32] contract that
    [SemKFront.field_contracts] asks for (SemKFront's [callchain_field_contracts]).
    [callchain_inject_entries] and [callchain_inject]: its contracts inject (corollaries of
    [field_h_inject_entries] and [field_h_inject]).
  - [field_internalized_on]: THE FAMILY INTERNALIZED, at every program
    whose definitions at the five identifiers, where internal, meet the five contracts
    ([SemK.table_internalized_K]); [callchain_internalized_on]: its instance at SimplLocals'
    output of ccomp's export of CallChainWrap.c, under K48 ([HelperCtor.alloc_ctor_externals_on]),
    as [SemKWrapOf.wrapof_internalized_on] at WrapOfWrap's ([simpl_defmap_none]: SimplLocals
    defines no new identifier, so nothing at the [lean_box_uint32] entry).
  Scope: [fresh_ident_none], [fold_max_ge]: every program and list; [field_alloc_inject]: every
  symbol environment; [field_h_inject_entries], [field_h_inject]: all five identifiers and every
  symbol environment;
  [wrapof_h_field]: one table; [callchain_table], [callchain_inject_entries],
  [callchain_inject]: one program (ccomp's export of CallChainWrap.c), one table;
  [option_rel_none_l], [simpl_defmap_none]: every relation, program and identifier;
  [field_internalized_on]: every program, all five identifiers and every symbol environment;
  [callchain_internalized_on]: one program. *)

From compcert Require Import Coqlib Maps Errors AST Integers Values Memory Globalenvs Events Smallstep Ctypes Clight.
Require Import Bridge.Internalize Bridge.HelperBodies Bridge.HelperCtor.
Require Bridge.SemK Bridge.SemKSimpl Bridge.LeanRuntimeContracts Bridge.SemKWrapOf.
Require HelperExports.ExportCallChainWrap HelperExports.ExportWrapOfWrap.
From compcert Require SimplLocals SimplLocalsproof Linking.
Require Bridge.CallsAdmitted.
Require HelperExports.HelperExports HelperExports.CheckCallChainWrap HelperExports.CtorCallChainWrap.
Local Open Scope string_scope.

(** The largest of [a] and the elements of [l] bounds [a] and every element of [l].  Every list
    and start. *)
Lemma fold_max_ge (l: list positive) (a: positive) :
  Pos.le a (fold_left Pos.max l a) /\ forall x, In x l -> Pos.le x (fold_left Pos.max l a).
Proof.
  revert a. induction l as [| y l IH]; intros a; cbn [fold_left In].
  - split; [apply Pos.le_refl | intros x []].
  - destruct (IH (Pos.max a y)) as [G F]. split.
    + exact (Pos.le_trans _ _ _ (Pos.le_max_l a y) G).
    + intros x [<- | I]; [exact (Pos.le_trans _ _ _ (Pos.le_max_r _ _) G) | exact (F x I)].
Qed.

(** An identifier past every definition of [p]. *)
Definition fresh_ident (p: program) : ident :=
  Pos.succ (fold_left Pos.max (prog_defs_names p) 1%positive).

(** [p] defines nothing at [fresh_ident p].  Every program. *)
Lemma fresh_ident_none (p: program) : (prog_defmap p) ! (fresh_ident p) = None.
Proof.
  destruct ((prog_defmap p) ! (fresh_ident p)) as [g |] eqn:E; [exfalso | reflexivity].
  apply in_prog_defmap in E. apply (in_map fst) in E. cbn [fst] in E.
  pose proof (proj2 (fold_max_ge (prog_defs_names p) 1%positive) _ E) as F.
  unfold fresh_ident in F.
  exact (Pos.lt_irrefl _ (Pos.lt_le_trans _ _ _ (Pos.lt_succ_diag_r _) F)).
Qed.

(** THE FAMILY: the five helpers a field main of the WrapOf shape calls, at the identifiers
    [bu], [ac], [cs], [cg] and [ub] of a program and the symbol environment [se] of
    [lean_alloc_ctor]'s contract, by external name, with the contracts their bodies meet. *)
Definition field_h (bu ac cs cg ub: ident) (se: Senv.t) : list (ident * string * contract) :=
  (bu, "lean_box_uint32", box_uint32_out) ::
  (ac, "lean_alloc_ctor", LeanRuntimeContracts.alloc_init_sem LeanRuntimeContracts.ctor_spec se) ::
  (cs, "lean_ctor_set", ctor_set_out) ::
  (cg, "lean_ctor_get", ctor_get_out) ::
  (ub, "lean_unbox", unbox_out) :: nil.

(** [lean_alloc_ctor]'s field injects at every symbol environment: [ec_mem_inject] of
    [LeanRuntimeContracts.ctor_alloc_ok] (proved, at [sig_alloc_ctor]), whose semantics does not
    depend on the symbol environment ([HelperCtor.alloc_init_se]).  Every symbol environment. *)
Lemma field_alloc_inject (se: Senv.t) : SemKSimpl.k_inject
  (LeanRuntimeContracts.alloc_init_sem LeanRuntimeContracts.ctor_spec se).
Proof.
  exact (SemKSimpl.k_inject_of (LeanRuntimeContracts.alloc_init_sem LeanRuntimeContracts.ctor_spec)
    LeanRuntimeContracts.sig_alloc_ctor se
    (LeanRuntimeContracts.ctor_alloc_ok LeanRuntimeContracts.sig_alloc_ctor eq_refl)
    (alloc_init_se LeanRuntimeContracts.ctor_spec)).
Qed.

(** The five contracts of every table of the family inject.  Every identifiers and symbol
    environment. *)
Lemma field_h_inject_entries bu ac cs cg ub se :
  Forall (fun e => SemKSimpl.k_inject (snd e)) (field_h bu ac cs cg ub se).
Proof.
  unfold field_h.
  apply Forall_cons; [exact Bridge.SemKWrapOf.box_uint32_inject |].
  apply Forall_cons; [exact (field_alloc_inject se) |].
  apply Forall_cons; [exact Bridge.SemKWrapOf.ctor_set_inject |].
  apply Forall_cons; [exact Bridge.SemKWrapOf.ctor_get_inject |].
  apply Forall_cons; [exact Bridge.SemKWrapOf.unbox_inject |]. apply Forall_nil.
Qed.

(** Every contract of every table of the family injects ([SemKWrapOf.kt_of_inject] at
    [field_h_inject_entries]).  Every identifiers and symbol environment. *)
Corollary field_h_inject bu ac cs cg ub se :
  Bridge.SemKWrapOf.kt_inject (SemK.kt_of (field_h bu ac cs cg ub se)).
Proof. exact (Bridge.SemKWrapOf.kt_of_inject _ (field_h_inject_entries bu ac cs cg ub se)). Qed.

(** SemKWrapOf's [wrapof_h] is the member of the family at WrapOfWrap's identifiers and global
    environment.  One table. *)
Lemma wrapof_h_field : Bridge.SemKWrapOf.wrapof_h =
  field_h HelperExports.ExportWrapOfWrap._lean_box_uint32 HelperExports.ExportWrapOfWrap._lean_alloc_ctor
    HelperExports.ExportWrapOfWrap._lean_ctor_set HelperExports.ExportWrapOfWrap._lean_ctor_get
    HelperExports.ExportWrapOfWrap._lean_unbox (Clight.globalenv HelperExports.ExportWrapOfWrap.prog).
Proof. reflexivity. Qed.

(** CALLCHAINWRAP'S TABLE: the member of the family at the identifiers of ccomp's export of
    CallChainWrap.c and its global environment, the [lean_box_uint32] entry at an identifier
    the export does not define ([fresh_ident_none]), so [SemK.ext_table] replaces only the
    four helpers the export has ([callchain_table]); its table [SemK.kt_of callchain_h] reads
    names only and has all five contracts.  One program. *)
Definition callchain_h : list (ident * string * contract) :=
  field_h (fresh_ident HelperExports.ExportCallChainWrap.prog) HelperExports.ExportCallChainWrap._lean_alloc_ctor
    HelperExports.ExportCallChainWrap._lean_ctor_set HelperExports.ExportCallChainWrap._lean_ctor_get
    HelperExports.ExportCallChainWrap._lean_unbox (Clight.globalenv HelperExports.ExportCallChainWrap.prog).

(** The table replaces four helpers of ccomp's export of CallChainWrap.c, [lean_alloc_ctor],
    [lean_ctor_set], [lean_ctor_get] and [lean_unbox] (each an internal function there), and
    nothing at the [lean_box_uint32] entry.  One program. *)
Lemma callchain_table :
  map fst (SemK.ext_table HelperExports.ExportCallChainWrap.prog callchain_h) =
    HelperExports.ExportCallChainWrap._lean_alloc_ctor :: HelperExports.ExportCallChainWrap._lean_ctor_set ::
    HelperExports.ExportCallChainWrap._lean_ctor_get :: HelperExports.ExportCallChainWrap._lean_unbox :: nil.
Proof.
  unfold callchain_h, field_h. cbn [SemK.ext_table].
  rewrite fresh_ident_none,
    (Bridge.SemKWrapOf.found_defmap HelperExports.ExportCallChainWrap.prog HelperExports.ExportCallChainWrap._lean_alloc_ctor
       (Internal HelperExports.ExportCallChainWrap.f_lean_alloc_ctor) ltac:(found_src)),
    (Bridge.SemKWrapOf.found_defmap HelperExports.ExportCallChainWrap.prog HelperExports.ExportCallChainWrap._lean_ctor_set
       (Internal HelperExports.ExportCallChainWrap.f_lean_ctor_set) ltac:(found_src)),
    (Bridge.SemKWrapOf.found_defmap HelperExports.ExportCallChainWrap.prog HelperExports.ExportCallChainWrap._lean_ctor_get
       (Internal HelperExports.ExportCallChainWrap.f_lean_ctor_get) ltac:(found_src)),
    (Bridge.SemKWrapOf.found_defmap HelperExports.ExportCallChainWrap.prog HelperExports.ExportCallChainWrap._lean_unbox
       (Internal HelperExports.ExportCallChainWrap.f_lean_unbox) ltac:(found_src)).
  reflexivity.
Qed.

(** The five contracts of CallChainWrap's table inject.  One list: [field_h_inject_entries]. *)
Corollary callchain_inject_entries : Forall (fun e => SemKSimpl.k_inject (snd e)) callchain_h.
Proof. exact (field_h_inject_entries _ _ _ _ _ _). Qed.

(** Every contract of CallChainWrap's table injects.  One table: [field_h_inject].  (As at
    [SemKWrapOf.wrapof_inject], no [injection] at the table's own equation, which would compute
    the export's global environment.) *)
Corollary callchain_inject : Bridge.SemKWrapOf.kt_inject (SemK.kt_of callchain_h).
Proof. exact (field_h_inject _ _ _ _ _ _). Qed.

(** ** CallChainWrap's export internalized at its table *)

Import HelperExports.HelperExports HelperExports.ExportCallChainWrap HelperExports.CheckCallChainWrap.

(** [option_rel] at [None] on the left is [None] on the right.  Every relation. *)
Lemma option_rel_none_l {A B: Type} (R: A -> B -> Prop) (a: option A) (b: option B) :
  option_rel R a b -> a = None -> b = None.
Proof. intros D; destruct D as [|x y _]; intros E; [reflexivity | discriminate E]. Qed.

(** SimplLocals defines nothing new: an identifier that [p] does not define, its output [p2]
    does not define ([match_program_defmap] of CompCert's [match_transf_program]).  Every
    program and identifier. *)
Lemma simpl_defmap_none (p p2: program) (id: ident) :
  SimplLocals.transf_program p = OK p2 -> (prog_defmap p) ! id = None -> (prog_defmap p2) ! id = None.
Proof.
  intros T N. destruct (SimplLocalsproof.match_transf_program p p2 T) as [M _].
  (* [exact], not [rewrite N in R] (that fails with "Found no subterm matching" N's left side
     in [R]): [exact] compares the two statements of the defmap by conversion. *)
  exact (option_rel_none_l _ _ _ (Linking.match_program_defmap _ _ _ _ _ M id) N).
Qed.

(** THE FAMILY INTERNALIZED: at a program [E2] with distinct names and no external that has a
    contract of [kt_of (field_h ..)], whose definitions at the five identifiers, where internal,
    meet the five contracts, [E2] with those definitions made external by [SemK.ext_table] is
    internalized into [E2] at [SemK.kt_of (field_h ..)] ([SemK.table_internalized_K]; the five
    external names are distinct).  An identifier that [E2] does not define as an internal
    function needs nothing.  Every program, all five identifiers and every symbol environment. *)
Theorem field_internalized_on (E2: program) bu ac cs cg ub se :
  list_norepet (prog_defs_names E2) ->
  SemK.kt_none (SemK.kt_of (field_h bu ac cs cg ub se)) (prog_defs E2) = true ->
  (forall f, (prog_defmap E2) ! bu = Some (Gfun (Internal f)) ->
    body_meets function_entry2 box_uint32_out f (globalenv E2)) ->
  (forall f, (prog_defmap E2) ! ac = Some (Gfun (Internal f)) ->
    body_meets function_entry2 (LeanRuntimeContracts.alloc_init_sem LeanRuntimeContracts.ctor_spec se) f
      (globalenv E2)) ->
  (forall f, (prog_defmap E2) ! cs = Some (Gfun (Internal f)) ->
    body_meets function_entry2 ctor_set_out f (globalenv E2)) ->
  (forall f, (prog_defmap E2) ! cg = Some (Gfun (Internal f)) ->
    body_meets function_entry2 ctor_get_out f (globalenv E2)) ->
  (forall f, (prog_defmap E2) ! ub = Some (Gfun (Internal f)) ->
    body_meets function_entry2 unbox_out f (globalenv E2)) ->
  SemK.internalized_K function_entry2 (SemK.kt_of (field_h bu ac cs cg ub se))
    (Bridge.CallsAdmitted.ext_prog (SemK.ext_table E2 (field_h bu ac cs cg ub se)) E2) E2.
Proof.
  intros NR KN Mbu Mac Mcs Mcg Mub.
  apply SemK.table_internalized_K; [exact NR | | | exact KN].
  - unfold field_h. cbn [map fst snd]. repeat constructor; cbn [In]; intuition discriminate.
  - intros id n K f IN DM.
    (* [pair_equal_spec], not [injection], as in [SemKWrapOf.wrapof_internalized_on]. *)
    destruct IN as [E|[E|[E|[E|[E|[]]]]]];
      apply pair_equal_spec in E; destruct E as [E EK]; apply pair_equal_spec in E;
      destruct E as [Ei En]; subst id n K.
    + exact (Mbu f DM).
    + exact (Mac f DM).
    + exact (Mcs f DM).
    + exact (Mcg f DM).
    + exact (Mub f DM).
Qed.

(** THE INSTANCE AT CALLCHAINWRAP: ccomp's export of CallChainWrap.c with its four helpers as
    externals is internalized into the export after SimplLocals at the table
    [SemK.kt_of callchain_h], at [function_entry2] ([field_internalized_on]; the
    [lean_box_uint32] entry at [fresh_ident prog], which SimplLocals' output does not define
    either, [simpl_defmap_none]).  Premise: K48, the three true externals of
    [lean_alloc_ctor]'s body at [external_functions_sem] with [mi_malloc] only at the sizes
    [mi_malloc_size_ok] accepts (HelperCtor.v's [alloc_ctor_externals_on];
    CtorCallChainWrap's [alloc_ctor_export_on]; satisfiable: AllocModel.v's
    [alloc_ctor_externals_on_satisfiable]).  One program. *)
Theorem callchain_internalized_on: forall E2, SimplLocals.transf_program prog = OK E2 ->
  alloc_ctor_externals_on external_functions_sem ->
  SemK.internalized_K function_entry2 (SemK.kt_of callchain_h)
    (Bridge.CallsAdmitted.ext_prog (SemK.ext_table E2 callchain_h) E2) E2.
Proof.
  intros E2 T R3.
  assert (C: proj_sumbool (list_norepet_dec ident_eq (prog_defs_names E2)) &&
    SemK.kt_none (SemK.kt_of callchain_h) (prog_defs E2) = true).
  { clear - T. vm_compute in T. injection T as <-.
    first [vm_compute; reflexivity
      | match goal with |- context [?d tt] => destruct (d tt); vm_compute; reflexivity end]. }
  apply andb_prop in C. destruct C as [NR KN].
  assert (NR': list_norepet (prog_defs_names E2)).
  { destruct (list_norepet_dec ident_eq (prog_defs_names E2)); [assumption | discriminate NR]. }
  pose proof (found_simpl _ _ _ _ T export_lean_ctor_set _lean_ctor_set ltac:(found_src)) as F_cs.
  pose proof (found_simpl _ _ _ _ T export_lean_ctor_get _lean_ctor_get ltac:(found_src)) as F_cg.
  pose proof (found_simpl _ _ _ _ T export_lean_ctor_obj_cptr _lean_ctor_obj_cptr ltac:(found_src)) as F_oc.
  pose proof (found_simpl _ _ _ _ T export_lean_to_ctor _lean_to_ctor ltac:(found_src)) as F_tc.
  pose proof (found_simpl _ _ _ _ T export_lean_unbox _lean_unbox ltac:(found_src)) as F_ub.
  destruct (HelperExports.CtorCallChainWrap.alloc_ctor_export_on E2 T R3) as (fa & F_ac & BMa).
  (* [lean_ctor_obj_cptr], the callee of [lean_ctor_set] and [lean_ctor_get]. *)
  assert (OC: body_meets function_entry2 objs_out
    (obj_cptr_fn SimplLocals.add_debug_params _o _t'1 __884 __891 _m_objs _lean_to_ctor) (globalenv E2)).
  { destruct F_tc as (btc & Stc & Ptc).
    apply (obj_cptr_meets _ _ (debug_ok_simpl _) _ _ _ _ _m_header _ _ btc
      (to_ctor_fn SimplLocals.add_debug_params _o __884 __891));
      [discriminate | discriminate | | exact Stc | exact Ptc | reflexivity
      | exact (to_ctor_meets _ _ (debug_ok_simpl _) _ _ _)].
    unfold ctor_layout. rewrite (cenv_simpl _ _ T). exact export_ctor_layout. }
  unfold callchain_h in KN |- *.
  refine (field_internalized_on E2 (fresh_ident prog) _lean_alloc_ctor _lean_ctor_set _lean_ctor_get
    _lean_unbox (Clight.globalenv prog) NR' KN _ _ _ _ _).
  - intros f DM. rewrite (simpl_defmap_none prog E2 (fresh_ident prog) T (fresh_ident_none prog)) in DM.
    discriminate DM.
  - intros f DM. rewrite (Bridge.SemKWrapOf.found_defmap _ _ _ F_ac) in DM. injection DM as <-. exact (BMa _).
  - intros f DM. rewrite (Bridge.SemKWrapOf.found_defmap _ _ _ F_cs) in DM. injection DM as <-.
    destruct F_oc as (boc & Soc & Poc).
    apply (ctor_set_meets _ _ (debug_ok_simpl _) _ _ _ _ _ _ boc
      (obj_cptr_fn SimplLocals.add_debug_params _o _t'1 __884 __891 _m_objs _lean_to_ctor));
      [discriminate | discriminate | discriminate | discriminate | discriminate | discriminate
      | exact Soc | exact Poc | reflexivity | exact OC].
  - intros f DM. rewrite (Bridge.SemKWrapOf.found_defmap _ _ _ F_cg) in DM. injection DM as <-.
    destruct F_oc as (boc & Soc & Poc).
    apply (ctor_get_meets _ _ (debug_ok_simpl _) _ _ _ _ _ boc
      (obj_cptr_fn SimplLocals.add_debug_params _o _t'1 __884 __891 _m_objs _lean_to_ctor));
      [discriminate | discriminate | discriminate | exact Soc | exact Poc | reflexivity | exact OC].
  - intros f DM. rewrite (Bridge.SemKWrapOf.found_defmap _ _ _ F_ub) in DM. injection DM as <-.
    exact (unbox_meets _ _ (debug_ok_simpl _) _ _).
Qed.
