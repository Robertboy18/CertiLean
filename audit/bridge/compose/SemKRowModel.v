(* Copyright (c) 2026 Robert Joseph George. All rights reserved.
   SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
   Authors: Robert Joseph George *)

(** * K13 at ccomp's export with K38 replaced by the runtime model

    [wrapof_export_behaves_row_model] is SemKRow's [wrapof_export_behaves_row] (one program,
    ccomp's export of WrapOfWrap.c; one P, the row WrapOf; one assembly program, [asm13]) with
    K38 ([alloc_ctor_externals external_functions_sem]) replaced by
    AllocModel.[model_linked_on external_functions_sem]: at the calls K38 asks about
    (AllocModel.[alloc_ctor_call]: [lean_alloc_small_object_core] at a positive multiple of 8
    of at most [MI_SMALL_SIZE_MAX], [lean_inc_heartbeat] with no argument, [mi_malloc] at every
    size from [lean_object_size] on), every run of the Clight model of the three functions
    (audit/runtime/alloc-model/alloc_model.c, compiled by clightgen) is a run of CompCert's
    [external_functions_sem] at that name and signature, with the same CompCert memories,
    trace and result; the runtime's other state (the heartbeat counter, mimalloc's heaps) is in
    no relation.  The step is AllocModel.[alloc_ctor_externals_of_model_on].  The premise is
    SATISFIABLE: AllocModel.[model_linked_on_satisfiable] gives one semantics with
    [extcall_properties] at every name and signature that contains the model's runs.  It stays
    OPEN at the fixed [external_functions_sem] (a Parameter), and the model is not the linked
    object code of libleanrt.a (C++ members of mimalloc.cpp.o and alloc.cpp.o): that agreement
    is a TRUST assumption.  K11 ([Box BridgeWrapOf_FieldRunsOfRules]) and the two agreements at
    the recorded values remain.  The stronger [model_linked] (K46) implies the premise
    (AllocModel.[model_linked_on_of]).
    [wrapof_export_behaves_row_model_ctor] is the same under
    AllocModel.[model_linked_ctor external_functions_sem], the model's runs at the calls K48
    asks about only ([alloc_ctor_call_on]: [mi_malloc] at the sizes
    [HelperCtor.mi_malloc_size_ok] accepts, the sizes [lean_alloc_ctor]'s body passes it),
    through SemKRowC_WrapOf's [export_behaves_rowC_at_false] (K48) and
    AllocModel.[alloc_ctor_externals_on_of_model_ctor]; [model_linked_on] implies it
    (AllocModel.[model_linked_ctor_of_on]), so [wrapof_export_behaves_row_model] is its
    corollary.  SATISFIABLE: AllocModel.[model_linked_ctor_counter]. *)
From compcert Require Import Coqlib Errors AST Integers Events Smallstep.
From compcert Require Compopts Archi Asm Behaviors.
From LeanCodegenParams Require RowVal_WrapOf.
Require Bridge.EvalExpr Bridge.ImportStep Bridge.AllocModel Bridge.SemKRowC_WrapOf.

(** K13 AT CCOMP'S EXPORT, MAKE(ROW)'S EQUATION PROVED, K48 AT THE RUNTIME MODEL: under
    [model_linked_ctor external_functions_sem] (K47 at the calls K48
    asks about, AllocModel.[alloc_ctor_call_on]: [mi_malloc] only at the sizes
    [HelperCtor.mi_malloc_size_ok] accepts), K11 and the two agreements at the recorded values,
    CompCert's [Asm.semantics asm13] behaves as [Terminates E0 (Int.repr 7)] and has no other
    behaviour.  SemKRowC_WrapOf's [export_behaves_rowC_at_false] at
    AllocModel.[alloc_ctor_externals_on_of_model_ctor].  One program, one P, one assembly
    program. *)
Corollary wrapof_export_behaves_row_model_ctor :
  Bridge.AllocModel.model_linked_ctor external_functions_sem ->
  Bridge.EvalExpr.Box Bridge.ImportStep.BridgeWrapOf_FieldRunsOfRules ->
  Archi.win64 = false -> Compopts.debug tt = false ->
  Behaviors.program_behaves (Asm.semantics RowVal_WrapOf.asm13) (Behaviors.Terminates E0 (Int.repr 7)) /\
  (forall beh, Behaviors.program_behaves (Asm.semantics RowVal_WrapOf.asm13) beh ->
    beh = Behaviors.Terminates E0 (Int.repr 7)).
Proof.
  intros L.
  exact (Bridge.SemKRowC_WrapOf.export_behaves_rowC_at_false
    (Bridge.AllocModel.alloc_ctor_externals_on_of_model_ctor external_functions_sem L)).
Qed.

Print Assumptions wrapof_export_behaves_row_model_ctor.

(** K13 AT CCOMP'S EXPORT, MAKE(ROW)'S EQUATION PROVED, K38 AT THE RUNTIME MODEL: under
    [model_linked_on external_functions_sem], K11 and the two agreements at the recorded values,
    CompCert's [Asm.semantics asm13] behaves as [Terminates E0 (Int.repr 7)] and has no other
    behaviour.  [wrapof_export_behaves_row_model_ctor] at
    AllocModel.[model_linked_ctor_of_on].  One program, one P, one assembly program. *)
Corollary wrapof_export_behaves_row_model :
  Bridge.AllocModel.model_linked_on external_functions_sem ->
  Bridge.EvalExpr.Box Bridge.ImportStep.BridgeWrapOf_FieldRunsOfRules ->
  Archi.win64 = false -> Compopts.debug tt = false ->
  Behaviors.program_behaves (Asm.semantics RowVal_WrapOf.asm13) (Behaviors.Terminates E0 (Int.repr 7)) /\
  (forall beh, Behaviors.program_behaves (Asm.semantics RowVal_WrapOf.asm13) beh ->
    beh = Behaviors.Terminates E0 (Int.repr 7)).
Proof.
  intros L.
  exact (wrapof_export_behaves_row_model_ctor
    (Bridge.AllocModel.model_linked_ctor_of_on external_functions_sem L)).
Qed.

Print Assumptions wrapof_export_behaves_row_model.
