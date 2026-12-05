(* Copyright (c) 2026 Robert Joseph George. All rights reserved.
   SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
   Authors: Robert Joseph George *)

(** * K13 at ccomp's export with Make(P)'s compilation equation proved, at one P

    One program: ccomp's export of WrapOfWrap.c (HelperExports.ExportWrapOfWrap.prog), its
    assembly [asm13] (RowVal_WrapOf); one P: the row WrapOf of params/rowgen/rows.txt
    ([Endpoint_WrapOf.Row], the Parameters ccomp records at that compilation); one backend
    instance: the release row's own, Make(Row) = [Endpoint_WrapOf.RowC]
    (compose/SemKRowC_WrapOf.v, semkrowc.py's line WrapOf: SemKAt.v's functor at
    [Bridge.BackRowWrapOf], with certify's [WrapOfRowC.e30_at_rowC] for Make(Row)'s equation
    [RowC.Compiler.transf_clight_program ExportWrapOfWrap.prog = OK asm13]).
    [wrapof_export_behaves_row] is SemKRowC_WrapOf's [export_behaves_rowC_at_false] (the K48
    form) at [HelperCtor.alloc_ctor_externals_on_of].  The compilation equation is
    discharged at this one instance; the premises
    that remain are K38 ([alloc_ctor_externals external_functions_sem], OPEN at
    [external_functions_sem]), K11 ([Box BridgeWrapOf_FieldRunsOfRules]) and the two agreements
    at the recorded values (E33: [Archi.win64 = false], [Compopts.debug tt = false];
    [Row.win64] and [Row.debug tt] compute to [false]).  CompCert's stock equation
    ([Compiler.transf_clight_program ExportWrapOfWrap.prog = OK tp], K15) is not this one and
    stays OPEN; this theorem is about Make(Row)'s compiler and CompCert's own [Asm.semantics].
    SemKRowC_WrapOf's [export_behaves_rowC_at_false] is the same under K48
    ([HelperCtor.alloc_ctor_externals_on]: [mi_malloc] only at the sizes
    [HelperCtor.mi_malloc_size_ok] accepts) in place of K38.
    [wrapof_export_behaves_row_route] is the same conclusion with the
    route bundle WrapOfExport.[wrapof_route_premises inits external_functions_sem] (K45: the
    runtime, initializer, helper, row and renaming contracts and K38 at CompCert's semantics) as
    its runtime premise set; one witness meets the whole bundle with [extcall_properties] at
    every name and signature (WrapOfExport.[wrapof_route_satisfiable], FrontendTable's
    [es_store inits]), so the premise set is jointly satisfiable, OPEN at
    [external_functions_sem]. *)
From compcert Require Import Coqlib Errors AST Integers Events Smallstep.
From compcert Require Compopts Archi Asm Behaviors.
From LeanCodegenParams Require Endpoint_WrapOf RowVal_WrapOf.
Require Bridge.HelperCtor Bridge.EvalExpr Bridge.ImportStep.
Require Bridge.SemKRowC_WrapOf Bridge.WrapOfExport.

(** K13 AT CCOMP'S EXPORT, MAKE(ROW)'S EQUATION PROVED: under K38, K11 and the two agreements
    at the recorded values, CompCert's [Asm.semantics asm13] behaves as [Terminates E0
    (Int.repr 7)] and has no other behaviour.  SemKRowC_WrapOf's
    [export_behaves_rowC_at_false] (K48) at [HelperCtor.alloc_ctor_externals_on_of].  One program,
    one P, one assembly program. *)
Theorem wrapof_export_behaves_row :
  Bridge.HelperCtor.alloc_ctor_externals external_functions_sem ->
  Bridge.EvalExpr.Box Bridge.ImportStep.BridgeWrapOf_FieldRunsOfRules ->
  Archi.win64 = false -> Compopts.debug tt = false ->
  Behaviors.program_behaves (Asm.semantics RowVal_WrapOf.asm13) (Behaviors.Terminates E0 (Int.repr 7)) /\
  (forall beh, Behaviors.program_behaves (Asm.semantics RowVal_WrapOf.asm13) beh ->
    beh = Behaviors.Terminates E0 (Int.repr 7)).
Proof.
  intros R3.
  exact (Bridge.SemKRowC_WrapOf.export_behaves_rowC_at_false (Bridge.HelperCtor.alloc_ctor_externals_on_of _ R3)).
Qed.

Print Assumptions wrapof_export_behaves_row.

(** THE SAME AT THE ROUTE BUNDLE: [wrapof_export_behaves_row] with the bundle
    [wrapof_route_premises inits external_functions_sem] for K38 (K38 is its last conjunct,
    WrapOfExport.[wrapof_route_premises_use]), at every [inits].  Joint non-vacuity:
    WrapOfExport.[wrapof_route_satisfiable] (one semantics with [extcall_properties] at every
    name and signature meets the whole bundle when every name of [inits] starts with
    "initialize_"). *)
Corollary wrapof_export_behaves_row_route (inits : list String.string) :
  Bridge.WrapOfExport.wrapof_route_premises inits external_functions_sem ->
  Bridge.EvalExpr.Box Bridge.ImportStep.BridgeWrapOf_FieldRunsOfRules ->
  Archi.win64 = false -> Compopts.debug tt = false ->
  Behaviors.program_behaves (Asm.semantics RowVal_WrapOf.asm13) (Behaviors.Terminates E0 (Int.repr 7)) /\
  (forall beh, Behaviors.program_behaves (Asm.semantics RowVal_WrapOf.asm13) beh ->
    beh = Behaviors.Terminates E0 (Int.repr 7)).
Proof.
  intros J.
  destruct (Bridge.WrapOfExport.wrapof_route_premises_use inits J) as (_ & _ & _ & _ & _ & K).
  exact (wrapof_export_behaves_row K).
Qed.

Print Assumptions wrapof_export_behaves_row_route.
