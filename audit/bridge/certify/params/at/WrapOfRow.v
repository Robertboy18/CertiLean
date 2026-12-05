(* Copyright (c) 2026 Robert Joseph George. All rights reserved.
   SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
   Authors: Robert Joseph George *)

(** * WrapOf's field main to CompCert's Asm with Make(P)'s equation proved at one P
    (E30)

    One program: ccomp's export of WrapOfWrap.c (HelperExports.ExportWrapOfWrap.prog), the word 7;
    one P: the Parameters ccomp records at that compilation (the row WrapOf of
    params/rowgen/rows.txt, Endpoint_WrapOf.Row, run-row.sh's record).  WrapOfBridge.v's
    [wrapof_main_compiled_at] takes Make(P)'s compilation equation (E30) at its own instance
    [WI.M] of [WrapOfBridge Row] (RowWAt_WrapOf.v: [WI], [RowW := WI.M]); RowWClight_WrapOf's
    [clight_asm_eq] proves it there at the stage's copy of the export (WrapOfWrap.prog,
    check-asmbridge.sh step 2) and [export_eq] is the link to helper_exports.sh's
    ExportWrapOfWrap.prog (the same file, compiled twice; reflexivity).  So
    [wrapof_main_compiled_row] is [wrapof_main_compiled_at] at [Row] and [asm13] with E30 proved:
    its premises are the six of FrontendTable.wrapof_main_compiled and the two agreements;
    [wrapof_main_compiled_row_at_false] states the agreements at the recorded values;
    [wrapof_export_compiled_row] is [wrapof_export_compiled_at] at [Row] and [asm13] the same way. *)
From Stdlib Require Import String List.
From compcert Require Import Coqlib AST Events Smallstep Behaviors.
From compcert Require Errors Integers Clight Asm Compopts Archi.
Require Import Bridge.LeanRuntimeContracts Bridge.LeanRuntimeHelpers.
Require Bridge.EvalExpr Bridge.ImportStep Bridge.NamesWrapOfWrap Bridge.FrontendTable Bridge.WrapOfBridge.
Require HelperExports.ExportWrapOfWrap.
From Frontend Require Transport Globals Temps.
From LeanCodegenParams Require Import Endpoint_WrapOf RowVal_WrapOf.
From LeanCodegenParams Require WrapOfWrap.
From Bridge Require Import RowWAt_WrapOf RowWClight_WrapOf.

(** The stage's copy of the export is helper_exports.sh's (the same Clight program). *)
Theorem export_eq : WrapOfWrap.prog = HelperExports.ExportWrapOfWrap.prog.
Proof. reflexivity. Qed.

(** E30 AT ONE P: Make(Row)'s compiler at WrapOfBridge(Row)'s instance sends ccomp's export of
    WrapOfWrap.c to [asm13]. *)
Theorem e30_at_row :
  RowW.Compiler.transf_clight_program HelperExports.ExportWrapOfWrap.prog = Errors.OK asm13.
Proof. rewrite <- export_eq. exact clight_asm_eq. Qed.

(** WrapOfBridge.v's [wrapof_main_compiled_at] at the row: its equation premise discharged. *)
Theorem wrapof_main_compiled_row inits init_run mark_run io_error :
  LeanRuntimeContracts external_functions_sem ->
  ModuleInitializerContracts inits external_functions_sem ->
  LeanRuntimeHelperContracts init_run mark_run io_error external_functions_sem ->
  Bridge.EvalExpr.Box Bridge.ImportStep.BridgeWrapOf_FieldRunsOfRules ->
  (forall p q, Forall (Frontend.Transport.row_ok p q) Frontend.Transport.helper_rows) ->
  Frontend.Globals.ext_rename_at
    (Frontend.Temps.sw_app
       (Frontend.Temps.sw_build (Bridge.FrontendTable.export_pairs Bridge.NamesWrapOfWrap.names) nil))
    (fun ef => In ef Bridge.FrontendTable.wrapof_A) ->
  Archi.win64 = Row.win64 -> Compopts.debug tt = Row.debug tt ->
  program_behaves (Asm.semantics asm13) (Terminates Events.E0 (Integers.Int.repr 7)) /\
  (forall beh, program_behaves (Asm.semantics asm13) beh -> beh = Terminates Events.E0 (Integers.Int.repr 7)).
Proof.
  intros Rc Mi Rh FB ROWS EX W D.
  exact (WI.wrapof_main_compiled_at inits init_run mark_run io_error asm13 Rc Mi Rh FB ROWS EX W D e30_at_row).
Qed.

(** The same at the recorded values (Recorded_WrapOf: [win64 := false], [debug := false]): the
    agreements are equations on CompCert's Parameters [Archi.win64] (x86_64/Archi.v:65) and
    [Compopts.debug] (driver/Compopts.v), the x86_64 Linux boundary and ccomp's -g off. *)
Corollary wrapof_main_compiled_row_at_false inits init_run mark_run io_error :
  LeanRuntimeContracts external_functions_sem ->
  ModuleInitializerContracts inits external_functions_sem ->
  LeanRuntimeHelperContracts init_run mark_run io_error external_functions_sem ->
  Bridge.EvalExpr.Box Bridge.ImportStep.BridgeWrapOf_FieldRunsOfRules ->
  (forall p q, Forall (Frontend.Transport.row_ok p q) Frontend.Transport.helper_rows) ->
  Frontend.Globals.ext_rename_at
    (Frontend.Temps.sw_app
       (Frontend.Temps.sw_build (Bridge.FrontendTable.export_pairs Bridge.NamesWrapOfWrap.names) nil))
    (fun ef => In ef Bridge.FrontendTable.wrapof_A) ->
  Archi.win64 = false -> Compopts.debug tt = false ->
  program_behaves (Asm.semantics asm13) (Terminates Events.E0 (Integers.Int.repr 7)) /\
  (forall beh, program_behaves (Asm.semantics asm13) beh -> beh = Terminates Events.E0 (Integers.Int.repr 7)).
Proof.
  intros Rc Mi Rh FB ROWS EX W0 D0.
  exact (wrapof_main_compiled_row inits init_run mark_run io_error Rc Mi Rh FB ROWS EX
    (eq_trans W0 (eq_refl : false = Row.win64)) (eq_trans D0 (eq_refl : false = Row.debug tt))).
Qed.

(** WrapOfBridge.v's [wrapof_export_compiled_at] (WrapOfExport.v's [wrapof_export_compiled]
    through Make(P)) at the row, its equation premise discharged the same way. *)
Theorem wrapof_export_compiled_row inits init_run mark_run io_error :
  LeanRuntimeContracts external_functions_sem ->
  ModuleInitializerContracts inits external_functions_sem ->
  LeanRuntimeHelperContracts init_run mark_run io_error external_functions_sem ->
  Bridge.EvalExpr.Box Bridge.ImportStep.BridgeWrapOf_FieldRunsOfRules ->
  (forall p q, Forall (Frontend.Transport.row_ok p q) Frontend.Transport.helper_rows) ->
  Frontend.Globals.ext_rename_at
    (Frontend.Temps.sw_app
       (Frontend.Temps.sw_build (Bridge.FrontendTable.export_pairs Bridge.NamesWrapOfWrap.names) nil))
    (fun ef => In ef Bridge.FrontendTable.wrapof_A) ->
  Archi.win64 = Row.win64 -> Compopts.debug tt = Row.debug tt ->
  program_behaves (Asm.semantics asm13) (Terminates Events.E0 (Integers.Int.repr 7)) /\
  (forall beh, program_behaves (Asm.semantics asm13) beh -> beh = Terminates Events.E0 (Integers.Int.repr 7)).
Proof.
  intros Rc Mi Rh FB ROWS EX W D.
  exact (WI.wrapof_export_compiled_at inits init_run mark_run io_error asm13 Rc Mi Rh FB ROWS EX W D e30_at_row).
Qed.

Print Assumptions export_eq.
Print Assumptions e30_at_row.
Print Assumptions wrapof_main_compiled_row.
Print Assumptions wrapof_main_compiled_row_at_false.
Print Assumptions wrapof_export_compiled_row.
