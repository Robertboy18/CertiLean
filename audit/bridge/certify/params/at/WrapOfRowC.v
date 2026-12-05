(* Copyright (c) 2026 Robert Joseph George. All rights reserved.
   SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
   Authors: Robert Joseph George *)

(** * WrapOf's export and its release row at ONE instance, Make(Row) = Endpoint_WrapOf.RowC

    WrapOfRow.v (no compose file uses it) proves E30 at [WI.M], the instance
    of the functor [WrapOfBridge Row] (RowWAt_WrapOf.v), while the row's release corollaries
    (rows/RowCClight_WrapOf.v: [clight_asm_eq], [row_release_C]) are at [Endpoint_WrapOf.RowC] =
    [AsmBridge.AsmBridge(Row).CA.M], a second instance (functor applications are generative).  This
    file states the export theorems at the release row's instance instead: compose/clightback.py
    gen-at writes [Bridge.BackRowWrapOf] (a build artifact, check-at.sh), BackAt.v's
    [back_correct_at] at the AsmBridge instance [Endpoint_WrapOf.RowAB] itself (module aliases, no
    new functor application), so its compiler [BackRowWrapOf.M] is [Endpoint_WrapOf.RowC].
    - [e30_at_rowC]: Make(Row)'s equation at RowC for ccomp's export of WrapOfWrap.c
      (HelperExports.ExportWrapOfWrap.prog), from RowCClight_WrapOf's [clight_asm_eq] (the stage's
      copy WrapOfWrap.prog is the same Clight program; conversion).
    - [wrapof_main_compiled_rowC], [wrapof_export_compiled_rowC]: FrontendTable's
      [wrapof_main_fsim] and WrapOfExport's [wrapof_export_fsim] at BackRowWrapOf's
      [back_correct_at] with [e30_at_rowC]: the premises are the six of
      FrontendTable.wrapof_main_compiled and the two agreements (as WrapOfRow.v's
      [wrapof_main_compiled_row] at [WI.M]; no new premise); the [_at_false] corollaries state the
      agreements at the recorded values.
    Scope: one program (ccomp's export of WrapOfWrap.c), one P (Endpoint_WrapOf.Row), one
    assembly program (RowVal_WrapOf.asm13), at Make(Row) = Endpoint_WrapOf.RowC.  CompCert's own
    [Compiler.transf_clight_program] equation (the stock equation) is not proved here. *)
From Stdlib Require Import String List.
From compcert Require Import Coqlib AST Events Smallstep Behaviors.
From compcert Require Errors Integers Clight Asm SimplLocals Compopts Archi.
Require Import Bridge.LeanRuntimeContracts Bridge.LeanRuntimeHelpers.
Require Bridge.EvalExpr Bridge.ImportStep Bridge.NamesWrapOfWrap Bridge.FrontendTable Bridge.WrapOfExport.
Require HelperExports.ExportWrapOfWrap.
From Frontend Require Transport Globals Temps.
From LeanCodegenParams Require Import Endpoint_WrapOf RowVal_WrapOf.
From LeanCodegenParams Require WrapOfWrap RowCClight_WrapOf.
Require Bridge.BackRowWrapOf.

(** E30 AT THE RELEASE ROW'S INSTANCE: Make(Row) = Endpoint_WrapOf.RowC sends ccomp's export of
    WrapOfWrap.c to [asm13]. *)
Theorem e30_at_rowC :
  RowC.Compiler.transf_clight_program HelperExports.ExportWrapOfWrap.prog = Errors.OK asm13.
Proof.
  exact (eq_rect _ (fun p => RowC.Compiler.transf_clight_program p = Errors.OK asm13)
    RowCClight_WrapOf.clight_asm_eq _
    (eq_refl : WrapOfWrap.prog = HelperExports.ExportWrapOfWrap.prog)).
Qed.

(** BackRowWrapOf's compiler is RowC (module aliases): its [back_correct_at] takes [e30_at_rowC]. *)
Theorem back_correct_rowC :
  Archi.win64 = Row.win64 -> Compopts.debug tt = Row.debug tt ->
  forall p2, SimplLocals.transf_program HelperExports.ExportWrapOfWrap.prog = Errors.OK p2 ->
  forward_simulation (Clight.semantics2 p2) (Asm.semantics asm13).
Proof.
  intros W D p2 T.
  exact (Bridge.BackRowWrapOf.BackRowWrapOf.back_correct_at W D _ p2 asm13 T e30_at_rowC).
Qed.

(** FrontendTable's [wrapof_main_fsim] at RowC: [asm13] behaves as [Terminates E0 (Int.repr 7)]
    and has no other behaviour. *)
Theorem wrapof_main_compiled_rowC inits init_run mark_run io_error :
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
  exact (Bridge.FrontendTable.wrapof_main_fsim inits init_run mark_run io_error asm13 Rc Mi Rh FB ROWS EX
    (fun Ex2 T => back_correct_rowC W D Ex2 T)).
Qed.

(** The same at the recorded values (Recorded_WrapOf: [win64 := false], [debug := false]). *)
Corollary wrapof_main_compiled_rowC_at_false inits init_run mark_run io_error :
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
  exact (wrapof_main_compiled_rowC inits init_run mark_run io_error Rc Mi Rh FB ROWS EX
    (eq_trans W0 (eq_refl : false = Row.win64)) (eq_trans D0 (eq_refl : false = Row.debug tt))).
Qed.

(** WrapOfExport's [wrapof_export_fsim] at RowC, the same way. *)
Theorem wrapof_export_compiled_rowC inits init_run mark_run io_error :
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
  exact (Bridge.WrapOfExport.wrapof_export_fsim inits init_run mark_run io_error asm13 Rc Mi Rh FB ROWS EX
    (fun Ex2 T => back_correct_rowC W D Ex2 T)).
Qed.

(** ONE INSTANCE: at RowC, the release row's forward simulation (rows/RowCClight_WrapOf.v,
    [row_release_C], at the row's Clight program) and the export's behaviours above hold of the same
    [asm13], each from the same [clight_asm_eq]. *)
Corollary wrapof_release_and_export_rowC inits init_run mark_run io_error :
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
  forward_simulation (Clight.semantics1 WrapOfWrap.prog) (Asm.semantics asm13) /\
  program_behaves (Asm.semantics asm13) (Terminates Events.E0 (Integers.Int.repr 7)) /\
  (forall beh, program_behaves (Asm.semantics asm13) beh -> beh = Terminates Events.E0 (Integers.Int.repr 7)).
Proof.
  intros Rc Mi Rh FB ROWS EX W0 D0. split.
  - exact (RowCClight_WrapOf.row_release_C_at_false W0).
  - exact (wrapof_main_compiled_rowC_at_false inits init_run mark_run io_error Rc Mi Rh FB ROWS EX W0 D0).
Qed.
