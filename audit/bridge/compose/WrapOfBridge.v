(* Copyright (c) 2026 Robert Joseph George. All rights reserved.
   SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
   Authors: Robert Joseph George *)

(** * WrapOf's field main to CompCert's Asm through Make(P)'s compiler

    One program: ccomp's export of WrapOfWrap.c (HelperExports.ExportWrapOfWrap.prog), the word 7.
    For every [P : CompCertP7.Params7] ([wrapof_main_compiled_at]): FrontendTable.v's
    [wrapof_main_compiled] with its premise (7), CompCert's compilation equation
    [Compiler.transf_clight_program ExportWrapOfWrap.prog = OK tp], replaced by
    [Archi.win64 = PARAMS.win64], [Compopts.debug tt = PARAMS.debug tt] and Make(P)'s equation
    [M.Compiler.transf_clight_program ExportWrapOfWrap.prog = OK tp]; the six other premises and
    the conclusion (about CompCert's own [Asm.semantics tp]) as they are.  The proof is
    FrontendTable.v's [wrapof_main_fsim] at BackAt.v's [back_correct_at]: the Make(P) backend
    from SimplLocals' output on, composed with AsmBridge's [forward_of_step] at [asm_step_eq],
    the two steps that AsmBridge.v's [stock_correct] composes (whose own statement starts at
    [Clight.semantics1 p]; this route internalizes the helpers' externals at
    [Clight.semantics2], between SimplLocals and Cshmgen, so it needs the backend form).
    [wrapof_export_compiled_at]: WrapOfExport.v's [wrapof_export_compiled] the same way (its
    [wrapof_export_fsim] at [back_correct_at]).
    Make(P), the bridge and the equation are at the one AsmBridge instance [BA.AB]: an instance
    of the theorem at a row takes the row's equation at that same instance (the inductive types
    of a functor application are generative).
    The two agreement premises hold at [CompilerParams.Stock] ([BackAt.agreement_at_stock];
    [wrapof_main_compiled_at_stock] is the theorem there) and, at a recorded row, follow from
    certify's [RowAgree] ([win64_of_agree], [debug_of_agree]).  Make(P)'s equation at
    ExportWrapOfWrap.prog (E30) is a premise here at every P.  It is PROVED at one P, the row
    WrapOf's recorded Parameters [Endpoint_WrapOf.Row], at the release row's instance
    [Endpoint_WrapOf.RowC] (also at this functor's instance [WI := WrapOfBridge Row],
    params/at/WrapOfRow.v's [e30_at_row]): certify/params/at/WrapOfRowC.v's [e30_at_rowC], and
    [WrapOfRowC.wrapof_main_compiled_rowC] is FrontendTable's [wrapof_main_fsim] there with it
    discharged.  compose/SemKAt.v applies no backend functor of its own: its functor
    [SemKAt] takes the instance as an argument, [StockSemKAt] at [StockWrapOf.BA] below
    (Make(Stock)'s equation a premise) and compose/SemKRowC_WrapOf.v's [RowSemKAt] at
    [BackRowWrapOf], where [export_behaves_rowC_on] takes the equation from [e30_at_rowC].  At any other
    instance (a separate application of [BackAt]) the equation does not carry over (functor
    instances are generative) and stays a premise.  The stock equation
    [Compiler.transf_clight_program ExportWrapOfWrap.prog = OK tp] (E13, at CompCert's own
    [Compiler]) stays OPEN.
    At an AsmBridge instance that another file creates (a certify row's
    [Module RowAB := AsmBridge.AsmBridge Row.], where certify proves Make(Row)'s equation), the
    functors above are another instance; there the theorem is [wrapof_main_fsim] at the
    backend lemma of clightback.py gen-at's module at that instance (BackAt.v's proof, its
    names the instance's).  [wrapof_main_compiled_stockbridge] is that construction at
    AsmBridge.v's own instance [AsmBridge.StockBridge], with its equation stated at
    [AsmBridge.StockBridge.CA.M] as a file of certify's states it. *)
From Stdlib Require Import String List.
From compcert Require Import Coqlib AST Events Smallstep Behaviors.
From compcert Require Errors Integers Clight Asm SimplLocals Compopts Archi.
From LeanCodegenParams Require CompilerParams CompCertP7 AsmBridge.
Require Import Bridge.LeanRuntimeContracts Bridge.LeanRuntimeHelpers.
Require Bridge.EvalExpr Bridge.ImportStep Bridge.NamesWrapOfWrap Bridge.FrontendTable Bridge.WrapOfExport.
Require Bridge.BackAt Bridge.BackStockBridge.
Require HelperExports.ExportWrapOfWrap.
From Frontend Require Transport Globals Temps.

Module WrapOfBridge (PARAMS : CompCertP7.Params7).

Module BA := Bridge.BackAt.BackAt PARAMS.
Module M := BA.M.

(** E11'S WRAPOF INSTANCE THROUGH MAKE(P): every assembly [tp] that Make(P) compiles ccomp's
    export of WrapOfWrap.c to behaves, at CompCert's own Asm semantics, as
    [Terminates E0 (Int.repr 7)] and has no other behaviour, under the six premises of
    [FrontendTable.wrapof_main_compiled] and the two agreements. *)
Theorem wrapof_main_compiled_at inits init_run mark_run io_error tp :
  LeanRuntimeContracts external_functions_sem ->
  ModuleInitializerContracts inits external_functions_sem ->
  LeanRuntimeHelperContracts init_run mark_run io_error external_functions_sem ->
  Bridge.EvalExpr.Box Bridge.ImportStep.BridgeWrapOf_FieldRunsOfRules ->
  (forall p q, Forall (Frontend.Transport.row_ok p q) Frontend.Transport.helper_rows) ->
  Frontend.Globals.ext_rename_at
    (Frontend.Temps.sw_app
       (Frontend.Temps.sw_build (Bridge.FrontendTable.export_pairs Bridge.NamesWrapOfWrap.names) nil))
    (fun ef => In ef Bridge.FrontendTable.wrapof_A) ->
  Archi.win64 = PARAMS.win64 -> Compopts.debug tt = PARAMS.debug tt ->
  M.Compiler.transf_clight_program HelperExports.ExportWrapOfWrap.prog = Errors.OK tp ->
  program_behaves (Asm.semantics tp) (Terminates Events.E0 (Integers.Int.repr 7)) /\
  (forall beh, program_behaves (Asm.semantics tp) beh -> beh = Terminates Events.E0 (Integers.Int.repr 7)).
Proof.
  intros Rc Mi Rh FB ROWS EX W D C.
  exact (Bridge.FrontendTable.wrapof_main_fsim inits init_run mark_run io_error tp Rc Mi Rh FB ROWS EX
    (fun Ex2 T => BA.back_correct_at W D _ Ex2 tp T C)).
Qed.

(** WRAPOFEXPORT.V'S [wrapof_export_compiled] THROUGH MAKE(P): its statement with
    Make(P)'s equation and the two agreements in place of CompCert's equation, for every [P];
    WrapOfExport.v's [wrapof_export_fsim] at [back_correct_at]. *)
Theorem wrapof_export_compiled_at inits init_run mark_run io_error tp :
  LeanRuntimeContracts external_functions_sem ->
  ModuleInitializerContracts inits external_functions_sem ->
  LeanRuntimeHelperContracts init_run mark_run io_error external_functions_sem ->
  Bridge.EvalExpr.Box Bridge.ImportStep.BridgeWrapOf_FieldRunsOfRules ->
  (forall p q, Forall (Frontend.Transport.row_ok p q) Frontend.Transport.helper_rows) ->
  Frontend.Globals.ext_rename_at
    (Frontend.Temps.sw_app
       (Frontend.Temps.sw_build (Bridge.FrontendTable.export_pairs Bridge.NamesWrapOfWrap.names) nil))
    (fun ef => In ef Bridge.FrontendTable.wrapof_A) ->
  Archi.win64 = PARAMS.win64 -> Compopts.debug tt = PARAMS.debug tt ->
  M.Compiler.transf_clight_program HelperExports.ExportWrapOfWrap.prog = Errors.OK tp ->
  program_behaves (Asm.semantics tp) (Terminates Events.E0 (Integers.Int.repr 7)) /\
  (forall beh, program_behaves (Asm.semantics tp) beh -> beh = Terminates Events.E0 (Integers.Int.repr 7)).
Proof.
  intros Rc Mi Rh FB ROWS EX W D C.
  exact (Bridge.WrapOfExport.wrapof_export_fsim inits init_run mark_run io_error tp Rc Mi Rh FB ROWS EX
    (fun Ex2 T => BA.back_correct_at W D _ Ex2 tp T C)).
Qed.

End WrapOfBridge.

(** NON-VACUITY of the two agreements: at CompCert's own Parameters they are [eq_refl]
    ([BackAt.agreement_at_stock]), and the theorem there takes Make(Stock)'s equation alone. *)
Module StockWrapOf := WrapOfBridge CompilerParams.Stock.

Theorem wrapof_main_compiled_at_stock inits init_run mark_run io_error tp :
  LeanRuntimeContracts external_functions_sem ->
  ModuleInitializerContracts inits external_functions_sem ->
  LeanRuntimeHelperContracts init_run mark_run io_error external_functions_sem ->
  Bridge.EvalExpr.Box Bridge.ImportStep.BridgeWrapOf_FieldRunsOfRules ->
  (forall p q, Forall (Frontend.Transport.row_ok p q) Frontend.Transport.helper_rows) ->
  Frontend.Globals.ext_rename_at
    (Frontend.Temps.sw_app
       (Frontend.Temps.sw_build (Bridge.FrontendTable.export_pairs Bridge.NamesWrapOfWrap.names) nil))
    (fun ef => In ef Bridge.FrontendTable.wrapof_A) ->
  StockWrapOf.M.Compiler.transf_clight_program HelperExports.ExportWrapOfWrap.prog = Errors.OK tp ->
  program_behaves (Asm.semantics tp) (Terminates Events.E0 (Integers.Int.repr 7)) /\
  (forall beh, program_behaves (Asm.semantics tp) beh -> beh = Terminates Events.E0 (Integers.Int.repr 7)).
Proof.
  intros Rc Mi Rh FB ROWS EX C.
  exact (StockWrapOf.wrapof_main_compiled_at inits init_run mark_run io_error tp Rc Mi Rh FB ROWS EX
    eq_refl eq_refl C).
Qed.

(** AT AN INSTANCE OF ANOTHER FILE: Make(P)'s equation as stated at AsmBridge.v's own instance
    [AsmBridge.StockBridge] (AsmBridge.v:171, [AsmBridge Stock]), not at an instance of this file;
    [BackStockBridge] is clightback.py gen-at's module at that instance (wrapof-bridge.sh writes
    it). The same two lines give the theorem at a certify row's [RowAB] from Make(Row)'s equation
    at ExportWrapOfWrap.prog stated at that [RowAB]; for the row WrapOf certify proves it at
    [Endpoint_WrapOf.RowC := RowAB.CA.M] (RowCClight_WrapOf's [clight_asm_eq], WrapOfRowC.v's
    [e30_at_rowC]; also at this file's instance [WI.M], see the header). *)
Theorem wrapof_main_compiled_stockbridge inits init_run mark_run io_error tp :
  LeanRuntimeContracts external_functions_sem ->
  ModuleInitializerContracts inits external_functions_sem ->
  LeanRuntimeHelperContracts init_run mark_run io_error external_functions_sem ->
  Bridge.EvalExpr.Box Bridge.ImportStep.BridgeWrapOf_FieldRunsOfRules ->
  (forall p q, Forall (Frontend.Transport.row_ok p q) Frontend.Transport.helper_rows) ->
  Frontend.Globals.ext_rename_at
    (Frontend.Temps.sw_app
       (Frontend.Temps.sw_build (Bridge.FrontendTable.export_pairs Bridge.NamesWrapOfWrap.names) nil))
    (fun ef => In ef Bridge.FrontendTable.wrapof_A) ->
  AsmBridge.StockBridge.CA.M.Compiler.transf_clight_program HelperExports.ExportWrapOfWrap.prog = Errors.OK tp ->
  program_behaves (Asm.semantics tp) (Terminates Events.E0 (Integers.Int.repr 7)) /\
  (forall beh, program_behaves (Asm.semantics tp) beh -> beh = Terminates Events.E0 (Integers.Int.repr 7)).
Proof.
  intros Rc Mi Rh FB ROWS EX C.
  exact (Bridge.FrontendTable.wrapof_main_fsim inits init_run mark_run io_error tp Rc Mi Rh FB ROWS EX
    (fun Ex2 T => Bridge.BackStockBridge.BackStockBridge.back_correct_at eq_refl eq_refl _ Ex2 tp T C)).
Qed.
