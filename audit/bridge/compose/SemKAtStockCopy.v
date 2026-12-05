(* Copyright (c) 2026 Robert Joseph George. All rights reserved.
   SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
   Authors: Robert Joseph George *)

(** * [wrapof_export_behaves_narrow_at_stock] at its own backend application (statement gate
    of K42)

    SemKAt.v applies no backend functor: its functor takes the instance, and its
    [wrapof_export_behaves_narrow_at_stock] is at [WrapOfBridge.StockWrapOf.M].
    Functor applications are generative, so two applications of
    [BackAt CompilerParams.Stock] are distinct copies and not convertible (each copy of
    CompCertP6.Make has its own Tunneling [record_conds], a [Function] whose termination proof
    is closed by [Qed]): the statement at [StockWrapOf.M] and the one at another copy are
    distinct propositions.  This file states it at its own copy: [StockSemKAtCopy] is the backend
    application [BA := BackAt CompilerParams.Stock] (a fresh copy) with SemKAt's theorems at
    it, and [wrapof_export_behaves_narrow_at_stock_copy] is the statement with Make(Stock)'s
    equation at [StockSemKAtCopy.BA.M]: the corollary of SemKAt's
    [wrapof_export_behaves_narrow_at] at that instance, both agreements [eq_refl].  K38, K11 and
    Make(Stock)'s equation at the export (OPEN) remain.  One program, every [tp]. *)
From compcert Require Import Coqlib Errors AST Integers Events Smallstep.
From compcert Require Compopts Archi Clight Asm SimplLocals Behaviors.
From LeanCodegenParams Require CompilerParams CompCertP7.
Require Bridge.BackAt Bridge.SemKAt Bridge.HelperCtor Bridge.EvalExpr Bridge.ImportStep.
Require HelperExports.ExportWrapOfWrap.

(** The instance: its own [BackAt CompilerParams.Stock] as [BA], and SemKAt's theorems at it. *)
Module StockSemKAtCopy.
Module BA := Bridge.BackAt.BackAt CompilerParams.Stock.
Include Bridge.SemKAt.SemKAt CompilerParams.Stock BA.
End StockSemKAtCopy.

(** [wrapof_export_behaves_narrow_at_stock] at [StockSemKAtCopy.BA.M]: K38, K11 and Make(Stock)'s
    equation at the export (OPEN) remain. *)
Theorem wrapof_export_behaves_narrow_at_stock_copy :
  Bridge.HelperCtor.alloc_ctor_externals external_functions_sem ->
  Bridge.EvalExpr.Box Bridge.ImportStep.BridgeWrapOf_FieldRunsOfRules ->
  forall tp, StockSemKAtCopy.BA.M.Compiler.transf_clight_program HelperExports.ExportWrapOfWrap.prog = OK tp ->
  Behaviors.program_behaves (Asm.semantics tp) (Behaviors.Terminates E0 (Int.repr 7)) /\
  (forall beh, Behaviors.program_behaves (Asm.semantics tp) beh -> beh = Behaviors.Terminates E0 (Int.repr 7)).
Proof.
  intros R3 F. exact (StockSemKAtCopy.wrapof_export_behaves_narrow_at R3 F eq_refl eq_refl).
Qed.
