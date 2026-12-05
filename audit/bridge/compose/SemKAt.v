(* Copyright (c) 2026 Robert Joseph George. All rights reserved.
   SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
   Authors: Robert Joseph George *)

(** * [SemK.route_K] and K13 at ccomp's export through Make(P), at WrapOfBridge's backend instance

    [SemK.route_K] reads CompCert's own compilation equation [Compiler.transf_clight_program p
    = OK tp] through [ClightBackendSemantics.back_correct] at SimplLocals' output.
    BackAt.v (compose/BackAt.v, [BackAt.back_correct_at]) proves the same backend simulation,
    [forward_simulation (Clight.semantics2 p2) (Asm.semantics tp)], from Make(P)'s equation
    [M.Compiler.transf_clight_program p = OK tp] and the two agreements [Archi.win64 =
    PARAMS.win64] and [Compopts.debug tt = PARAMS.debug tt], for every [P :
    CompCertP7.Params7]: the backend form of certify's [AsmBridge.stock_correct].
    The functor [SemKAt] applies no backend functor of its own: it
    takes the instance [BA] as an argument of the module type [BackOf PARAMS] (a compiler [M]
    and [back_correct_at]'s statement at it), which every [BackAt PARAMS] instance meets, so its
    theorems take Make(P)'s equation at the instance of the caller's choice; functor inductives
    and opaque constants are generative, so an equation proved at one instance is a proof at
    that instance only, and SemKAt reads it where the proof is.
    - [route_K_at]: the Make(P) form of [SemK.route_K]: [SemK.route_back] (internalization at
      [function_entry2] composed with a backend simulation) at [BA.back_correct_at].  Every
      program pair, table and assembly program that [BA.M] produces.
    - [wrapof_export_behaves_narrow_at]: [SemKExport.wrapof_export_behaves_narrow] with K15 in
      its Make(P) form: the two agreements and [BA.M.Compiler.transf_clight_program
      ExportWrapOfWrap.prog = OK tp], through SemKExport's [wrapof_export_behaves_back] (the
      backend simulation as the premise) at [BA.back_correct_at].  The old statement
      ([wrapof_export_behaves_narrow], stock equation) is the corollary of the same
      [wrapof_export_behaves_back] at [back_correct].  One program, every [tp].
    - [wrapof_export_behaves_narrow_at_on]: the same under K48
      ([HelperCtor.alloc_ctor_externals_on]: [mi_malloc] only at the sizes
      [HelperCtor.mi_malloc_size_ok] accepts) in place of K38, through SemKExport's
      [wrapof_export_behaves_back_on]; [wrapof_export_behaves_narrow_at] is its corollary at
      [HelperCtor.alloc_ctor_externals_on_of], and [wrapof_export_behaves_narrow_at_stock_on]
      its instance at [StockSemKAt].
    - [make_step_at]: THE MAKE(P) STEP once for every program:
      a property of the assembly programs that holds at every [tp] simulating SimplLocals'
      output of [p] (SemKExport's [_back_on] forms take the backend simulation as their
      premise) holds at every [tp] that [BA.M] compiles [p] to, with the two agreements:
      [BA.back_correct_at] at [p].  [wrapof_export_behaves_narrow_at_on] (statement unchanged)
      and [callchain_export_behaves_narrow_at_on] are its instances.
    - [callchain_export_behaves_narrow_at_on]: K13 at ccomp's
      export of CallChainWrap.c through Make(P): SemKExport's [callchain_export_behaves_back_on]
      (K48 and E50's [Box BridgeCallChainStep.FieldRunsOfRules], K11's place at CallChain) at
      [make_step_at]; [callchain_export_behaves_narrow_at_stock_on] its instance at
      [StockSemKAt], where both agreements are [eq_refl] and Make(Stock)'s equation at the
      export stays OPEN, as at WrapOfWrap.c.  One program, every [P], instance and [tp].
    [StockSemKAt] is the functor at [PARAMS := CompilerParams.Stock] and the instance
    [WrapOfBridge.StockWrapOf.BA] (the one at which [wrapof_main_compiled_at_stock] takes its
    equation), where both agreements are [eq_refl] (BackAt.v's [agreement_at_stock],
    non-vacuity of the two premises); Make(Stock)'s equation stays OPEN, like the stock one: at
    [Stock] the 24 Parameters are CompCert's own, which Rocq does not compute (the stock
    equation is also blocked by Allocation's sealed solver; Make(P)'s solvers are the
    transparent copies).  At the row WrapOf the instance is the release row's [BackRowWrapOf],
    where certify's [WrapOfRowC.e30_at_rowC] proves the equation:
    compose/SemKRowC_WrapOf.v.  The existing export route ([SemKLean]'s theorems at [SemK.route_K])
    still consumes the stock equation; this file adds the Make(P) form beside it. *)
From compcert Require Import Coqlib Errors AST Integers Events Smallstep.
From compcert Require Compopts Archi Clight Asm SimplLocals Behaviors.
From LeanCodegenParams Require CompilerParams CompCertP7.
Require Bridge.SemK Bridge.HelperCtor Bridge.EvalExpr Bridge.ImportStep Bridge.SemKExport
  Bridge.WrapOfBridge.
Require HelperExports.ExportWrapOfWrap.
Require Bridge.CallChainImport HelperExports.ExportCallChainWrap.

(** A compiler from Clight to Asm, as Make(P)'s [Compiler] has it. *)
Module Type CompilerOf.
Parameter transf_clight_program : Clight.program -> res Asm.program.
End CompilerOf.

(** A module with such a compiler [Compiler], as Make(P) is. *)
Module Type MakeOf.
Declare Module Compiler : CompilerOf.
End MakeOf.

(** A backend instance at [PARAMS]: a compiler [M] and BackAt.v's [back_correct_at] at it,
    word for word (BackAt.v states it at its [M], Make(PARAMS)).
    [WrapOfBridge.StockWrapOf.BA] (below) and clightback.py gen-at's [BackRow<M>] at a row's
    AsmBridge instance (compose/SemKRowC_<M>.v) are checked at this type. *)
Module Type BackOf (PARAMS : CompCertP7.Params7).
Declare Module M : MakeOf.
Parameter back_correct_at :
  Archi.win64 = PARAMS.win64 -> Compopts.debug tt = PARAMS.debug tt ->
  forall p p2 tp,
  SimplLocals.transf_program p = OK p2 ->
  M.Compiler.transf_clight_program p = OK tp ->
  forward_simulation (Clight.semantics2 p2) (Asm.semantics tp).
End BackOf.

Module SemKAt (PARAMS : CompCertP7.Params7) (BA : BackOf PARAMS).

(** THE MAKE(P) FORM OF [SemK.route_K]: when SimplLocals translates [p] to [p2], [p2] replaces
    the externals of the table [KT] in [q] by bodies that meet their contracts at
    [function_entry2] ([SemK.internalized_K]) and [BA.M] compiles [p] to [tp], with the two
    agreements, [Asm.semantics tp] simulates [SemK.sem_K KT function_entry2 q]: [SemK.route_back]
    at [BA.back_correct_at], as [SemK.route_K] is [route_back] at CompCert's
    [ClightBackendSemantics.back_correct].  Every [P], instance, program pair, table and
    compiled program. *)
Corollary route_K_at :
  Archi.win64 = PARAMS.win64 -> Compopts.debug tt = PARAMS.debug tt ->
  forall (KT : Bridge.SemK.ktable) (p p2 q : Clight.program) (tp : Asm.program),
  SimplLocals.transf_program p = OK p2 ->
  Bridge.SemK.internalized_K Clight.function_entry2 KT q p2 ->
  BA.M.Compiler.transf_clight_program p = OK tp ->
  forward_simulation (Bridge.SemK.sem_K KT Clight.function_entry2 q) (Asm.semantics tp).
Proof.
  intros W D KT p p2 q tp T I C. exact (Bridge.SemK.route_back KT p2 q tp I (BA.back_correct_at W D p p2 tp T C)).
Qed.

(** THE MAKE(P) STEP: a property [B] of the assembly programs
    that holds at every [tp] simulating SimplLocals' output of [p] (the backend simulation
    [forward_simulation (Clight.semantics2 p2) (Asm.semantics tp)] as the premise, as
    SemKExport's [wrapof_export_behaves_back_on] and [callchain_export_behaves_back_on] take
    it) holds, with the two agreements, at every [tp] that [BA.M] compiles [p] to:
    [BA.back_correct_at] at [p].  Every [P], instance, program and property. *)
Lemma make_step_at (p : Clight.program) (B : Asm.program -> Prop) :
  Archi.win64 = PARAMS.win64 -> Compopts.debug tt = PARAMS.debug tt ->
  (forall tp, (forall p2, SimplLocals.transf_program p = OK p2 ->
    forward_simulation (Clight.semantics2 p2) (Asm.semantics tp)) -> B tp) ->
  forall tp, BA.M.Compiler.transf_clight_program p = OK tp -> B tp.
Proof.
  intros W D H tp C. exact (H tp (fun p2 T => BA.back_correct_at W D p p2 tp T C)).
Qed.

(** K13 AT CCOMP'S EXPORT THROUGH MAKE(P) UNDER K48: with K48
    ([HelperCtor.alloc_ctor_externals_on external_functions_sem]: the three true externals
    inside [lean_alloc_ctor]'s body, [mi_malloc] only at the sizes [HelperCtor.mi_malloc_size_ok]
    accepts), K11 ([Box BridgeWrapOf_FieldRunsOfRules]) and K15 in its Make(P) form (the two
    agreements and the equation of [BA.M] at the export), the assembly [tp] behaves as
    [Terminates E0 (Int.repr 7)] and has no other behaviour.  SemKExport's
    [wrapof_export_behaves_back_on] at [BA.back_correct_at], through
    [make_step_at].  Every [P] and instance; one program, every [tp]. *)
Theorem wrapof_export_behaves_narrow_at_on :
  Bridge.HelperCtor.alloc_ctor_externals_on external_functions_sem ->
  Bridge.EvalExpr.Box Bridge.ImportStep.BridgeWrapOf_FieldRunsOfRules ->
  Archi.win64 = PARAMS.win64 -> Compopts.debug tt = PARAMS.debug tt ->
  forall tp, BA.M.Compiler.transf_clight_program HelperExports.ExportWrapOfWrap.prog = OK tp ->
  Behaviors.program_behaves (Asm.semantics tp) (Behaviors.Terminates E0 (Int.repr 7)) /\
  (forall beh, Behaviors.program_behaves (Asm.semantics tp) beh -> beh = Behaviors.Terminates E0 (Int.repr 7)).
Proof.
  intros R3 F W D.
  exact (make_step_at HelperExports.ExportWrapOfWrap.prog
    (fun tp => Behaviors.program_behaves (Asm.semantics tp) (Behaviors.Terminates E0 (Int.repr 7)) /\
      (forall beh, Behaviors.program_behaves (Asm.semantics tp) beh -> beh = Behaviors.Terminates E0 (Int.repr 7)))
    W D (Bridge.SemKExport.wrapof_export_behaves_back_on R3 F)).
Qed.

(** K13 AT CCOMP'S EXPORT THROUGH MAKE(P): with K38 ([HelperCtor.alloc_ctor_externals
    external_functions_sem]), K11 ([Box BridgeWrapOf_FieldRunsOfRules]) and K15 in its Make(P)
    form (the two agreements and the equation of [BA.M] at the export), the assembly [tp]
    behaves as [Terminates E0 (Int.repr 7)] and has no other behaviour.  The corollary of
    [wrapof_export_behaves_narrow_at_on] at [HelperCtor.alloc_ctor_externals_on_of].  Every [P]
    and instance; one program, every [tp]. *)
Theorem wrapof_export_behaves_narrow_at :
  Bridge.HelperCtor.alloc_ctor_externals external_functions_sem ->
  Bridge.EvalExpr.Box Bridge.ImportStep.BridgeWrapOf_FieldRunsOfRules ->
  Archi.win64 = PARAMS.win64 -> Compopts.debug tt = PARAMS.debug tt ->
  forall tp, BA.M.Compiler.transf_clight_program HelperExports.ExportWrapOfWrap.prog = OK tp ->
  Behaviors.program_behaves (Asm.semantics tp) (Behaviors.Terminates E0 (Int.repr 7)) /\
  (forall beh, Behaviors.program_behaves (Asm.semantics tp) beh -> beh = Behaviors.Terminates E0 (Int.repr 7)).
Proof.
  intros R3. exact (wrapof_export_behaves_narrow_at_on (Bridge.HelperCtor.alloc_ctor_externals_on_of _ R3)).
Qed.

(** K13 AT CCOMP'S EXPORT OF CALLCHAINWRAP.C THROUGH MAKE(P) UNDER K48: with K48
    ([HelperCtor.alloc_ctor_externals_on external_functions_sem]), E50 ([Box
    BridgeCallChainStep.FieldRunsOfRules], K11's place at CallChain, a premise) and K15 in its
    Make(P) form (the two agreements and the equation of [BA.M] at the export), the assembly
    [tp] behaves as [Terminates E0 (Int.repr 7)] and has no other behaviour.  SemKExport's
    [callchain_export_behaves_back_on] at [make_step_at], as [wrapof_export_behaves_narrow_at_on]
    at WrapOf.  Every [P] and instance; one program, every [tp]. *)
Theorem callchain_export_behaves_narrow_at_on :
  Bridge.HelperCtor.alloc_ctor_externals_on external_functions_sem ->
  Bridge.EvalExpr.Box Bridge.CallChainImport.BridgeCallChainStep_FieldRunsOfRules ->
  Archi.win64 = PARAMS.win64 -> Compopts.debug tt = PARAMS.debug tt ->
  forall tp, BA.M.Compiler.transf_clight_program HelperExports.ExportCallChainWrap.prog = OK tp ->
  Behaviors.program_behaves (Asm.semantics tp) (Behaviors.Terminates E0 (Int.repr 7)) /\
  (forall beh, Behaviors.program_behaves (Asm.semantics tp) beh -> beh = Behaviors.Terminates E0 (Int.repr 7)).
Proof.
  intros R3 F W D.
  exact (make_step_at HelperExports.ExportCallChainWrap.prog
    (fun tp => Behaviors.program_behaves (Asm.semantics tp) (Behaviors.Terminates E0 (Int.repr 7)) /\
      (forall beh, Behaviors.program_behaves (Asm.semantics tp) beh -> beh = Behaviors.Terminates E0 (Int.repr 7)))
    W D (Bridge.SemKExport.callchain_export_behaves_back_on R3 F)).
Qed.

End SemKAt.

(** The instance at CompCert's own Parameters and [StockWrapOf.BA] (no backend
    application of this file's own), where both agreements are [eq_refl] (their non-vacuity,
    BackAt.v's [agreement_at_stock]). *)
Module StockSemKAt := SemKAt CompilerParams.Stock Bridge.WrapOfBridge.StockWrapOf.BA.

(** [wrapof_export_behaves_narrow_at_on] at Make(Stock), at the compiler [StockWrapOf.M] of
    [wrapof_main_compiled_at_stock]: K48, K11 and Make(Stock)'s equation at the export
    (OPEN) remain. *)
Theorem wrapof_export_behaves_narrow_at_stock_on :
  Bridge.HelperCtor.alloc_ctor_externals_on external_functions_sem ->
  Bridge.EvalExpr.Box Bridge.ImportStep.BridgeWrapOf_FieldRunsOfRules ->
  forall tp, Bridge.WrapOfBridge.StockWrapOf.M.Compiler.transf_clight_program HelperExports.ExportWrapOfWrap.prog = OK tp ->
  Behaviors.program_behaves (Asm.semantics tp) (Behaviors.Terminates E0 (Int.repr 7)) /\
  (forall beh, Behaviors.program_behaves (Asm.semantics tp) beh -> beh = Behaviors.Terminates E0 (Int.repr 7)).
Proof.
  intros R3 F. exact (StockSemKAt.wrapof_export_behaves_narrow_at_on R3 F eq_refl eq_refl).
Qed.

(** [wrapof_export_behaves_narrow_at] at Make(Stock), at the compiler [StockWrapOf.M] of
    [wrapof_main_compiled_at_stock]: K38, K11 and Make(Stock)'s equation at the export
    (OPEN) remain. *)
Theorem wrapof_export_behaves_narrow_at_stock :
  Bridge.HelperCtor.alloc_ctor_externals external_functions_sem ->
  Bridge.EvalExpr.Box Bridge.ImportStep.BridgeWrapOf_FieldRunsOfRules ->
  forall tp, Bridge.WrapOfBridge.StockWrapOf.M.Compiler.transf_clight_program HelperExports.ExportWrapOfWrap.prog = OK tp ->
  Behaviors.program_behaves (Asm.semantics tp) (Behaviors.Terminates E0 (Int.repr 7)) /\
  (forall beh, Behaviors.program_behaves (Asm.semantics tp) beh -> beh = Behaviors.Terminates E0 (Int.repr 7)).
Proof.
  intros R3 F. exact (StockSemKAt.wrapof_export_behaves_narrow_at R3 F eq_refl eq_refl).
Qed.

(** [callchain_export_behaves_narrow_at_on] at Make(Stock), at the compiler [StockWrapOf.M] of
    [wrapof_main_compiled_at_stock] (program-independent: [BackAt CompilerParams.Stock]),
    both agreements [eq_refl]: K48, E50 and Make(Stock)'s
    equation at ccomp's export of CallChainWrap.c (OPEN) remain. *)
Theorem callchain_export_behaves_narrow_at_stock_on :
  Bridge.HelperCtor.alloc_ctor_externals_on external_functions_sem ->
  Bridge.EvalExpr.Box Bridge.CallChainImport.BridgeCallChainStep_FieldRunsOfRules ->
  forall tp, Bridge.WrapOfBridge.StockWrapOf.M.Compiler.transf_clight_program HelperExports.ExportCallChainWrap.prog = OK tp ->
  Behaviors.program_behaves (Asm.semantics tp) (Behaviors.Terminates E0 (Int.repr 7)) /\
  (forall beh, Behaviors.program_behaves (Asm.semantics tp) beh -> beh = Behaviors.Terminates E0 (Int.repr 7)).
Proof.
  intros R3 F. exact (StockSemKAt.callchain_export_behaves_narrow_at_on R3 F eq_refl eq_refl).
Qed.
