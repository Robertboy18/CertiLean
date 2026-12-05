(* Copyright (c) 2026 Robert Joseph George. All rights reserved.
   SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
   Authors: Robert Joseph George *)

(** * Make(P)'s compiler from SimplLocals' output on, at CompCert's Asm

    The backend form of AsmBridge.v's [stock_correct], for every [P : CompCertP7.Params7]: when
    Make(P) compiles a Clight program [p] to [tp] and CompCert's own SimplLocals translates [p] to
    [p2], [Clight.semantics2 p2] is simulated by CompCert's own [Asm.semantics tp]
    ([back_correct_at]).  This is the Make(P) form of ClightBackendSemantics.v's [back_correct]
    (premise [Compiler.transf_clight_program p = OK tp], CompCert's compiler), which the routes
    that internalize externals at [Clight.semantics2] need: [stock_correct] starts at
    [Clight.semantics1 p], and the internalization step sits between SimplLocals and Cshmgen.
    The proof composes ClightBack.v's [clight_back_preservation] (ClightAt's proof without its
    first pass; compose/clightback.py writes it at build time from the pinned Compiler.v) with
    AsmBridge's [forward_of_step] at [asm_step_eq], the two steps that [stock_correct] composes,
    at the one AsmBridge instance [CB.AB] (inductive types of a functor application are
    generative, so Make(P)'s equation and the bridge are at the same instance), and Make(P)'s
    SimplLocals is CompCert's by [simpl_locals_eq], a one-line corollary of certify's
    [Bridge1.simpl_locals_bridge] at [B1 := Bridge1 PARAMS] (chunk 1 has no inductive type and
    no opaque constant in the seven blocks it repeats, so [B1.M]'s SimplLocals and [M.C1]'s are
    convertible, as in certify's BridgeRow_<row>.v).
    The two premises: [Archi.win64 = PARAMS.win64] (AsmBridge's; at a row certify's
    [win64_of_agree]) and [Compopts.debug tt = PARAMS.debug tt] (chunk 1's one Parameter; at a
    row certify's [debug_of_agree]); both hold at [CompilerParams.Stock] ([agreement_at_stock]). *)
From compcert Require Import Coqlib Errors AST Smallstep.
From compcert Require Compopts Archi Clight Asm SimplLocals.
From LeanCodegenParams Require CompilerParams CompCertP7 AsmBridge Bridge1.
Require Bridge.ClightBack.

Module BackAt (PARAMS : CompCertP7.Params7).

Module CB := Bridge.ClightBack.ClightBack PARAMS.
Module AB := CB.AB.
Module M := AB.CA.M.
Module B1 := Bridge1.Bridge1 PARAMS.

(** Make(P)'s SimplLocals is CompCert's when the debug Parameter agrees: certify's
    [Bridge1.simpl_locals_bridge] (Bridge1.v), stated at this instance's chunk 1 [M.C1]. *)
Lemma simpl_locals_eq :
  Compopts.debug tt = PARAMS.debug tt ->
  M.C1.SimplLocals.transf_program = SimplLocals.transf_program.
Proof. exact B1.simpl_locals_bridge. Qed.

(** ALL PROGRAMS, EVERY P: Make(P)'s compilation of [p] to [tp], with CompCert's SimplLocals
    output [p2] of [p], is a forward simulation of [Clight.semantics2 p2] by CompCert's own
    [Asm.semantics tp]. *)
Theorem back_correct_at :
  Archi.win64 = PARAMS.win64 -> Compopts.debug tt = PARAMS.debug tt ->
  forall p p2 tp,
  SimplLocals.transf_program p = OK p2 ->
  M.Compiler.transf_clight_program p = OK tp ->
  forward_simulation (Clight.semantics2 p2) (compcert.x86.Asm.semantics tp).
Proof.
  intros W D p p2 tp T C. rewrite <- (simpl_locals_eq D) in T.
  exact (compose_forward_simulations (CB.clight_back_preservation p2 tp (CB.transf_clight_back_match p p2 tp C T))
    (AB.forward_of_step (AB.asm_step_eq W) tp)).
Qed.

End BackAt.

(** NON-VACUITY: at CompCert's own Parameters both premises are [eq_refl]. *)
Module StockBackAt := BackAt CompilerParams.Stock.

Theorem agreement_at_stock :
  Archi.win64 = CompilerParams.Stock.win64 /\ Compopts.debug tt = CompilerParams.Stock.debug tt.
Proof. split; reflexivity. Qed.

Theorem back_correct_at_stock : forall p p2 tp,
  SimplLocals.transf_program p = OK p2 ->
  StockBackAt.M.Compiler.transf_clight_program p = OK tp ->
  forward_simulation (Clight.semantics2 p2) (compcert.x86.Asm.semantics tp).
Proof. exact (StockBackAt.back_correct_at eq_refl eq_refl). Qed.
