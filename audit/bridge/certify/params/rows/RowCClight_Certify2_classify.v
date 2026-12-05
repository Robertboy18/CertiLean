(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* audit/bridge/certify/params/rows/RowCClight_Certify2_classify.v:
   THE COMPILATION EQUATION of the row Certify2_classifyWrap, one program, in proof form:
   Make(Row) as the release route names it (Endpoint_Certify2_classify.RowC = CompCertP7.Make Row) sends the
   row's Clight program (Certify2_classifyWrap.prog, ccomp-cert's -export-clight output) to the Asm
   program [asm13] (RowVal_Certify2_classify), one theorem, Qed: [clight_asm_eq]. Its passes:
   1 SimplLocals at RowC.C1 ([simpl_locals_C], vm_compute), 2 Cshmgen and 3 Cminorgen (CompCert's own,
   Row2_Certify2_classify.cshmgen_at_row and cminorgen_at_row), 4 Selection at RowC.C2 ([selection_C],
   vm_compute with WfFunction's cminortyping_unstick), 5 RTLgen at RowC.C3 ([rtlgen_C]), 6-13
   RowC.Compiler.transf_rtl_program (RowCRtl_Certify2_classify.transf_rtl_program_C_eq). [row_release_C]: with
   it, the row's stock endpoint (EndpointProof_Certify2_classify.stock_endpoint_at_row_holds) holds at [asm13]
   with no compilation-equation premise; its one premise is win64. *)
From Stdlib Require Import ZArith List Bool String.
From compcert Require Import Coqlib Maps Errors AST Compiler Smallstep.
From compcert Require Clight Csharpminor Cminor CminorSel RTL Asm Archi Cshmgen Cminorgen Cminortyping.
From LeanCodegenParams Require Import WfFunction Endpoint_Certify2_classify EndpointProof_Certify2_classify.
From LeanCodegenParams Require Import RowVal_Certify2_classify RowCVal_Certify2_classify RowCRtl_Certify2_classify.
From LeanCodegenParams Require Row1_Certify2_classify Row2_Certify2_classify Certify2_classifyWrap.

(** Pass 1 at RowC.C1. *)
Lemma simpl_locals_C :
  RowC.C1.SimplLocals.transf_program Certify2_classifyWrap.prog = OK Row1_Certify2_classify.simpl_locals_out.
Proof. vm_compute. reflexivity. Qed.

(** Pass 4 at RowC.C2: Cminortyping's solve_constraints computed by WfFunction.wf_value. *)
Lemma selection_C :
  RowC.C2.Selection.sel_program Row2_Certify2_classify.cminor_out = OK Row2_Certify2_classify.cminorsel_out.
Proof. vm_compute; cminortyping_unstick; reflexivity. Qed.

(** Pass 5 at RowC.C3. *)
Lemma rtlgen_C : RowC.C3.RTLgen.transl_program Row2_Certify2_classify.cminorsel_out = OK rtl_closed.
Proof. rewrite cminorsel_closed_eq. vm_compute. reflexivity. Qed.

Ltac comb := cbv beta iota zeta delta [compcert.driver.Compiler.apply_partial
  compcert.driver.Compiler.apply_total compcert.driver.Compiler.print compcert.driver.Compiler.time].

(** The compilation equation at the row. *)
Theorem clight_asm_eq : RowC.Compiler.transf_clight_program Certify2_classifyWrap.prog = OK asm13.
Proof.
  unfold RowC.Compiler.transf_clight_program, RowC.Compiler.transf_cminor_program.
  comb.
  rewrite simpl_locals_C; cbv beta iota.
  rewrite Row2_Certify2_classify.cshmgen_at_row; cbv beta iota.
  rewrite Row2_Certify2_classify.cminorgen_at_row; cbv beta iota.
  rewrite selection_C; cbv beta iota.
  rewrite rtlgen_C; cbv beta iota.
  exact transf_rtl_program_C_eq.
Qed.

(** The row's stock endpoint at [asm13], its compilation equation discharged. *)
Corollary row_release_C : Archi.win64 = Row.win64 ->
  forward_simulation (Clight.semantics1 Certify2_classifyWrap.prog) (Asm.semantics asm13).
Proof. intro W. exact (stock_endpoint_at_row_holds W asm13 clight_asm_eq). Qed.

(** The same at the row's recorded value (Recorded_Certify2_classify: [win64 := false]): the premise is
    the architecture boundary, [Archi.win64 = false] (x86_64 Linux), an equation on a CompCert
    Parameter (x86_64/Archi.v:65). *)
Corollary row_release_C_at_false : Archi.win64 = false ->
  forward_simulation (Clight.semantics1 Certify2_classifyWrap.prog) (Asm.semantics asm13).
Proof. intro W0. exact (row_release_C (eq_trans W0 (eq_refl : false = Row.win64))). Qed.

(** With no premise: Make(Row)'s own correctness (row_endpoint_holds) at [asm13], to the functor's
    Asm semantics (RowC.C4.Asm.semantics). *)
Corollary row_endpoint_asm13 :
  forward_simulation (Clight.semantics1 Certify2_classifyWrap.prog) (RowC.C4.Asm.semantics asm13).
Proof. exact (row_endpoint_holds asm13 clight_asm_eq). Qed.

(** Two of the seven pass-function links, at the instance RowC (Endpoint_Certify2_classify.RowC), by
    conversion: SimplLocals against Row1_Certify2_classify's RowP1 and Selection against Row2_Certify2_classify's RowP2.
    The other five are below.  [clight_asm_eq] uses no link. *)
Lemma link_simpl : RowC.C1.SimplLocals.transf_program = Row1_Certify2_classify.RowP1.SimplLocals.transf_program.
Proof. reflexivity. Qed.
Lemma link_select : RowC.C2.Selection.sel_program = Row2_Certify2_classify.RowP2.Selection.sel_program.
Proof. reflexivity. Qed.

(** The other five links, link_rtlgen, link_tailcall, link_inlining, link_linearize and
    link_stacking, by conversion.  They equate RowC's RTLgen, Tailcall, Inlining, Linearize and
    Stacking with RP's; RP and its parameter module RowAll7 are CompCertP3, CompCertP5 and
    CompCertP6's Make applied a second time, at the row's values (RowAll7's text is Endpoint_Certify2_classify.Row's).  [clight_asm_eq] uses no link. *)
From LeanCodegenParams Require CompCertP3 CompCertP5 CompCertP6 Recorded_Certify2_classify Oracles_Certify2_classify OraclesLTL_Certify2_classify.
Module RowAll7.
  Include Recorded_Certify2_classify.Certify2_classify.
  Definition if_conversion_heuristic :
    ident -> Cminor.expr -> Cminor.expr -> Cminor.expr -> AST.typ -> CminorSel.stmt -> bool :=
    fun _ _ _ _ _ _ => false.
  Definition more_likely := Oracles_Certify2_classify.Certify2_classify_more_likely.more_likely.
  Definition regalloc := OraclesLTL_Certify2_classify.Certify2_classify_ltl.regalloc.
  Definition enumerate_aux := OraclesLTL_Certify2_classify.Certify2_classify_ltl.enumerate_aux.
End RowAll7.
Module RP.
  Module C3 := CompCertP3.Make RowAll7.
  Module C5 := CompCertP5.Make RowAll7.
  Module C6 := CompCertP6.Make RowAll7.
End RP.

Lemma link_rtlgen : RowC.C3.RTLgen.transl_program = RP.C3.RTLgen.transl_program.
Proof. reflexivity. Qed.

Lemma link_tailcall : RowC.C5.Tailcall.transf_program = RP.C5.Tailcall.transf_program.
Proof. reflexivity. Qed.

Lemma link_inlining : RowC.C5.Inlining.transf_program = RP.C5.Inlining.transf_program.
Proof. reflexivity. Qed.

Lemma link_linearize : RowC.C6.Linearize.transf_program = RP.C6.Linearize.transf_program.
Proof. reflexivity. Qed.

Lemma link_stacking : RowC.C6.Stacking.transf_program = RP.C6.Stacking.transf_program.
Proof. reflexivity. Qed.

Print Assumptions clight_asm_eq.
Print Assumptions row_release_C.
Print Assumptions row_release_C_at_false.
Print Assumptions row_endpoint_asm13.
Print Assumptions link_simpl.
Print Assumptions link_select.
Print Assumptions link_rtlgen.
Print Assumptions link_tailcall.
Print Assumptions link_inlining.
Print Assumptions link_linearize.
Print Assumptions link_stacking.
