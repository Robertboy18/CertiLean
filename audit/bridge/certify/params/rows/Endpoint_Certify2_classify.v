(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* audit/bridge/certify/params/rows/Endpoint_Certify2_classify.v:
   the compiler/semantics endpoint of method (i) at the row Certify2_classifyWrap, and the
   bridge it needs, as statements. Make(Row) is CompCertP7.Make at the row's recorded values;
   every name RowC.* is Make(Row), never CompCert's own. RowC is the instance at
   which the row's compilation equation (RowCClight_Certify2_classify.clight_asm_eq) and, at a certify row, its
   release application (release/ReleaseRow_Certify2_classify.v) are stated. *)
From Stdlib Require Import ZArith List Bool.
Import ListNotations.
From compcert Require Import Coqlib Maps AST Errors Smallstep.
From compcert Require Clight Cminor CminorSel RTL LTL Asm Archi Compiler.
From LeanCodegenParams Require Import CompilerParams Endpoint.
From LeanCodegenParams Require CompCertP7 ClightAt AsmBridge Recorded_Certify2_classify Oracles_Certify2_classify OraclesLTL_Certify2_classify.
From LeanCodegenParams Require Certify2_classifyWrap Row2_Certify2_classify.

(** The row's values of the 24 Parameters: the record's 20 (Recorded_Certify2_classify), the
    three oracle tables (Oracles_, OraclesLTL_), and if_conversion_heuristic (0 calls at this
    row) at [false]. *)
Module Row.
  Include Recorded_Certify2_classify.Certify2_classify.
  Definition if_conversion_heuristic :
    ident -> Cminor.expr -> Cminor.expr -> Cminor.expr -> AST.typ -> CminorSel.stmt -> bool :=
    fun _ _ _ _ _ _ => false.
  Definition more_likely := Oracles_Certify2_classify.Certify2_classify_more_likely.more_likely.
  Definition regalloc := OraclesLTL_Certify2_classify.Certify2_classify_ltl.regalloc.
  Definition enumerate_aux := OraclesLTL_Certify2_classify.Certify2_classify_ltl.enumerate_aux.
End Row.

(** Make(Row): chunks 1-7 of the functor at the row's values, as ClightAt's [M] (ClightAt.v: its
    [transf_clight_program_correct] at Row is about these names), taken from AsmBridge's instance at
    Row (AsmBridge.v: its [asm_step_eq] and [stock_correct] at Row are about these names). *)
Module RowAB := AsmBridge.AsmBridge Row.
Module RowCA := RowAB.CA.
Module RowC := RowCA.M.

(** The programs at which Make(Row) asks [more_likely] (its CminorSel program, passes 1-4,
    Row2_Certify2_classify.cminorsel_out) and the [Inlining] oracles (the RTL program after
    Tailcall). *)
Definition rtl_row : RTL.program :=
  match RowC.C3.RTLgen.transl_program Row2_Certify2_classify.cminorsel_out with
  | OK p => p
  | Error _ => {| prog_defs := nil; prog_public := nil; prog_main := 1%positive |}
  end.
Definition inlining_input_row : RTL.program :=
  if Row.optim_tailcalls tt then RowC.C5.Tailcall.transf_program rtl_row else rtl_row.

(** The row's queries: the six switches the record shows read (optim_for_size and the two
    float switches are not read at this row), win64, the 7 idents of symbol_is_relocatable,
    should_inline at each internal function of [inlining_input_row], the 1 recorded
    compile_switch call, no if_conversion_heuristic call, more_likely at each [Sifthenelse] of
    the CminorSel program, and the 3 + 3 recorded calls of enumerate_aux and regalloc. *)
Definition q_row : queries := {|
  q_flags := [F_va_strict; F_optim_tailcalls; F_optim_constprop; F_optim_CSE; F_optim_redundancy; F_debug];
  q_win64 := true;
  q_symbol := [64%positive; 73%positive; 93%positive; 94%positive; 95%positive; 96%positive; 97%positive];
  q_inline := inline_queries inlining_input_row;
  q_switch := List.map (fun e => let '(m, d, t, _) := e in (m, d, t)) Row.compile_switch_answers;
  q_ifconv := [];
  q_likely := program_ifs Row2_Certify2_classify.cminorsel_out;
  q_enum := List.map (fun e => let '(f, r, _) := e in (f, r))
              OraclesLTL_Certify2_classify.Certify2_classify_ltl.enumerate_aux_answers;
  q_regalloc := List.map fst OraclesLTL_Certify2_classify.Certify2_classify_ltl.regalloc_answers |}.

Module AS := Agreement Stock Row.
Module AR := AgreeSelf Row.

(** (i) THE PARAMETER-AGREEMENT PREMISE at the row, over CompCert's own Parameters (Stock's
    fields are CompCert's Parameters, CompilerParams.v:57-82): at each query of [q_row], the
    Parameter returns the row's recorded answer. TRUST: the record is ccomp-cert's (its OCaml
    oracles' answers, logged by lib/Recordparams.ml; record-params.py writes the tables), and
    run-row.sh's byte comparison shows that recording changes no output. *)
Definition RowAgree : Prop := AS.agree q_row.

(** A Row/Row consistency witness, NOT a model of (i): the agreement of Row
    with itself at q_row, so the recorded answers that q_row lists are Row's own and do not
    contradict one another. It says nothing about CompCert's Parameters: [RowAgree] (Stock/Row) is
    a premise about the oracles that ccomp ran, and no theorem here shows it satisfiable at the
    stock Parameters (they are Rocq Parameters, with no value to compute). *)
Theorem RowAgree_self_consistent : AR.A.agree q_row.
Proof. exact (AR.agree_self q_row). Qed.

(** (ii) THE BRIDGE, equation form: under the agreement, Make(Row)'s equation is CompCert's,
    with the same Asm program (Asm.program is CompCert's type in the functor: chunk 4 repeats
    no type of the syntax). A proposition definition only: no theorem proves it and none
    takes it as a premise; it is not provable where Make(Row)'s equation holds (stock Allocation's
    sealed solver, certify README "`Make(Row)` and stock CompCert"). *)
Definition bridge_equation : Prop :=
  RowAgree ->
  forall tp, RowC.Compiler.transf_clight_program Certify2_classifyWrap.prog = OK tp ->
             Compiler.transf_clight_program Certify2_classifyWrap.prog = OK tp.

(** (ii') THE BRIDGE, semantics form: Make(Row)'s proofs end at the functor's Asm semantics
    (RowC.C4.Asm.semantics, whose [step] is a new inductive: chunk 4 repeats Asm.v's step,
    extcall_arg and extcall_arg_pair, which read Stacklayout.fe_ofs_arg and Conventions1, which
    read win64). Under the one agreement it needs, win64, its steps are CompCert's. *)
Definition asm_step_bridge : Prop :=
  Archi.win64 = Row.win64 ->
  forall ge s t s', RowC.C4.Asm.step ge s t s' <-> Asm.step ge s t s'.

(** The endpoint of Make(Row)'s own correctness: the Clight program to the functor's Asm. *)
Definition row_endpoint : Prop :=
  forall tp, RowC.Compiler.transf_clight_program Certify2_classifyWrap.prog = OK tp ->
             forward_simulation (Clight.semantics1 Certify2_classifyWrap.prog) (RowC.C4.Asm.semantics tp).

(** What the release route needs instead of the stock equation K15 (compose's
    [Compiler.transf_clight_program E = OK tp], ClightBackendSemantics.v:287): *)
Definition stock_endpoint_at_row : Prop :=
  Archi.win64 = Row.win64 ->
  forall tp, RowC.Compiler.transf_clight_program Certify2_classifyWrap.prog = OK tp ->
             forward_simulation (Clight.semantics1 Certify2_classifyWrap.prog) (Asm.semantics tp).

(** The one agreement that [asm_step_bridge] and [stock_endpoint_at_row] assume, win64, is part
    of (i): q_row reads win64, so (i) implies it. It is [Archi.win64 = false], an equation on a
    CompCert Parameter (x86_64/Archi.v:65) that no Rocq proof can show or refute (AsmBridge.v's
    header: the configuration that fixes it is ccomp-cert's x86_64 Linux extraction, win64 =
    false); [RowAgree_self_consistent] is a Row/Row witness and does not show it. AsmBridge.v's
    instance at Stock is where the same premise is proved ([eq_refl]). *)
Theorem win64_of_agree : RowAgree -> Archi.win64 = Row.win64.
Proof.
  unfold RowAgree, AS.agree. intros [_ [W _]].
  first [ exact (W eq_refl) | (apply W; reflexivity) ].
Qed.

Print Assumptions RowAgree_self_consistent.
