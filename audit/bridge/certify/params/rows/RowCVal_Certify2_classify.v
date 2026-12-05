(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* audit/bridge/certify/params/rows/RowCVal_Certify2_classify.v:
   Make(Row) as the release route names it, Endpoint_Certify2_classify.RowC
   (CompCertP7.Make Row, chunks 1-7 at the row's values Row), at the row Certify2_classifyWrap, one
   program: [prefixC6] .. [prefixC13] are the prefixes of transf_rtl_program with RowC's chunks 5 and
   6 and Row's values (RowVal_Certify2_classify computes the program after each), and [transf_rtl_program_C] says
   that prefix 13 is RowC.Compiler.transf_rtl_program (by reflexivity: the same text). Definitions
   and one conversion. *)
From Stdlib Require Import ZArith List Bool String.
From compcert Require Import Coqlib Maps Errors AST Compiler.
From compcert Require RTL LTL Linear Mach Asm Renumber Unusedglob CleanupLabels Asmgen.
From LeanCodegenParams Require Import Endpoint_Certify2_classify.
Local Open Scope string_scope.

(** ** The prefixes of transf_rtl_program (CompCertP7.v, Compiler.transf_rtl_program) at the row *)
Definition prefixC6 (f : RTL.program) : res RTL.program :=
   OK f
 @@ print (Row.print_RTL 0)
 @@ total_if Row.optim_tailcalls (time "Tail calls" RowC.C5.Tailcall.transf_program)
 @@ print (Row.print_RTL 1)
@@@ time "Inlining" RowC.C5.Inlining.transf_program
 @@ print (Row.print_RTL 2)
 @@ time "Renumbering" Renumber.transf_program
 @@ print (Row.print_RTL 3)
 @@ total_if Row.optim_constprop (time "Constant propagation" RowC.C5.Constprop.transf_program)
 @@ print (Row.print_RTL 4)
 @@ total_if Row.optim_constprop (time "Renumbering" Renumber.transf_program)
 @@ print (Row.print_RTL 5)
@@@ partial_if Row.optim_CSE (time "CSE" RowC.C5.CSE.transf_program)
 @@ print (Row.print_RTL 6)
@@@ partial_if Row.optim_redundancy (time "Redundancy elimination" RowC.C5.Deadcode.transf_program)
 @@ print (Row.print_RTL 7)
@@@ time "Unused globals" Unusedglob.transform_program.

Definition prefixC7 (f : RTL.program) : res LTL.program :=
   prefixC6 f
 @@ print (Row.print_RTL 8)
@@@ time "Register allocation" RowC.C6.Allocation.transf_program.

Definition prefixC8 (f : RTL.program) : res LTL.program :=
   prefixC7 f
 @@ print Row.print_LTL
 @@ time "Branch tunneling" RowC.C6.Tunneling.tunnel_program.

Definition prefixC9 (f : RTL.program) : res Linear.program :=
   prefixC8 f
@@@ time "CFG linearization" RowC.C6.Linearize.transf_program.

Definition prefixC10 (f : RTL.program) : res Linear.program :=
   prefixC9 f
 @@ time "Label cleanup" CleanupLabels.transf_program.

Definition prefixC11 (f : RTL.program) : res Linear.program :=
   prefixC10 f
@@@ partial_if Row.debug (time "Debugging info for local variables" RowC.C6.Debugvar.transf_program).

Definition prefixC12 (f : RTL.program) : res Mach.program :=
   prefixC11 f
@@@ time "Mach generation" RowC.C6.Stacking.transf_program
 @@ print Row.print_Mach.

Definition prefixC13 (f : RTL.program) : res Asm.program :=
   prefixC12 f
@@@ time "Asm generation" Asmgen.transf_program.

Lemma transf_rtl_program_C : RowC.Compiler.transf_rtl_program = prefixC13.
Proof. reflexivity. Qed.

Print Assumptions transf_rtl_program_C.
