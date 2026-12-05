(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* audit/bridge/certify/params/rows/RowCPass10_Certify2_classify.v:
   the pass equations at Make(Row) = Endpoint_Certify2_classify.RowC (CompCertP7.Make Row),
   with RowVal_Certify2_classify's closed values:
   Make(Row) at the row Certify2_classifyWrap, one program: passes 10-13 (Label cleanup, Debugvar, off at
   the row, Mach generation, Asm generation), each by vm_compute alone. *)
From Stdlib Require Import ZArith List Bool String.
From compcert Require Import Coqlib Maps Errors AST Compiler.
From compcert Require Linear Mach Asm CleanupLabels Asmgen.
From LeanCodegenParams Require Import RowVal_Certify2_classify.
From LeanCodegenParams Require Import Endpoint_Certify2_classify RowCVal_Certify2_classify.
Local Open Scope string_scope.

Theorem passC10_eq : CleanupLabels.transf_program lin9 = lin10.
Proof. vm_compute. reflexivity. Qed.

Theorem passC11_eq :
  partial_if Row.debug (time "Debugging info for local variables" RowC.C6.Debugvar.transf_program) lin10
  = OK lin10.
Proof. vm_compute. reflexivity. Qed.

Theorem passC12_eq : RowC.C6.Stacking.transf_program lin10 = OK mach12.
Proof. vm_compute. reflexivity. Qed.

Theorem passC13_eq : Asmgen.transf_program mach12 = OK asm13.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions passC12_eq.
Print Assumptions passC13_eq.
