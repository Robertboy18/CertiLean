(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* audit/bridge/certify/params/rows/RowCRtl_Certify2_classify.v:
   the chain at Make(Row) = Endpoint_Certify2_classify.RowC: prefixC6_eq .. prefixC13_eq,
   then RowC.Compiler.transf_rtl_program sends the row's RTL program [rtl_closed] to [asm13]
   (RowVal_Certify2_classify's closed values). *)
From Stdlib Require Import ZArith List Bool String.
From compcert Require Import Coqlib Maps Errors AST Compiler.
From compcert Require RTL LTL Linear Mach Asm.
From LeanCodegenParams Require Import RowVal_Certify2_classify Endpoint_Certify2_classify RowCVal_Certify2_classify.
From LeanCodegenParams Require Import RowCPass6_Certify2_classify RowCPass7_Certify2_classify RowCPass8_Certify2_classify.
From LeanCodegenParams Require Import RowCPass9_Certify2_classify RowCPass10_Certify2_classify.
Local Open Scope string_scope.

(** One step: the previous prefix rewritten to its value, the driver's combinators reduced, then the
    pass's equation, by rewrite first (an [exact] against a goal that differs from the equation by a
    [match] could make the unifier evaluate the pass by weak-head reduction). *)
Ltac prefix_step prev pass :=
  rewrite prev;
  cbv beta iota zeta delta [compcert.driver.Compiler.apply_partial compcert.driver.Compiler.apply_total
                            compcert.driver.Compiler.print compcert.driver.Compiler.time];
  first [ (rewrite pass; reflexivity) | exact pass ].

Theorem prefixC6_eq : prefixC6 rtl_closed = OK rtl6.
Proof. exact passC6_eq. Qed.

Theorem prefixC7_eq : prefixC7 rtl_closed = OK ltl7.
Proof. unfold prefixC7. prefix_step prefixC6_eq passC7_eq. Qed.

Theorem prefixC8_eq : prefixC8 rtl_closed = OK ltl8.
Proof. unfold prefixC8. prefix_step prefixC7_eq passC8_eq. Qed.

Theorem prefixC9_eq : prefixC9 rtl_closed = OK lin9.
Proof. unfold prefixC9. prefix_step prefixC8_eq passC9_eq. Qed.

Theorem prefixC10_eq : prefixC10 rtl_closed = OK lin10.
Proof. unfold prefixC10. prefix_step prefixC9_eq passC10_eq. Qed.

Theorem prefixC11_eq : prefixC11 rtl_closed = OK lin10.
Proof. unfold prefixC11. prefix_step prefixC10_eq passC11_eq. Qed.

Theorem prefixC12_eq : prefixC12 rtl_closed = OK mach12.
Proof. unfold prefixC12. prefix_step prefixC11_eq passC12_eq. Qed.

(** Prefix 13 is transf_rtl_program of Make(Row) at the row (Row, RowC.C5, RowC.C6): the row's RTL
    program to its Asm program. *)
Theorem prefixC13_eq : prefixC13 rtl_closed = OK asm13.
Proof. unfold prefixC13. prefix_step prefixC12_eq passC13_eq. Qed.

(** RowC.Compiler.transf_rtl_program at the row's RTL program. *)
Theorem transf_rtl_program_C_eq : RowC.Compiler.transf_rtl_program rtl_closed = OK asm13.
Proof. rewrite transf_rtl_program_C. exact prefixC13_eq. Qed.

Print Assumptions transf_rtl_program_C_eq.
