(* Copyright (c) 2026 Robert Joseph George. All rights reserved.
   SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
   Authors: Robert Joseph George *)

(** * Tests of WfFunction.v: [Cminortyping.type_function] at
    small Cminor functions of our own, computed by [vm_compute] and [cminortyping_unstick].
    [vm_compute] alone stops at the opaque termination proof of
    [Cminortyping.S.solve_constraints]; that is checked here too ([Fail]). *)

From compcert Require Import Coqlib Errors AST Integers Floats Cminor.
From compcert Require Cminortyping.
From LeanCodegenParams Require Import WfFunction.

(** x2 := x1; x3 := x2; return x3, with x1 an int parameter: the constraints x2 = x1 and
    x3 = x2 are solved by iteration. *)
Definition f_chain : Cminor.function := {|
  fn_sig := mksignature (Xint :: nil) Xint cc_default;
  fn_params := 1%positive :: nil;
  fn_vars := 3%positive :: 2%positive :: nil;
  fn_stackspace := 0;
  fn_body := Sseq (Sassign 3%positive (Evar 2%positive))
               (Sseq (Sassign 2%positive (Evar 1%positive))
                     (Sreturn (Some (Evar 3%positive)))) |}.

(** x3 := x2; x2 := 0.0 (a float); x3 := 0 (an int): no typing (the constraint x3 = x2 fails
    when it is solved). *)
Definition f_bad : Cminor.function := {|
  fn_sig := mksignature (Xint :: nil) Xint cc_default;
  fn_params := 1%positive :: nil;
  fn_vars := 2%positive :: 3%positive :: nil;
  fn_stackspace := 0;
  fn_body := Sseq (Sassign 3%positive (Evar 2%positive))
               (Sseq (Sassign 2%positive (Econst (Ofloatconst Float.zero)))
                 (Sseq (Sassign 3%positive (Econst (Ointconst Int.zero)))
                       (Sreturn (Some (Evar 1%positive))))) |}.

Lemma type_chain :
  match Cminortyping.type_function f_chain with
  | OK env => env 3%positive = Tint /\ env 2%positive = Tint
  | Error _ => False
  end.
Proof.
  Fail (vm_compute; split; reflexivity).
  vm_compute. cminortyping_unstick. split; reflexivity.
Qed.

Lemma type_bad :
  match Cminortyping.type_function f_bad with OK _ => False | Error _ => True end.
Proof. vm_compute. cminortyping_unstick. exact I. Qed.

(** Two calls in one computation, the second inside the first's [OK] branch. *)
Lemma type_both :
  match Cminortyping.type_function f_chain with
  | OK _ => match Cminortyping.type_function f_bad with OK _ => False | Error _ => True end
  | Error _ => False
  end.
Proof. vm_compute. cminortyping_unstick. exact I. Qed.

Print Assumptions type_chain.
Print Assumptions type_bad.
Print Assumptions type_both.
