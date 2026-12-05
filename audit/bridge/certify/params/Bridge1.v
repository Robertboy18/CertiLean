(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* audit/bridge/certify/params/Bridge1.v:
   the bridge of method (i) for the first pass, in equation form. For every
   value P of chunk 1's one Parameter, [debug], that agrees with CompCert's [Compopts.debug] at
   [tt], the functor's SimplLocals (CompCertP1.Make P, written by functorize.py gen 1) is
   CompCert's own [SimplLocals.transf_program]: the same function. So Make(P)'s first pass
   compiles every Clight program to what CompCert's first pass compiles it to.

   The proof unfolds, on both sides, the 7 blocks that chunk 1 repeats (functorize.py's report
   for cfrontend/SimplLocals.v: Sset_debug, simpl_stmt, add_debug_vars, add_debug_params,
   transf_function, transf_fundef, transf_program), rewrites the one Parameter, and the two
   terms are then the same. Nothing here is assumed; the premise is satisfiable
   ([premise_at_stock]: at P = CompilerParams.Stock it is [eq_refl]). *)
From compcert Require Import Coqlib Errors AST.
From compcert Require Compopts Clight SimplLocals.
From LeanCodegenParams Require CompilerParams CompCertP1.

Module Bridge1 (P : CompCertP1.Params1).
  Module M := CompCertP1.Make P.

  Theorem simpl_locals_bridge :
    Compopts.debug tt = P.debug tt ->
    M.SimplLocals.transf_program = SimplLocals.transf_program.
  Proof.
    intro H.
    cbv delta [M.SimplLocals.transf_program M.SimplLocals.transf_fundef M.SimplLocals.transf_function
               M.SimplLocals.add_debug_params M.SimplLocals.add_debug_vars M.SimplLocals.simpl_stmt
               M.SimplLocals.Sset_debug
               SimplLocals.transf_program SimplLocals.transf_fundef SimplLocals.transf_function
               SimplLocals.add_debug_params SimplLocals.add_debug_vars SimplLocals.simpl_stmt
               SimplLocals.Sset_debug].
    rewrite H. reflexivity.
  Qed.

  Corollary simpl_locals_bridge_at (p p2 : Clight.program) :
    Compopts.debug tt = P.debug tt ->
    M.SimplLocals.transf_program p = OK p2 -> SimplLocals.transf_program p = OK p2.
  Proof. intros H E. rewrite <- (simpl_locals_bridge H). exact E. Qed.
End Bridge1.

(** NON-VACUITY: the premise holds at CompCert's own Parameter. *)
Lemma premise_at_stock : Compopts.debug tt = CompilerParams.Stock.debug tt.
Proof. reflexivity. Qed.
