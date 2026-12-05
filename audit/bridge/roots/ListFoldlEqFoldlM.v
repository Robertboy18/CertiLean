(* Copyright (c) 2026 Robert Joseph George. All rights reserved.
   SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
   Authors: Robert Joseph George *)

(* The checked replacement (patch 0009) of Lean's List.foldl_eq_foldlM (Init/Data/List/Lemmas.lean) at its
   universe instance 3 (both Lean universes 0), List_foldl_eq_foldlM_inst3: List.foldl f b l = Id.run
   (List.foldlM (fun x y => pure (f x y)) b l), for every f, b and l.  Lean's proof is simp with
   List.foldlM_pure, whose proof uses the LawfulMonad structure of Id (LawfulApplicative, LawfulFunctor and
   LawfulMonad at instance 3 carry the import's unsafe-hierarchy flag).  This proof is structural
   induction on l (generalizing b): both sides compute, by iota and by Id's pure and bind, to b at [] and to
   the same expression at f b a and l at a :: l.  The statement is Lean's, read by l2r.py at that instance,
   with Lean's Type (Sort 1) taken from the domain of List_inst1 as in SizeOfLtOfMem.v.

   Scope: the statement is Lean's statement of List.foldl_eq_foldlM with every argument quantified, so the
   replacement holds for all arguments, not for one example.  Listed in lists.sh's $flagged:
   roots_pairs gives it to every import that sources lists.sh (the Box chain,
   the compose's import_tail.sh), and the import uses it only where it finds its type and body
   convertible with Lean's List.foldl_eq_foldlM ("is replaced by ListFoldlEqFoldlM_checked (type and body convertible)"). *)
Definition ListFoldlEqFoldlM_checked : ltac:(lazymatch type of List_inst1 with forall _ : ?S, _ => exact (forall (v__UU03b2_ : S), (forall (v__UU03b1_ : S), (forall (v_f : (forall (v_a____at____internal__hyg0 : v__UU03b2_), (forall (v_a____at____internal__hyg01 : v__UU03b1_), v__UU03b2_))), (forall (v_b : v__UU03b2_), (forall (v_l : (@List_inst1 v__UU03b1_)), (@LeanImport.Lean.eq v__UU03b2_ (@List_foldl_inst3 v__UU03b2_ v__UU03b1_ v_f v_b v_l) (@Id_run_inst1 v__UU03b2_ (@List_foldlM_inst7 Id_inst1 Id_instMonad_inst1 v__UU03b2_ v__UU03b1_ (fun (v_x1 : v__UU03b2_) => (fun (v_x2 : v__UU03b1_) => (@Pure_pure_inst3 Id_inst1 (@Applicative_toPure_inst3 Id_inst1 (@Monad_toApplicative_inst3 Id_inst1 Id_instMonad_inst1)) v__UU03b2_ (v_f v_x1 v_x2)))) v_b v_l)))))))) end).
Proof.
  intros B A f.
  fix IH 2.
  intros b l.
  destruct l as [|a l].
  - exact (@LeanImport.Lean.eq_refl B b).
  - exact (IH (f b a) l).
Qed.
Register ListFoldlEqFoldlM_checked as lean.List_foldl_eq_foldlM_inst3.checked.
