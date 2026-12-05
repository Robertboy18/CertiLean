(* Copyright (c) 2026 Robert Joseph George. All rights reserved.
   SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
   Authors: Robert Joseph George *)

(* The checked replacement (patch 0009) of Lean core's String.join_cons:
   String.join (s :: l) = s ++ String.join l, for every string s and list l.  Lean's proof
   rewrites with List.foldl_assoc at the instance String.instAssociativeHAppend, whose type is the
   structure Std.Associative: the import declares that structure with a flag outside
   compose/trusted-assumptions.txt ("relies on an unsafe hierarchy"), and this theorem is the
   only place where the release root reaches it.  This proof
   generalizes the initial value of String.join's List.foldl (structural induction on the list) and
   uses String.append_assoc, String.append_empty and String.empty_append directly, so it names no
   Std.Associative instance.

   Scope: the statement is Lean's statement of String.join_cons with every argument quantified, so the
   replacement holds for all arguments, not for one example.  Listed in lists.sh's $flagged:
   roots_pairs gives it to every import that sources lists.sh (the Box chain,
   the compose's import_tail.sh), and the import uses it only where it finds its type and body
   convertible with Lean's String.join_cons ("is replaced by StringJoinCons_checked (type and body convertible)"). *)
Definition StringJoinCons_checked : (forall (v_s : String), (forall (v_l : (@List_inst1 String)), (@LeanImport.Lean.eq String (@String_join (@List_cons_inst1 String v_s v_l)) (@HAppend_hAppend_inst7 String String String (@instHAppendOfAppend_inst1 String instAppendString) v_s (@String_join v_l))))).
Proof.
  intros s l.
  pose (f := fun (r t : String) => @HAppend_hAppend_inst7 String String String (@instHAppendOfAppend_inst1 String instAppendString) r t).
  pose (e := @String_ofList (@List_nil_inst1 Char)).
  assert (tr : forall (x y z : String), LeanImport.Lean.eq x y -> LeanImport.Lean.eq y z -> LeanImport.Lean.eq x z).
  { intros x y z p q. destruct q. exact p. }
  assert (sy : forall (x y : String), LeanImport.Lean.eq x y -> LeanImport.Lean.eq y x).
  { intros x y p. destruct p. constructor. }
  assert (cgF : forall (g : String -> String) (x y : String), LeanImport.Lean.eq x y -> LeanImport.Lean.eq (g x) (g y)).
  { intros g x y p. destruct p. constructor. }
  assert (G : forall (l0 : @List_inst1 String) (a : String),
      LeanImport.Lean.eq (@List_foldl_inst3 String String f a l0) (f a (@List_foldl_inst3 String String f e l0))).
  { fix IH 1. intros l0 a. destruct l0 as [|x l0].
    - change (LeanImport.Lean.eq a (f a e)). exact (sy _ _ (String_append_empty a)).
    - change (LeanImport.Lean.eq (@List_foldl_inst3 String String f (f a x) l0) (f a (@List_foldl_inst3 String String f (f e x) l0))).
      exact (tr _ _ _ (IH l0 (f a x)) (tr _ _ _ (String_append_assoc a x (@List_foldl_inst3 String String f e l0))
        (cgF (f a) _ _ (tr _ _ _ (sy _ _ (IH l0 x))
          (cgF (fun y => @List_foldl_inst3 String String f y l0) _ _ (sy _ _ (String_empty_append x))))))). }
  change (LeanImport.Lean.eq (@List_foldl_inst3 String String f (f e s) l) (f s (@List_foldl_inst3 String String f e l))).
  exact (tr _ _ _ (G l (f e s)) (cgF (fun y => f y (@List_foldl_inst3 String String f e l)) _ _ (String_empty_append s))).
Qed.
Register StringJoinCons_checked as lean.String_join_cons.checked.
