(* Copyright (c) 2026 Robert Joseph George. All rights reserved.
   SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
   Authors: Robert Joseph George *)

(* The checked replacement (patch 0009) of Lean core's
   _private.Lean.Compiler.ExternAttr.0.Lean.expandExternPatternAux._unary._proof_3:
   the decreasing proof of expandExternPatternAux, it < String.Pos.ofSliceFrom it2 for every
   position it of a string that is not at its end and every position it2 of the slice from
   it.next.  Lean's proof is Std.lt_of_lt_of_le at the instance String.Pos.instLawfulOrderLT, whose
   type is the structure Std.LawfulOrderLT: the import declares that structure (instance 1) with a
   flag outside compose/trusted-assumptions.txt ("relies on an unsafe hierarchy"), and this
   theorem is the only place where the release root reaches it.
   String.Pos's < and <= are those of the byte indices of the offsets (String.instLTPos,
   String.instLTRaw, String.instLEPos, String.instLERaw), so this proof is the transitivity of Nat.le (by
   recursion on the second proof) applied to String.Pos.lt_next and String.Pos.le_ofSliceFrom, the two
   facts Lean's proof uses; it names only constants of the theorem's own closure, which the import
   declares before the theorem's line.

   Scope: the statement is Lean's statement of _private.Lean.Compiler.ExternAttr.0.Lean.expandExternPatternAux._unary._proof_3 with every argument quantified, so the
   replacement holds for all arguments, not for one example.  Listed in lists.sh's $flagged: roots_pairs gives it to every import that sources lists.sh (the Box chain,
   the compose's import_tail.sh), and the import uses it only where it finds its type and body
   convertible with Lean's _private.Lean.Compiler.ExternAttr.0.Lean.expandExternPatternAux._unary._proof_3 ("is replaced by ExternPatternAuxProof3_checked (type and body convertible)"). *)
Definition ExternPatternAuxProof3_checked : (forall (v_pattern : String), (forall (v_it : (@String_Pos v_pattern)), (forall (v_h : (@Not (@String_Pos_IsAtEnd v_pattern v_it))), (forall (v_it_UU2082_ : (@String_Slice_Pos (@String_sliceFrom v_pattern (@String_Pos_next v_pattern v_it v_h)))), (@LT_lt_inst1 (@String_Pos v_pattern) (@String_instLTPos v_pattern) v_it (@String_Pos_ofSliceFrom v_pattern (@String_Pos_next v_pattern v_it v_h) v_it_UU2082_)))))).
Proof.
  intros v_pattern v_it v_h v_it_UU2082_.
  assert (le_trans : forall (n m k : Nat), Nat_le n m -> Nat_le m k -> Nat_le n k).
  { fix IH 5. intros n m k h1 h2. destruct h2 as [|k' h2'].
    - exact h1.
    - exact (@Nat_le_step n k' (IH n m k' h1 h2')). }
  assert (lt_of_lt_of_le : forall (n m k : Nat), LT_lt_inst1 Nat instLTNat n m -> LE_le_inst1 Nat instLENat m k -> LT_lt_inst1 Nat instLTNat n k).
  { intros n m k h1 h2. change (Nat_le (Nat_succ n) m) in h1. change (Nat_le m k) in h2. change (Nat_le (Nat_succ n) k).
    exact (le_trans _ _ _ h1 h2). }
  exact (lt_of_lt_of_le
      (@String_Pos_Raw_byteIdx (@String_Pos_offset v_pattern v_it))
      (@String_Pos_Raw_byteIdx (@String_Pos_offset v_pattern (@String_Pos_next v_pattern v_it v_h)))
      (@String_Pos_Raw_byteIdx (@String_Pos_offset v_pattern (@String_Pos_ofSliceFrom v_pattern (@String_Pos_next v_pattern v_it v_h) v_it_UU2082_)))
      (@String_Pos_lt_next v_pattern v_it v_h)
      (@String_Pos_le_ofSliceFrom v_pattern (@String_Pos_next v_pattern v_it v_h) v_it_UU2082_)).
Qed.
Register ExternPatternAuxProof3_checked as lean._private_Lean_Compiler_ExternAttr0_Lean_expandExternPatternAux__unary__proof_3.checked.
