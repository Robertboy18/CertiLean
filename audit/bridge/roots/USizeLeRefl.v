(* Copyright (c) 2026 Robert Joseph George. All rights reserved.
   SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
   Authors: Robert Joseph George *)

(* The checked replacement (patch 0009) of Lean's USize.le_refl, generated from
   Lean's proof term, printed by l2r.py, with each `Std.le_refl._simp_1`
   ((a <= a) = True through a Std.Refl instance) as `eq_true (a <= a) (Nat.le.refl n)` (1 use; n = a at
   Nat, BitVec.toNat a at BitVec w), so that the proof names none of the order-family classes that the
   import declares with an unsafe-hierarchy flag.

   Scope: the statement is Lean's statement of USize.le_refl with every argument quantified, so the
   replacement holds for all arguments, not for one example.  Listed in lists.sh's $flagged: roots_pairs gives
   it to every import that sources lists.sh (the Box chain,
   the compose's import_tail.sh), and the import uses it only where it finds its type and body
   convertible with Lean's USize.le_refl ("is replaced by USizeLeRefl_checked (type and body convertible)"). *)
Definition USizeLeRefl_checked : (forall (v_a : USize), (@LE_le_inst1 USize instLEUSize v_a v_a)).
Proof.
  exact (fun (v_a : USize) => (@of_eq_true (@LE_le_inst1 USize instLEUSize v_a v_a) (@Eq_trans SProp (@LE_le_inst1 USize instLEUSize v_a v_a) (@LE_le_inst1 (@BitVec System_Platform_numBits) (@instLEBitVec System_Platform_numBits) (@USize_toBitVec v_a) (@USize_toBitVec v_a)) True (@_private_Init_Data_UInt_Lemmas0_USize_le_refl__simp_1_1 v_a v_a) (@eq_true (@LE_le_inst1 (@BitVec System_Platform_numBits) (@instLEBitVec System_Platform_numBits) (@USize_toBitVec v_a) (@USize_toBitVec v_a)) (@Nat_le_refl (@BitVec_toNat System_Platform_numBits (@USize_toBitVec v_a))))))).
Qed.
Register USizeLeRefl_checked as lean.USize_le_refl.checked.
