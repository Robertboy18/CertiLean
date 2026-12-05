(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement of Lean's ISize.toInt32_toInt64 (Init/Data/SInt/Lemmas.lean, Lean 4.35):
   n.toInt64.toInt32 = n.toInt32 for every n : ISize, on both platforms.  A theorem of
   check_sound's closure whose import times out at 30 s.  This proof is Lean's: Int32.toInt.inj, then both sides as Int values by
   the closure's lemmas Int64.toInt_toInt32 and ISize.toInt_toInt64 (left) and ISize.toInt_toInt32 (right), which
   give the same term n.toInt.bmod (2 ^ 32); the power stays a power, no case on the platform, no closed equation
   is rewritten.  No premise is added. *)
Module ISizeToInt32ToInt64M.
Abbreviation to_eq := RootEq.to_eq.
Definition ISizeToInt32ToInt64_checked :
  (forall (v_n : ISize), (@LeanImport.Lean.eq Int32 (@Int64_toInt32 (@ISize_toInt64 v_n)) (@ISize_toInt32 v_n))).
Proof.
  intros n.
  (* Int32_toInt_inj names two Lean theorems: Int32.toInt.inj, an implication, and Int32.toInt_inj, an Iff; a split
     import binds it to the later one once they are in different files. refine, not apply, with either binding: with
     the Iff binding, the former apply of the name went through and the kernel rejected the proof at Qed
     ("Pattern-matching expression on an object of inductive type Iff has invalid information") *)
  first [ refine (Int32_toInt_inj _ _ _) | refine (Iff_mp _ _ (Int32_toInt_inj _ _) _) ].
  rewrite (to_eq _ _ _ (Int64_toInt_toInt32 (ISize_toInt64 n))).
  rewrite (to_eq _ _ _ (ISize_toInt_toInt64 n)).
  rewrite (to_eq _ _ _ (ISize_toInt_toInt32 n)).
  exact (LeanImport.Lean.eq_refl _).
Qed.
End ISizeToInt32ToInt64M.
Register ISizeToInt32ToInt64M.ISizeToInt32ToInt64_checked as lean.ISize_toInt32_toInt64.checked.
