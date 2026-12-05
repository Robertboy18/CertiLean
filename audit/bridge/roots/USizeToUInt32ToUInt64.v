(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement for Lean's USize.toUInt32_toUInt64 (Init/Data/UInt/Lemmas.lean):
   n.toUInt64.toUInt32 = n.toUInt32 for every n : USize.  The import of its closure over CertBox.S002
   stops on this theorem with "Stack overflow.", after the four replacements of its closure.  This proof compares the
   two sides as Nat values (UInt32.toNat.inj): UInt64.toNat_toUInt32 and USize.toNat_toUInt64 give
   n.toNat % 2 ^ 32 on the left, USize.toNat_toUInt32 gives n.toNat % 2 ^ 32 on the right, and the two are the same
   term; no power is computed.  Every lemma named here is in the theorem's closure.  No premise is added. *)
Definition USizeToUInt32ToUInt64_checked :
  (forall (v_n : USize), (@LeanImport.Lean.eq UInt32 (@UInt64_toUInt32 (@USize_toUInt64 v_n)) (@USize_toUInt32 v_n))).
Proof.
  intros n.
  assert (to_eq : forall (T : Type) (x y : T), @LeanImport.Lean.eq T x y -> x = y).
  { intros T x y e. destruct e. reflexivity. }
  apply (UInt32_toNat_inj (UInt64_toUInt32 (USize_toUInt64 n)) (USize_toUInt32 n)).
  rewrite (to_eq _ _ _ (UInt64_toNat_toUInt32 (USize_toUInt64 n))), (to_eq _ _ _ (USize_toNat_toUInt64 n)).
  rewrite (to_eq _ _ _ (USize_toNat_toUInt32 n)).
  exact (LeanImport.Lean.eq_refl _).
Qed.
Register USizeToUInt32ToUInt64_checked as lean.USize_toUInt32_toUInt64.checked.
