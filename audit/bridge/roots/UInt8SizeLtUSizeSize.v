(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement for Lean's UInt8.size_lt_usizeSize (Init/Data/UInt/Lemmas.lean): UInt8.size < USize.size.
   The import of its closure over CertBox.S002 stops on this
   theorem with "Stack overflow.".  This proof takes
   USize.size_eq's two cases (imported as USize_size_eq_checked, USizeSizeEq.v; USize.size is 4294967296 or 18446744073709551616, both doubling chains in the import)
   and proves 256 < each of them in nat (RootNat.to_le, RootNat.norm, lia).  No power is computed.  No premise is
   added. *)
Definition UInt8SizeLtUSizeSize_checked : (@LT_lt_inst1 Nat instLTNat UInt8_size USize_size).
Proof.
  assert (to_eq : forall (T : Type) (x y : T), @LeanImport.Lean.eq T x y -> x = y).
  { intros T x y e. destruct e. reflexivity. }
  destruct USize_size_eq_checked as [e|e]; rewrite (to_eq _ _ _ e); cbn [UIntBounds.iterD];
    match goal with |- LT_lt_inst1 _ _ _ ?b => apply (RootNat.to_le (Nat_succ UInt8_size) b) end;
    cbv [UInt8_size]; RootNat.norm; lia.
Qed.
Register UInt8SizeLtUSizeSize_checked as lean.UInt8_size_lt_usizeSize.checked.
