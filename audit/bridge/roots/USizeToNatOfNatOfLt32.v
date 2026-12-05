(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement for Lean's USize.toNat_ofNat_of_lt_32 (Init/Data/UInt/Lemmas.lean):
   (USize.ofNat n).toNat = n for every n < 4294967296.  The import of its closure over CertBox.S002
   stops on this theorem with "Stack overflow.": Lean's proof compares the literal 4294967296 of the statement with 2 ^ 32 of USize.le_size.  This proof
   takes USize.toNat_ofNat_of_lt' at n < USize.size, which is Nat.lt_of_lt_of_le at the hypothesis and
   4294967296 <= USize.size; that bound is USize.size_eq's two cases (imported as USize_size_eq_checked, USizeSizeEq.v; USize.size is 4294967296 or 18446744073709551616,
   both doubling chains in the import), each proved in nat (RootNat.to_le, RootNat.norm, lia).  No power is computed.
   No premise is added. *)
Definition USizeToNatOfNatOfLt32_checked :
  (forall (v_n : Nat), (forall (v_h : (@LT_lt_inst1 Nat instLTNat v_n (@OfNat_ofNat_inst1 Nat RootNat.L4294967296
    (@instOfNatNat RootNat.L4294967296)))), (@LeanImport.Lean.eq Nat (@USize_toNat (@USize_ofNat v_n)) v_n))).
Proof.
  intros n h.
  assert (to_eq : forall (T : Type) (x y : T), @LeanImport.Lean.eq T x y -> x = y).
  { intros T x y e. destruct e. reflexivity. }
  (* 4294967296 <= USize.size, by USize.size_eq's two cases *)
  assert (hle : LE_le_inst1 Nat instLENat (OfNat_ofNat_inst1 Nat RootNat.L4294967296 (instOfNatNat RootNat.L4294967296))
      USize_size).
  { destruct USize_size_eq_checked as [e|e]; rewrite (to_eq _ _ _ e); cbn [UIntBounds.iterD];
    apply RootNat.to_le; RootNat.norm; lia. }
  exact (USize_toNat_ofNat_of_lt' n (Nat_lt_of_lt_of_le n (OfNat_ofNat_inst1 Nat RootNat.L4294967296
    (instOfNatNat RootNat.L4294967296)) USize_size h hle)).
Qed.
Register USizeToNatOfNatOfLt32_checked as lean.USize_toNat_ofNat_of_lt_32.checked.
