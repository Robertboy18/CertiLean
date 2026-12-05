(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement (patch 0009) for Lean's UInt32.ofNatLT_eq_ofNat (Init/Data/UInt/Lemmas.lean, Lean 4.35):
   UInt32.ofNatLT n h = UInt32.ofNat n for every n : Nat and h : n < UInt32.size.  The import of Lean's proof (by
   simp) over CertBox.S002 stops with "Stack overflow.".  This proof uses UInt32.toNat.inj: the toNat of the left side is n by
   definition (UInt32.ofNatLT's replacement UIntBounds.UInt32_ofNatLT_checked builds the BitVec of n), the one of the
   right side is [n % 2 ^ 32] by definition, and RootU32.mod_two32 removes the [% 2 ^ 32] with the bound
   UIntBounds.UInt32_ofNatLT_bound of h (as UInt32OfNatToNat.v).  [2 ^ 32] stays a power.  No premise is added. *)
Definition UInt32OfNatLTEqOfNat_checked :
  forall (n : Nat) (h : LT_lt_inst1 Nat instLTNat n UInt32_size),
    @LeanImport.Lean.eq UInt32 (UInt32_ofNatLT_checked n h) (UInt32_ofNat n).
Proof.
  intros n h.
  lazymatch goal with |- @LeanImport.Lean.eq _ ?x ?y =>
    assert (H : @LeanImport.Lean.eq Nat (UInt32_toNat x) (UInt32_toNat y)) end.
  {
  change (LeanImport.Lean.eq n (RootNat.nMod n RootU32.two32)).
  rewrite RootU32.mod_two32.
  - exact (LeanImport.Lean.eq_refl _).
  - pose proof (UInt32_ofNatLT_bound n h) as b.
    change (LT_lt_inst1 Nat instLTNat n RootU32.two32) in b.
    apply RootNat.of_le in b. rewrite RootU32.of_two32 in b. exact b. }
  (* UInt32_toNat_inj is Lean's UInt32.toNat.inj, an implication, where the import declares it first; a later file
     of a split import declares UInt32.toNat_inj, an Iff, under that name.  Both branches take H explicitly (as
     UInt64OfNatAdd.v): an [apply] of the Iff descends into it and builds a match that the kernel refuses at Qed. *)
  first [ exact (UInt32_toNat_inj _ _ H) | exact (Iff_mp _ _ (UInt32_toNat_inj _ _) H) ].
Qed.
Register UInt32OfNatLTEqOfNat_checked as lean.UInt32_ofNatLT_eq_ofNat.checked.
