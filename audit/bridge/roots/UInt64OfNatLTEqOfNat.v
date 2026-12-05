(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement (patch 0009) for Lean's UInt64.ofNatLT_eq_ofNat (Init/Data/UInt/Lemmas.lean, Lean 4.35):
   UInt64.ofNatLT n h = UInt64.ofNat n for every n : Nat and h : n < UInt64.size.  The import of Lean's proof (by
   simp) over CertBox.S002 times out (Lean Line Timeout).  This proof uses UInt64.toNat.inj: the toNat of the left side is n by
   definition (UInt64.ofNatLT's replacement UInt64OfNatLT.UInt64_ofNatLT_checked builds the BitVec of n), the one of
   the right side is [n % 2 ^ 64] by definition, and RootNat.mod_small removes the [% 2 ^ 64] with the bound
   UInt64_ofNatLT_bound of h (UInt64OfNatLT.v).  [2 ^ 64] stays a power.  No premise is added. *)
Definition UInt64OfNatLTEqOfNat_checked :
  forall (n : Nat) (h : LT_lt_inst1 Nat instLTNat n UInt64_size),
    @LeanImport.Lean.eq UInt64 (UInt64_ofNatLT_checked n h) (UInt64_ofNat n).
Proof.
  intros n h.
  lazymatch goal with |- @LeanImport.Lean.eq _ ?x ?y =>
    assert (H : @LeanImport.Lean.eq Nat (UInt64_toNat x) (UInt64_toNat y)) end.
  {
  change (LeanImport.Lean.eq n (RootNat.nMod n (RootNat.nPow (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2))
    (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64))))).
  rewrite RootNat.mod_small.
  - exact (LeanImport.Lean.eq_refl _).
  - pose proof (UInt64_ofNatLT_bound n h) as b.
    apply RootNat.of_le in b. exact b. }
  (* UInt64_toNat_inj is Lean's UInt64.toNat.inj, an implication, where the import declares it first; a later file
     of a split import declares UInt64.toNat_inj, an Iff, under that name.  Both branches take H explicitly (as
     UInt64OfNatAdd.v): an [apply] of the Iff descends into it and builds a match that the kernel refuses at Qed. *)
  first [ exact (UInt64_toNat_inj _ _ H) | exact (Iff_mp _ _ (UInt64_toNat_inj _ _) H) ].
Qed.
Register UInt64OfNatLTEqOfNat_checked as lean.UInt64_ofNatLT_eq_ofNat.checked.
