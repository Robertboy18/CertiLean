(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement (patch 0009) for Lean's
   LeanCodegen.CompCert.V318.Concrete.Memory.aligned_eq_false_of_modulus_lt._proof_1_14:
   o < 2 ^ 64 and 2 ^ 64 < o + 1 is False.
   The import does not check Lean's proof, which computes with literals of
   5000 or more; the import writes them as chains of doublings.  This proof maps the bounds to nat and closes them
   with lia (RootNat.v, loaded before the first replacement). *)
Definition AlignedProof14_checked :
  forall offset : LeanCodegen_CompCert_V318_Concrete_Offset, LT_lt_inst1 Nat instLTNat (UInt64_toNat offset) (OfNat_ofNat_inst1 Nat RootNat.L18446744073709551616 (instOfNatNat RootNat.L18446744073709551616)) -> LT_lt_inst1 Nat instLTNat (OfNat_ofNat_inst1 Nat RootNat.L18446744073709551616 (instOfNatNat RootNat.L18446744073709551616)) (RootNat.nAdd (UInt64_toNat offset) (OfNat_ofNat_inst1 Nat 1 (instOfNatNat 1))) -> False.
Proof. intros offset H1 H2. RootNat.absurd. Qed.
Register AlignedProof14_checked as lean.LeanCodegen_CompCert_V318_Concrete_Memory_aligned_eq_false_of_modulus_lt__proof_1_14.checked.
