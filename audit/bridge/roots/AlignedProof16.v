(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement (patch 0009) for Lean's
   LeanCodegen.CompCert.V318.Concrete.Memory.aligned_eq_false_of_modulus_lt._proof_1_16:
   o < 2 ^ 64, 2 ^ 64 < o + 4 and (o : Int) % 4 = 0 is False.
   The import does not check Lean's proof, which computes with literals of
   5000 or more; the import writes them as chains of doublings.  This proof reads the Int remainder as a Nat
   remainder, applies Lean's Nat.div_add_mod (an imported theorem of the
   closure) and closes the bounds with lia (RootInt.v and RootNat.v, loaded
   before the first replacement). *)
Definition AlignedProof16_checked :
  forall offset : LeanCodegen_CompCert_V318_Concrete_Offset, LT_lt_inst1 Nat instLTNat (UInt64_toNat offset) (OfNat_ofNat_inst1 Nat RootNat.L18446744073709551616 (instOfNatNat RootNat.L18446744073709551616)) -> LT_lt_inst1 Nat instLTNat (OfNat_ofNat_inst1 Nat RootNat.L18446744073709551616 (instOfNatNat RootNat.L18446744073709551616)) (RootNat.nAdd (UInt64_toNat offset) (OfNat_ofNat_inst1 Nat 4 (instOfNatNat 4))) -> Lean.eq (HMod_hMod_inst7 Int Int Int (instHMod_inst1 Int Int_instMod) (Nat_cast_inst1 Int instNatCastInt (UInt64_toNat offset)) (Nat_cast_inst1 Int instNatCastInt (OfNat_ofNat_inst1 Nat 4 (instOfNatNat 4)))) (OfNat_ofNat_inst1 Int 0 (instOfNat 0)) -> False.
Proof. intros offset H1 H2 H3. pose proof (RootInt.emod_zero _ _ H3) as Hq. RootNat.norm_in Hq. RootNat.absurd. Qed.
Register AlignedProof16_checked as lean.LeanCodegen_CompCert_V318_Concrete_Memory_aligned_eq_false_of_modulus_lt__proof_1_16.checked.
