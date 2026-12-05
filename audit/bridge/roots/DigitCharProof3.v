(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement (patch 0009) for Lean's
   _private.Lean.Compiler.NameMangling.0.String.digitChar._proof_3:
   n.toNat < 16 gives (n.toNat + 87) % 4294967296 < 55296.
   The import does not check Lean's proof, which computes with literals of
   5000 or more; the import writes them as chains of doublings.  This proof maps the bounds to nat and closes them
   with lia (RootNat.v, loaded before the first replacement). *)
Definition DigitCharProof3_checked :
  forall n : UInt32, LT_lt_inst1 Nat instLTNat (UInt32_toNat n) (OfNat_ofNat_inst1 Nat 16 (instOfNatNat 16)) -> LE_le_inst1 Nat instLENat (OfNat_ofNat_inst1 Nat 10 (instOfNatNat 10)) (UInt32_toNat n) -> Not (Or (LT_lt_inst1 Nat instLTNat (RootNat.nMod (RootNat.nAdd (UInt32_toNat n) (OfNat_ofNat_inst1 Nat 87 (instOfNatNat 87))) (OfNat_ofNat_inst1 Nat RootNat.L4294967296 (instOfNatNat RootNat.L4294967296))) (OfNat_ofNat_inst1 Nat RootNat.L55296 (instOfNatNat RootNat.L55296))) (And (LT_lt_inst1 Nat instLTNat (OfNat_ofNat_inst1 Nat RootNat.L57343 (instOfNatNat RootNat.L57343)) (RootNat.nMod (RootNat.nAdd (UInt32_toNat n) (OfNat_ofNat_inst1 Nat 87 (instOfNatNat 87))) (OfNat_ofNat_inst1 Nat RootNat.L4294967296 (instOfNatNat RootNat.L4294967296)))) (LT_lt_inst1 Nat instLTNat (RootNat.nMod (RootNat.nAdd (UInt32_toNat n) (OfNat_ofNat_inst1 Nat 87 (instOfNatNat 87))) (OfNat_ofNat_inst1 Nat RootNat.L4294967296 (instOfNatNat RootNat.L4294967296))) (OfNat_ofNat_inst1 Nat RootNat.L1114112 (instOfNatNat RootNat.L1114112))))) -> False.
Proof. intros n H1 H2 H3. apply H3. apply Or_inl. apply RootNat.lt_mod_small; RootNat.norm; RootNat.natify; lia. Qed.
Register DigitCharProof3_checked as lean._private_Lean_Compiler_NameMangling0_String_digitChar__proof_3.checked.
