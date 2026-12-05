(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement (patch 0009) for Lean's
   LeanCodegen.CompCert.V318.Concrete.Memory.aligned_eq_false_of_modulus_lt._proof_1_1:
   not (o + s <= 2 ^ 64) and not (2 ^ 64 < o + s) is False, for o the offset and s the chunk size.
   The import does not check Lean's proof, which computes with literals of
   5000 or more; the import writes them as chains of doublings.  This proof maps the bounds to nat and closes them
   with lia (RootNat.v, loaded before the first replacement). *)
Definition AlignedProof1_checked :
  forall (chunk : LeanCodegen_CompCert_V318_Clight_MemoryChunk) (offset : LeanCodegen_CompCert_V318_Concrete_Offset), Not (LE_le_inst1 Nat instLENat (RootNat.nAdd (UInt64_toNat offset) (LeanCodegen_CompCert_V318_Concrete_Memory_chunkSize chunk)) (OfNat_ofNat_inst1 Nat RootNat.L18446744073709551616 (instOfNatNat RootNat.L18446744073709551616))) -> Not (LT_lt_inst1 Nat instLTNat (OfNat_ofNat_inst1 Nat RootNat.L18446744073709551616 (instOfNatNat RootNat.L18446744073709551616)) (RootNat.nAdd (UInt64_toNat offset) (LeanCodegen_CompCert_V318_Concrete_Memory_chunkSize chunk))) -> False.
Proof. intros chunk offset H1 H2. RootNat.absurd. Qed.
Register AlignedProof1_checked as lean.LeanCodegen_CompCert_V318_Concrete_Memory_aligned_eq_false_of_modulus_lt__proof_1_1.checked.
