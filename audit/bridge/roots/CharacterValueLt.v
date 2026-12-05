(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement (patch 0009) for Lean's
   LeanCodegen.EmitC.LP64ClightContext.characterValue_lt._proof_1_1:
   c.toNat < 55296 or 57343 < c.toNat < 1114112 gives c.toNat < 2 ^ 21.
   The import does not check Lean's proof, which computes with literals of
   5000 or more; the import writes them as chains of doublings.  This proof maps the bounds to nat and closes them
   with lia (RootNat.v, loaded before the first replacement). *)
Definition CharacterValueLt_checked :
  forall character : Char, Or (LT_lt_inst1 Nat instLTNat (Char_toNat character) (OfNat_ofNat_inst1 Nat RootNat.L55296 (instOfNatNat RootNat.L55296))) (And (LT_lt_inst1 Nat instLTNat (OfNat_ofNat_inst1 Nat RootNat.L57343 (instOfNatNat RootNat.L57343)) (Char_toNat character)) (LT_lt_inst1 Nat instLTNat (Char_toNat character) (OfNat_ofNat_inst1 Nat RootNat.L1114112 (instOfNatNat RootNat.L1114112)))) -> Not (LT_lt_inst1 Nat instLTNat (Char_toNat character) (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat)) (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 21 (instOfNatNat 21)))) -> False.
Proof. intros c H1 H2. apply H2. destruct H1 as [h|[h0 h]]; RootNat.bound. Qed.
Register CharacterValueLt_checked as lean.LeanCodegen_EmitC_LP64ClightContext_characterValue_lt__proof_1_1.checked.
