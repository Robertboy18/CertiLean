(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement (patch 0009) for Lean's
   _private.Init.Data.String.Decode.0.Char.toNat_le._proof_1_1:
   c.toNat < 55296 or 57343 < c.toNat < 1114112 gives c.toNat <= 1114111.
   The import does not check Lean's proof, which computes with literals of
   5000 or more; the import writes them as chains of doublings.  This proof maps the bounds to nat and closes them
   with lia (RootNat.v, loaded before the first replacement). *)
Definition CharToNatLe_checked :
  forall c : Char, Or (LT_lt_inst1 Nat instLTNat (Char_toNat c) (OfNat_ofNat_inst1 Nat RootNat.L55296 (instOfNatNat RootNat.L55296))) (And (LT_lt_inst1 Nat instLTNat (OfNat_ofNat_inst1 Nat RootNat.L57343 (instOfNatNat RootNat.L57343)) (Char_toNat c)) (LT_lt_inst1 Nat instLTNat (Char_toNat c) (OfNat_ofNat_inst1 Nat RootNat.L1114112 (instOfNatNat RootNat.L1114112)))) -> Not (LE_le_inst1 Nat instLENat (Char_toNat c) (OfNat_ofNat_inst1 Nat RootNat.L1114111 (instOfNatNat RootNat.L1114111))) -> False.
Proof. intros c H1 H2. apply H2. destruct H1 as [h|[h0 h]]; RootNat.bound. Qed.
Register CharToNatLe_checked as lean._private_Init_Data_String_Decode0_Char_toNat_le__proof_1_1.checked.
