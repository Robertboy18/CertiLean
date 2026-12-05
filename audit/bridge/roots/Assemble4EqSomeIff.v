(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement (patch 0009) for Lean's
   _private.Init.Data.String.Decode.0.ByteArray.utf8DecodeChar?.assemble₄_eq_some_iff_utf8EncodeChar_eq._proof_1_13:
   c.toNat <= 1114111 gives c.toNat < 2097152.
   The import does not check Lean's proof, which computes with literals of
   5000 or more; the import writes them as chains of doublings.  This proof maps the bounds to nat and closes them
   with lia (RootNat.v, loaded before the first replacement). *)
Definition Assemble4EqSomeIff_checked :
  forall c : Char, LE_le_inst1 Nat instLENat (Char_toNat c) (OfNat_ofNat_inst1 Nat RootNat.L1114111 (instOfNatNat RootNat.L1114111)) -> Not (LT_lt_inst1 Nat instLTNat (Char_toNat c) (OfNat_ofNat_inst1 Nat RootNat.L2097152 (instOfNatNat RootNat.L2097152))) -> False.
Proof. intros c H1 H2. apply H2. RootNat.bound. Qed.
Register Assemble4EqSomeIff_checked as lean._private_Init_Data_String_Decode0_ByteArray_utf8DecodeChar__q_assemble_UU2084__eq_some_iff_utf8EncodeChar_eq__proof_1_13.checked.
