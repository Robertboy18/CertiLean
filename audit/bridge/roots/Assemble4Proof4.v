(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement (patch 0009) for Lean's
   _private.Init.Data.String.Decode.0.ByteArray.utf8DecodeChar?.assemble₄._proof_4:
   65536 <= u <= 1114111 gives u < 1114112, for u the UInt32 of assemble₄Unchecked.
   The import does not check Lean's proof, which computes with literals of
   5000 or more; the import writes them as chains of doublings.  This proof maps the bounds to nat and closes them
   with lia (RootNat.v, loaded before the first replacement). *)
Definition Assemble4Proof4_checked :
  forall w x y z : UInt8, LE_le_inst1 Nat instLENat (OfNat_ofNat_inst1 Nat RootNat.L65536 (instOfNatNat RootNat.L65536)) (UInt32_toNat (ByteArray_utf8DecodeChar__q_assemble_UU2084_Unchecked w x y z)) -> LE_le_inst1 Nat instLENat (UInt32_toNat (ByteArray_utf8DecodeChar__q_assemble_UU2084_Unchecked w x y z)) (OfNat_ofNat_inst1 Nat RootNat.L1114111 (instOfNatNat RootNat.L1114111)) -> Not (LT_lt_inst1 Nat instLTNat (UInt32_toNat (ByteArray_utf8DecodeChar__q_assemble_UU2084_Unchecked w x y z)) (OfNat_ofNat_inst1 Nat RootNat.L1114112 (instOfNatNat RootNat.L1114112))) -> False.
Proof. intros w x y z H1 H2 H3. apply H3. RootNat.bound. Qed.
Register Assemble4Proof4_checked as lean._private_Init_Data_String_Decode0_ByteArray_utf8DecodeChar__q_assemble_UU2084___proof_4.checked.
