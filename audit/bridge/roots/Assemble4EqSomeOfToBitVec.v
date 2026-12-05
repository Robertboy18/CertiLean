(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement (patch 0009) for Lean's
   _private.Init.Data.String.Decode.0.ByteArray.utf8DecodeChar?.assemble₄_eq_some_of_toBitVec._proof_1_8:
   1114111 < u and (u < 55296 or 57343 < u < 1114112) is False.
   The import does not check Lean's proof, which computes with literals of
   5000 or more; the import writes them as chains of doublings.  This proof maps the bounds to nat and closes them
   with lia (RootNat.v, loaded before the first replacement). *)
Definition Assemble4EqSomeOfToBitVec_checked :
  forall w x y z : UInt8, And (LT_lt_inst1 Nat instLTNat (OfNat_ofNat_inst1 Nat RootNat.L1114111 (instOfNatNat RootNat.L1114111)) (UInt32_toNat (ByteArray_utf8DecodeChar__q_assemble_UU2084_Unchecked w x y z))) (Or (LT_lt_inst1 Nat instLTNat (UInt32_toNat (ByteArray_utf8DecodeChar__q_assemble_UU2084_Unchecked w x y z)) (OfNat_ofNat_inst1 Nat RootNat.L55296 (instOfNatNat RootNat.L55296))) (And (LT_lt_inst1 Nat instLTNat (OfNat_ofNat_inst1 Nat RootNat.L57343 (instOfNatNat RootNat.L57343)) (UInt32_toNat (ByteArray_utf8DecodeChar__q_assemble_UU2084_Unchecked w x y z))) (LT_lt_inst1 Nat instLTNat (UInt32_toNat (ByteArray_utf8DecodeChar__q_assemble_UU2084_Unchecked w x y z)) (OfNat_ofNat_inst1 Nat RootNat.L1114112 (instOfNatNat RootNat.L1114112))))) -> False.
Proof. intros w x y z [H1 H2]. destruct H2 as [h|[h0 h]]; RootNat.absurd. Qed.
Register Assemble4EqSomeOfToBitVec_checked as lean._private_Init_Data_String_Decode0_ByteArray_utf8DecodeChar__q_assemble_UU2084__eq_some_of_toBitVec__proof_1_8.checked.
