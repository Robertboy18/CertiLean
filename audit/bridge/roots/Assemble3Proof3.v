(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement (patch 0009) for Lean's
   _private.Init.Data.String.Decode.0.ByteArray.utf8DecodeChar?.assemble₃._proof_3:
   (w &&& 15).toNat < 16 gives (w &&& 15).toNat * 2 ^ 12 < 4294967296.
   The import does not check Lean's proof, which computes with literals of
   5000 or more; the import writes them as chains of doublings.  This proof maps the bounds to nat and closes them
   with lia (RootNat.v, loaded before the first replacement). *)
Definition Assemble3Proof3_checked :
  forall w : UInt8, UInt8 -> UInt8 -> LT_lt_inst1 Nat instLTNat (UInt8_toNat (HAnd_hAnd_inst7 UInt8 UInt8 UInt8 (instHAndOfAndOp_inst1 UInt8 instAndOpUInt8) w (OfNat_ofNat_inst1 UInt8 15 (UInt8_instOfNat 15)))) (OfNat_ofNat_inst1 Nat 16 (instOfNatNat 16)) -> Not (LT_lt_inst1 Nat instLTNat (RootNat.nMul (UInt8_toNat (HAnd_hAnd_inst7 UInt8 UInt8 UInt8 (instHAndOfAndOp_inst1 UInt8 instAndOpUInt8) w (OfNat_ofNat_inst1 UInt8 15 (UInt8_instOfNat 15)))) (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat)) (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 12 (instOfNatNat 12)))) (OfNat_ofNat_inst1 Nat RootNat.L4294967296 (instOfNatNat RootNat.L4294967296))) -> False.
Proof. intros w x y H1 H2. apply H2. RootNat.bound. Qed.
Register Assemble3Proof3_checked as lean._private_Init_Data_String_Decode0_ByteArray_utf8DecodeChar__q_assemble_UU2083___proof_3.checked.
