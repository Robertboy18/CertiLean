(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement (patch 0009) for Lean's
   _private.Init.Data.String.Decode.0.ByteArray.utf8DecodeChar?.assemble₂._proof_1:
   (w &&& 31).toNat < 32 gives (w &&& 31).toNat * 2 ^ 6 < 4294967296.
   The import does not check Lean's proof, which computes with literals of
   5000 or more; the import writes them as chains of doublings.  This proof maps the bounds to nat and closes them
   with lia (RootNat.v, loaded before the first replacement). *)
Definition Assemble2Proof1_checked :
  forall w : UInt8, UInt8 -> LT_lt_inst1 Nat instLTNat (UInt8_toNat (HAnd_hAnd_inst7 UInt8 UInt8 UInt8 (instHAndOfAndOp_inst1 UInt8 instAndOpUInt8) w (OfNat_ofNat_inst1 UInt8 31 (UInt8_instOfNat 31)))) (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32)) -> Not (LT_lt_inst1 Nat instLTNat (RootNat.nMul (UInt8_toNat (HAnd_hAnd_inst7 UInt8 UInt8 UInt8 (instHAndOfAndOp_inst1 UInt8 instAndOpUInt8) w (OfNat_ofNat_inst1 UInt8 31 (UInt8_instOfNat 31)))) (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat)) (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 6 (instOfNatNat 6)))) (OfNat_ofNat_inst1 Nat RootNat.L4294967296 (instOfNatNat RootNat.L4294967296))) -> False.
Proof. intros w x H1 H2. apply H2. RootNat.bound. Qed.
Register Assemble2Proof1_checked as lean._private_Init_Data_String_Decode0_ByteArray_utf8DecodeChar__q_assemble_UU2082___proof_1.checked.
