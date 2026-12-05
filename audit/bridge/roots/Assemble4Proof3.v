(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement (patch 0009) for Lean's
   _private.Init.Data.String.Decode.0.ByteArray.utf8DecodeChar?.assemble₄._proof_3
   (Init/Data/String/Decode.lean, the omega step of assemble₄'s validity proof [threemore]):
   65536 <= r and r <= 1114111 contradict not (57343 < r) for r = (assemble₄Unchecked w x y z).toNat.
   The import times out on Lean's omega proof, which computes with these literals (UInt32 bounds
   written as chains of doublings); RootNat.absurd closes it by lia. *)
Definition Assemble4Proof3_checked :
  (forall (v_w : UInt8), (forall (v_x : UInt8), (forall (v_y : UInt8), (forall (v_z : UInt8), (forall (v_h_UU2081_ : (@LE_le_inst1 Nat instLENat (@OfNat_ofNat_inst1 Nat RootNat.L65536 (@instOfNatNat RootNat.L65536)) (@UInt32_toNat (@ByteArray_utf8DecodeChar__q_assemble_UU2084_Unchecked v_w v_x v_y v_z)))), (forall (v_h_UU2082_ : (@LE_le_inst1 Nat instLENat (@UInt32_toNat (@ByteArray_utf8DecodeChar__q_assemble_UU2084_Unchecked v_w v_x v_y v_z)) (@OfNat_ofNat_inst1 Nat RootNat.L1114111 (@instOfNatNat RootNat.L1114111)))), (forall (v_a____at____internal0_Init_Data_String_Decode1473084995__hygCtx__hyg99 : (@Not (@LT_lt_inst1 Nat instLTNat (@OfNat_ofNat_inst1 Nat RootNat.L57343 (@instOfNatNat RootNat.L57343)) (@UInt32_toNat (@ByteArray_utf8DecodeChar__q_assemble_UU2084_Unchecked v_w v_x v_y v_z))))), False))))))).
Proof. intros w x y z H1 H2 H3. RootNat.absurd. Qed.
Register Assemble4Proof3_checked as lean._private_Init_Data_String_Decode0_ByteArray_utf8DecodeChar__q_assemble_UU2084___proof_3.checked.
