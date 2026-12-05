(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement (patch 0009) for Lean's
   ByteArray.utf8DecodeChar?.assemble₄._proof_5: if the assembled code point
   v is not below 65536 and 1114111 is not below v (both UInt32 comparisons),
   then v.toNat < 55296 or 57343 < v.toNat < 1114112.  The import times out
   on Lean's proof (literals of 5000 or more, written as chains of doublings).  This proof reads both comparisons as Nat bounds of
   v.toNat (RootU32.v), takes the right disjunct and closes the bounds with
   lia (RootNat.v). *)
Definition Assemble4Proof5_checked :
  forall (v_w : UInt8), forall (v_x : UInt8), forall (v_y : UInt8), forall (v_z : UInt8), @Not (@LT_lt_inst1 UInt32 instLTUInt32 (@ByteArray_utf8DecodeChar__q_assemble_UU2084_Unchecked v_w v_x v_y v_z) (@OfNat_ofNat_inst1 UInt32 RootNat.L65536 (@UInt32_instOfNat RootNat.L65536))) -> @Not (@LT_lt_inst1 UInt32 instLTUInt32 (@OfNat_ofNat_inst1 UInt32 RootNat.L1114111 (@UInt32_instOfNat RootNat.L1114111)) (@ByteArray_utf8DecodeChar__q_assemble_UU2084_Unchecked v_w v_x v_y v_z)) -> @Or (@LT_lt_inst1 Nat instLTNat (@UInt32_toNat (@ByteArray_utf8DecodeChar__q_assemble_UU2084_Unchecked v_w v_x v_y v_z)) (@OfNat_ofNat_inst1 Nat RootNat.L55296 (@instOfNatNat RootNat.L55296))) (@And (@LT_lt_inst1 Nat instLTNat (@OfNat_ofNat_inst1 Nat RootNat.L57343 (@instOfNatNat RootNat.L57343)) (@UInt32_toNat (@ByteArray_utf8DecodeChar__q_assemble_UU2084_Unchecked v_w v_x v_y v_z))) (@LT_lt_inst1 Nat instLTNat (@UInt32_toNat (@ByteArray_utf8DecodeChar__q_assemble_UU2084_Unchecked v_w v_x v_y v_z)) (@OfNat_ofNat_inst1 Nat RootNat.L1114112 (@instOfNatNat RootNat.L1114112)))).
Proof.
  intros w x y z H1 H2.
  set (v := ByteArray_utf8DecodeChar__q_assemble_UU2084_Unchecked w x y z) in *.
  change (Not (LT_lt_inst1 Nat instLTNat (UInt32_toNat v)
    (RootNat.nMod (OfNat_ofNat_inst1 Nat RootNat.L65536 (instOfNatNat RootNat.L65536)) RootU32.two32))) in H1.
  change (Not (LT_lt_inst1 Nat instLTNat
    (RootNat.nMod (OfNat_ofNat_inst1 Nat RootNat.L1114111 (instOfNatNat RootNat.L1114111)) RootU32.two32)
    (UInt32_toNat v))) in H2.
  rewrite RootU32.mod_two32 in H1 by RootU32.lit_bound.
  rewrite RootU32.mod_two32 in H2 by RootU32.lit_bound.
  apply Or_inr. apply And_intro; RootNat.bound.
Qed.
Register Assemble4Proof5_checked as lean.ByteArray_utf8DecodeChar__q_assemble_UU2084___proof_5.checked.
