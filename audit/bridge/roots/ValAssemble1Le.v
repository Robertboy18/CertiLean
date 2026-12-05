(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement (patch 0009) for Lean's
   ByteArray.utf8DecodeChar?.val_assemble₁_le (Init/Data/String/Decode.lean):
   [assemble₁ w h = some c -> c.val <= 127].  The import times out on Lean's
   proof, which rewrites [c.val <= 127] to BitVec form and normalises
   [w.toBitVec.setWidth 32] and [127 % 2 ^ 32] (the unary [2 ^ 32]) before omega.
   This proof transports the bound along [h'] from [assemble₁ w h], whose value is
   [some ⟨w.toUInt32, _⟩] by definition: helper₅ gives [w.toNat < 128], and
   UInt8.toNat_toUInt32 and RootU32.lit (the literal 127 below 2 ^ 32, by lia)
   turn [w.toUInt32 <= 127] into the nat bound [w.toNat <= 127]. *)
Module ValAssemble1LeM.
Import RootNat.
Abbreviation to_eq := (RootEq.to_eq Nat).
Abbreviation tr := RootEq.tr.
Abbreviation L127 := (OfNat_ofNat_inst1 UInt32 127 (UInt32_instOfNat 127)).
Abbreviation U128 := (OfNat_ofNat_inst1 UInt8 128 (UInt8_instOfNat 128)).
Lemma e128 : @LeanImport.Lean.eq Nat (UInt8_toNat U128) 128.
Proof. exact (LeanImport.Lean.eq_refl _). Qed.
Lemma key (w : UInt8) : LT_lt_inst1 UInt8 instLTUInt8 w U128 ->
  LE_le_inst1 UInt32 instLEUInt32 (UInt8_toUInt32 w) L127.
Proof.
  intros hx.
  change (LT_lt_inst1 Nat instLTNat (UInt8_toNat w) (UInt8_toNat U128)) in hx.
  rewrite (to_eq _ _ e128) in hx.
  change (LE_le_inst1 Nat instLENat (UInt32_toNat (UInt8_toUInt32 w)) (UInt32_toNat L127)).
  rewrite (to_eq _ _ (UInt8_toNat_toUInt32 w)).
  rewrite (RootU32.lit 127) by RootU32.lit_bound.
  apply of_le in hx. apply to_le. cbn [nat_of_Nat] in hx |- *. lia.
Qed.
End ValAssemble1LeM.
Definition ValAssemble1Le_checked :
  forall (v_w : UInt8)
    (v_h : @LeanImport.Lean.eq ByteArray_utf8DecodeChar__q_FirstByte (ByteArray_utf8DecodeChar__q_parseFirstByte v_w) ByteArray_utf8DecodeChar__q_FirstByte_done)
    (v_c : Char),
  LeanImport.Lean.eq (ByteArray_utf8DecodeChar__q_assemble_UU2081_ v_w v_h) (Option_some_inst1 Char v_c) ->
  LE_le_inst1 UInt32 instLEUInt32 (Char_val v_c) ValAssemble1LeM.L127.
Proof.
  intros w h c e.
  exact (ValAssemble1LeM.tr _
    (fun z => match z with Option_some_inst1 _ d => LE_le_inst1 UInt32 instLEUInt32 (Char_val d) ValAssemble1LeM.L127 | _ => True end)
    _ _ e (ValAssemble1LeM.key w (_private_Init_Data_String_Decode0_ByteArray_utf8DecodeChar__q_helper_UU2085_ w h))).
Qed.
Register ValAssemble1Le_checked as lean._private_Init_Data_String_Decode0_ByteArray_utf8DecodeChar__q_val_assemble_UU2081__le.checked.
