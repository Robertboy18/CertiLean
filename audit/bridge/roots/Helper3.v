(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement (patch 0009) for Lean's
   _private.Init.Data.String.Decode.0.ByteArray.utf8DecodeChar?.helper₃:
   for n < 8, (x &&& UInt8.ofNat (2 ^ n - 1)).toUInt32.toBitVec =
   (x.toBitVec.setWidth n).setWidth 32.  The import times out on Lean's
   proof, whose simp lemmas compute with 2 ^ 32.
   This proof follows it with the same Lean lemmas (BitVec.eq_of_toNat_eq,
   BitVec.toNat_setWidth, UInt8.toNat_toUInt32, UInt8.toNat_and,
   Nat.and_two_pow_sub_one_eq_mod) and removes the two [% 2 ^ m] by
   RootNat.mod_small, with the bounds 2 ^ n - 1 < 2 ^ n <= 2 ^ 8 and
   x % 2 ^ n < 2 ^ n <= 2 ^ 32 (Nat.sub_lt, Nat.mod_lt, Nat.two_pow_pos,
   Nat.pow_le_pow_right); 2 ^ 32 is never computed. *)
Module Helper3M.
Import RootNat.
Abbreviation to_eq := (RootEq.to_eq Nat).
Abbreviation two := (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)).
Lemma lt_le (a p q : Nat) : LT_lt_inst1 Nat instLTNat a p -> LE_le_inst1 Nat instLENat p q ->
  (nat_of_Nat a < nat_of_Nat q)%nat.
Proof.
  intros h1 h2. apply of_le in h1. apply of_le in h2.
  change (Datatypes.S (nat_of_Nat a) <= nat_of_Nat p)%nat in h1. lia.
Qed.
Lemma pow_le (n m : Nat) : (nat_of_Nat n <= nat_of_Nat m)%nat -> LE_le_inst1 Nat instLENat (nPow two n) (nPow two m).
Proof. intros h. apply Nat_pow_le_pow_right; [ exact Nat_zero_lt_two | apply to_le; exact h ]. Qed.
Lemma lhs (m : UInt8) :
  BitVec_toNat (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32)) (UInt32_toBitVec (UInt8_toUInt32 m)) = UInt8_toNat m.
Proof. exact (to_eq _ _ (UInt8_toNat_toUInt32 m)). Qed.
Lemma u8ofnat (k : Nat) : UInt8_toNat (UInt8_ofNat k) = nMod k (nPow two (OfNat_ofNat_inst1 Nat 8 (instOfNatNat 8))).
Proof. reflexivity. Qed.
End Helper3M.
Definition Helper3_checked :
  forall (v_x : UInt8), forall (v_n : Nat), @LT_lt_inst1 Nat instLTNat v_n (@OfNat_ofNat_inst1 Nat 8 (@instOfNatNat 8)) -> @LeanImport.Lean.eq (@BitVec (@OfNat_ofNat_inst1 Nat 32 (@instOfNatNat 32))) (@UInt32_toBitVec (@UInt8_toUInt32 (@HAnd_hAnd_inst7 UInt8 UInt8 UInt8 (@instHAndOfAndOp_inst1 UInt8 instAndOpUInt8) v_x (@UInt8_ofNat (@HSub_hSub_inst7 Nat Nat Nat (@instHSub_inst1 Nat instSubNat) (@HPow_hPow_inst7 Nat Nat Nat (@instHPow_inst3 Nat Nat (@instPowNat_inst1 Nat instNatPowNat)) (@OfNat_ofNat_inst1 Nat 2 (@instOfNatNat 2)) v_n) (@OfNat_ofNat_inst1 Nat 1 (@instOfNatNat 1))))))) (@BitVec_setWidth v_n (@OfNat_ofNat_inst1 Nat 32 (@instOfNatNat 32)) (@BitVec_setWidth (@OfNat_ofNat_inst1 Nat 8 (@instOfNatNat 8)) v_n (@UInt8_toBitVec v_x))).
Proof.
  intros x n hn.
  assert (hn' : (nat_of_Nat n < 8)%nat).
  { apply RootNat.of_le in hn. rewrite RootNat.ofnat_nat in hn. cbn [nat_of_Nat] in hn. lia. }
  apply BitVec_eq_of_toNat_eq.
  rewrite (Helper3M.to_eq _ _ (BitVec_toNat_setWidth _ _ _)).
  rewrite (Helper3M.to_eq _ _ (BitVec_toNat_setWidth _ _ _)).
  rewrite Helper3M.lhs, (Helper3M.to_eq _ _ (UInt8_toNat_and _ _)), Helper3M.u8ofnat.
  rewrite (RootNat.mod_small
             (HSub_hSub_inst7 Nat Nat Nat (instHSub_inst1 Nat instSubNat) (RootNat.nPow Helper3M.two n) (OfNat_ofNat_inst1 Nat 1 (instOfNatNat 1)))
             (RootNat.nPow Helper3M.two (OfNat_ofNat_inst1 Nat 8 (instOfNatNat 8)))).
  2:{ apply (Helper3M.lt_le _ (RootNat.nPow Helper3M.two n)).
      - apply Nat_sub_lt; [ exact (Nat_two_pow_pos n) | apply RootNat.to_le; RootNat.norm; lia ].
      - apply Helper3M.pow_le. rewrite RootNat.ofnat_nat. cbn [nat_of_Nat]. lia. }
  rewrite (Helper3M.to_eq _ _ (Nat_and_two_pow_sub_one_eq_mod _ _)).
  rewrite (RootNat.mod_small
             (RootNat.nMod (BitVec_toNat (OfNat_ofNat_inst1 Nat 8 (instOfNatNat 8)) (UInt8_toBitVec x)) (RootNat.nPow Helper3M.two n))
             (RootNat.nPow Helper3M.two (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32)))).
  2:{ apply (Helper3M.lt_le _ (RootNat.nPow Helper3M.two n)).
      - apply Nat_mod_lt. exact (Nat_two_pow_pos n).
      - apply Helper3M.pow_le. rewrite RootNat.ofnat_nat. cbn [nat_of_Nat]. lia. }
  exact (LeanImport.Lean.eq_refl _).
Qed.
Register Helper3_checked as lean._private_Init_Data_String_Decode0_ByteArray_utf8DecodeChar__q_helper_UU2083_.checked.
