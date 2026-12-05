(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* Lemmas for the checked replacements (patch 0009) in this directory whose
   statements compare UInt32 values with literals, loaded once, after RootNat.v
   and before the first of them (split.py, "@first").  The import unfolds a
   UInt32 literal [OfNat.ofNat n] to [n % 2 ^ 32] (UInt32.ofNat, BitVec.ofNat,
   Fin.Internal.ofNat) and a UInt32 [<] or [<=] to the Nat comparison of the
   [toNat]s (instLTUInt32, instLTBitVec, UInt32.toNat).  [mod_two32] removes
   the [% 2 ^ 32] of a literal below 2 ^ 32, [lit] the one of a literal
   written as a Lean numeral, [lt_of] reads [a < n] as a bound of [a.toNat];
   [lit_bound] proves the bound below 2 ^ 32, expanding [Nat.pow 2 32] to a
   product of 32 twos for lia (RootNat.norm would compute the unary
   [Nat.pow 2 32]).  The lemmas name only instLTUInt32 and UInt32.instOfNat,
   which the export lists before the first replacement that loads this file. *)
Module RootU32.
Import RootNat.
Abbreviation two32 := (nPow (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32))).
Lemma of_two32 : nat_of_Nat two32 = Nat.pow 2 32.
Proof. rewrite of_pow. reflexivity. Qed.
Ltac pow_lia :=
  rewrite ?of_two32, ?of_pow; cbn [nat_of_Nat]; repeat rewrite Nat.pow_succ_r'; rewrite ?Nat.pow_0_r; lia.
Lemma mod_two32 a : (nat_of_Nat a < Nat.pow 2 32)%nat -> nMod a two32 = a.
Proof. intros h. apply mod_small. rewrite of_two32. exact h. Qed.
Ltac norm_lit :=
  rewrite ?of_two32;
  repeat first [ rewrite ofnat_nat | rewrite of_add | rewrite of_double | progress cbn [nat_of_Nat] ].
(* the side condition of [mod_two32], [lit] and [lt_of] for a literal *)
Ltac lit_bound := norm_lit; pow_lia.
Lemma lit (k : Nat) : (nat_of_Nat k < Nat.pow 2 32)%nat ->
  UInt32_toNat (OfNat_ofNat_inst1 UInt32 k (UInt32_instOfNat k)) = k.
Proof. intros h. change (nMod k two32 = k). exact (mod_two32 k h). Qed.
Lemma lt_of (a : UInt32) (k : Nat) : (nat_of_Nat k < Nat.pow 2 32)%nat ->
  LT_lt_inst1 UInt32 instLTUInt32 a (OfNat_ofNat_inst1 UInt32 k (UInt32_instOfNat k)) ->
  (nat_of_Nat (UInt32_toNat a) < nat_of_Nat k)%nat.
Proof.
  intros hk H.
  change (LT_lt_inst1 Nat instLTNat (UInt32_toNat a)
    (UInt32_toNat (OfNat_ofNat_inst1 UInt32 k (UInt32_instOfNat k)))) in H.
  rewrite (lit k hk) in H. exact (of_le (Nat_succ (UInt32_toNat a)) k H).
Qed.
End RootU32.
