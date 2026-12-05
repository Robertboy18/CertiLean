(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* Checked replacement (patch 0009) of
   LeanCodegen.CompCert.V318.Concrete.Memory.word_after_two_bytes
   (LeanCodegen/CompCert/V318/Concrete/Memory/Lemmas.lean), whose import times
   out at 30 s.  Lean's proof (natOfBytes_bytesOfNat, UInt32.toNat.inj, simp)
   converts [2 ^ 32] with 4294967296.  This proof applies
   UInt32.toNat.inj; the toNat of [UInt32.ofNat n] is [n % 2 ^ 32] and the
   toNat of [Word32.cast .i16 .unsigned bits] is [bits.toNat % 2 ^ 16] by
   definition (BitVec.setWidth at 16 and back at 32); natOfBytes_bytesOfNat
   gives [bits.toNat % 256 ^ 2], [256 ^ 2] and [2 ^ 16] are equal (by lia on
   Rocq's nat, as NatOfBytesBytesOfUInt32.v), and RootU32.mod_two32 removes the [% 2 ^ 32] with Lean's Nat.mod_lt;
   [2 ^ 32] is never computed. *)
Module WordAfterTwoBytesM.
Import RootNat.
Abbreviation to_eq := RootEq.to_eq.
Abbreviation PB := (nPow (OfNat_ofNat_inst1 Nat 256 (instOfNatNat 256)) (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2))).
Abbreviation PW := (nPow (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 16 (instOfNatNat 16))).
Lemma mod_bound (x m : Nat) : (0 < nat_of_Nat m)%nat -> (nat_of_Nat (nMod x m) < nat_of_Nat m)%nat.
Proof.
  intros h. pose proof (Nat_mod_lt x m (to_le (Nat_succ Nat_zero) m h)) as H.
  apply of_le in H. exact H.
Qed.
Lemma pw : nat_of_Nat PW = Nat.pow 2 16.
Proof. rewrite of_pow. reflexivity. Qed.
Lemma mod_eq (x : Nat) : nMod (nMod x PB) RootU32.two32 = nMod x PW.
Proof.
  assert (hp : PB = PW).
  { apply to_eq, Nat_le_antisymm; apply to_le;
    repeat first [ rewrite ofnat_nat | rewrite of_pow | progress cbn [nat_of_Nat] ];
    repeat rewrite Nat.pow_succ_r'; rewrite ?Nat.pow_0_r; lia. }
  rewrite hp. apply RootU32.mod_two32.
  pose proof (mod_bound x PW) as h. rewrite pw in h.
  assert (h2 : (0 < Nat.pow 2 16)%nat) by (apply Nat.neq_0_lt_0, Nat.pow_nonzero; lia).
  specialize (h h2).
  assert (h3 : (Nat.pow 2 16 <= Nat.pow 2 32)%nat) by (apply Nat.pow_le_mono_r; lia).
  lia.
Qed.
End WordAfterTwoBytesM.
Definition WordAfterTwoBytes_checked :
  forall (v_bits : UInt32), @LeanImport.Lean.eq UInt32 (UInt32_ofNat (LeanCodegen_CompCert_V318_Concrete_Memory_natOfBytes (LeanCodegen_CompCert_V318_Concrete_Memory_bytesOfNat (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (UInt32_toNat v_bits)))) (LeanCodegen_CompCert_V318_Concrete_Word32_cast LeanCodegen_CompCert_V318_Clight_IntSize_i16 LeanCodegen_CompCert_V318_Clight_Signedness_unsigned v_bits).
Proof.
  intros bits. apply UInt32_toNat_inj.
  change (LeanImport.Lean.eq (RootNat.nMod (LeanCodegen_CompCert_V318_Concrete_Memory_natOfBytes (LeanCodegen_CompCert_V318_Concrete_Memory_bytesOfNat (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (UInt32_toNat bits))) RootU32.two32) (RootNat.nMod (UInt32_toNat bits) WordAfterTwoBytesM.PW)).
  rewrite (WordAfterTwoBytesM.to_eq _ _ _ (LeanCodegen_CompCert_V318_Concrete_Memory_natOfBytes_bytesOfNat _ _)).
  rewrite WordAfterTwoBytesM.mod_eq. exact (LeanImport.Lean.eq_refl _).
Qed.
Register WordAfterTwoBytes_checked as lean.LeanCodegen_CompCert_V318_Concrete_Memory_word_after_two_bytes.checked.
