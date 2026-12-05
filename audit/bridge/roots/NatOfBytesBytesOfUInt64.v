(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* Checked replacement (patch 0009) of
   LeanCodegen.CompCert.V318.Concrete.Memory.natOfBytes_bytesOfUInt64
   (LeanCodegen/CompCert/V318/Concrete/Memory/Basic.lean), whose import times
   out at 30 s.  Lean's proof is [natOfBytes_bytesOfNat_of_lt 8 v.toNat
   v.toNat_lt]: it uses [UInt64.toNat_lt v], of type [v.toNat < 2 ^ 64], at
   the type [v.toNat < 256 ^ 8], which Lean's kernel converts with GMP and
   Rocq through the unary [Nat.pow].  This proof is the same term with that
   bound transported along [pow64 : 2 ^ 64 = 256 ^ 8], proved in nat by lia
   on the two products (RootNat.v). *)
Module NatOfBytesM.
Import RootNat.
Lemma pow64 :
  @LeanImport.Lean.eq Nat (nPow (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64)))
    (nPow (OfNat_ofNat_inst1 Nat 256 (instOfNatNat 256)) (OfNat_ofNat_inst1 Nat 8 (instOfNatNat 8))).
Proof.
  apply Nat_le_antisymm; apply to_le;
  repeat first [ rewrite ofnat_nat | rewrite of_pow | progress cbn [nat_of_Nat] ];
  repeat rewrite Nat.pow_succ_r'; rewrite ?Nat.pow_0_r; lia.
Qed.
Lemma bound (v : UInt64) :
  LT_lt_inst1 Nat instLTNat (UInt64_toNat v)
    (nPow (OfNat_ofNat_inst1 Nat 256 (instOfNatNat 256)) (OfNat_ofNat_inst1 Nat 8 (instOfNatNat 8))).
Proof.
  exact (match pow64 in LeanImport.Lean.eq _ z return LT_lt_inst1 Nat instLTNat (UInt64_toNat v) z with
         | LeanImport.Lean.eq_refl _ => UInt64_toNat_lt_checked v end).
Qed.
End NatOfBytesM.
Definition NatOfBytesBytesOfUInt64_checked :
  forall (v_value : UInt64), @LeanImport.Lean.eq Nat (@LeanCodegen_CompCert_V318_Concrete_Memory_natOfBytes (@LeanCodegen_CompCert_V318_Concrete_Memory_bytesOfNat (@OfNat_ofNat_inst1 Nat 8 (@instOfNatNat 8)) (@UInt64_toNat v_value))) (@UInt64_toNat v_value).
Proof.
  intros v.
  exact (@LeanCodegen_CompCert_V318_Concrete_Memory_natOfBytes_bytesOfNat_of_lt
           (@OfNat_ofNat_inst1 Nat 8 (@instOfNatNat 8)) (@UInt64_toNat v) (NatOfBytesM.bound v)).
Qed.
Register NatOfBytesBytesOfUInt64_checked as lean.LeanCodegen_CompCert_V318_Concrete_Memory_natOfBytes_bytesOfUInt64.checked.
