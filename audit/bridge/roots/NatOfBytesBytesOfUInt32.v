(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* Checked replacement (patch 0009) of
   LeanCodegen.CompCert.V318.Concrete.Memory.natOfBytes_bytesOfUInt32
   (LeanCodegen/CompCert/V318/Concrete/Memory/Basic.lean), whose import times
   out at 30 s.  Lean's proof is [natOfBytes_bytesOfNat_of_lt 4 v.toNat
   v.toNat_lt]: it uses [UInt32.toNat_lt v], of type [v.toNat < 2 ^ 32], at
   the type [v.toNat < 256 ^ 4], which Lean's kernel converts with GMP and
   Rocq through the unary [Nat.pow].  This proof is the same term with that
   bound transported along [pow32 : 2 ^ 32 = 256 ^ 4], proved in nat by lia
   on the two products (RootNat.v). *)
Module NatOfBytes32M.
Import RootNat.
Lemma pow32 :
  @LeanImport.Lean.eq Nat (nPow (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32)))
    (nPow (OfNat_ofNat_inst1 Nat 256 (instOfNatNat 256)) (OfNat_ofNat_inst1 Nat 4 (instOfNatNat 4))).
Proof.
  apply Nat_le_antisymm; apply to_le;
  repeat first [ rewrite ofnat_nat | rewrite of_pow | progress cbn [nat_of_Nat] ];
  repeat rewrite Nat.pow_succ_r'; rewrite ?Nat.pow_0_r; lia.
Qed.
Lemma bound (v : UInt32) :
  LT_lt_inst1 Nat instLTNat (UInt32_toNat v)
    (nPow (OfNat_ofNat_inst1 Nat 256 (instOfNatNat 256)) (OfNat_ofNat_inst1 Nat 4 (instOfNatNat 4))).
Proof.
  exact (match pow32 in LeanImport.Lean.eq _ z return LT_lt_inst1 Nat instLTNat (UInt32_toNat v) z with
         | LeanImport.Lean.eq_refl _ => UInt32_toNat_lt_checked v end).
Qed.
End NatOfBytes32M.
Definition NatOfBytesBytesOfUInt32_checked :
  forall (v_value : UInt32), @LeanImport.Lean.eq Nat (@LeanCodegen_CompCert_V318_Concrete_Memory_natOfBytes (@LeanCodegen_CompCert_V318_Concrete_Memory_bytesOfNat (@OfNat_ofNat_inst1 Nat 4 (@instOfNatNat 4)) (@UInt32_toNat v_value))) (@UInt32_toNat v_value).
Proof.
  intros v.
  exact (@LeanCodegen_CompCert_V318_Concrete_Memory_natOfBytes_bytesOfNat_of_lt
           (@OfNat_ofNat_inst1 Nat 4 (@instOfNatNat 4)) (@UInt32_toNat v) (NatOfBytes32M.bound v)).
Qed.
Register NatOfBytesBytesOfUInt32_checked as lean.LeanCodegen_CompCert_V318_Concrete_Memory_natOfBytes_bytesOfUInt32.checked.
