(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement for LeanCodegen's private taggedWord_toNat_ofNat
   (LeanCodegen/Simulation/Concrete/Let/Nat.lean): taggedWord (UInt32.ofNat value).toNat = taggedWord value for
   every value : Nat with value < UInt32.size. Lean's proof (simpa [UInt32.size], then simp [taggedWord,
   Nat.mod_eq_of_lt fit]) rewrites (UInt32.ofNat value).toNat with UInt32.toNat_ofNat' to value % 2 ^ 32 and closes
   that with Nat.mod_eq_of_lt at the literal 4294967296, so the kernel compares 2 ^ 32 with the literal, which the
   import's unary Nat does not do: the import of check_sound's closure stops on this theorem with "Stack
   overflow." This proof rewrites the argument of taggedWord with the same two lemmas, UInt32.toNat_ofNat' and
   Nat.mod_eq_of_lt, at the modulus 2 ^ 32, whose bound value < 2 ^ 32 is UInt32_ofNatLT_bound (UIntBounds.v, which
   run.sh loads first) of the premise range; taggedWord is not unfolded. No premise is added. *)
Definition TaggedWordToNatOfNat_checked :
  forall value : Nat, LT_lt_inst1 Nat instLTNat value UInt32_size ->
    LeanImport.Lean.eq (LeanCodegen_CompCert_V318_Concrete_Runtime_taggedWord (UInt32_toNat (UInt32_ofNat value)))
      (LeanCodegen_CompCert_V318_Concrete_Runtime_taggedWord value) :=
  fun value range => congrArg Nat UInt64 (UInt32_toNat (UInt32_ofNat value)) value
    LeanCodegen_CompCert_V318_Concrete_Runtime_taggedWord
    (Eq_trans Nat (UInt32_toNat (UInt32_ofNat value))
       (HMod_hMod_inst7 Nat Nat Nat (instHMod_inst1 Nat Nat_instMod) value
          (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
             (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32)))) value
       (UInt32_toNat_ofNat' value)
       (Nat_mod_eq_of_lt value
          (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
             (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32)))
          (UInt32_ofNatLT_bound value range))).
Register TaggedWordToNatOfNat_checked as lean._private_LeanCodegen_Simulation_Concrete_Let_Nat0_LeanCodegen_CompCert_V318_Concrete_Runtime_taggedWord_toNat_ofNat.checked.
