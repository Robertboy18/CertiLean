(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement of LeanCodegen.CompCert.V318.Concrete.Runtime.boxLiteralArgumentCast._proof_1_1, the
   `by omega` of boxLiteralArgumentCast (LeanCodegen/Simulation/Concrete/Let/BoxedScalar.lean): for every index,
   index < 2 ^ 31 and not index < 2 ^ 63 give False.  The import of check_sound's closure
   stops on this theorem with "Timed out (Lean Line
   Timeout)": omega's proof decides its constraints with the literals 2 ^ 31 and 2 ^ 63, which the import's unary
   Nat does not compute in time.  This proof never computes either power: 2 ^ 31 <= 2 ^ 63 is Nat.pow_le_pow_right
   at 0 < 2 and 31 <= 63, and Nat.lt_of_lt_of_le turns index < 2 ^ 31 into index < 2 ^ 63.  No premise is added. *)
Definition BoxLiteralArgumentCastProof11_checked :
  (forall (v_index : Nat), (forall (v_fit : (@LT_lt_inst1 Nat instLTNat v_index (@HPow_hPow_inst7 Nat Nat Nat (@instHPow_inst3 Nat Nat (@instPowNat_inst1 Nat instNatPowNat)) (@OfNat_ofNat_inst1 Nat 2%Nat (@instOfNatNat 2%Nat)) (@OfNat_ofNat_inst1 Nat 31%Nat (@instOfNatNat 31%Nat))))), (forall (v_a____at____internal0_LeanCodegen_Simulation_Concrete_Let_BoxedScalar220318182__hygCtx__hyg72 : (@Not (@LT_lt_inst1 Nat instLTNat v_index (@HPow_hPow_inst7 Nat Nat Nat (@instHPow_inst3 Nat Nat (@instPowNat_inst1 Nat instNatPowNat)) (@OfNat_ofNat_inst1 Nat 2%Nat (@instOfNatNat 2%Nat)) (@OfNat_ofNat_inst1 Nat 63%Nat (@instOfNatNat 63%Nat)))))), False))).
Proof.
  intros v_index v_fit v_a.
  exact (v_a (@Nat_lt_of_lt_of_le v_index (@HPow_hPow_inst7 Nat Nat Nat (@instHPow_inst3 Nat Nat (@instPowNat_inst1 Nat instNatPowNat)) (@OfNat_ofNat_inst1 Nat 2%Nat (@instOfNatNat 2%Nat)) (@OfNat_ofNat_inst1 Nat 31%Nat (@instOfNatNat 31%Nat))) (@HPow_hPow_inst7 Nat Nat Nat (@instHPow_inst3 Nat Nat (@instPowNat_inst1 Nat instNatPowNat)) (@OfNat_ofNat_inst1 Nat 2%Nat (@instOfNatNat 2%Nat)) (@OfNat_ofNat_inst1 Nat 63%Nat (@instOfNatNat 63%Nat))) v_fit
    (@Nat_pow_le_pow_right (@OfNat_ofNat_inst1 Nat 2%Nat (@instOfNatNat 2%Nat)) Nat_zero_lt_two (@OfNat_ofNat_inst1 Nat 31%Nat (@instOfNatNat 31%Nat)) (@OfNat_ofNat_inst1 Nat 63%Nat (@instOfNatNat 63%Nat)) (@Nat_le_of_ble_eq_true (@OfNat_ofNat_inst1 Nat 31%Nat (@instOfNatNat 31%Nat)) (@OfNat_ofNat_inst1 Nat 63%Nat (@instOfNatNat 63%Nat)) (LeanImport.Lean.eq_refl _))))).
Qed.
Register BoxLiteralArgumentCastProof11_checked as lean.LeanCodegen_CompCert_V318_Concrete_Runtime_boxLiteralArgumentCast__proof_1_1.checked.
