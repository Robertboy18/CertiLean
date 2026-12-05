(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement of LeanCodegen.EmitC.RuntimeRefinement.emittedNatLiteralClightExpr_lp64
   (LeanCodegen/ToClight/Literal.lean), for every context whose target is LP64 and every value below 2 ^ 63:
   emittedNatLiteralClightExpr context value is constInt (UInt32.ofNat value) (intType signed) if value < 2 ^ 31,
   and constLong (UInt64.ofNat value) (long signed noAttr) otherwise.  The import of check_sound's
   closure stops on this theorem with "Stack overflow":
   Lean's simp proof computes with 2 ^ 31 and 2 ^ 63, which the kernel's unary Nat arithmetic does not finish.
   This proof never computes either power.  It replaces context.target by TargetModel.lp64 (targetEq), reads
   fitsSignedDecimal at the LP64 widths 32, 64 and 64 as the decisions of value < 2 ^ 31 and value < 2 ^ 63 (by
   conversion: only 32 - 1 and 64 - 1 are computed), and then destructs those two decisions; both sides of the
   equation reduce in each case, and the case value >= 2 ^ 63 contradicts fit.  No premise is added. *)
Definition EmittedNatLiteralClightExprLp64_checked :
  (forall (v_context : LeanCodegen_EmitC_ToClight_Context), (forall (v_value : Nat), (forall (v_targetEq : (@LeanImport.Lean.eq LeanCodegen_EmitC_Surface_TargetModel (@LeanCodegen_EmitC_ToClight_Context_target v_context) LeanCodegen_EmitC_Surface_TargetModel_lp64)), (forall (v_fit : (@LT_lt_inst1 Nat instLTNat v_value (@HPow_hPow_inst7 Nat Nat Nat (@instHPow_inst3 Nat Nat (@instPowNat_inst1 Nat instNatPowNat)) (@OfNat_ofNat_inst1 Nat 2%Nat (@instOfNatNat 2%Nat)) (@OfNat_ofNat_inst1 Nat 63%Nat (@instOfNatNat 63%Nat))))), (@LeanImport.Lean.eq LeanCodegen_CompCert_V318_Clight_Expr (@LeanCodegen_EmitC_RuntimeRefinement_emittedNatLiteralClightExpr v_context v_value) (@ite LeanCodegen_CompCert_V318_Clight_Expr (@LT_lt_inst1 Nat instLTNat v_value (@HPow_hPow_inst7 Nat Nat Nat (@instHPow_inst3 Nat Nat (@instPowNat_inst1 Nat instNatPowNat)) (@OfNat_ofNat_inst1 Nat 2%Nat (@instOfNatNat 2%Nat)) (@OfNat_ofNat_inst1 Nat 31%Nat (@instOfNatNat 31%Nat)))) (@Nat_decLt v_value (@HPow_hPow_inst7 Nat Nat Nat (@instHPow_inst3 Nat Nat (@instPowNat_inst1 Nat instNatPowNat)) (@OfNat_ofNat_inst1 Nat 2%Nat (@instOfNatNat 2%Nat)) (@OfNat_ofNat_inst1 Nat 31%Nat (@instOfNatNat 31%Nat)))) (@LeanCodegen_CompCert_V318_Clight_Expr_constInt (@UInt32_ofNat v_value) (@LeanCodegen_EmitC_ToClight_intType LeanCodegen_EmitC_Surface_Signedness_signed)) (@LeanCodegen_CompCert_V318_Clight_Expr_constLong (@UInt64_ofNat v_value) (@LeanCodegen_CompCert_V318_Clight_CType_long LeanCodegen_CompCert_V318_Clight_Signedness_signed LeanCodegen_CompCert_V318_Clight_noAttr)))))))).
Proof.
  intros v_context v_value v_targetEq v_fit.
  unfold LeanCodegen_EmitC_RuntimeRefinement_emittedNatLiteralClightExpr.
  assert (tS : @LeanImport.Lean.eq LeanCodegen_EmitC_Surface_TargetModel LeanCodegen_EmitC_Surface_TargetModel_lp64
      (@LeanCodegen_EmitC_ToClight_Context_target v_context))
    by exact (match v_targetEq in LeanImport.Lean.eq _ z
                return @LeanImport.Lean.eq LeanCodegen_EmitC_Surface_TargetModel z (@LeanCodegen_EmitC_ToClight_Context_target v_context)
              with LeanImport.Lean.eq_refl _ => LeanImport.Lean.eq_refl _ end).
  clear v_targetEq. revert tS.
  generalize (@LeanCodegen_EmitC_ToClight_Context_target v_context) as t. intros t tS. destruct tS.
  unfold LeanCodegen_EmitC_Surface_integerLiteralType.
  change (@LeanCodegen_EmitC_Surface_fitsSignedDecimal (@LeanCodegen_EmitC_Surface_IntegerModel_intBits (@LeanCodegen_EmitC_Surface_TargetModel_integers LeanCodegen_EmitC_Surface_TargetModel_lp64)) v_value) with (@Decidable_decide (@LT_lt_inst1 Nat instLTNat v_value (@HPow_hPow_inst7 Nat Nat Nat (@instHPow_inst3 Nat Nat (@instPowNat_inst1 Nat instNatPowNat)) (@OfNat_ofNat_inst1 Nat 2%Nat (@instOfNatNat 2%Nat)) (@OfNat_ofNat_inst1 Nat 31%Nat (@instOfNatNat 31%Nat)))) (@Nat_decLt v_value (@HPow_hPow_inst7 Nat Nat Nat (@instHPow_inst3 Nat Nat (@instPowNat_inst1 Nat instNatPowNat)) (@OfNat_ofNat_inst1 Nat 2%Nat (@instOfNatNat 2%Nat)) (@OfNat_ofNat_inst1 Nat 31%Nat (@instOfNatNat 31%Nat))))).
  change (@LeanCodegen_EmitC_Surface_fitsSignedDecimal (@LeanCodegen_EmitC_Surface_IntegerModel_longBits (@LeanCodegen_EmitC_Surface_TargetModel_integers LeanCodegen_EmitC_Surface_TargetModel_lp64)) v_value) with (@Decidable_decide (@LT_lt_inst1 Nat instLTNat v_value (@HPow_hPow_inst7 Nat Nat Nat (@instHPow_inst3 Nat Nat (@instPowNat_inst1 Nat instNatPowNat)) (@OfNat_ofNat_inst1 Nat 2%Nat (@instOfNatNat 2%Nat)) (@OfNat_ofNat_inst1 Nat 63%Nat (@instOfNatNat 63%Nat)))) (@Nat_decLt v_value (@HPow_hPow_inst7 Nat Nat Nat (@instHPow_inst3 Nat Nat (@instPowNat_inst1 Nat instNatPowNat)) (@OfNat_ofNat_inst1 Nat 2%Nat (@instOfNatNat 2%Nat)) (@OfNat_ofNat_inst1 Nat 63%Nat (@instOfNatNat 63%Nat))))).
  change (@LeanCodegen_EmitC_Surface_fitsSignedDecimal (@LeanCodegen_EmitC_Surface_IntegerModel_longLongBits (@LeanCodegen_EmitC_Surface_TargetModel_integers LeanCodegen_EmitC_Surface_TargetModel_lp64)) v_value) with (@Decidable_decide (@LT_lt_inst1 Nat instLTNat v_value (@HPow_hPow_inst7 Nat Nat Nat (@instHPow_inst3 Nat Nat (@instPowNat_inst1 Nat instNatPowNat)) (@OfNat_ofNat_inst1 Nat 2%Nat (@instOfNatNat 2%Nat)) (@OfNat_ofNat_inst1 Nat 63%Nat (@instOfNatNat 63%Nat)))) (@Nat_decLt v_value (@HPow_hPow_inst7 Nat Nat Nat (@instHPow_inst3 Nat Nat (@instPowNat_inst1 Nat instNatPowNat)) (@OfNat_ofNat_inst1 Nat 2%Nat (@instOfNatNat 2%Nat)) (@OfNat_ofNat_inst1 Nat 63%Nat (@instOfNatNat 63%Nat))))).
  destruct (@Nat_decLt v_value (@HPow_hPow_inst7 Nat Nat Nat (@instHPow_inst3 Nat Nat (@instPowNat_inst1 Nat instNatPowNat)) (@OfNat_ofNat_inst1 Nat 2%Nat (@instOfNatNat 2%Nat)) (@OfNat_ofNat_inst1 Nat 31%Nat (@instOfNatNat 31%Nat)))) as [b r]; destruct b; [ | exact (LeanImport.Lean.eq_refl _) ].
  destruct (@Nat_decLt v_value (@HPow_hPow_inst7 Nat Nat Nat (@instHPow_inst3 Nat Nat (@instPowNat_inst1 Nat instNatPowNat)) (@OfNat_ofNat_inst1 Nat 2%Nat (@instOfNatNat 2%Nat)) (@OfNat_ofNat_inst1 Nat 63%Nat (@instOfNatNat 63%Nat)))) as [b' r']; destruct b'; [ | exact (LeanImport.Lean.eq_refl _) ].
  cut Logic.False; [ intros [] | exact (match r' v_fit return Logic.False with end) ].
Qed.
Register EmittedNatLiteralClightExprLp64_checked as lean.LeanCodegen_EmitC_RuntimeRefinement_emittedNatLiteralClightExpr_lp64.checked.
