(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The kept statements of a removed checked replacement of the same name, which no longer applies
   because LeanCodegen.EmitC.Direct.ofImpureType? is defined by Correspondence.SupportedType.ofExpr? (the UTF-8
   bytes of the type's name): its proofs named seven roots of the old ofImpureType?.match_1 that roots/gen_sparse.py
   no longer writes.  Every statement of Module ScalarImpE and the Definition ScalarImpureTypeOfOfImpureType_checked
   is the old text word for word (to_eq, ok_inv, canonE_X and the Definition with their old proofs too); canon_X and
   inv_X are proved again over the current closure, by Lean's own lemma
   LeanCodegen.EmitC.Correspondence.SupportedType.ofExpr?_eq_some_iff (ofExpr? e = some t <-> t.expr = e), with no
   generated match root and no string decision computed:
   - canon_X: ofImpureType? at the ImpureType constant of X unfolds to its match on ofExpr? of that constant, which
     ofExpr?_eq_some_iff (right to left, at t.expr = e by eq_refl) rewrites to some of X's supported type; the match
     then reduces;
   - inv_X: for every t, ofImpureType? t unfolds to its match on ofExpr? t, which is destructed: at none and at each
     supported type other than X's the match reduces to a value other than some of X's C type (discriminate), and at
     X's, ofExpr?_eq_some_iff (left to right) gives X.expr = t, and X.expr is the ImpureType constant of X.
   This file is no import replacement: it has no Register line, so Lean's own proof of
   LeanCodegen.CompCert.V318.Concrete.Runtime.scalarImpureType_of_ofImpureType is imported, and the Definition
   below states that theorem's type.  roots/lists.sh
   keeps the old pair of `plain`, so the chain's import (split.py) loads this file just before the theorem's line, past
   S110's imports, where every constant named here is declared; its statements are then checked in Error Mode Fail.
   No premise is added. *)
Module ScalarImpE.

Abbreviation to_eq := RootEq.to_eq.

Lemma canon_uint8 : @LeanImport.Lean.eq (@Option_inst1 LeanCodegen_EmitC_Direct_SType) (@LeanCodegen_EmitC_Direct_ofImpureType__q Lean_Compiler_LCNF_ImpureType_uint8) (@Option_some_inst1 LeanCodegen_EmitC_Direct_SType LeanCodegen_EmitC_Surface_CType_uint8).
Proof.
  unfold LeanCodegen_EmitC_Direct_ofImpureType__q.
  rewrite (to_eq _ _ _ (@Iff_mpr _ _ (@LeanCodegen_EmitC_Correspondence_SupportedType_ofExpr__q_eq_some_iff Lean_Compiler_LCNF_ImpureType_uint8 LeanCodegen_EmitC_Correspondence_SupportedType_uint8)
    (@LeanImport.Lean.eq_refl _ _))).
  exact (@LeanImport.Lean.eq_refl _ _).
Qed.

Lemma canon_uint16 : @LeanImport.Lean.eq (@Option_inst1 LeanCodegen_EmitC_Direct_SType) (@LeanCodegen_EmitC_Direct_ofImpureType__q Lean_Compiler_LCNF_ImpureType_uint16) (@Option_some_inst1 LeanCodegen_EmitC_Direct_SType LeanCodegen_EmitC_Surface_CType_uint16).
Proof.
  unfold LeanCodegen_EmitC_Direct_ofImpureType__q.
  rewrite (to_eq _ _ _ (@Iff_mpr _ _ (@LeanCodegen_EmitC_Correspondence_SupportedType_ofExpr__q_eq_some_iff Lean_Compiler_LCNF_ImpureType_uint16 LeanCodegen_EmitC_Correspondence_SupportedType_uint16)
    (@LeanImport.Lean.eq_refl _ _))).
  exact (@LeanImport.Lean.eq_refl _ _).
Qed.

Lemma canon_uint32 : @LeanImport.Lean.eq (@Option_inst1 LeanCodegen_EmitC_Direct_SType) (@LeanCodegen_EmitC_Direct_ofImpureType__q Lean_Compiler_LCNF_ImpureType_uint32) (@Option_some_inst1 LeanCodegen_EmitC_Direct_SType LeanCodegen_EmitC_Surface_CType_uint32).
Proof.
  unfold LeanCodegen_EmitC_Direct_ofImpureType__q.
  rewrite (to_eq _ _ _ (@Iff_mpr _ _ (@LeanCodegen_EmitC_Correspondence_SupportedType_ofExpr__q_eq_some_iff Lean_Compiler_LCNF_ImpureType_uint32 LeanCodegen_EmitC_Correspondence_SupportedType_uint32)
    (@LeanImport.Lean.eq_refl _ _))).
  exact (@LeanImport.Lean.eq_refl _ _).
Qed.

Lemma canon_uint64 : @LeanImport.Lean.eq (@Option_inst1 LeanCodegen_EmitC_Direct_SType) (@LeanCodegen_EmitC_Direct_ofImpureType__q Lean_Compiler_LCNF_ImpureType_uint64) (@Option_some_inst1 LeanCodegen_EmitC_Direct_SType LeanCodegen_EmitC_Surface_CType_uint64).
Proof.
  unfold LeanCodegen_EmitC_Direct_ofImpureType__q.
  rewrite (to_eq _ _ _ (@Iff_mpr _ _ (@LeanCodegen_EmitC_Correspondence_SupportedType_ofExpr__q_eq_some_iff Lean_Compiler_LCNF_ImpureType_uint64 LeanCodegen_EmitC_Correspondence_SupportedType_uint64)
    (@LeanImport.Lean.eq_refl _ _))).
  exact (@LeanImport.Lean.eq_refl _ _).
Qed.

Lemma canon_usize : @LeanImport.Lean.eq (@Option_inst1 LeanCodegen_EmitC_Direct_SType) (@LeanCodegen_EmitC_Direct_ofImpureType__q Lean_Compiler_LCNF_ImpureType_usize) (@Option_some_inst1 LeanCodegen_EmitC_Direct_SType LeanCodegen_EmitC_Surface_CType_size).
Proof.
  unfold LeanCodegen_EmitC_Direct_ofImpureType__q.
  rewrite (to_eq _ _ _ (@Iff_mpr _ _ (@LeanCodegen_EmitC_Correspondence_SupportedType_ofExpr__q_eq_some_iff Lean_Compiler_LCNF_ImpureType_usize LeanCodegen_EmitC_Correspondence_SupportedType_usize)
    (@LeanImport.Lean.eq_refl _ _))).
  exact (@LeanImport.Lean.eq_refl _ _).
Qed.

Lemma canon_floatBits : @LeanImport.Lean.eq (@Option_inst1 LeanCodegen_EmitC_Direct_SType) (@LeanCodegen_EmitC_Direct_ofImpureType__q Lean_Compiler_LCNF_ImpureType_float) (@Option_some_inst1 LeanCodegen_EmitC_Direct_SType LeanCodegen_EmitC_Surface_CType_float64).
Proof.
  unfold LeanCodegen_EmitC_Direct_ofImpureType__q.
  rewrite (to_eq _ _ _ (@Iff_mpr _ _ (@LeanCodegen_EmitC_Correspondence_SupportedType_ofExpr__q_eq_some_iff Lean_Compiler_LCNF_ImpureType_float LeanCodegen_EmitC_Correspondence_SupportedType_float)
    (@LeanImport.Lean.eq_refl _ _))).
  exact (@LeanImport.Lean.eq_refl _ _).
Qed.

Lemma canon_float32Bits : @LeanImport.Lean.eq (@Option_inst1 LeanCodegen_EmitC_Direct_SType) (@LeanCodegen_EmitC_Direct_ofImpureType__q Lean_Compiler_LCNF_ImpureType_float32) (@Option_some_inst1 LeanCodegen_EmitC_Direct_SType LeanCodegen_EmitC_Surface_CType_float32).
Proof.
  unfold LeanCodegen_EmitC_Direct_ofImpureType__q.
  rewrite (to_eq _ _ _ (@Iff_mpr _ _ (@LeanCodegen_EmitC_Correspondence_SupportedType_ofExpr__q_eq_some_iff Lean_Compiler_LCNF_ImpureType_float32 LeanCodegen_EmitC_Correspondence_SupportedType_float32)
    (@LeanImport.Lean.eq_refl _ _))).
  exact (@LeanImport.Lean.eq_refl _ _).
Qed.

Lemma ok_inv (t : Lean_Expr) (S : LeanCodegen_EmitC_Direct_SType) :
  @Logic.eq (@LeanCodegen_EmitC_Direct_EmitResult LeanCodegen_EmitC_Direct_SType) (@LeanCodegen_EmitC_Direct_ofImpureType t) (@Except_ok_inst3 LeanCodegen_EmitC_Direct_Error LeanCodegen_EmitC_Direct_SType S) ->
  @Logic.eq (@Option_inst1 LeanCodegen_EmitC_Direct_SType) (@LeanCodegen_EmitC_Direct_ofImpureType__q t) (@Option_some_inst1 LeanCodegen_EmitC_Direct_SType S).
Proof.
  unfold LeanCodegen_EmitC_Direct_ofImpureType.
  destruct (@LeanCodegen_EmitC_Direct_ofImpureType__q t) as [ | r ];
    [ intros E; discriminate E | intros E; injection E as Er; rewrite Er; reflexivity ].
Qed.

Lemma canonE_uint8 (v : _) : @Logic.eq (@LeanCodegen_EmitC_Direct_EmitResult LeanCodegen_EmitC_Direct_SType) (@LeanCodegen_EmitC_Direct_ofImpureType (@LeanCodegen_Runtime_Scalar_impureType (@LeanCodegen_Runtime_Scalar_uint8 v))) (@Except_ok_inst3 LeanCodegen_EmitC_Direct_Error LeanCodegen_EmitC_Direct_SType LeanCodegen_EmitC_Surface_CType_uint8).
Proof.
  change (@LeanCodegen_Runtime_Scalar_impureType (@LeanCodegen_Runtime_Scalar_uint8 v)) with Lean_Compiler_LCNF_ImpureType_uint8.
  unfold LeanCodegen_EmitC_Direct_ofImpureType.
  rewrite (to_eq _ _ _ canon_uint8).
  reflexivity.
Qed.

Lemma canonE_uint16 (v : _) : @Logic.eq (@LeanCodegen_EmitC_Direct_EmitResult LeanCodegen_EmitC_Direct_SType) (@LeanCodegen_EmitC_Direct_ofImpureType (@LeanCodegen_Runtime_Scalar_impureType (@LeanCodegen_Runtime_Scalar_uint16 v))) (@Except_ok_inst3 LeanCodegen_EmitC_Direct_Error LeanCodegen_EmitC_Direct_SType LeanCodegen_EmitC_Surface_CType_uint16).
Proof.
  change (@LeanCodegen_Runtime_Scalar_impureType (@LeanCodegen_Runtime_Scalar_uint16 v)) with Lean_Compiler_LCNF_ImpureType_uint16.
  unfold LeanCodegen_EmitC_Direct_ofImpureType.
  rewrite (to_eq _ _ _ canon_uint16).
  reflexivity.
Qed.

Lemma canonE_uint32 (v : _) : @Logic.eq (@LeanCodegen_EmitC_Direct_EmitResult LeanCodegen_EmitC_Direct_SType) (@LeanCodegen_EmitC_Direct_ofImpureType (@LeanCodegen_Runtime_Scalar_impureType (@LeanCodegen_Runtime_Scalar_uint32 v))) (@Except_ok_inst3 LeanCodegen_EmitC_Direct_Error LeanCodegen_EmitC_Direct_SType LeanCodegen_EmitC_Surface_CType_uint32).
Proof.
  change (@LeanCodegen_Runtime_Scalar_impureType (@LeanCodegen_Runtime_Scalar_uint32 v)) with Lean_Compiler_LCNF_ImpureType_uint32.
  unfold LeanCodegen_EmitC_Direct_ofImpureType.
  rewrite (to_eq _ _ _ canon_uint32).
  reflexivity.
Qed.

Lemma canonE_uint64 (v : _) : @Logic.eq (@LeanCodegen_EmitC_Direct_EmitResult LeanCodegen_EmitC_Direct_SType) (@LeanCodegen_EmitC_Direct_ofImpureType (@LeanCodegen_Runtime_Scalar_impureType (@LeanCodegen_Runtime_Scalar_uint64 v))) (@Except_ok_inst3 LeanCodegen_EmitC_Direct_Error LeanCodegen_EmitC_Direct_SType LeanCodegen_EmitC_Surface_CType_uint64).
Proof.
  change (@LeanCodegen_Runtime_Scalar_impureType (@LeanCodegen_Runtime_Scalar_uint64 v)) with Lean_Compiler_LCNF_ImpureType_uint64.
  unfold LeanCodegen_EmitC_Direct_ofImpureType.
  rewrite (to_eq _ _ _ canon_uint64).
  reflexivity.
Qed.

Lemma canonE_usize (v : _) : @Logic.eq (@LeanCodegen_EmitC_Direct_EmitResult LeanCodegen_EmitC_Direct_SType) (@LeanCodegen_EmitC_Direct_ofImpureType (@LeanCodegen_Runtime_Scalar_impureType (@LeanCodegen_Runtime_Scalar_usize v))) (@Except_ok_inst3 LeanCodegen_EmitC_Direct_Error LeanCodegen_EmitC_Direct_SType LeanCodegen_EmitC_Surface_CType_size).
Proof.
  change (@LeanCodegen_Runtime_Scalar_impureType (@LeanCodegen_Runtime_Scalar_usize v)) with Lean_Compiler_LCNF_ImpureType_usize.
  unfold LeanCodegen_EmitC_Direct_ofImpureType.
  rewrite (to_eq _ _ _ canon_usize).
  reflexivity.
Qed.

Lemma canonE_floatBits (v : _) : @Logic.eq (@LeanCodegen_EmitC_Direct_EmitResult LeanCodegen_EmitC_Direct_SType) (@LeanCodegen_EmitC_Direct_ofImpureType (@LeanCodegen_Runtime_Scalar_impureType (@LeanCodegen_Runtime_Scalar_floatBits v))) (@Except_ok_inst3 LeanCodegen_EmitC_Direct_Error LeanCodegen_EmitC_Direct_SType LeanCodegen_EmitC_Surface_CType_float64).
Proof.
  change (@LeanCodegen_Runtime_Scalar_impureType (@LeanCodegen_Runtime_Scalar_floatBits v)) with Lean_Compiler_LCNF_ImpureType_float.
  unfold LeanCodegen_EmitC_Direct_ofImpureType.
  rewrite (to_eq _ _ _ canon_floatBits).
  reflexivity.
Qed.

Lemma canonE_float32Bits (v : _) : @Logic.eq (@LeanCodegen_EmitC_Direct_EmitResult LeanCodegen_EmitC_Direct_SType) (@LeanCodegen_EmitC_Direct_ofImpureType (@LeanCodegen_Runtime_Scalar_impureType (@LeanCodegen_Runtime_Scalar_float32Bits v))) (@Except_ok_inst3 LeanCodegen_EmitC_Direct_Error LeanCodegen_EmitC_Direct_SType LeanCodegen_EmitC_Surface_CType_float32).
Proof.
  change (@LeanCodegen_Runtime_Scalar_impureType (@LeanCodegen_Runtime_Scalar_float32Bits v)) with Lean_Compiler_LCNF_ImpureType_float32.
  unfold LeanCodegen_EmitC_Direct_ofImpureType.
  rewrite (to_eq _ _ _ canon_float32Bits).
  reflexivity.
Qed.

Lemma inv_uint8 (t : Lean_Expr) :
  @Logic.eq (@Option_inst1 LeanCodegen_EmitC_Direct_SType) (@LeanCodegen_EmitC_Direct_ofImpureType__q t) (@Option_some_inst1 LeanCodegen_EmitC_Direct_SType LeanCodegen_EmitC_Surface_CType_uint8) -> @LeanImport.Lean.eq Lean_Expr t Lean_Compiler_LCNF_ImpureType_uint8.
Proof.
  intros K.
  unfold LeanCodegen_EmitC_Direct_ofImpureType__q in K.
  pose proof (fun ty : LeanCodegen_EmitC_Correspondence_SupportedType => @Iff_mp _ _ (@LeanCodegen_EmitC_Correspondence_SupportedType_ofExpr__q_eq_some_iff t ty)) as F.
  revert K F.
  destruct (@LeanCodegen_EmitC_Correspondence_SupportedType_ofExpr__q t) as [ | ty ];
    [ intros K F; lazy in K; discriminate K | ].
  destruct ty; intros K F;
    first [ lazy in K; discriminate K
          | specialize (F _ (@LeanImport.Lean.eq_refl _ _)); apply to_eq in F; subst t;
            exact (@LeanImport.Lean.eq_refl _ _) ].
Qed.

Lemma inv_uint16 (t : Lean_Expr) :
  @Logic.eq (@Option_inst1 LeanCodegen_EmitC_Direct_SType) (@LeanCodegen_EmitC_Direct_ofImpureType__q t) (@Option_some_inst1 LeanCodegen_EmitC_Direct_SType LeanCodegen_EmitC_Surface_CType_uint16) -> @LeanImport.Lean.eq Lean_Expr t Lean_Compiler_LCNF_ImpureType_uint16.
Proof.
  intros K.
  unfold LeanCodegen_EmitC_Direct_ofImpureType__q in K.
  pose proof (fun ty : LeanCodegen_EmitC_Correspondence_SupportedType => @Iff_mp _ _ (@LeanCodegen_EmitC_Correspondence_SupportedType_ofExpr__q_eq_some_iff t ty)) as F.
  revert K F.
  destruct (@LeanCodegen_EmitC_Correspondence_SupportedType_ofExpr__q t) as [ | ty ];
    [ intros K F; lazy in K; discriminate K | ].
  destruct ty; intros K F;
    first [ lazy in K; discriminate K
          | specialize (F _ (@LeanImport.Lean.eq_refl _ _)); apply to_eq in F; subst t;
            exact (@LeanImport.Lean.eq_refl _ _) ].
Qed.

Lemma inv_uint32 (t : Lean_Expr) :
  @Logic.eq (@Option_inst1 LeanCodegen_EmitC_Direct_SType) (@LeanCodegen_EmitC_Direct_ofImpureType__q t) (@Option_some_inst1 LeanCodegen_EmitC_Direct_SType LeanCodegen_EmitC_Surface_CType_uint32) -> @LeanImport.Lean.eq Lean_Expr t Lean_Compiler_LCNF_ImpureType_uint32.
Proof.
  intros K.
  unfold LeanCodegen_EmitC_Direct_ofImpureType__q in K.
  pose proof (fun ty : LeanCodegen_EmitC_Correspondence_SupportedType => @Iff_mp _ _ (@LeanCodegen_EmitC_Correspondence_SupportedType_ofExpr__q_eq_some_iff t ty)) as F.
  revert K F.
  destruct (@LeanCodegen_EmitC_Correspondence_SupportedType_ofExpr__q t) as [ | ty ];
    [ intros K F; lazy in K; discriminate K | ].
  destruct ty; intros K F;
    first [ lazy in K; discriminate K
          | specialize (F _ (@LeanImport.Lean.eq_refl _ _)); apply to_eq in F; subst t;
            exact (@LeanImport.Lean.eq_refl _ _) ].
Qed.

Lemma inv_uint64 (t : Lean_Expr) :
  @Logic.eq (@Option_inst1 LeanCodegen_EmitC_Direct_SType) (@LeanCodegen_EmitC_Direct_ofImpureType__q t) (@Option_some_inst1 LeanCodegen_EmitC_Direct_SType LeanCodegen_EmitC_Surface_CType_uint64) -> @LeanImport.Lean.eq Lean_Expr t Lean_Compiler_LCNF_ImpureType_uint64.
Proof.
  intros K.
  unfold LeanCodegen_EmitC_Direct_ofImpureType__q in K.
  pose proof (fun ty : LeanCodegen_EmitC_Correspondence_SupportedType => @Iff_mp _ _ (@LeanCodegen_EmitC_Correspondence_SupportedType_ofExpr__q_eq_some_iff t ty)) as F.
  revert K F.
  destruct (@LeanCodegen_EmitC_Correspondence_SupportedType_ofExpr__q t) as [ | ty ];
    [ intros K F; lazy in K; discriminate K | ].
  destruct ty; intros K F;
    first [ lazy in K; discriminate K
          | specialize (F _ (@LeanImport.Lean.eq_refl _ _)); apply to_eq in F; subst t;
            exact (@LeanImport.Lean.eq_refl _ _) ].
Qed.

Lemma inv_usize (t : Lean_Expr) :
  @Logic.eq (@Option_inst1 LeanCodegen_EmitC_Direct_SType) (@LeanCodegen_EmitC_Direct_ofImpureType__q t) (@Option_some_inst1 LeanCodegen_EmitC_Direct_SType LeanCodegen_EmitC_Surface_CType_size) -> @LeanImport.Lean.eq Lean_Expr t Lean_Compiler_LCNF_ImpureType_usize.
Proof.
  intros K.
  unfold LeanCodegen_EmitC_Direct_ofImpureType__q in K.
  pose proof (fun ty : LeanCodegen_EmitC_Correspondence_SupportedType => @Iff_mp _ _ (@LeanCodegen_EmitC_Correspondence_SupportedType_ofExpr__q_eq_some_iff t ty)) as F.
  revert K F.
  destruct (@LeanCodegen_EmitC_Correspondence_SupportedType_ofExpr__q t) as [ | ty ];
    [ intros K F; lazy in K; discriminate K | ].
  destruct ty; intros K F;
    first [ lazy in K; discriminate K
          | specialize (F _ (@LeanImport.Lean.eq_refl _ _)); apply to_eq in F; subst t;
            exact (@LeanImport.Lean.eq_refl _ _) ].
Qed.

Lemma inv_floatBits (t : Lean_Expr) :
  @Logic.eq (@Option_inst1 LeanCodegen_EmitC_Direct_SType) (@LeanCodegen_EmitC_Direct_ofImpureType__q t) (@Option_some_inst1 LeanCodegen_EmitC_Direct_SType LeanCodegen_EmitC_Surface_CType_float64) -> @LeanImport.Lean.eq Lean_Expr t Lean_Compiler_LCNF_ImpureType_float.
Proof.
  intros K.
  unfold LeanCodegen_EmitC_Direct_ofImpureType__q in K.
  pose proof (fun ty : LeanCodegen_EmitC_Correspondence_SupportedType => @Iff_mp _ _ (@LeanCodegen_EmitC_Correspondence_SupportedType_ofExpr__q_eq_some_iff t ty)) as F.
  revert K F.
  destruct (@LeanCodegen_EmitC_Correspondence_SupportedType_ofExpr__q t) as [ | ty ];
    [ intros K F; lazy in K; discriminate K | ].
  destruct ty; intros K F;
    first [ lazy in K; discriminate K
          | specialize (F _ (@LeanImport.Lean.eq_refl _ _)); apply to_eq in F; subst t;
            exact (@LeanImport.Lean.eq_refl _ _) ].
Qed.

Lemma inv_float32Bits (t : Lean_Expr) :
  @Logic.eq (@Option_inst1 LeanCodegen_EmitC_Direct_SType) (@LeanCodegen_EmitC_Direct_ofImpureType__q t) (@Option_some_inst1 LeanCodegen_EmitC_Direct_SType LeanCodegen_EmitC_Surface_CType_float32) -> @LeanImport.Lean.eq Lean_Expr t Lean_Compiler_LCNF_ImpureType_float32.
Proof.
  intros K.
  unfold LeanCodegen_EmitC_Direct_ofImpureType__q in K.
  pose proof (fun ty : LeanCodegen_EmitC_Correspondence_SupportedType => @Iff_mp _ _ (@LeanCodegen_EmitC_Correspondence_SupportedType_ofExpr__q_eq_some_iff t ty)) as F.
  revert K F.
  destruct (@LeanCodegen_EmitC_Correspondence_SupportedType_ofExpr__q t) as [ | ty ];
    [ intros K F; lazy in K; discriminate K | ].
  destruct ty; intros K F;
    first [ lazy in K; discriminate K
          | specialize (F _ (@LeanImport.Lean.eq_refl _ _)); apply to_eq in F; subst t;
            exact (@LeanImport.Lean.eq_refl _ _) ].
Qed.

End ScalarImpE.

Definition ScalarImpureTypeOfOfImpureType_checked :
  (forall (v_type : Lean_Expr), (forall (v_scalar : LeanCodegen_Runtime_Scalar), (forall (v_sameEmission : (@LeanImport.Lean.eq (@LeanCodegen_EmitC_Direct_EmitResult LeanCodegen_EmitC_Direct_SType) (@LeanCodegen_EmitC_Direct_ofImpureType v_type) (@LeanCodegen_EmitC_Direct_ofImpureType (@LeanCodegen_Runtime_Scalar_impureType v_scalar)))), (@LeanImport.Lean.eq Lean_Expr v_type (@LeanCodegen_Runtime_Scalar_impureType v_scalar))))).
Proof.
  intros t sc H.
  apply ScalarImpE.to_eq in H.
  destruct sc as [ v | v | v | v | v | v | v ].
  - exact (ScalarImpE.inv_uint8 t (ScalarImpE.ok_inv t _ (Logic.eq_trans H (ScalarImpE.canonE_uint8 v)))).
  - exact (ScalarImpE.inv_uint16 t (ScalarImpE.ok_inv t _ (Logic.eq_trans H (ScalarImpE.canonE_uint16 v)))).
  - exact (ScalarImpE.inv_uint32 t (ScalarImpE.ok_inv t _ (Logic.eq_trans H (ScalarImpE.canonE_uint32 v)))).
  - exact (ScalarImpE.inv_uint64 t (ScalarImpE.ok_inv t _ (Logic.eq_trans H (ScalarImpE.canonE_uint64 v)))).
  - exact (ScalarImpE.inv_usize t (ScalarImpE.ok_inv t _ (Logic.eq_trans H (ScalarImpE.canonE_usize v)))).
  - exact (ScalarImpE.inv_floatBits t (ScalarImpE.ok_inv t _ (Logic.eq_trans H (ScalarImpE.canonE_floatBits v)))).
  - exact (ScalarImpE.inv_float32Bits t (ScalarImpE.ok_inv t _ (Logic.eq_trans H (ScalarImpE.canonE_float32Bits v)))).
Qed.
