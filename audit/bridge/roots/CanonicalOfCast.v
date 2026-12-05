(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement of LeanCodegen.CompCert.V318.Concrete.Scalar.canonical_of_cast
   (LeanCodegen/CompCert/V318/Concrete/Cop.lean): every successful concrete cast produces a canonical target value,
   for every memory type, context, value, converted value, source and target C types and memory.  The import of check_sound's closure
   stops on this theorem: Lean's proof (cases over target, size, signedness, source and value, then simp_all;
   set_option maxHeartbeats 1000000) does not finish in the Lean Line Timeout of 120 s, nor alone in 1800 s.
   The Rocq proof makes the same split: case analysis on the target type (and on its integer size or float size, which
   classifyCast tests), on the source type (and its float size) and on the value; in each case `lazy` computes
   classifyCast and cast in the hypothesis, with the word and float conversions, valueOfBool, weakValidPointer and the
   decision of Positive equality kept folded (CanonCast.rd).  A case whose cast is none is closed by discriminate; a
   case whose cast is some value gives the converted value by injection, and the goal by one of the lemmas of the cast
   classes (CanonCast.close): Word32.cast_idempotent for intToInt, floatToInt and singleToInt (and longToInt,
   Word64.toInt being Word32.cast of lowWord), canonicalFor_valueOfBool for the four truth casts, and True for the other
   classes.  A case that stops at a folded conversion (floatToInt, singleToInt, floatToLong, singleToLong: Option.map of
   the conversion), at weakValidPointer (longToBool of a pointer) or at the decision of the struct or union names first
   destructs that term.  No premise is added. *)
(* The sort of Lean's Type in the import: a universe level the import declares (printed Lean.Set+1.0, without a
   Rocq name), read off the type of Scalar.Context. *)
Notation CanonCastLeanType := (ltac:(lazymatch type of @LeanCodegen_CompCert_V318_Concrete_Scalar_Context with
  | ?A -> _ => exact A end)) (only parsing).

Module CanonCast.

(* The kernel's conversion test unfolds, of two different constants of the same level, the one on the right first:
   for the reduced cast hypothesis that is the float conversion, whose body it then reduces on a variable float
   (minutes per case). Unfolded last, the conversion functions are compared as they stand once the cast's
   classification is reduced. *)
Local Strategy opaque [ LeanCodegen_CompCert_V318_Concrete_Binary64_toWord32
    LeanCodegen_CompCert_V318_Concrete_Binary64_toWord64 LeanCodegen_CompCert_V318_Concrete_Binary32_toWord32
    LeanCodegen_CompCert_V318_Concrete_Binary32_toWord64 ].

Abbreviation to_eq := RootEq.to_eq.

(* Injectivity of some, as a lemma: injection would compute the converted value (Word32.cast unfolded), and close
   matches it folded. *)
Lemma some_inj (A : Type) (x y : A) : Logic.eq (Option_some_inst1 A x) (Option_some_inst1 A y) -> Logic.eq x y.
Proof. intros e. injection e as e'. exact e'. Qed.

(* classifyCast and cast computed in the hypothesis; the conversions stay folded. *)
Ltac rd H := lazy -[ LeanCodegen_CompCert_V318_Concrete_Word32_cast LeanCodegen_CompCert_V318_Concrete_Word32_equal
    LeanCodegen_CompCert_V318_Concrete_Word32_zero LeanCodegen_CompCert_V318_Concrete_Word32_one
    LeanCodegen_CompCert_V318_Concrete_Word32_toLong LeanCodegen_CompCert_V318_Concrete_Word64_equal
    LeanCodegen_CompCert_V318_Concrete_Word64_zero LeanCodegen_CompCert_V318_Concrete_Word64_toInt
    LeanCodegen_CompCert_V318_Concrete_Word64_lowWord LeanCodegen_CompCert_V318_Concrete_Binary32_ofWord32
    LeanCodegen_CompCert_V318_Concrete_Binary32_ofWord64 LeanCodegen_CompCert_V318_Concrete_Binary32_toWord32
    LeanCodegen_CompCert_V318_Concrete_Binary32_toWord64 LeanCodegen_CompCert_V318_Concrete_Binary32_truth
    LeanCodegen_CompCert_V318_Concrete_Binary64_ofSingle LeanCodegen_CompCert_V318_Concrete_Binary64_ofWord32
    LeanCodegen_CompCert_V318_Concrete_Binary64_ofWord64 LeanCodegen_CompCert_V318_Concrete_Binary64_toSingle
    LeanCodegen_CompCert_V318_Concrete_Binary64_toWord32 LeanCodegen_CompCert_V318_Concrete_Binary64_toWord64
    LeanCodegen_CompCert_V318_Concrete_Binary64_truth LeanCodegen_CompCert_V318_Concrete_Scalar_valueOfBool
    LeanCodegen_CompCert_V318_Concrete_Scalar_Context_weakValidPointer
    LeanCodegen_CompCert_V318_Clight_instDecidableEqPositive ] in H.

(* The goal CanonicalFor target converted, once converted is known. *)
Ltac close :=
  lazymatch goal with
  | |- LeanCodegen_CompCert_V318_Concrete_Scalar_CanonicalFor (LeanCodegen_CompCert_V318_Clight_CType_int _ ?g ?a)
      (LeanCodegen_CompCert_V318_Concrete_Scalar_valueOfBool ?b) =>
      exact (LeanCodegen_CompCert_V318_Concrete_Scalar_canonicalFor_valueOfBool g a b)
  | |- LeanCodegen_CompCert_V318_Concrete_Scalar_CanonicalFor _ (LeanCodegen_CompCert_V318_Concrete_Value_int
      (LeanCodegen_CompCert_V318_Concrete_Word32_cast ?s ?g ?v)) =>
      exact (LeanCodegen_CompCert_V318_Concrete_Word32_cast_idempotent s g v)
  | |- LeanCodegen_CompCert_V318_Concrete_Scalar_CanonicalFor _ (LeanCodegen_CompCert_V318_Concrete_Value_int
      (LeanCodegen_CompCert_V318_Concrete_Word64_toInt ?s ?g ?v)) =>
      exact (LeanCodegen_CompCert_V318_Concrete_Word32_cast_idempotent s g
          (LeanCodegen_CompCert_V318_Concrete_Word64_lowWord v))
  | |- _ => exact True_intro
  end.

(* One case: a cast that is none is refuted, a cast that is some value gives the goal by close, and a cast that stops
   at a folded conversion, at weakValidPointer or at the decision of Positive equality is split on that term first.
   The dispatch is deterministic (lazymatch), so that a failing case reports its own error. *)
Ltac step H :=
  rd H;
  tryif discriminate H then idtac else
  lazymatch type of H with
  | Logic.eq (Option_some_inst1 _ _) (Option_some_inst1 _ _) => apply some_inj in H; subst; close
  | context [LeanCodegen_CompCert_V318_Concrete_Binary64_toWord32 ?a ?b] => revert H; destruct
      (LeanCodegen_CompCert_V318_Concrete_Binary64_toWord32 a b); intro H; step H
  | context [LeanCodegen_CompCert_V318_Concrete_Binary64_toWord64 ?a ?b] => revert H; destruct
      (LeanCodegen_CompCert_V318_Concrete_Binary64_toWord64 a b); intro H; step H
  | context [LeanCodegen_CompCert_V318_Concrete_Binary32_toWord32 ?a ?b] => revert H; destruct
      (LeanCodegen_CompCert_V318_Concrete_Binary32_toWord32 a b); intro H; step H
  | context [LeanCodegen_CompCert_V318_Concrete_Binary32_toWord64 ?a ?b] => revert H; destruct
      (LeanCodegen_CompCert_V318_Concrete_Binary32_toWord64 a b); intro H; step H
  | context [LeanCodegen_CompCert_V318_Concrete_Scalar_Context_weakValidPointer ?M ?c ?m ?b ?o] =>
      revert H; destruct (LeanCodegen_CompCert_V318_Concrete_Scalar_Context_weakValidPointer M c m b o); intro H; step H
  | context [LeanCodegen_CompCert_V318_Clight_instDecidableEqPositive ?a ?b] =>
      revert H; destruct (LeanCodegen_CompCert_V318_Clight_instDecidableEqPositive a b) as [d r]; destruct d; intro H;
      step H
  | _ => fail 100 "CanonCast.step: no case for this hypothesis"
  end.

(* The statement for one target type: the theorem with the target fixed. *)
Definition For (t : LeanCodegen_CompCert_V318_Clight_CType) : SProp :=
  forall (M : CanonCastLeanType) (ctx : @LeanCodegen_CompCert_V318_Concrete_Scalar_Context M) (v c :
      LeanCodegen_CompCert_V318_Concrete_Value) (s : LeanCodegen_CompCert_V318_Clight_CType) (m : M),
    Logic.eq (@LeanCodegen_CompCert_V318_Concrete_Scalar_cast M ctx v s t m) (Option_some_inst1
        LeanCodegen_CompCert_V318_Concrete_Value c) ->
    LeanCodegen_CompCert_V318_Concrete_Scalar_CanonicalFor t c.

(* One target: case analysis on the source type (and its float size) and on the value, then step. *)
Ltac target := intros M ctx v c s m H;
  destruct s as [ | sz sg sa | sg sa | sf sa | se sa | se sl sa | sargs sres scc | sn sa | sn sa ];
  try destruct sf; destruct v; step H.

Lemma for_void : For LeanCodegen_CompCert_V318_Clight_CType_void.
Proof. target. Qed.

Lemma for_int_i8 : forall tg ta, For (LeanCodegen_CompCert_V318_Clight_CType_int
    LeanCodegen_CompCert_V318_Clight_IntSize_i8 tg ta).
Proof. intros tg ta; target. Qed.

Lemma for_int_i16 : forall tg ta, For (LeanCodegen_CompCert_V318_Clight_CType_int
    LeanCodegen_CompCert_V318_Clight_IntSize_i16 tg ta).
Proof. intros tg ta; target. Qed.

Lemma for_int_i32 : forall tg ta, For (LeanCodegen_CompCert_V318_Clight_CType_int
    LeanCodegen_CompCert_V318_Clight_IntSize_i32 tg ta).
Proof. intros tg ta; target. Qed.

Lemma for_int_ibool : forall tg ta, For (LeanCodegen_CompCert_V318_Clight_CType_int
    LeanCodegen_CompCert_V318_Clight_IntSize_ibool tg ta).
Proof. intros tg ta; target. Qed.

Lemma for_long : forall tg ta, For (LeanCodegen_CompCert_V318_Clight_CType_long tg ta).
Proof. intros tg ta; target. Qed.

Lemma for_float_f32 : forall ta, For (LeanCodegen_CompCert_V318_Clight_CType_float
    LeanCodegen_CompCert_V318_Clight_FloatSize_f32 ta).
Proof. intros ta; target. Qed.

Lemma for_float_f64 : forall ta, For (LeanCodegen_CompCert_V318_Clight_CType_float
    LeanCodegen_CompCert_V318_Clight_FloatSize_f64 ta).
Proof. intros ta; target. Qed.

Lemma for_pointer : forall te ta, For (LeanCodegen_CompCert_V318_Clight_CType_pointer te ta).
Proof. intros te ta; target. Qed.

Lemma for_array : forall te tl ta, For (LeanCodegen_CompCert_V318_Clight_CType_array te tl ta).
Proof. intros te tl ta; target. Qed.

Lemma for_function : forall targs tres tcc, For (LeanCodegen_CompCert_V318_Clight_CType_function targs tres tcc).
Proof. intros targs tres tcc; target. Qed.

Lemma for_struct : forall tn ta, For (LeanCodegen_CompCert_V318_Clight_CType_struct tn ta).
Proof. intros tn ta; target. Qed.

Lemma for_union : forall tn ta, For (LeanCodegen_CompCert_V318_Clight_CType_union tn ta).
Proof. intros tn ta; target. Qed.

End CanonCast.


Definition CanonicalOfCast_checked :
  (* LeanCodegen.CompCert.V318.Concrete.Scalar.canonical_of_cast (thm) *)
(forall (v_Memory : CanonCastLeanType), (forall (v_context : (@LeanCodegen_CompCert_V318_Concrete_Scalar_Context
    v_Memory)), (forall (v_value : LeanCodegen_CompCert_V318_Concrete_Value), (forall (v_converted :
    LeanCodegen_CompCert_V318_Concrete_Value), (forall (v_source : LeanCodegen_CompCert_V318_Clight_CType), (forall
    (v_target : LeanCodegen_CompCert_V318_Clight_CType), (forall (v_memory : v_Memory), (forall (v_convertedEquation :
    (@LeanImport.Lean.eq (@Option_inst1 LeanCodegen_CompCert_V318_Concrete_Value)
    (@LeanCodegen_CompCert_V318_Concrete_Scalar_cast v_Memory v_context v_value v_source v_target v_memory)
    (@Option_some_inst1 LeanCodegen_CompCert_V318_Concrete_Value v_converted))),
    (@LeanCodegen_CompCert_V318_Concrete_Scalar_CanonicalFor v_target v_converted))))))))).
Proof.
  intros M ctx v c s t m H. apply CanonCast.to_eq in H. revert M ctx v c s m H.
  destruct t as [ | tz tg ta | tg ta | tf ta | te ta | te tl ta | targs tres tcc | tn ta | tn ta ];
    try destruct tz; try destruct tf.
  - exact CanonCast.for_void.
  - exact (CanonCast.for_int_i8 tg ta).
  - exact (CanonCast.for_int_i16 tg ta).
  - exact (CanonCast.for_int_i32 tg ta).
  - exact (CanonCast.for_int_ibool tg ta).
  - exact (CanonCast.for_long tg ta).
  - exact (CanonCast.for_float_f32 ta).
  - exact (CanonCast.for_float_f64 ta).
  - exact (CanonCast.for_pointer te ta).
  - exact (CanonCast.for_array te tl ta).
  - exact (CanonCast.for_function targs tres tcc).
  - exact (CanonCast.for_struct tn ta).
  - exact (CanonCast.for_union tn ta).
Qed.
Register CanonicalOfCast_checked as lean.LeanCodegen_CompCert_V318_Concrete_Scalar_canonical_of_cast.checked.
