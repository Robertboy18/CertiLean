(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** [EvalExpr] over [Concrete.clightModel] against CompCert 3.18's
    [eval_expr], for the expression forms that do not read memory
    ([Econst_int], [Econst_float], [Econst_single], [Econst_long],
    [Etempvar], [Eunop], [Ebinop], [Ecast], [Esizeof], [Ealignof])
    (README.md, lemma S5, first part), through the expression bijection of
    Expr.v (L1), the value bijection of Value.v (S1) and the scalar
    operations of Scalar.v (S3).

    Both directions are proved.  From CompCert to Lean, a CompCert
    evaluation of such an expression gives a Lean evaluation of its image
    ([eval_expr_memory_free], [eval_expr_s3_fragment]).  [EvalExpr] is
    imported as an [SProp] inductive, so it cannot be eliminated into
    [Prop]; the proof inducts on the CompCert expression in [Prop], with the
    conclusion wrapped in [Box], and then unboxes it, which is an
    elimination of a [Prop] inductive into [SProp] and is allowed (section
    "SProp and Prop at the composition point").  From Lean to CompCert, a
    Lean evaluation of the image gives a CompCert evaluation at a value that
    [val_to_lean] maps to the Lean value ([eval_expr_lean_memory_free],
    [eval_expr_lean_s3_fragment]); section "From Lean to CompCert" below
    explains how the [SProp] derivation reaches a [Prop] conclusion.
    [eval_expr_s3_fragment_iff] states the two together.

    The temporaries are related by [temps_match].  The scalar operations a
    given expression applies are hypotheses, collected per node by
    [scalar_agree_at]: [Scalar.unary], [Scalar.binary] and [Scalar.cast]
    against [sem_unary_operation], [sem_binary_operation] and [sem_cast] at
    the operand types of the node, and [sizeOf] and [alignOf] against
    [sizeof] and [alignof] at the measured type.  [scalar_agree_at] is
    [False] at [Evar], [Ederef], [Eaddrof] and [Efield], the forms of the
    second part.  Scalar.v discharges the [Onotbool] and [Oneg] nodes on
    every operand type that is not a float ([unary_agree_notbool],
    [unary_agree_neg]), the casts outside the 12 float conversions
    ([cast_agree_float_free]; the identity casts of a [float] and of a
    [single] are included), [Oadd], [Osub], [Omul] and the six
    comparisons on [int] and [long] ([binary_agree_word]) and [Odiv] and
    [Omod] on [int] and [long] of either signedness
    ([binary_agree_division]), and [Oshl] and [Oshr] on every
    operand type ([binary_agree_shiftLeft], [binary_agree_shiftRight]),
    [Onotint] ([unary_agree_notint]) and the bitwise operators on [int] and
    [long] ([binary_agree_bitwise]), so [eval_expr_s3_fragment] needs no
    hypothesis on the model for the expressions of [s3_fragment].  Each of
    these is the corollary, by [unary_agree_of_eq], [binary_agree_of_eq] or
    [cast_agree_of_eq], of its node equation ([unary_eq_notbool],
    [unary_eq_neg], [cast_eq_float_free], [binary_eq_word],
    [binary_eq_division], [binary_eq_shiftLeft], [binary_eq_shiftRight],
    [unary_eq_notint], [binary_eq_bitwise]): the theorems of Scalar.v at the
    model's fields.  The Lean-to-CompCert direction collects the same nodes
    in [scalar_agree_lean_at] and discharges them with the same node
    equations by [unary_agree_lean_of_eq], [binary_agree_lean_of_eq] and
    [cast_agree_lean_of_eq], so [eval_expr_lean_s3_fragment] needs no
    hypothesis on the model either.

    The forms that read memory, [Evar], [Ederef], [Eaddrof] and [Efield],
    with [EvalLValue] against [eval_lvalue] (lemma S5, second part), are in
    the last three sections: [eval_expr_memory] and [eval_lvalue_memory]
    from CompCert to Lean, [eval_expr_lean_memory] and
    [eval_lvalue_lean_memory] from Lean to CompCert.  The local
    environments are related by [locals_match], the global symbols by
    [symbols_match] and the field layouts by [fields_match]; the memory
    read at a node is the hypothesis [deref_agree], collected per node with
    the scalar ones by [memory_agree_at] and [memory_agree_lean_at]. *)
From compcert Require Import Coqlib Maps Integers Floats Values AST Memory Ctypes Cop Clight
  Globalenvs Errors.
From LeanImport Require Lean.
Require Bridge.ImportStep.
Require Import Bridge.Types Bridge.Expr Bridge.Value Bridge.Cop Bridge.Memory Bridge.Scalar.

Module L := Bridge.ImportStep.

Local Abbreviation LProgram := L.LeanCodegen_CompCert_V318_Concrete_CheckedProgram.
Local Abbreviation LRuntime := L.LeanCodegen_CompCert_V318_Concrete_Runtime_Interface.
Local Abbreviation CM p r := (L.LeanCodegen_CompCert_V318_Concrete_clightModel p r).
Local Abbreviation LMemory p r := (L.LeanCodegen_CompCert_V318_ClightSemantics_Model_Memory (CM p r)).

(** A [Prop] wrapper for an [SProp]. *)
Inductive Box (P : SProp) : Prop := box : P -> Box P.

Lemma typeOf_to_lean a :
  L.LeanCodegen_CompCert_V318_Clight_Expr_typeOf (expr_to_lean a) = type_to_lean (typeof a).
Proof. destruct a; reflexivity. Qed.

(** * The relation between the temporary environments *)

Definition temps_match p r
    (temps : L.LeanCodegen_CompCert_V318_ClightSemantics_TempEnvironment (CM p r))
    (le : temp_env) : Prop :=
  forall id, temps (positive_to_lean id) = option_to_lean val_to_lean (le ! id).

(** The relation between the local environments: the block and the type of
    every local variable. *)
Definition locals_match p r
    (locals : L.LeanCodegen_CompCert_V318_ClightSemantics_LocalEnvironment (CM p r))
    (e : env) : Prop :=
  forall id,
    L.LeanCodegen_CompCert_V318_ClightSemantics_LocalEnvironmentData_lookup
      (L.LeanCodegen_CompCert_V318_ClightSemantics_Model_Block (CM p r)) locals (positive_to_lean id) =
    option_to_lean
      (fun bt : block * type =>
         L.Prod_mk_inst3 (L.LeanCodegen_CompCert_V318_ClightSemantics_Model_Block (CM p r))
           L.LeanCodegen_CompCert_V318_Clight_CType (positive_to_lean (fst bt)) (type_to_lean (snd bt)))
      (e ! id).

(** * The scalar operations an expression applies *)

Definition unary_agree p r (s : LMemory p r) (m : mem) (op : unary_operation) (t : type) : Prop :=
  forall v res, sem_unary_operation op v t m = Some res ->
    L.LeanCodegen_CompCert_V318_ClightSemantics_Model_unary (CM p r)
      (unary_operation_to_lean op) (val_to_lean v) (type_to_lean t) s =
    L.Option_some_inst1 _ (val_to_lean res).

Definition binary_agree p r (ce : composite_env) (s : LMemory p r) (m : mem)
    (op : binary_operation) (t1 t2 : type) : Prop :=
  forall v1 v2 res, sem_binary_operation ce op v1 t1 v2 t2 m = Some res ->
    L.LeanCodegen_CompCert_V318_ClightSemantics_Model_binary (CM p r)
      (binary_operation_to_lean op) (val_to_lean v1) (type_to_lean t1)
      (val_to_lean v2) (type_to_lean t2) s =
    L.Option_some_inst1 _ (val_to_lean res).

Definition cast_agree p r (s : LMemory p r) (m : mem) (t1 t2 : type) : Prop :=
  forall v res, sem_cast v t1 t2 m = Some res ->
    L.LeanCodegen_CompCert_V318_ClightSemantics_Model_cast (CM p r)
      (val_to_lean v) (type_to_lean t1) (type_to_lean t2) s =
    L.Option_some_inst1 _ (val_to_lean res).

Definition sizeof_agree p r (ce : composite_env) (t : type) : Prop :=
  L.LeanCodegen_CompCert_V318_ClightSemantics_Model_sizeValue (CM p r)
    (L.LeanCodegen_CompCert_V318_ClightSemantics_Model_sizeOf (CM p r) (type_to_lean t)) =
  val_to_lean (Vptrofs (Ptrofs.repr (sizeof ce t))).

Definition alignof_agree p r (ce : composite_env) (t : type) : Prop :=
  L.LeanCodegen_CompCert_V318_ClightSemantics_Model_alignValue (CM p r)
    (L.LeanCodegen_CompCert_V318_ClightSemantics_Model_alignOf (CM p r) (type_to_lean t)) =
  val_to_lean (Vptrofs (Ptrofs.repr (alignof ce t))).

Fixpoint scalar_agree_at p r (ce : composite_env) (s : LMemory p r) (m : mem) (a : expr) : Prop :=
  match a with
  | Econst_int _ _ | Econst_float _ _ | Econst_single _ _ | Econst_long _ _ | Etempvar _ _ => True
  | Eunop op a1 _ => unary_agree p r s m op (typeof a1) /\ scalar_agree_at p r ce s m a1
  | Ebinop op a1 a2 _ =>
      binary_agree p r ce s m op (typeof a1) (typeof a2) /\
      scalar_agree_at p r ce s m a1 /\ scalar_agree_at p r ce s m a2
  | Ecast a1 t => cast_agree p r s m (typeof a1) t /\ scalar_agree_at p r ce s m a1
  | Esizeof t' _ => sizeof_agree p r ce t'
  | Ealignof t' _ => alignof_agree p r ce t'
  | Evar _ _ | Ederef _ _ | Eaddrof _ _ | Efield _ _ _ => False
  end.

(** * The evaluation of the expressions that do not read memory *)

Ltac no_lvalue :=
  match goal with
  | H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => solve [inversion H]
  end.

Lemma eval_expr_box p r (ge : genv) e le m
    (locals : L.LeanCodegen_CompCert_V318_ClightSemantics_LocalEnvironment (CM p r))
    (temps : L.LeanCodegen_CompCert_V318_ClightSemantics_TempEnvironment (CM p r))
    (s : LMemory p r) a :
  temps_match p r temps le -> forall v,
  scalar_agree_at p r ge s m a -> eval_expr ge e le m a v ->
  Box (L.LeanCodegen_CompCert_V318_ClightSemantics_EvalExpr (CM p r) locals temps s
         (expr_to_lean a) (val_to_lean v)).
Proof.
  intros T. induction a; cbn [scalar_agree_at]; intros v A H; try contradiction;
    inversion H; subst; try no_lvalue; apply box.
  - exact (L.LeanCodegen_CompCert_V318_ClightSemantics_EvalExpr_constInt (CM p r) locals temps s
      (uint32_to_lean i) (type_to_lean t)).
  - exact (L.LeanCodegen_CompCert_V318_ClightSemantics_EvalExpr_constFloat (CM p r) locals temps s
      (uint64_to_lean (Float.to_bits f)) (type_to_lean t)).
  - exact (L.LeanCodegen_CompCert_V318_ClightSemantics_EvalExpr_constSingle (CM p r) locals temps s
      (uint32_to_lean (Float32.to_bits f)) (type_to_lean t)).
  - exact (L.LeanCodegen_CompCert_V318_ClightSemantics_EvalExpr_constLong (CM p r) locals temps s
      (uint64_to_lean i) (type_to_lean t)).
  - apply (L.LeanCodegen_CompCert_V318_ClightSemantics_EvalExpr_temp (CM p r) locals temps s
      (positive_to_lean i) (val_to_lean v) (type_to_lean t)).
    apply L.eq_to_leq. rewrite (T i).
    match goal with E : le ! i = Some v |- _ => rewrite E end. reflexivity.
  - destruct A as [Au A1].
    match goal with
    | H1 : eval_expr _ _ _ _ a ?v1, Hs : sem_unary_operation _ ?v1 _ _ = Some v |- _ =>
        destruct (IHa v1 A1 H1) as [E1];
        apply (L.LeanCodegen_CompCert_V318_ClightSemantics_EvalExpr_unary (CM p r) locals temps s
          (expr_to_lean a) (val_to_lean v1) (unary_operation_to_lean u) (val_to_lean v)
          (type_to_lean t) E1);
        apply L.eq_to_leq; rewrite typeOf_to_lean; exact (Au v1 v Hs)
    end.
  - destruct A as [Ab [A1 A2]].
    match goal with
    | H1 : eval_expr _ _ _ _ a1 ?v1, H2 : eval_expr _ _ _ _ a2 ?v2,
      Hs : sem_binary_operation _ _ ?v1 _ ?v2 _ _ = Some v |- _ =>
        destruct (IHa1 v1 A1 H1) as [E1]; destruct (IHa2 v2 A2 H2) as [E2];
        apply (L.LeanCodegen_CompCert_V318_ClightSemantics_EvalExpr_binary (CM p r) locals temps s
          (expr_to_lean a1) (val_to_lean v1) (expr_to_lean a2) (val_to_lean v2)
          (binary_operation_to_lean b) (val_to_lean v) (type_to_lean t) E1 E2);
        apply L.eq_to_leq; rewrite !typeOf_to_lean; exact (Ab v1 v2 v Hs)
    end.
  - destruct A as [Ac A1].
    match goal with
    | H1 : eval_expr _ _ _ _ a ?v1, Hs : sem_cast ?v1 _ _ _ = Some v |- _ =>
        destruct (IHa v1 A1 H1) as [E1];
        apply (L.LeanCodegen_CompCert_V318_ClightSemantics_EvalExpr_cast (CM p r) locals temps s
          (expr_to_lean a) (val_to_lean v1) (type_to_lean t) (val_to_lean v) E1);
        apply L.eq_to_leq; rewrite typeOf_to_lean; exact (Ac v1 v Hs)
    end.
  - unfold sizeof_agree in A. rewrite <- A.
    exact (L.LeanCodegen_CompCert_V318_ClightSemantics_EvalExpr_sizeOf (CM p r) locals temps s
      (type_to_lean t) (type_to_lean t0)).
  - unfold alignof_agree in A. rewrite <- A.
    exact (L.LeanCodegen_CompCert_V318_ClightSemantics_EvalExpr_alignOf (CM p r) locals temps s
      (type_to_lean t) (type_to_lean t0)).
Qed.

(** CompCert's evaluation gives Lean's, at the image of the expression and
    the value. *)
Theorem eval_expr_memory_free p r (ge : genv) e le m
    (locals : L.LeanCodegen_CompCert_V318_ClightSemantics_LocalEnvironment (CM p r))
    (temps : L.LeanCodegen_CompCert_V318_ClightSemantics_TempEnvironment (CM p r))
    (s : LMemory p r) a v :
  temps_match p r temps le -> scalar_agree_at p r ge s m a -> eval_expr ge e le m a v ->
  L.LeanCodegen_CompCert_V318_ClightSemantics_EvalExpr (CM p r) locals temps s
    (expr_to_lean a) (val_to_lean v).
Proof.
  intros T A H. destruct (eval_expr_box p r ge e le m locals temps s a T v A H) as [E]. exact E.
Qed.

(** A Lean option that reads back as [Some v] is [some (val_to_lean v)]. *)
Lemma option_of_lean_val_some o v :
  option_of_lean val_of_lean o = Some v -> o = L.Option_some_inst1 _ (val_to_lean v).
Proof.
  destruct o; cbn [option_of_lean]; intros h; try discriminate h.
  injection h as <-. rewrite val_to_of. reflexivity.
Qed.

(** * The node equations

    The field [unary], [binary] or [cast] of [clightModel p r], read back
    through [option_of_lean val_of_lean], is [sem_unary_operation],
    [sem_binary_operation ce] or [sem_cast] at every value.  They are the
    theorems of Scalar.v restated at the model's fields, and give the
    agreements in both directions: [unary_agree_of_eq], [binary_agree_of_eq]
    and [cast_agree_of_eq] from CompCert to Lean here,
    [unary_agree_lean_of_eq], [binary_agree_lean_of_eq] and
    [cast_agree_lean_of_eq] from Lean to CompCert below. *)
Definition unary_eq p r (s : LMemory p r) (m : mem) (op : unary_operation) (t : type) : Prop :=
  forall v,
    option_of_lean val_of_lean
      (L.LeanCodegen_CompCert_V318_ClightSemantics_Model_unary (CM p r)
         (unary_operation_to_lean op) (val_to_lean v) (type_to_lean t) s) =
    sem_unary_operation op v t m.

Definition binary_eq p r (ce : composite_env) (s : LMemory p r) (m : mem)
    (op : binary_operation) (t1 t2 : type) : Prop :=
  forall v1 v2,
    option_of_lean val_of_lean
      (L.LeanCodegen_CompCert_V318_ClightSemantics_Model_binary (CM p r)
         (binary_operation_to_lean op) (val_to_lean v1) (type_to_lean t1)
         (val_to_lean v2) (type_to_lean t2) s) =
    sem_binary_operation ce op v1 t1 v2 t2 m.

Definition cast_eq p r (s : LMemory p r) (m : mem) (t1 t2 : type) : Prop :=
  forall v,
    option_of_lean val_of_lean
      (L.LeanCodegen_CompCert_V318_ClightSemantics_Model_cast (CM p r)
         (val_to_lean v) (type_to_lean t1) (type_to_lean t2) s) =
    sem_cast v t1 t2 m.

(** A value of [sem_unary_operation], [sem_binary_operation ce] or
    [sem_cast] is the value of the model's [unary], [binary] or [cast] when
    the node equation holds. *)
Lemma unary_agree_of_eq p r (s : LMemory p r) m op t :
  unary_eq p r s m op t -> unary_agree p r s m op t.
Proof. intros U v res E. apply option_of_lean_val_some. rewrite U. exact E. Qed.

Lemma binary_agree_of_eq p r ce (s : LMemory p r) m op t1 t2 :
  binary_eq p r ce s m op t1 t2 -> binary_agree p r ce s m op t1 t2.
Proof. intros B v1 v2 res E. apply option_of_lean_val_some. rewrite B. exact E. Qed.

Lemma cast_agree_of_eq p r (s : LMemory p r) m t1 t2 :
  cast_eq p r s m t1 t2 -> cast_agree p r s m t1 t2.
Proof. intros C v res E. apply option_of_lean_val_some. rewrite C. exact E. Qed.

Lemma unary_eq_notbool p r (s : LMemory p r) m t :
  mem_match s m -> classify_bool t <> bool_case_f -> classify_bool t <> bool_case_s ->
  unary_eq p r s m Onotbool t.
Proof.
  intros M nf ns v.
  pose proof (notBool_match (L.LeanCodegen_CompCert_V318_Concrete_CheckedProgram_composites p)
    s m (val_to_lean v) t M nf ns) as N.
  rewrite val_of_to in N. exact N.
Qed.

Lemma unary_eq_neg p r (s : LMemory p r) m t :
  classify_neg t <> neg_case_f -> classify_neg t <> neg_case_s -> unary_eq p r s m Oneg t.
Proof.
  intros nf ns v. pose proof (negative_match (val_to_lean v) t nf ns) as N.
  rewrite val_of_to in N. exact N.
Qed.

Lemma cast_eq_float_free p r (s : LMemory p r) m t1 t2 :
  mem_match s m -> cast_float_free (classify_cast t1 t2) -> cast_eq p r s m t1 t2.
Proof.
  intros M F v.
  pose proof (cast_match (L.LeanCodegen_CompCert_V318_Concrete_CheckedProgram_composites p)
    s m (val_to_lean v) t1 t2 M F) as N.
  rewrite val_of_to in N. exact N.
Qed.

Lemma binary_eq_word p r ce (s : LMemory p r) m op t1 t2 :
  mem_match s m -> word_operation op = true -> binarith_word (classify_binarith t1 t2) ->
  binary_eq p r ce s m op t1 t2.
Proof.
  intros M W B v1 v2.
  pose proof (binary_word_match (L.LeanCodegen_CompCert_V318_Concrete_CheckedProgram_composites p)
    ce s m op (val_to_lean v1) (val_to_lean v2) t1 t2 M W B) as N.
  rewrite !val_of_to in N. exact N.
Qed.

Lemma binary_eq_division p r ce (s : LMemory p r) m op t1 t2 :
  mem_match s m -> word_division op = true -> binarith_word (classify_binarith t1 t2) ->
  binary_eq p r ce s m op t1 t2.
Proof.
  intros M W U v1 v2.
  pose proof (binary_division_match
    (L.LeanCodegen_CompCert_V318_Concrete_CheckedProgram_composites p)
    ce s m op (val_to_lean v1) (val_to_lean v2) t1 t2 M W U) as N.
  rewrite !val_of_to in N. exact N.
Qed.

Lemma binary_eq_shiftLeft p r ce (s : LMemory p r) m t1 t2 : binary_eq p r ce s m Oshl t1 t2.
Proof.
  intros v1 v2.
  pose proof (binary_shiftLeft_match (L.LeanCodegen_CompCert_V318_Concrete_CheckedProgram_composites p)
    ce s m (val_to_lean v1) (val_to_lean v2) t1 t2) as N.
  rewrite !val_of_to in N. exact N.
Qed.

Lemma binary_eq_shiftRight p r ce (s : LMemory p r) m t1 t2 : binary_eq p r ce s m Oshr t1 t2.
Proof.
  intros v1 v2.
  pose proof (binary_shiftRight_match (L.LeanCodegen_CompCert_V318_Concrete_CheckedProgram_composites p)
    ce s m (val_to_lean v1) (val_to_lean v2) t1 t2) as N.
  rewrite !val_of_to in N. exact N.
Qed.

Lemma unary_eq_notint p r (s : LMemory p r) m t : unary_eq p r s m Onotint t.
Proof.
  intros v. pose proof (notInt_match (val_to_lean v) t) as N.
  rewrite val_of_to in N. exact N.
Qed.

Lemma binary_eq_bitwise p r ce (s : LMemory p r) m op t1 t2 :
  mem_match s m -> bitwise_operation op = true -> binarith_word (classify_binarith t1 t2) ->
  binary_eq p r ce s m op t1 t2.
Proof.
  intros M W B v1 v2.
  pose proof (binary_bitwise_match (L.LeanCodegen_CompCert_V318_Concrete_CheckedProgram_composites p)
    ce s m op (val_to_lean v1) (val_to_lean v2) t1 t2 M W B) as N.
  rewrite !val_of_to in N. exact N.
Qed.

(** * The nodes Scalar.v discharges

    The CompCert-to-Lean agreements at the nodes of [s3_fragment], each
    the corollary of its node equation. *)
Lemma unary_agree_notbool p r (s : LMemory p r) m t :
  mem_match s m -> classify_bool t <> bool_case_f -> classify_bool t <> bool_case_s ->
  unary_agree p r s m Onotbool t.
Proof. intros. apply unary_agree_of_eq, unary_eq_notbool; assumption. Qed.

Lemma unary_agree_neg p r (s : LMemory p r) m t :
  classify_neg t <> neg_case_f -> classify_neg t <> neg_case_s ->
  unary_agree p r s m Oneg t.
Proof. intros. apply unary_agree_of_eq, unary_eq_neg; assumption. Qed.

Lemma cast_agree_float_free p r (s : LMemory p r) m t1 t2 :
  mem_match s m -> cast_float_free (classify_cast t1 t2) -> cast_agree p r s m t1 t2.
Proof. intros. apply cast_agree_of_eq, cast_eq_float_free; assumption. Qed.

(** The cast from a type to itself converts no float, at every type: at
    [float] and [single], [classify_cast t t] is [cast_case_f2f] or
    [cast_case_s2s]. *)
Lemma cast_float_free_same t : cast_float_free (classify_cast t t).
Proof. destruct t; split_types; cbn; destruct Archi.ptr64; exact I. Qed.

Lemma binary_agree_word p r ce (s : LMemory p r) m op t1 t2 :
  mem_match s m -> word_operation op = true -> binarith_word (classify_binarith t1 t2) ->
  binary_agree p r ce s m op t1 t2.
Proof. intros. apply binary_agree_of_eq, binary_eq_word; assumption. Qed.

Lemma binary_agree_division p r ce (s : LMemory p r) m op t1 t2 :
  mem_match s m -> word_division op = true -> binarith_word (classify_binarith t1 t2) ->
  binary_agree p r ce s m op t1 t2.
Proof. intros. apply binary_agree_of_eq, binary_eq_division; assumption. Qed.

Lemma binary_agree_shiftLeft p r ce (s : LMemory p r) m t1 t2 : binary_agree p r ce s m Oshl t1 t2.
Proof. apply binary_agree_of_eq, binary_eq_shiftLeft. Qed.

Lemma binary_agree_shiftRight p r ce (s : LMemory p r) m t1 t2 : binary_agree p r ce s m Oshr t1 t2.
Proof. apply binary_agree_of_eq, binary_eq_shiftRight. Qed.

Lemma unary_agree_notint p r (s : LMemory p r) m t : unary_agree p r s m Onotint t.
Proof. apply unary_agree_of_eq, unary_eq_notint. Qed.

Lemma binary_agree_bitwise p r ce (s : LMemory p r) m op t1 t2 :
  mem_match s m -> bitwise_operation op = true -> binarith_word (classify_binarith t1 t2) ->
  binary_agree p r ce s m op t1 t2.
Proof. intros. apply binary_agree_of_eq, binary_eq_bitwise; assumption. Qed.

(** The expressions built from constants, temporaries, [Onotbool], [Oneg],
    [Onotint], casts, [Oshl], [Oshr] and the binary operators of
    [word_operation], [word_division] and [bitwise_operation], with no
    operand of [Onotbool] or [Oneg] of float type, no cast that converts
    from or to a float or single ([cast_float_free]), [int] or [long] as the common type of an operator
    of [word_operation] or [bitwise_operation], and [int] or
    [long], signed or unsigned, as the common type of [Odiv] and [Omod]. *)
Fixpoint s3_fragment (a : expr) : Prop :=
  match a with
  | Econst_int _ _ | Econst_float _ _ | Econst_single _ _ | Econst_long _ _ | Etempvar _ _ => True
  | Eunop Onotbool a1 _ =>
      classify_bool (typeof a1) <> bool_case_f /\ classify_bool (typeof a1) <> bool_case_s /\
      s3_fragment a1
  | Eunop Oneg a1 _ =>
      classify_neg (typeof a1) <> neg_case_f /\ classify_neg (typeof a1) <> neg_case_s /\
      s3_fragment a1
  | Eunop Onotint a1 _ => s3_fragment a1
  | Ebinop op a1 a2 _ =>
      (word_operation op = true /\ binarith_word (classify_binarith (typeof a1) (typeof a2)) \/
       word_division op = true /\ binarith_word (classify_binarith (typeof a1) (typeof a2)) \/
       op = Oshl \/ op = Oshr \/
       bitwise_operation op = true /\ binarith_word (classify_binarith (typeof a1) (typeof a2))) /\
      s3_fragment a1 /\ s3_fragment a2
  | Ecast a1 t => cast_float_free (classify_cast (typeof a1) t) /\ s3_fragment a1
  | _ => False
  end.

Lemma s3_fragment_agree p r ce (s : LMemory p r) m a :
  mem_match s m -> s3_fragment a -> scalar_agree_at p r ce s m a.
Proof.
  intros M. induction a; cbn [s3_fragment scalar_agree_at]; try tauto.
  - destruct u; try tauto.
    + intros (nf & ns & F). split; [apply unary_agree_notbool|]; auto.
    + intros F. split; [apply unary_agree_notint|]; auto.
    + intros (nf & ns & F). split; [apply unary_agree_neg|]; auto.
  - intros ([[W B]|[[W U]|[O|[O|[W B]]]]] & F1 & F2); (split; [|auto]).
    + apply binary_agree_word; assumption.
    + apply binary_agree_division; assumption.
    + rewrite O. apply binary_agree_shiftLeft.
    + rewrite O. apply binary_agree_shiftRight.
    + apply binary_agree_bitwise; assumption.
  - intros (F & F1). split; [apply cast_agree_float_free|]; auto.
Qed.

(** The instance with no hypothesis on the model. *)
Theorem eval_expr_s3_fragment p r (ge : genv) e le m
    (locals : L.LeanCodegen_CompCert_V318_ClightSemantics_LocalEnvironment (CM p r))
    (temps : L.LeanCodegen_CompCert_V318_ClightSemantics_TempEnvironment (CM p r))
    (s : LMemory p r) a v :
  mem_match s m -> temps_match p r temps le -> s3_fragment a -> eval_expr ge e le m a v ->
  L.LeanCodegen_CompCert_V318_ClightSemantics_EvalExpr (CM p r) locals temps s
    (expr_to_lean a) (val_to_lean v).
Proof.
  intros M T F H. apply (eval_expr_memory_free p r ge e le m locals temps s a v T); auto.
  apply s3_fragment_agree; assumption.
Qed.

(** * From Lean to CompCert

    The converse direction, for the same forms: a Lean evaluation of the
    image of an expression gives a CompCert evaluation of the expression, at
    the value that [val_to_lean] maps to the Lean value.  The proof inducts
    on the Lean derivation, an [SProp], with a conclusion in [SProp]: a Lean
    equality between [option_to_lean val_to_lean] of the CompCert value that
    [eval_memory_free] computes and the Lean value.  [L.leq_to_eq] turns that
    Lean equality into a Rocq one, a case analysis on [Lean.eq] that Rocq
    allows under Definitional UIP (section "SProp and Prop at the
    composition point", case 1), and [eval_memory_free_sound] turns the
    computed value into an [eval_expr] derivation.  So the result is a
    [Prop] implication, with no [Box]. *)

Lemma option_to_lean_some {A B} (f : A -> B) (o : option A) (y : B) :
  option_to_lean f o = L.Option_some_inst1 _ y -> exists x, o = Some x /\ f x = y.
Proof.
  destruct o as [x|]; cbn [option_to_lean]; intros h; [|discriminate h].
  injection h as h. exists x. auto.
Qed.

(** The CompCert value of an expression that does not read memory, computed
    with [sem_unary_operation], [sem_binary_operation], [sem_cast], [sizeof]
    and [alignof]; [None] at [Evar], [Ederef], [Eaddrof] and [Efield]. *)
Fixpoint eval_memory_free (ce : composite_env) (le : temp_env) (m : mem) (a : expr) : option val :=
  match a with
  | Econst_int i _ => Some (Vint i)
  | Econst_float f _ => Some (Vfloat f)
  | Econst_single f _ => Some (Vsingle f)
  | Econst_long i _ => Some (Vlong i)
  | Etempvar id _ => le ! id
  | Eunop op a1 _ =>
      match eval_memory_free ce le m a1 with
      | Some v1 => sem_unary_operation op v1 (typeof a1) m
      | None => None
      end
  | Ebinop op a1 a2 _ =>
      match eval_memory_free ce le m a1 with
      | Some v1 =>
          match eval_memory_free ce le m a2 with
          | Some v2 => sem_binary_operation ce op v1 (typeof a1) v2 (typeof a2) m
          | None => None
          end
      | None => None
      end
  | Ecast a1 t =>
      match eval_memory_free ce le m a1 with
      | Some v1 => sem_cast v1 (typeof a1) t m
      | None => None
      end
  | Esizeof t' _ => Some (Vptrofs (Ptrofs.repr (sizeof ce t')))
  | Ealignof t' _ => Some (Vptrofs (Ptrofs.repr (alignof ce t')))
  | Evar _ _ | Ederef _ _ | Eaddrof _ _ | Efield _ _ _ => None
  end.

(** What [eval_memory_free] computes, [eval_expr] derives, for every local
    environment [e]. *)
Lemma eval_memory_free_sound (ge : genv) e le m a v :
  eval_memory_free ge le m a = Some v -> eval_expr ge e le m a v.
Proof.
  revert v. induction a; cbn [eval_memory_free]; intros v E; try discriminate E.
  - injection E as <-. apply eval_Econst_int.
  - injection E as <-. apply eval_Econst_float.
  - injection E as <-. apply eval_Econst_single.
  - injection E as <-. apply eval_Econst_long.
  - apply eval_Etempvar. exact E.
  - destruct (eval_memory_free ge le m a) as [v1|] eqn:E1; [|discriminate E].
    exact (eval_Eunop ge e le m u a t v1 v (IHa v1 eq_refl) E).
  - destruct (eval_memory_free ge le m a1) as [v1|] eqn:E1; [|discriminate E].
    destruct (eval_memory_free ge le m a2) as [v2|] eqn:E2; [|discriminate E].
    exact (eval_Ebinop ge e le m b a1 a2 t v1 v2 v (IHa1 v1 eq_refl) (IHa2 v2 eq_refl) E).
  - destruct (eval_memory_free ge le m a) as [v1|] eqn:E1; [|discriminate E].
    exact (eval_Ecast ge e le m a t v1 v (IHa v1 eq_refl) E).
  - injection E as <-. apply eval_Esizeof.
  - injection E as <-. apply eval_Ealignof.
Qed.

(** The scalar operations an expression applies, from Lean to CompCert:
    when the field [unary], [binary] or [cast] of [clightModel p r] returns
    [some v'] at the images of the operand values and types of the node,
    [sem_unary_operation], [sem_binary_operation ce] or [sem_cast] returns
    [Some (val_of_lean v')].  [sizeof_agree] and [alignof_agree] are
    equations and serve both directions. *)
Definition unary_agree_lean p r (s : LMemory p r) (m : mem) (op : unary_operation) (t : type) : Prop :=
  forall v v',
    L.LeanCodegen_CompCert_V318_ClightSemantics_Model_unary (CM p r)
      (unary_operation_to_lean op) (val_to_lean v) (type_to_lean t) s = L.Option_some_inst1 _ v' ->
    sem_unary_operation op v t m = Some (val_of_lean v').

Definition binary_agree_lean p r (ce : composite_env) (s : LMemory p r) (m : mem)
    (op : binary_operation) (t1 t2 : type) : Prop :=
  forall v1 v2 v',
    L.LeanCodegen_CompCert_V318_ClightSemantics_Model_binary (CM p r)
      (binary_operation_to_lean op) (val_to_lean v1) (type_to_lean t1)
      (val_to_lean v2) (type_to_lean t2) s = L.Option_some_inst1 _ v' ->
    sem_binary_operation ce op v1 t1 v2 t2 m = Some (val_of_lean v').

Definition cast_agree_lean p r (s : LMemory p r) (m : mem) (t1 t2 : type) : Prop :=
  forall v v',
    L.LeanCodegen_CompCert_V318_ClightSemantics_Model_cast (CM p r)
      (val_to_lean v) (type_to_lean t1) (type_to_lean t2) s = L.Option_some_inst1 _ v' ->
    sem_cast v t1 t2 m = Some (val_of_lean v').

Fixpoint scalar_agree_lean_at p r (ce : composite_env) (s : LMemory p r) (m : mem) (a : expr) : Prop :=
  match a with
  | Econst_int _ _ | Econst_float _ _ | Econst_single _ _ | Econst_long _ _ | Etempvar _ _ => True
  | Eunop op a1 _ => unary_agree_lean p r s m op (typeof a1) /\ scalar_agree_lean_at p r ce s m a1
  | Ebinop op a1 a2 _ =>
      binary_agree_lean p r ce s m op (typeof a1) (typeof a2) /\
      scalar_agree_lean_at p r ce s m a1 /\ scalar_agree_lean_at p r ce s m a2
  | Ecast a1 t => cast_agree_lean p r s m (typeof a1) t /\ scalar_agree_lean_at p r ce s m a1
  | Esizeof t' _ => sizeof_agree p r ce t'
  | Ealignof t' _ => alignof_agree p r ce t'
  | Evar _ _ | Ederef _ _ | Eaddrof _ _ | Efield _ _ _ => False
  end.

(** The induction on the Lean derivation, in [SProp].  The [addressOf]
    case and the [lvalue] case, whose [EvalLValue] premise has no rule for
    the forms of [scalar_agree_lean_at], are impossible. *)
Lemma eval_expr_lean_leq p r (ce : composite_env) le m
    (locals : L.LeanCodegen_CompCert_V318_ClightSemantics_LocalEnvironment (CM p r))
    (temps : L.LeanCodegen_CompCert_V318_ClightSemantics_TempEnvironment (CM p r))
    (s : LMemory p r) :
  temps_match p r temps le -> forall e v,
  L.LeanCodegen_CompCert_V318_ClightSemantics_EvalExpr (CM p r) locals temps s e v ->
  scalar_agree_lean_at p r ce s m (expr_of_lean e) ->
  Lean.eq (option_to_lean val_to_lean (eval_memory_free ce le m (expr_of_lean e)))
    (L.Option_some_inst1 _ v).
Proof.
  intros T. fix IH 3. intros e v D.
  destruct D as [b t | b t | b t | b t | x w t H | a blk ofs t DL | a w op res t D1 H
    | a1 w1 a2 w2 op res t D1 D2 H | a w t res D1 H | t' t | t' t | a blk ofs bf w DL H];
    cbn [expr_of_lean scalar_agree_lean_at eval_memory_free].
  - intros _. apply L.eq_to_leq. cbn [option_to_lean val_to_lean]. rewrite uint32_to_of. reflexivity.
  - intros _. apply L.eq_to_leq. cbn [option_to_lean val_to_lean].
    rewrite Float.to_of_bits, uint64_to_of. reflexivity.
  - intros _. apply L.eq_to_leq. cbn [option_to_lean val_to_lean].
    rewrite Float32.to_of_bits, uint32_to_of. reflexivity.
  - intros _. apply L.eq_to_leq. cbn [option_to_lean val_to_lean]. rewrite uint64_to_of. reflexivity.
  - intros _. apply L.eq_to_leq. rewrite <- (T (positive_of_lean x)), positive_to_of.
    exact (L.leq_to_eq _ _ H).
  - intros [].
  - intros [Au A1]. apply L.eq_to_leq.
    destruct (option_to_lean_some _ _ _ (L.leq_to_eq _ _ (IH _ _ D1 A1))) as (v1 & E1 & <-).
    rewrite E1. lazy beta iota.
    pose proof (L.leq_to_eq _ _ H) as Hs.
    rewrite <- (expr_to_of a), typeOf_to_lean, <- (unary_operation_to_of op) in Hs.
    rewrite (Au v1 res Hs). cbn [option_to_lean]. rewrite val_to_of. reflexivity.
  - intros [Ab [A1 A2]]. apply L.eq_to_leq.
    destruct (option_to_lean_some _ _ _ (L.leq_to_eq _ _ (IH _ _ D1 A1))) as (v1 & E1 & <-).
    destruct (option_to_lean_some _ _ _ (L.leq_to_eq _ _ (IH _ _ D2 A2))) as (v2 & E2 & <-).
    rewrite E1, E2. lazy beta iota.
    pose proof (L.leq_to_eq _ _ H) as Hs.
    rewrite <- (expr_to_of a1), <- (expr_to_of a2), !typeOf_to_lean,
      <- (binary_operation_to_of op) in Hs.
    rewrite (Ab v1 v2 res Hs). cbn [option_to_lean]. rewrite val_to_of. reflexivity.
  - intros [Ac A1]. apply L.eq_to_leq.
    destruct (option_to_lean_some _ _ _ (L.leq_to_eq _ _ (IH _ _ D1 A1))) as (v1 & E1 & <-).
    rewrite E1. lazy beta iota.
    pose proof (L.leq_to_eq _ _ H) as Hs.
    rewrite <- (expr_to_of a), typeOf_to_lean, <- (type_to_of t) in Hs.
    rewrite (Ac v1 res Hs). cbn [option_to_lean]. rewrite val_to_of. reflexivity.
  - intros A. apply L.eq_to_leq. unfold sizeof_agree in A. rewrite type_to_of in A.
    cbn [option_to_lean]. rewrite <- A. reflexivity.
  - intros A. apply L.eq_to_leq. unfold alignof_agree in A. rewrite type_to_of in A.
    cbn [option_to_lean]. rewrite <- A. reflexivity.
  - clear H. destruct DL; cbn [expr_of_lean scalar_agree_lean_at]; intros [].
Qed.

(** Lean's evaluation gives CompCert's, at the value that [val_to_lean]
    maps to the Lean value, for every local environment [e] on the CompCert
    side and [locals] on the Lean side, which these forms do not read. *)
Theorem eval_expr_lean_memory_free p r (ge : genv) e le m
    (locals : L.LeanCodegen_CompCert_V318_ClightSemantics_LocalEnvironment (CM p r))
    (temps : L.LeanCodegen_CompCert_V318_ClightSemantics_TempEnvironment (CM p r))
    (s : LMemory p r) a v' :
  temps_match p r temps le -> scalar_agree_lean_at p r ge s m a ->
  L.LeanCodegen_CompCert_V318_ClightSemantics_EvalExpr (CM p r) locals temps s (expr_to_lean a) v' ->
  exists v, eval_expr ge e le m a v /\ val_to_lean v = v'.
Proof.
  intros T A D. rewrite <- (expr_of_to a) in A.
  pose proof (L.leq_to_eq _ _ (eval_expr_lean_leq p r ge le m locals temps s T _ _ D A)) as E.
  rewrite expr_of_to in E.
  destruct (option_to_lean_some _ _ _ E) as (v & E1 & Ev).
  exists v. split; [apply eval_memory_free_sound; exact E1 | exact Ev].
Qed.

(** * The nodes Scalar.v discharges, from Lean to CompCert

    The node equations give the Lean-to-CompCert agreements. *)
Lemma unary_agree_lean_of_eq p r (s : LMemory p r) m op t :
  unary_eq p r s m op t -> unary_agree_lean p r s m op t.
Proof. intros U v v' E. rewrite <- (U v), E. reflexivity. Qed.

Lemma binary_agree_lean_of_eq p r ce (s : LMemory p r) m op t1 t2 :
  binary_eq p r ce s m op t1 t2 -> binary_agree_lean p r ce s m op t1 t2.
Proof. intros B v1 v2 v' E. rewrite <- (B v1 v2), E. reflexivity. Qed.

Lemma cast_agree_lean_of_eq p r (s : LMemory p r) m t1 t2 :
  cast_eq p r s m t1 t2 -> cast_agree_lean p r s m t1 t2.
Proof. intros C v v' E. rewrite <- (C v), E. reflexivity. Qed.

Lemma s3_fragment_agree_lean p r ce (s : LMemory p r) m a :
  mem_match s m -> s3_fragment a -> scalar_agree_lean_at p r ce s m a.
Proof.
  intros M. induction a; cbn [s3_fragment scalar_agree_lean_at]; try tauto.
  - destruct u; try tauto.
    + intros (nf & ns & F). split; [apply unary_agree_lean_of_eq, unary_eq_notbool|]; auto.
    + intros F. split; [apply unary_agree_lean_of_eq, unary_eq_notint|]; auto.
    + intros (nf & ns & F). split; [apply unary_agree_lean_of_eq, unary_eq_neg|]; auto.
  - intros ([[W B]|[[W U]|[O|[O|[W B]]]]] & F1 & F2); (split; [apply binary_agree_lean_of_eq|auto]).
    + apply binary_eq_word; assumption.
    + apply binary_eq_division; assumption.
    + rewrite O. apply binary_eq_shiftLeft.
    + rewrite O. apply binary_eq_shiftRight.
    + apply binary_eq_bitwise; assumption.
  - intros (F & F1). split; [apply cast_agree_lean_of_eq, cast_eq_float_free|]; auto.
Qed.

(** The instance with no hypothesis on the model. *)
Theorem eval_expr_lean_s3_fragment p r (ge : genv) e le m
    (locals : L.LeanCodegen_CompCert_V318_ClightSemantics_LocalEnvironment (CM p r))
    (temps : L.LeanCodegen_CompCert_V318_ClightSemantics_TempEnvironment (CM p r))
    (s : LMemory p r) a v' :
  mem_match s m -> temps_match p r temps le -> s3_fragment a ->
  L.LeanCodegen_CompCert_V318_ClightSemantics_EvalExpr (CM p r) locals temps s (expr_to_lean a) v' ->
  exists v, eval_expr ge e le m a v /\ val_to_lean v = v'.
Proof.
  intros M T F D. apply (eval_expr_lean_memory_free p r ge e le m locals temps s a v' T); auto.
  apply s3_fragment_agree_lean; assumption.
Qed.

(** Both directions: on [s3_fragment], under [mem_match] and [temps_match],
    CompCert evaluates [a] to a value that [val_to_lean] maps to [v'] if and
    only if Lean evaluates [expr_to_lean a] to [v']. *)
Theorem eval_expr_s3_fragment_iff p r (ge : genv) e le m
    (locals : L.LeanCodegen_CompCert_V318_ClightSemantics_LocalEnvironment (CM p r))
    (temps : L.LeanCodegen_CompCert_V318_ClightSemantics_TempEnvironment (CM p r))
    (s : LMemory p r) a v' :
  mem_match s m -> temps_match p r temps le -> s3_fragment a ->
  ((exists v, eval_expr ge e le m a v /\ val_to_lean v = v') <->
   Box (L.LeanCodegen_CompCert_V318_ClightSemantics_EvalExpr (CM p r) locals temps s
          (expr_to_lean a) v')).
Proof.
  intros M T F. split.
  - intros (v & H & <-). apply box. exact (eval_expr_s3_fragment p r ge e le m locals temps s a v M T F H).
  - intros [D]. exact (eval_expr_lean_s3_fragment p r ge e le m locals temps s a v' M T F D).
Qed.

(** * The forms that read memory

    [Evar], [Ederef], [Eaddrof] and [Efield], with [EvalLValue] against
    [eval_lvalue] (README.md, lemma S5, second part).  The local
    environments are related by [locals_match], the global symbols by
    [symbols_match] and the field layouts by [fields_match].  The memory
    read at a node is a hypothesis, [deref_agree]: the model's
    [Memory.dereferenceLocation] at the images of a block, an offset and a
    bitfield, read back through [option_of_lean val_of_lean], is
    [deref_value], the function that computes CompCert's [deref_loc]
    ([deref_value_sound], [deref_value_of_deref_loc]).  The offsets need no
    hypothesis: the model's [zeroOffset] and [addOffset] are [Ptrofs.zero]
    and [Ptrofs.add] through [ofs_to_lean] ([zeroOffset_eq],
    [addOffset_eq]). *)

(** A pointer offset: Lean's [Offset] is [UInt64], CompCert's [ptrofs]
    corresponds through [Ptrofs.to_int64] (Value.v). *)
Definition ofs_to_lean (o : ptrofs) : L.LeanCodegen_CompCert_V318_Concrete_Offset :=
  uint64_to_lean (Ptrofs.to_int64 o).

Definition bitfield_to_lean (bf : bitfield) : L.LeanCodegen_CompCert_V318_Concrete_Bitfield :=
  match bf with
  | Full => L.LeanCodegen_CompCert_V318_Concrete_Bitfield_full
  | Bits sz sg pos width =>
      L.LeanCodegen_CompCert_V318_Concrete_Bitfield_bits (intsize_to_lean sz) (signedness_to_lean sg)
        (Z_to_lean pos) (Z_to_lean width)
  end.

(** A location: a block, an offset and a bitfield. *)
Definition loc_to_lean (l : block * ptrofs * bitfield) :
    L.LeanCodegen_CompCert_V318_Concrete_Block * L.LeanCodegen_CompCert_V318_Concrete_Offset *
      L.LeanCodegen_CompCert_V318_Concrete_Bitfield :=
  let '(b, o, bf) := l in (positive_to_lean b, ofs_to_lean o, bitfield_to_lean bf).

Lemma zeroOffset_eq p r :
  L.LeanCodegen_CompCert_V318_ClightSemantics_Model_zeroOffset (CM p r) = ofs_to_lean Ptrofs.zero.
Proof.
  change (L.LeanCodegen_CompCert_V318_ClightSemantics_Model_zeroOffset (CM p r)) with
    (L.UInt64_ofBitVec (L.BitVec_ofNat uint64_width Lean.Nat_zero)).
  rewrite <- (uint64_to_of (L.UInt64_ofBitVec (L.BitVec_ofNat uint64_width Lean.Nat_zero))),
    uint64_of_ofNat.
  reflexivity.
Qed.

Lemma to_int64_add (o d : ptrofs) :
  Ptrofs.to_int64 (Ptrofs.add o d) = Int64.add (Ptrofs.to_int64 o) (Ptrofs.to_int64 d).
Proof.
  apply Ptrofs.agree64_to_int_eq.
  apply Ptrofs.agree64_add; first [apply (Ptrofs.agree64_to_int eq_refl) | reflexivity].
Qed.

Lemma addOffset_eq p r (o d : ptrofs) :
  L.LeanCodegen_CompCert_V318_ClightSemantics_Model_addOffset (CM p r) (ofs_to_lean o) (ofs_to_lean d) =
  ofs_to_lean (Ptrofs.add o d).
Proof.
  change (L.LeanCodegen_CompCert_V318_ClightSemantics_Model_addOffset (CM p r) (ofs_to_lean o)
    (ofs_to_lean d)) with (L.LeanCodegen_CompCert_V318_Concrete_Word64_add (ofs_to_lean o) (ofs_to_lean d)).
  rewrite <- (uint64_to_of (L.LeanCodegen_CompCert_V318_Concrete_Word64_add _ _)), word64_add_match.
  unfold ofs_to_lean. rewrite !uint64_of_to, to_int64_add. reflexivity.
Qed.

(** CompCert's [deref_loc], computed. *)
Definition deref_value (ty : type) (m : mem) (b : block) (o : ptrofs) (bf : bitfield) : option val :=
  match bf with
  | Full =>
      match access_mode ty with
      | By_value chunk => Mem.loadv chunk m (Vptr b o)
      | By_reference | By_copy => Some (Vptr b o)
      | By_nothing => None
      end
  | Bits sz sg pos width =>
      match ty with
      | Tint sz1 sg1 _ =>
          if intsize_eq sz1 sz then
          if signedness_eq sg1 (if zlt width (bitsize_intsize sz) then Signed else sg) then
          if zle 0 pos then if zlt 0 width then if zle width (bitsize_intsize sz) then
          if zle (pos + width) (bitsize_carrier sz) then
            match Mem.loadv (chunk_for_carrier sz) m (Vptr b o) with
            | Some (Vint c) => Some (Vint (bitfield_extract sz sg pos width c))
            | _ => None
            end
          else None else None else None else None else None else None
      | _ => None
      end
  end.

Lemma deref_value_sound ty m b o bf v :
  deref_value ty m b o bf = Some v -> deref_loc ty m b o bf v.
Proof.
  destruct bf as [|sz sg pos width]; cbn [deref_value].
  - destruct (access_mode ty) eqn:Am; intros E; try discriminate E.
    + eapply deref_loc_value; eauto.
    + injection E as <-. apply deref_loc_reference; exact Am.
    + injection E as <-. apply deref_loc_copy; exact Am.
  - destruct ty as [| sz1 sg1 at1 | | | | | | |]; intros E; try discriminate E.
    destruct (intsize_eq sz1 sz) as [<-|]; [|discriminate E].
    destruct (signedness_eq sg1 _) as [->|]; [|discriminate E].
    destruct (zle 0 pos); [|discriminate E]. destruct (zlt 0 width); [|discriminate E].
    destruct (zle width _); [|discriminate E]. destruct (zle (pos + width) _); [|discriminate E].
    destruct (Mem.loadv _ _ _) as [[]|] eqn:Ld; try discriminate E. injection E as <-.
    apply deref_loc_bitfield. apply load_bitfield_intro; auto.
Qed.

Lemma deref_value_of_deref_loc ty m b o bf v :
  deref_loc ty m b o bf v -> deref_value ty m b o bf = Some v.
Proof.
  intros D. destruct D as [chunk v Am Ld | Am | Am | sz sg pos width v LB]; cbn [deref_value].
  - rewrite Am. exact Ld.
  - rewrite Am. reflexivity.
  - rewrite Am. reflexivity.
  - inversion LB as [sz' sg1 attr sg' pos' width' m' addr c P W C S Ld]; subst.
    destruct (intsize_eq sz sz) as [_|n]; [|congruence].
    destruct (signedness_eq _ _) as [_|n]; [|congruence].
    destruct (zle 0 pos); [|lia]. destruct (zlt 0 width); [|lia].
    destruct (zle width _); [|lia]. destruct (zle (pos + width) _); [|lia].
    rewrite Ld. reflexivity.
Qed.

(** The memory read at a node of type [ty]. *)
Definition deref_agree p r (s : LMemory p r) (m : mem) (ty : type) : Prop :=
  forall b o bf,
    option_of_lean val_of_lean
      (L.LeanCodegen_CompCert_V318_Concrete_Memory_dereferenceLocation (type_to_lean ty) s
         (positive_to_lean b) (ofs_to_lean o) (bitfield_to_lean bf)) =
    deref_value ty m b o bf.

(** The global symbols. *)
Definition symbols_match p r (ge : genv) : Prop :=
  forall id,
    L.LeanCodegen_CompCert_V318_ClightSemantics_Model_findSymbol (CM p r) (positive_to_lean id) =
    option_to_lean positive_to_lean (Genv.find_symbol ge id).

(** The field layouts: the byte offset and the bitfield of field [f] of the
    struct or union [id], as [eval_Efield_struct] and [eval_Efield_union]
    compute them. *)
Definition struct_field (ge : genv) (id f : ident) : option (Z * bitfield) :=
  match (genv_cenv ge) ! id with
  | Some co => match field_offset ge f (co_members co) with OK df => Some df | Error _ => None end
  | None => None
  end.

Definition union_field (ge : genv) (id f : ident) : option (Z * bitfield) :=
  match (genv_cenv ge) ! id with
  | Some co => match union_field_offset ge f (co_members co) with OK df => Some df | Error _ => None end
  | None => None
  end.

Definition field_to_lean (df : Z * bitfield) :=
  L.Prod_mk_inst3 L.LeanCodegen_CompCert_V318_Concrete_Offset L.LeanCodegen_CompCert_V318_Concrete_Bitfield
    (ofs_to_lean (Ptrofs.repr (fst df))) (bitfield_to_lean (snd df)).

Definition fields_match p r (ge : genv) : Prop :=
  forall id f,
    L.LeanCodegen_CompCert_V318_ClightSemantics_Model_structFieldOffset (CM p r)
      (positive_to_lean id) (positive_to_lean f) = option_to_lean field_to_lean (struct_field ge id f) /\
    L.LeanCodegen_CompCert_V318_ClightSemantics_Model_unionFieldOffset (CM p r)
      (positive_to_lean id) (positive_to_lean f) = option_to_lean field_to_lean (union_field ge id f).

(** The location of an lvalue, from the value [v1] of its operand. *)
Definition var_location (ge : genv) (e : env) (id : ident) (ty : type) : option (block * ptrofs * bitfield) :=
  match e ! id with
  | Some (b, t) => if type_eq t ty then Some (b, Ptrofs.zero, Full) else None
  | None =>
      match Genv.find_symbol ge id with
      | Some b => Some (b, Ptrofs.zero, Full)
      | None => None
      end
  end.

Definition field_location (ge : genv) (t : type) (f : ident) : option (Z * bitfield) :=
  match t with
  | Tstruct id _ => struct_field ge id f
  | Tunion id _ => union_field ge id f
  | _ => None
  end.

Definition location_at (ge : genv) (e : env) (a : expr) (v1 : option val) :
    option (block * ptrofs * bitfield) :=
  match a with
  | Evar id ty => var_location ge e id ty
  | Ederef _ _ => match v1 with Some (Vptr b o) => Some (b, o, Full) | _ => None end
  | Efield a1 f _ =>
      match v1 with
      | Some (Vptr b o) =>
          match field_location ge (typeof a1) f with
          | Some (delta, bf) => Some (b, Ptrofs.add o (Ptrofs.repr delta), bf)
          | None => None
          end
      | _ => None
      end
  | _ => None
  end.

Definition deref_at (m : mem) (ty : type) (l : option (block * ptrofs * bitfield)) : option val :=
  match l with Some (b, o, bf) => deref_value ty m b o bf | None => None end.

Definition address_at (l : option (block * ptrofs * bitfield)) : option val :=
  match l with Some (b, o, Full) => Some (Vptr b o) | _ => None end.

(** The CompCert value of an expression, computed. *)
Fixpoint eval_value (ge : genv) (e : env) (le : temp_env) (m : mem) (a : expr) : option val :=
  match a with
  | Econst_int i _ => Some (Vint i)
  | Econst_float f _ => Some (Vfloat f)
  | Econst_single f _ => Some (Vsingle f)
  | Econst_long i _ => Some (Vlong i)
  | Etempvar id _ => le ! id
  | Eunop op a1 _ =>
      match eval_value ge e le m a1 with
      | Some v1 => sem_unary_operation op v1 (typeof a1) m
      | None => None
      end
  | Ebinop op a1 a2 _ =>
      match eval_value ge e le m a1 with
      | Some v1 =>
          match eval_value ge e le m a2 with
          | Some v2 => sem_binary_operation ge op v1 (typeof a1) v2 (typeof a2) m
          | None => None
          end
      | None => None
      end
  | Ecast a1 t =>
      match eval_value ge e le m a1 with
      | Some v1 => sem_cast v1 (typeof a1) t m
      | None => None
      end
  | Esizeof t' _ => Some (Vptrofs (Ptrofs.repr (sizeof ge t')))
  | Ealignof t' _ => Some (Vptrofs (Ptrofs.repr (alignof ge t')))
  | Evar id ty => deref_at m ty (var_location ge e id ty)
  | Ederef a1 ty => deref_at m ty (location_at ge e (Ederef a1 ty) (eval_value ge e le m a1))
  | Efield a1 f ty => deref_at m ty (location_at ge e (Efield a1 f ty) (eval_value ge e le m a1))
  | Eaddrof a1 _ =>
      address_at (location_at ge e a1
        (match a1 with Ederef a2 _ | Efield a2 _ _ => eval_value ge e le m a2 | _ => None end))
  end.

(** The CompCert location of an lvalue, computed. *)
Definition eval_location (ge : genv) (e : env) (le : temp_env) (m : mem) (a : expr) :
    option (block * ptrofs * bitfield) :=
  location_at ge e a (match a with Ederef a1 _ | Efield a1 _ _ => eval_value ge e le m a1 | _ => None end).

Definition is_lvalue (a : expr) : bool :=
  match a with Evar _ _ | Ederef _ _ | Efield _ _ _ => true | _ => false end.

Lemma eval_value_lvalue ge e le m a :
  is_lvalue a = true -> eval_value ge e le m a = deref_at m (typeof a) (eval_location ge e le m a).
Proof. destruct a; cbn [is_lvalue]; intros h; try discriminate h; reflexivity. Qed.

Lemma eval_value_addrof ge e le m a ty :
  eval_value ge e le m (Eaddrof a ty) = address_at (eval_location ge e le m a).
Proof. reflexivity. Qed.

Lemma eval_lvalue_is_lvalue (ge : genv) e le m a b o bf :
  eval_lvalue ge e le m a b o bf -> is_lvalue a = true.
Proof. intros H. destruct H; reflexivity. Qed.

(** What [eval_value] and [eval_location] compute, [eval_expr] and
    [eval_lvalue] derive. *)
Lemma eval_value_sound (ge : genv) e le m a :
  (forall v, eval_value ge e le m a = Some v -> eval_expr ge e le m a v) /\
  (forall b o bf, eval_location ge e le m a = Some (b, o, bf) -> eval_lvalue ge e le m a b o bf).
Proof.
  assert (lv : forall a, is_lvalue a = true ->
            (forall b o bf, eval_location ge e le m a = Some (b, o, bf) -> eval_lvalue ge e le m a b o bf) ->
            forall v, eval_value ge e le m a = Some v -> eval_expr ge e le m a v).
  { intros a0 La HL v E. rewrite (eval_value_lvalue ge e le m a0 La) in E. unfold deref_at in E.
    destruct (eval_location ge e le m a0) as [[[b o] bf]|] eqn:EL; [|discriminate E].
    apply (eval_Elvalue ge e le m a0 b o bf v (HL b o bf eq_refl)). apply deref_value_sound. exact E. }
  induction a as [i t | f t | f t | i t | id ty | id ty | a1 IH1 ty | a1 IH1 ty
    | op a1 IH1 ty | op a1 IH1 a2 IH2 ty | a1 IH1 ty | a1 IH1 f ty | t' ty | t' ty].
  - split; [|discriminate]. intros v E. injection E as <-. apply eval_Econst_int.
  - split; [|discriminate]. intros v E. injection E as <-. apply eval_Econst_float.
  - split; [|discriminate]. intros v E. injection E as <-. apply eval_Econst_single.
  - split; [|discriminate]. intros v E. injection E as <-. apply eval_Econst_long.
  - assert (HL : forall b o bf, eval_location ge e le m (Evar id ty) = Some (b, o, bf) ->
                   eval_lvalue ge e le m (Evar id ty) b o bf).
    { intros b o bf. cbn [eval_location location_at]. unfold var_location.
      destruct (e ! id) as [[b' t]|] eqn:Ee.
      - destruct (type_eq t ty) as [<-|]; [|discriminate]. intros E. injection E as <- <- <-.
        apply eval_Evar_local. exact Ee.
      - destruct (Genv.find_symbol ge id) as [b'|] eqn:Eg; [|discriminate].
        intros E. injection E as <- <- <-. apply eval_Evar_global; assumption. }
    split; [apply lv; [reflexivity|]|]; exact HL.
  - split; [|discriminate]. intros v E. apply eval_Etempvar. exact E.
  - assert (HL : forall b o bf, eval_location ge e le m (Ederef a1 ty) = Some (b, o, bf) ->
                   eval_lvalue ge e le m (Ederef a1 ty) b o bf).
    { intros b o bf. cbn [eval_location location_at].
      destruct (eval_value ge e le m a1) as [[]|] eqn:E1; try discriminate.
      intros E. injection E as <- <- <-. apply eval_Ederef. apply (proj1 IH1). first [exact E1 | reflexivity]. }
    split; [apply lv; [reflexivity|]|]; exact HL.
  - split; [|discriminate]. intros v E. rewrite eval_value_addrof in E. unfold address_at in E.
    destruct (eval_location ge e le m a1) as [[[b o] [|]]|] eqn:EL; try discriminate E.
    injection E as <-. apply eval_Eaddrof. apply (proj2 IH1). first [exact EL | reflexivity].
  - split; [|discriminate]. intros v E. cbn [eval_value] in E.
    destruct (eval_value ge e le m a1) as [v1|] eqn:E1; [|discriminate E].
    exact (eval_Eunop ge e le m op a1 ty v1 v (proj1 IH1 v1 eq_refl) E).
  - split; [|discriminate]. intros v E. cbn [eval_value] in E.
    destruct (eval_value ge e le m a1) as [v1|] eqn:E1; [|discriminate E].
    destruct (eval_value ge e le m a2) as [v2|] eqn:E2; [|discriminate E].
    exact (eval_Ebinop ge e le m op a1 a2 ty v1 v2 v (proj1 IH1 v1 eq_refl) (proj1 IH2 v2 eq_refl) E).
  - split; [|discriminate]. intros v E. cbn [eval_value] in E.
    destruct (eval_value ge e le m a1) as [v1|] eqn:E1; [|discriminate E].
    exact (eval_Ecast ge e le m a1 ty v1 v (proj1 IH1 v1 eq_refl) E).
  - assert (HL : forall b o bf, eval_location ge e le m (Efield a1 f ty) = Some (b, o, bf) ->
                   eval_lvalue ge e le m (Efield a1 f ty) b o bf).
    { intros b o bf. cbn [eval_location location_at].
      destruct (eval_value ge e le m a1) as [[| i1 | i1 | f1 | f1 | b1 o1]|] eqn:E1; try discriminate.
      destruct (field_location ge (typeof a1) f) as [[delta bf']|] eqn:Ef; [|discriminate].
      intros E. injection E as <- <- <-. unfold field_location in Ef.
      destruct (typeof a1) as [ | | | | | | | id att | id att] eqn:Ty; try discriminate Ef.
      - unfold struct_field in Ef. destruct ((genv_cenv ge) ! id) as [co|] eqn:Ec; [|discriminate Ef].
        destruct (field_offset ge f (co_members co)) as [[d bfd]|] eqn:Fo; [|discriminate Ef].
        injection Ef as <- <-.
        exact (eval_Efield_struct ge e le m a1 f ty b1 o1 id co att d bfd
          (proj1 IH1 _ ltac:(first [exact E1 | reflexivity])) Ty Ec Fo).
      - unfold union_field in Ef. destruct ((genv_cenv ge) ! id) as [co|] eqn:Ec; [|discriminate Ef].
        destruct (union_field_offset ge f (co_members co)) as [[d bfd]|] eqn:Fo; [|discriminate Ef].
        injection Ef as <- <-.
        exact (eval_Efield_union ge e le m a1 f ty b1 o1 id co att d bfd
          (proj1 IH1 _ ltac:(first [exact E1 | reflexivity])) Ty Ec Fo). }
    split; [apply lv; [reflexivity|]|]; exact HL.
  - split; [|discriminate]. intros v E. injection E as <-. apply eval_Esizeof.
  - split; [|discriminate]. intros v E. injection E as <-. apply eval_Ealignof.
Qed.

(** * The forms that read memory, from Lean to CompCert

    The hypotheses per node: [scalar_agree_lean_at] at the scalar nodes,
    [deref_agree] at the type of every node that reads memory ([Evar],
    [Ederef], [Efield]), and none at [Eaddrof] beyond the hypotheses of the
    operand of its lvalue. *)
Fixpoint memory_agree_lean_at p r (ce : composite_env) (s : LMemory p r) (m : mem) (a : expr) : Prop :=
  match a with
  | Econst_int _ _ | Econst_float _ _ | Econst_single _ _ | Econst_long _ _ | Etempvar _ _ => True
  | Eunop op a1 _ => unary_agree_lean p r s m op (typeof a1) /\ memory_agree_lean_at p r ce s m a1
  | Ebinop op a1 a2 _ =>
      binary_agree_lean p r ce s m op (typeof a1) (typeof a2) /\
      memory_agree_lean_at p r ce s m a1 /\ memory_agree_lean_at p r ce s m a2
  | Ecast a1 t => cast_agree_lean p r s m (typeof a1) t /\ memory_agree_lean_at p r ce s m a1
  | Esizeof t' _ => sizeof_agree p r ce t'
  | Ealignof t' _ => alignof_agree p r ce t'
  | Evar _ ty => deref_agree p r s m ty
  | Ederef a1 ty | Efield a1 _ ty => deref_agree p r s m ty /\ memory_agree_lean_at p r ce s m a1
  | Eaddrof a1 _ =>
      match a1 with
      | Ederef a2 _ | Efield a2 _ _ => memory_agree_lean_at p r ce s m a2
      | _ => True
      end
  end.

(** The hypotheses for the location of an lvalue: those of its operand. *)
Definition lvalue_agree_lean_at p r (ce : composite_env) (s : LMemory p r) (m : mem) (a : expr) : Prop :=
  match a with
  | Ederef a1 _ | Efield a1 _ _ => memory_agree_lean_at p r ce s m a1
  | _ => True
  end.

Lemma memory_agree_lean_lvalue p r ce s m a :
  is_lvalue a = true -> memory_agree_lean_at p r ce s m a ->
  deref_agree p r s m (typeof a) /\ lvalue_agree_lean_at p r ce s m a.
Proof. destruct a; cbn; intros h A; try discriminate h; tauto. Qed.

Lemma evalLValue_is_lvalue p r locals temps (s : LMemory p r) a blk ofs bf :
  L.LeanCodegen_CompCert_V318_ClightSemantics_EvalLValue (CM p r) locals temps s a blk ofs bf ->
  Lean.eq (is_lvalue (expr_of_lean a)) true.
Proof. intros DL. destruct DL; apply L.eq_to_leq; reflexivity. Qed.

(** The induction on the Lean derivations, [EvalExpr] and [EvalLValue]
    together, in [SProp]. *)
Lemma eval_expr_lean_memory_leq p r (ge : genv) e le m
    (locals : L.LeanCodegen_CompCert_V318_ClightSemantics_LocalEnvironment (CM p r))
    (temps : L.LeanCodegen_CompCert_V318_ClightSemantics_TempEnvironment (CM p r))
    (s : LMemory p r) :
  temps_match p r temps le -> locals_match p r locals e -> symbols_match p r ge -> fields_match p r ge ->
  forall a v,
  L.LeanCodegen_CompCert_V318_ClightSemantics_EvalExpr (CM p r) locals temps s a v ->
  memory_agree_lean_at p r ge s m (expr_of_lean a) ->
  Lean.eq (option_to_lean val_to_lean (eval_value ge e le m (expr_of_lean a))) (L.Option_some_inst1 _ v).
Proof.
  intros T Lc Sy Fm.
  fix IH 3 with (IHL (a : L.LeanCodegen_CompCert_V318_Clight_Expr)
      (blk : L.LeanCodegen_CompCert_V318_ClightSemantics_Model_Block (CM p r))
      (ofs : L.LeanCodegen_CompCert_V318_ClightSemantics_Model_Offset (CM p r))
      (bf : L.LeanCodegen_CompCert_V318_ClightSemantics_Model_Bitfield (CM p r))
      (DL : L.LeanCodegen_CompCert_V318_ClightSemantics_EvalLValue (CM p r) locals temps s a blk ofs bf)
      {struct DL} :
    lvalue_agree_lean_at p r ge s m (expr_of_lean a) ->
    Lean.eq (option_map loc_to_lean (eval_location ge e le m (expr_of_lean a))) (Some (blk, ofs, bf))).
  - intros a v D.
    destruct D as [b t | b t | b t | b t | x w t H | a blk ofs t DL | a w op res t D1 H
      | a1 w1 a2 w2 op res t D1 D2 H | a w t res D1 H | t' t | t' t | a blk ofs bf w DL H];
      cbn [expr_of_lean].
    + intros _. apply L.eq_to_leq. cbn [option_to_lean val_to_lean eval_value]. rewrite uint32_to_of. reflexivity.
    + intros _. apply L.eq_to_leq. cbn [option_to_lean val_to_lean eval_value].
      rewrite Float.to_of_bits, uint64_to_of. reflexivity.
    + intros _. apply L.eq_to_leq. cbn [option_to_lean val_to_lean eval_value].
      rewrite Float32.to_of_bits, uint32_to_of. reflexivity.
    + intros _. apply L.eq_to_leq. cbn [option_to_lean val_to_lean eval_value]. rewrite uint64_to_of. reflexivity.
    + intros _. apply L.eq_to_leq. cbn [eval_value]. rewrite <- (T (positive_of_lean x)), positive_to_of.
      exact (L.leq_to_eq _ _ H).
    + intros A. change (lvalue_agree_lean_at p r ge s m (expr_of_lean a)) in A.
      pose proof (L.leq_to_eq _ _ (IHL _ _ _ _ DL A)) as EL.
      apply L.eq_to_leq. rewrite eval_value_addrof.
      destruct (eval_location ge e le m (expr_of_lean a)) as [[[b o] bf]|]; cbn in EL; [|discriminate EL].
      injection EL as Eb Eo Ebf. subst blk ofs.
      destruct bf; [reflexivity | discriminate Ebf].
    + cbn [memory_agree_lean_at eval_value]. intros [Au A1]. apply L.eq_to_leq.
      destruct (option_to_lean_some _ _ _ (L.leq_to_eq _ _ (IH _ _ D1 A1))) as (v1 & E1 & <-).
      rewrite E1. lazy beta iota.
      pose proof (L.leq_to_eq _ _ H) as Hs.
      rewrite <- (expr_to_of a), typeOf_to_lean, <- (unary_operation_to_of op) in Hs.
      rewrite (Au v1 res Hs). cbn [option_to_lean]. rewrite val_to_of. reflexivity.
    + cbn [memory_agree_lean_at eval_value]. intros [Ab [A1 A2]]. apply L.eq_to_leq.
      destruct (option_to_lean_some _ _ _ (L.leq_to_eq _ _ (IH _ _ D1 A1))) as (v1 & E1 & <-).
      destruct (option_to_lean_some _ _ _ (L.leq_to_eq _ _ (IH _ _ D2 A2))) as (v2 & E2 & <-).
      rewrite E1, E2. lazy beta iota.
      pose proof (L.leq_to_eq _ _ H) as Hs.
      rewrite <- (expr_to_of a1), <- (expr_to_of a2), !typeOf_to_lean,
        <- (binary_operation_to_of op) in Hs.
      rewrite (Ab v1 v2 res Hs). cbn [option_to_lean]. rewrite val_to_of. reflexivity.
    + cbn [memory_agree_lean_at eval_value]. intros [Ac A1]. apply L.eq_to_leq.
      destruct (option_to_lean_some _ _ _ (L.leq_to_eq _ _ (IH _ _ D1 A1))) as (v1 & E1 & <-).
      rewrite E1. lazy beta iota.
      pose proof (L.leq_to_eq _ _ H) as Hs.
      rewrite <- (expr_to_of a), typeOf_to_lean, <- (type_to_of t) in Hs.
      rewrite (Ac v1 res Hs). cbn [option_to_lean]. rewrite val_to_of. reflexivity.
    + cbn [memory_agree_lean_at eval_value]. intros A. apply L.eq_to_leq. unfold sizeof_agree in A.
      rewrite type_to_of in A. cbn [option_to_lean]. rewrite <- A. reflexivity.
    + cbn [memory_agree_lean_at eval_value]. intros A. apply L.eq_to_leq. unfold alignof_agree in A.
      rewrite type_to_of in A. cbn [option_to_lean]. rewrite <- A. reflexivity.
    + intros A. pose proof (L.leq_to_eq _ _ (evalLValue_is_lvalue p r locals temps s _ _ _ _ DL)) as La.
      destruct (memory_agree_lean_lvalue p r ge s m _ La A) as [Ad AL].
      pose proof (L.leq_to_eq _ _ (IHL _ _ _ _ DL AL)) as EL.
      change (Lean.eq (L.LeanCodegen_CompCert_V318_Concrete_Memory_dereferenceLocation
        (L.LeanCodegen_CompCert_V318_Clight_Expr_typeOf a) s blk ofs bf) (L.Option_some_inst1 _ w)) in H.
      pose proof (L.leq_to_eq _ _ H) as Hd. clear H.
      apply L.eq_to_leq. rewrite (eval_value_lvalue ge e le m _ La). unfold deref_at.
      destruct (eval_location ge e le m (expr_of_lean a)) as [[[b o] bf']|]; cbn in EL; [|discriminate EL].
      injection EL as Eb Eo Ebf. subst blk ofs bf.
      rewrite <- (expr_to_of a), typeOf_to_lean in Hd.
      rewrite <- (Ad b o bf'), Hd. cbn [option_of_lean option_to_lean]. rewrite val_to_of. reflexivity.
  - intros a0 blk0 ofs0 bf0 DL.
    destruct DL as [x blk t H | x blk t H1 H2 | a blk ofs t D1
      | a blk ofs c att f delta bf t D1 Hty Hf | a blk ofs c att f delta bf t D1 Hty Hf];
      cbn [expr_of_lean lvalue_agree_lean_at]; intros A; apply L.eq_to_leq.
    + unfold eval_location, location_at, var_location.
      pose proof (L.leq_to_eq _ _ H) as Hl. rewrite <- (positive_to_of x), Lc in Hl.
      destruct (option_to_lean_some _ _ _ Hl) as ([b' t'] & Ee & Ebt). cbn [fst snd] in Ebt.
      injection Ebt as Eb Et. subst blk t. rewrite Ee, type_of_to.
      destruct (type_eq t' t') as [_|n]; [|congruence]. rewrite zeroOffset_eq. reflexivity.
    + unfold eval_location, location_at, var_location.
      pose proof (L.leq_to_eq _ _ H1) as Hl. rewrite <- (positive_to_of x), Lc in Hl.
      destruct (e ! (positive_of_lean x)); [discriminate Hl|].
      pose proof (L.leq_to_eq _ _ H2) as Hg. rewrite <- (positive_to_of x), Sy in Hg.
      destruct (option_to_lean_some _ _ _ Hg) as (b' & Eg & <-). rewrite Eg, zeroOffset_eq. reflexivity.
    + destruct (option_to_lean_some _ _ _ (L.leq_to_eq _ _ (IH _ _ D1 A))) as (v1 & E1 & Ev).
      unfold eval_location, location_at. rewrite E1.
      destruct v1 as [| | | | | b o]; cbn [val_to_lean] in Ev; try discriminate Ev.
      injection Ev as Eb Eo. subst blk ofs. reflexivity.
    + destruct (option_to_lean_some _ _ _ (L.leq_to_eq _ _ (IH _ _ D1 A))) as (v1 & E1 & Ev).
      unfold eval_location, location_at. rewrite E1.
      destruct v1 as [| | | | | b o]; cbn [val_to_lean] in Ev; try discriminate Ev.
      injection Ev as Eb Eo. subst blk ofs.
      pose proof (L.leq_to_eq _ _ Hty) as Ht. rewrite <- (expr_to_of a), typeOf_to_lean in Ht.
      rewrite <- (type_of_to (typeof (expr_of_lean a))), Ht. cbn [type_of_lean field_location].
      pose proof (L.leq_to_eq _ _ Hf) as Hfo.
      rewrite <- (positive_to_of c), <- (positive_to_of f), (proj1 (Fm _ _)) in Hfo.
      destruct (option_to_lean_some _ _ _ Hfo) as ([d bfd] & Ed & Edb). rewrite Ed.
      unfold field_to_lean in Edb. cbn [fst snd] in Edb. injection Edb as Edl Ebf. subst delta bf.
      change (uint64_to_lean (Ptrofs.to_int64 o)) with (ofs_to_lean o).
      rewrite (addOffset_eq p r o (Ptrofs.repr d)). reflexivity.
    + destruct (option_to_lean_some _ _ _ (L.leq_to_eq _ _ (IH _ _ D1 A))) as (v1 & E1 & Ev).
      unfold eval_location, location_at. rewrite E1.
      destruct v1 as [| | | | | b o]; cbn [val_to_lean] in Ev; try discriminate Ev.
      injection Ev as Eb Eo. subst blk ofs.
      pose proof (L.leq_to_eq _ _ Hty) as Ht. rewrite <- (expr_to_of a), typeOf_to_lean in Ht.
      rewrite <- (type_of_to (typeof (expr_of_lean a))), Ht. cbn [type_of_lean field_location].
      pose proof (L.leq_to_eq _ _ Hf) as Hfo.
      rewrite <- (positive_to_of c), <- (positive_to_of f), (proj2 (Fm _ _)) in Hfo.
      destruct (option_to_lean_some _ _ _ Hfo) as ([d bfd] & Ed & Edb). rewrite Ed.
      unfold field_to_lean in Edb. cbn [fst snd] in Edb. injection Edb as Edl Ebf. subst delta bf.
      change (uint64_to_lean (Ptrofs.to_int64 o)) with (ofs_to_lean o).
      rewrite (addOffset_eq p r o (Ptrofs.repr d)). reflexivity.
Qed.

(** Lean's evaluation gives CompCert's, at the value that [val_to_lean]
    maps to the Lean value. *)
Theorem eval_expr_lean_memory p r (ge : genv) e le m
    (locals : L.LeanCodegen_CompCert_V318_ClightSemantics_LocalEnvironment (CM p r))
    (temps : L.LeanCodegen_CompCert_V318_ClightSemantics_TempEnvironment (CM p r))
    (s : LMemory p r) a v' :
  temps_match p r temps le -> locals_match p r locals e -> symbols_match p r ge -> fields_match p r ge ->
  memory_agree_lean_at p r ge s m a ->
  L.LeanCodegen_CompCert_V318_ClightSemantics_EvalExpr (CM p r) locals temps s (expr_to_lean a) v' ->
  exists v, eval_expr ge e le m a v /\ val_to_lean v = v'.
Proof.
  intros T Lc Sy Fm A D. rewrite <- (expr_of_to a) in A.
  pose proof (L.leq_to_eq _ _ (eval_expr_lean_memory_leq p r ge e le m locals temps s T Lc Sy Fm _ _ D A)) as E.
  rewrite expr_of_to in E.
  destruct (option_to_lean_some _ _ _ E) as (v & E1 & Ev).
  exists v. split; [apply (proj1 (eval_value_sound ge e le m a)); exact E1 | exact Ev].
Qed.

(** The same induction for an lvalue and its location. *)
Lemma eval_lvalue_lean_memory_leq p r (ge : genv) e le m
    (locals : L.LeanCodegen_CompCert_V318_ClightSemantics_LocalEnvironment (CM p r))
    (temps : L.LeanCodegen_CompCert_V318_ClightSemantics_TempEnvironment (CM p r))
    (s : LMemory p r) :
  temps_match p r temps le -> locals_match p r locals e -> symbols_match p r ge -> fields_match p r ge ->
  forall a blk ofs bf,
  L.LeanCodegen_CompCert_V318_ClightSemantics_EvalLValue (CM p r) locals temps s a blk ofs bf ->
  lvalue_agree_lean_at p r ge s m (expr_of_lean a) ->
  Lean.eq (option_map loc_to_lean (eval_location ge e le m (expr_of_lean a))) (Some (blk, ofs, bf)).
Proof.
  intros T Lc Sy Fm a0 blk0 ofs0 bf0 DL.
  pose proof (eval_expr_lean_memory_leq p r ge e le m locals temps s T Lc Sy Fm) as IH.
  destruct DL as [x blk t H | x blk t H1 H2 | a blk ofs t D1
    | a blk ofs c att f delta bf t D1 Hty Hf | a blk ofs c att f delta bf t D1 Hty Hf];
    cbn [expr_of_lean lvalue_agree_lean_at]; intros A; apply L.eq_to_leq.
  - unfold eval_location, location_at, var_location.
    pose proof (L.leq_to_eq _ _ H) as Hl. rewrite <- (positive_to_of x), Lc in Hl.
    destruct (option_to_lean_some _ _ _ Hl) as ([b' t'] & Ee & Ebt). cbn [fst snd] in Ebt.
    injection Ebt as Eb Et. subst blk t. rewrite Ee, type_of_to.
    destruct (type_eq t' t') as [_|n]; [|congruence]. rewrite zeroOffset_eq. reflexivity.
  - unfold eval_location, location_at, var_location.
    pose proof (L.leq_to_eq _ _ H1) as Hl. rewrite <- (positive_to_of x), Lc in Hl.
    destruct (e ! (positive_of_lean x)); [discriminate Hl|].
    pose proof (L.leq_to_eq _ _ H2) as Hg. rewrite <- (positive_to_of x), Sy in Hg.
    destruct (option_to_lean_some _ _ _ Hg) as (b' & Eg & <-). rewrite Eg, zeroOffset_eq. reflexivity.
  - destruct (option_to_lean_some _ _ _ (L.leq_to_eq _ _ (IH _ _ D1 A))) as (v1 & E1 & Ev).
    unfold eval_location, location_at. rewrite E1.
    destruct v1 as [| | | | | b o]; cbn [val_to_lean] in Ev; try discriminate Ev.
    injection Ev as Eb Eo. subst blk ofs. reflexivity.
  - destruct (option_to_lean_some _ _ _ (L.leq_to_eq _ _ (IH _ _ D1 A))) as (v1 & E1 & Ev).
    unfold eval_location, location_at. rewrite E1.
    destruct v1 as [| | | | | b o]; cbn [val_to_lean] in Ev; try discriminate Ev.
    injection Ev as Eb Eo. subst blk ofs.
    pose proof (L.leq_to_eq _ _ Hty) as Ht. rewrite <- (expr_to_of a), typeOf_to_lean in Ht.
    rewrite <- (type_of_to (typeof (expr_of_lean a))), Ht. cbn [type_of_lean field_location].
    pose proof (L.leq_to_eq _ _ Hf) as Hfo.
    rewrite <- (positive_to_of c), <- (positive_to_of f), (proj1 (Fm _ _)) in Hfo.
    destruct (option_to_lean_some _ _ _ Hfo) as ([d bfd] & Ed & Edb). rewrite Ed.
    unfold field_to_lean in Edb. cbn [fst snd] in Edb. injection Edb as Edl Ebf. subst delta bf.
    change (uint64_to_lean (Ptrofs.to_int64 o)) with (ofs_to_lean o).
    rewrite (addOffset_eq p r o (Ptrofs.repr d)). reflexivity.
  - destruct (option_to_lean_some _ _ _ (L.leq_to_eq _ _ (IH _ _ D1 A))) as (v1 & E1 & Ev).
    unfold eval_location, location_at. rewrite E1.
    destruct v1 as [| | | | | b o]; cbn [val_to_lean] in Ev; try discriminate Ev.
    injection Ev as Eb Eo. subst blk ofs.
    pose proof (L.leq_to_eq _ _ Hty) as Ht. rewrite <- (expr_to_of a), typeOf_to_lean in Ht.
    rewrite <- (type_of_to (typeof (expr_of_lean a))), Ht. cbn [type_of_lean field_location].
    pose proof (L.leq_to_eq _ _ Hf) as Hfo.
    rewrite <- (positive_to_of c), <- (positive_to_of f), (proj2 (Fm _ _)) in Hfo.
    destruct (option_to_lean_some _ _ _ Hfo) as ([d bfd] & Ed & Edb). rewrite Ed.
    unfold field_to_lean in Edb. cbn [fst snd] in Edb. injection Edb as Edl Ebf. subst delta bf.
    change (uint64_to_lean (Ptrofs.to_int64 o)) with (ofs_to_lean o).
    rewrite (addOffset_eq p r o (Ptrofs.repr d)). reflexivity.
Qed.

(** Lean's location of an lvalue gives CompCert's, at the location that
    [loc_to_lean] maps to the Lean one. *)
Theorem eval_lvalue_lean_memory p r (ge : genv) e le m
    (locals : L.LeanCodegen_CompCert_V318_ClightSemantics_LocalEnvironment (CM p r))
    (temps : L.LeanCodegen_CompCert_V318_ClightSemantics_TempEnvironment (CM p r))
    (s : LMemory p r) a blk ofs bf :
  temps_match p r temps le -> locals_match p r locals e -> symbols_match p r ge -> fields_match p r ge ->
  lvalue_agree_lean_at p r ge s m a ->
  L.LeanCodegen_CompCert_V318_ClightSemantics_EvalLValue (CM p r) locals temps s (expr_to_lean a) blk ofs bf ->
  exists b o bf', eval_lvalue ge e le m a b o bf' /\ loc_to_lean (b, o, bf') = (blk, ofs, bf).
Proof.
  intros T Lc Sy Fm A DL. rewrite <- (expr_of_to a) in A.
  pose proof (L.leq_to_eq _ _
    (eval_lvalue_lean_memory_leq p r ge e le m locals temps s T Lc Sy Fm _ _ _ _ DL A)) as E.
  rewrite expr_of_to in E.
  destruct (eval_location ge e le m a) as [[[b o] bf']|] eqn:EL; cbn [option_map] in E; [|discriminate E].
  injection E as Eb Eo Ebf. exists b, o, bf'. split; [apply (proj2 (eval_value_sound ge e le m a)); exact EL | cbn [loc_to_lean]; rewrite Eb, Eo, Ebf; reflexivity].
Qed.

(** * The forms that read memory, from CompCert to Lean

    The hypotheses per node: [scalar_agree_at] at the scalar nodes and
    [deref_agree] at the nodes that read memory, as in
    [memory_agree_lean_at]. *)
Fixpoint memory_agree_at p r (ce : composite_env) (s : LMemory p r) (m : mem) (a : expr) : Prop :=
  match a with
  | Econst_int _ _ | Econst_float _ _ | Econst_single _ _ | Econst_long _ _ | Etempvar _ _ => True
  | Eunop op a1 _ => unary_agree p r s m op (typeof a1) /\ memory_agree_at p r ce s m a1
  | Ebinop op a1 a2 _ =>
      binary_agree p r ce s m op (typeof a1) (typeof a2) /\
      memory_agree_at p r ce s m a1 /\ memory_agree_at p r ce s m a2
  | Ecast a1 t => cast_agree p r s m (typeof a1) t /\ memory_agree_at p r ce s m a1
  | Esizeof t' _ => sizeof_agree p r ce t'
  | Ealignof t' _ => alignof_agree p r ce t'
  | Evar _ ty => deref_agree p r s m ty
  | Ederef a1 ty | Efield a1 _ ty => deref_agree p r s m ty /\ memory_agree_at p r ce s m a1
  | Eaddrof a1 _ =>
      match a1 with
      | Ederef a2 _ | Efield a2 _ _ => memory_agree_at p r ce s m a2
      | _ => True
      end
  end.

Definition lvalue_agree_at p r (ce : composite_env) (s : LMemory p r) (m : mem) (a : expr) : Prop :=
  match a with
  | Ederef a1 _ | Efield a1 _ _ => memory_agree_at p r ce s m a1
  | _ => True
  end.

Lemma memory_agree_lvalue p r ce s m a :
  is_lvalue a = true -> memory_agree_at p r ce s m a ->
  deref_agree p r s m (typeof a) /\ lvalue_agree_at p r ce s m a.
Proof. destruct a; cbn; intros h A; try discriminate h; tauto. Qed.

(** The induction on the CompCert derivations, [eval_expr] and
    [eval_lvalue] together, with the conclusions in [Box]. *)
Lemma eval_expr_lvalue_box p r (ge : genv) e le m
    (locals : L.LeanCodegen_CompCert_V318_ClightSemantics_LocalEnvironment (CM p r))
    (temps : L.LeanCodegen_CompCert_V318_ClightSemantics_TempEnvironment (CM p r))
    (s : LMemory p r) :
  temps_match p r temps le -> locals_match p r locals e -> symbols_match p r ge -> fields_match p r ge ->
  (forall a v, eval_expr ge e le m a v -> memory_agree_at p r ge s m a ->
     Box (L.LeanCodegen_CompCert_V318_ClightSemantics_EvalExpr (CM p r) locals temps s
            (expr_to_lean a) (val_to_lean v))) /\
  (forall a b o bf, eval_lvalue ge e le m a b o bf -> lvalue_agree_at p r ge s m a ->
     Box (L.LeanCodegen_CompCert_V318_ClightSemantics_EvalLValue (CM p r) locals temps s
            (expr_to_lean a) (positive_to_lean b) (ofs_to_lean o) (bitfield_to_lean bf))).
Proof.
  intros T Lc Sy Fm. apply eval_expr_lvalue_ind.
  - intros i ty _. apply box.
    exact (L.LeanCodegen_CompCert_V318_ClightSemantics_EvalExpr_constInt (CM p r) locals temps s
      (uint32_to_lean i) (type_to_lean ty)).
  - intros f ty _. apply box.
    exact (L.LeanCodegen_CompCert_V318_ClightSemantics_EvalExpr_constFloat (CM p r) locals temps s
      (uint64_to_lean (Float.to_bits f)) (type_to_lean ty)).
  - intros f ty _. apply box.
    exact (L.LeanCodegen_CompCert_V318_ClightSemantics_EvalExpr_constSingle (CM p r) locals temps s
      (uint32_to_lean (Float32.to_bits f)) (type_to_lean ty)).
  - intros i ty _. apply box.
    exact (L.LeanCodegen_CompCert_V318_ClightSemantics_EvalExpr_constLong (CM p r) locals temps s
      (uint64_to_lean i) (type_to_lean ty)).
  - intros id ty v E _. apply box.
    apply (L.LeanCodegen_CompCert_V318_ClightSemantics_EvalExpr_temp (CM p r) locals temps s
      (positive_to_lean id) (val_to_lean v) (type_to_lean ty)).
    apply L.eq_to_leq. rewrite (T id), E. reflexivity.
  - intros a ty loc ofs _ IHL A. destruct (IHL A) as [DL]. apply box.
    exact (L.LeanCodegen_CompCert_V318_ClightSemantics_EvalExpr_addressOf (CM p r) locals temps s
      (expr_to_lean a) (positive_to_lean loc) (ofs_to_lean ofs) (type_to_lean ty) DL).
  - intros op a ty v1 v _ IH1 Hs [Au A1]. destruct (IH1 A1) as [E1]. apply box.
    apply (L.LeanCodegen_CompCert_V318_ClightSemantics_EvalExpr_unary (CM p r) locals temps s
      (expr_to_lean a) (val_to_lean v1) (unary_operation_to_lean op) (val_to_lean v)
      (type_to_lean ty) E1).
    apply L.eq_to_leq. rewrite typeOf_to_lean. exact (Au v1 v Hs).
  - intros op a1 a2 ty v1 v2 v _ IH1 _ IH2 Hs [Ab [A1 A2]].
    destruct (IH1 A1) as [E1]. destruct (IH2 A2) as [E2]. apply box.
    apply (L.LeanCodegen_CompCert_V318_ClightSemantics_EvalExpr_binary (CM p r) locals temps s
      (expr_to_lean a1) (val_to_lean v1) (expr_to_lean a2) (val_to_lean v2)
      (binary_operation_to_lean op) (val_to_lean v) (type_to_lean ty) E1 E2).
    apply L.eq_to_leq. rewrite !typeOf_to_lean. exact (Ab v1 v2 v Hs).
  - intros a ty v1 v _ IH1 Hs [Ac A1]. destruct (IH1 A1) as [E1]. apply box.
    apply (L.LeanCodegen_CompCert_V318_ClightSemantics_EvalExpr_cast (CM p r) locals temps s
      (expr_to_lean a) (val_to_lean v1) (type_to_lean ty) (val_to_lean v) E1).
    apply L.eq_to_leq. rewrite typeOf_to_lean. exact (Ac v1 v Hs).
  - intros t' ty A. cbn [memory_agree_at] in A. unfold sizeof_agree in A. rewrite <- A. apply box.
    exact (L.LeanCodegen_CompCert_V318_ClightSemantics_EvalExpr_sizeOf (CM p r) locals temps s
      (type_to_lean t') (type_to_lean ty)).
  - intros t' ty A. cbn [memory_agree_at] in A. unfold alignof_agree in A. rewrite <- A. apply box.
    exact (L.LeanCodegen_CompCert_V318_ClightSemantics_EvalExpr_alignOf (CM p r) locals temps s
      (type_to_lean t') (type_to_lean ty)).
  - intros a loc ofs bf v H IHL Hd A.
    destruct (memory_agree_lvalue p r ge s m a (eval_lvalue_is_lvalue ge e le m a loc ofs bf H) A)
      as [Ad AL].
    destruct (IHL AL) as [DL]. apply box.
    apply (L.LeanCodegen_CompCert_V318_ClightSemantics_EvalExpr_lvalue (CM p r) locals temps s
      (expr_to_lean a) (positive_to_lean loc) (ofs_to_lean ofs) (bitfield_to_lean bf) (val_to_lean v) DL).
    change (Lean.eq (L.LeanCodegen_CompCert_V318_Concrete_Memory_dereferenceLocation
      (L.LeanCodegen_CompCert_V318_Clight_Expr_typeOf (expr_to_lean a)) s (positive_to_lean loc)
      (ofs_to_lean ofs) (bitfield_to_lean bf)) (L.Option_some_inst1 _ (val_to_lean v))).
    apply L.eq_to_leq. rewrite typeOf_to_lean. apply option_of_lean_val_some.
    rewrite (Ad loc ofs bf). apply deref_value_of_deref_loc. exact Hd.
  - intros id l ty E _. rewrite <- (zeroOffset_eq p r). apply box.
    apply (L.LeanCodegen_CompCert_V318_ClightSemantics_EvalLValue_local (CM p r) locals temps s
      (positive_to_lean id) (positive_to_lean l) (type_to_lean ty)).
    apply L.eq_to_leq. rewrite Lc, E. reflexivity.
  - intros id l ty E G _. rewrite <- (zeroOffset_eq p r). apply box.
    apply (L.LeanCodegen_CompCert_V318_ClightSemantics_EvalLValue_global (CM p r) locals temps s
      (positive_to_lean id) (positive_to_lean l) (type_to_lean ty)).
    + apply L.eq_to_leq. rewrite Lc, E. reflexivity.
    + apply L.eq_to_leq. rewrite Sy, G. reflexivity.
  - intros a ty l ofs _ IH1 A. destruct (IH1 A) as [E1]. apply box.
    exact (L.LeanCodegen_CompCert_V318_ClightSemantics_EvalLValue_dereference (CM p r) locals temps s
      (expr_to_lean a) (positive_to_lean l) (ofs_to_lean ofs) (type_to_lean ty) E1).
  - intros a i ty l ofs id co att delta bf _ IH1 Ty Ec Fo A. destruct (IH1 A) as [E1].
    rewrite <- (addOffset_eq p r). apply box.
    apply (L.LeanCodegen_CompCert_V318_ClightSemantics_EvalLValue_structField (CM p r) locals temps s
      (expr_to_lean a) (positive_to_lean l) (ofs_to_lean ofs) (positive_to_lean id) (attr_to_lean att)
      (positive_to_lean i) (ofs_to_lean (Ptrofs.repr delta)) (bitfield_to_lean bf) (type_to_lean ty) E1).
    + apply L.eq_to_leq. rewrite typeOf_to_lean, Ty. reflexivity.
    + apply L.eq_to_leq. rewrite (proj1 (Fm id i)). unfold struct_field. rewrite Ec, Fo. reflexivity.
  - intros a i ty l ofs id co att delta bf _ IH1 Ty Ec Fo A. destruct (IH1 A) as [E1].
    rewrite <- (addOffset_eq p r). apply box.
    apply (L.LeanCodegen_CompCert_V318_ClightSemantics_EvalLValue_unionField (CM p r) locals temps s
      (expr_to_lean a) (positive_to_lean l) (ofs_to_lean ofs) (positive_to_lean id) (attr_to_lean att)
      (positive_to_lean i) (ofs_to_lean (Ptrofs.repr delta)) (bitfield_to_lean bf) (type_to_lean ty) E1).
    + apply L.eq_to_leq. rewrite typeOf_to_lean, Ty. reflexivity.
    + apply L.eq_to_leq. rewrite (proj2 (Fm id i)). unfold union_field. rewrite Ec, Fo. reflexivity.
Qed.

(** CompCert's evaluation gives Lean's, at the image of the expression and
    the value. *)
Theorem eval_expr_memory p r (ge : genv) e le m
    (locals : L.LeanCodegen_CompCert_V318_ClightSemantics_LocalEnvironment (CM p r))
    (temps : L.LeanCodegen_CompCert_V318_ClightSemantics_TempEnvironment (CM p r))
    (s : LMemory p r) a v :
  temps_match p r temps le -> locals_match p r locals e -> symbols_match p r ge -> fields_match p r ge ->
  memory_agree_at p r ge s m a -> eval_expr ge e le m a v ->
  L.LeanCodegen_CompCert_V318_ClightSemantics_EvalExpr (CM p r) locals temps s
    (expr_to_lean a) (val_to_lean v).
Proof.
  intros T Lc Sy Fm A H.
  destruct (proj1 (eval_expr_lvalue_box p r ge e le m locals temps s T Lc Sy Fm) a v H A) as [D].
  exact D.
Qed.

(** The same for an lvalue and its location. *)
Theorem eval_lvalue_memory p r (ge : genv) e le m
    (locals : L.LeanCodegen_CompCert_V318_ClightSemantics_LocalEnvironment (CM p r))
    (temps : L.LeanCodegen_CompCert_V318_ClightSemantics_TempEnvironment (CM p r))
    (s : LMemory p r) a b o bf :
  temps_match p r temps le -> locals_match p r locals e -> symbols_match p r ge -> fields_match p r ge ->
  lvalue_agree_at p r ge s m a -> eval_lvalue ge e le m a b o bf ->
  L.LeanCodegen_CompCert_V318_ClightSemantics_EvalLValue (CM p r) locals temps s
    (expr_to_lean a) (positive_to_lean b) (ofs_to_lean o) (bitfield_to_lean bf).
Proof.
  intros T Lc Sy Fm A H.
  destruct (proj2 (eval_expr_lvalue_box p r ge e le m locals temps s T Lc Sy Fm) a b o bf H A) as [D].
  exact D.
Qed.
