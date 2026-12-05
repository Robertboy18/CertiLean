(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** Correspondence between CompCert 3.18's Clight statements
    ([Clight.statement] and [Clight.labeled_statements]), with their external
    functions and signatures, and the imported Lean model
    [LeanCodegen.CompCert.V318.Clight.Statement] (the overview is in
    README.md, "What it checks").

    The translation goes from Lean to CompCert ([stmt_of_lean]).  The name of
    an external function is a Lean [String] on one side, whose bytes are
    valid UTF-8 ([String.isValidUTF8]), and a CompCert [string] on the other,
    which is any byte sequence: [string_of_lean] maps a string to its bytes
    and is injective, not surjective.  Everything else corresponds
    bijectively: expressions ([rocq/Expr.v]), types ([rocq/Types.v]),
    signatures, memory chunks and [AST.typ] (below).  Hence [stmt_of_lean]
    is injective ([stmt_of_lean_injective]), and a CompCert statement is in
    its image when the external function of each of its [Sbuiltin]
    statements is ([stmt_of_lean_surjective]).  A statement without
    [Sbuiltin], which is every statement the Lean code generator emits
    (LeanCodegen/ToClight never builds [Statement.builtin]), satisfies this
    hypothesis: for it, [builtins_from_lean] reduces to a conjunction of
    [True]. *)
From Stdlib Require Import ZArith NArith Lia.
From Stdlib Require Ascii String.
From compcert Require Import Coqlib Integers Floats AST Ctypes Cop Clight.
From LeanImport Require Lean.
Require Bridge.ImportStep.
Require Import Bridge.Types Bridge.Expr.

Local Abbreviation LList := Bridge.ImportStep.List_inst1.
Local Abbreviation LOption := Bridge.ImportStep.Option_inst1.
Local Abbreviation LUInt8 := Bridge.ImportStep.UInt8.
Local Abbreviation LString := Bridge.ImportStep.String.
Local Abbreviation LSignature := Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Signature.
Local Abbreviation LExternalFunction := Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_ExternalFunction.
Local Abbreviation LStatement := Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Statement.
Local Abbreviation LLabeledStatements := Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_LabeledStatements.

Strategy expand [bitvec_modulus].

(** * Lists and options *)

Fixpoint list_to_lean {A B} (f : A -> B) (l : list A) : LList B :=
  match l with
  | nil => Bridge.ImportStep.List_nil_inst1 _
  | cons x xs => Bridge.ImportStep.List_cons_inst1 _ (f x) (list_to_lean f xs)
  end.
Fixpoint list_of_lean {A B} (f : A -> B) (l : LList A) : list B :=
  match l with
  | Bridge.ImportStep.List_nil_inst1 _ => nil
  | Bridge.ImportStep.List_cons_inst1 _ x xs => cons (f x) (list_of_lean f xs)
  end.

Lemma list_of_to {A B} (f : A -> B) (g : B -> A) (h : forall a, g (f a) = a) l :
  list_of_lean g (list_to_lean f l) = l.
Proof. induction l; cbn; rewrite ?h; congruence. Qed.
Lemma list_to_of {A B} (f : A -> B) (g : B -> A) (h : forall b, f (g b) = b) l :
  list_to_lean f (list_of_lean g l) = l.
Proof. induction l; cbn; rewrite ?h; congruence. Qed.

Lemma list_of_lean_injective {A B} (f : A -> B) (h : forall a b, f a = f b -> a = b) l1 l2 :
  list_of_lean f l1 = list_of_lean f l2 -> l1 = l2.
Proof.
  revert l2. induction l1 as [|x xs IH]; intros [|y ys]; cbn; intro e;
    try discriminate e; try reflexivity.
  injection e as e1 e2. rewrite (h _ _ e1), (IH _ e2). reflexivity.
Qed.

Lemma option_of_lean_injective {A B} (f : A -> B) (h : forall a b, f a = f b -> a = b) o1 o2 :
  option_of_lean f o1 = option_of_lean f o2 -> o1 = o2.
Proof.
  destruct o1 as [|a1], o2 as [|a2]; cbn; intro e; try discriminate e; try reflexivity.
  injection e as e. rewrite (h _ _ e). reflexivity.
Qed.

(** The translations of [rocq/Types.v] and [rocq/Expr.v] are injective. *)
Lemma positive_of_lean_injective p1 p2 : positive_of_lean p1 = positive_of_lean p2 -> p1 = p2.
Proof. intro e. rewrite <- (positive_to_of p1), <- (positive_to_of p2), e. reflexivity. Qed.
Lemma Z_of_lean_injective i1 i2 : Z_of_lean i1 = Z_of_lean i2 -> i1 = i2.
Proof. intro e. rewrite <- (Z_to_of i1), <- (Z_to_of i2), e. reflexivity. Qed.
Lemma typelist_of_lean_injective l1 l2 : typelist_of_lean l1 = typelist_of_lean l2 -> l1 = l2.
Proof. intro e. rewrite <- (typelist_to_of l1), <- (typelist_to_of l2), e. reflexivity. Qed.
Lemma expr_of_lean_injective e1 e2 : expr_of_lean e1 = expr_of_lean e2 -> e1 = e2.
Proof. intro e. rewrite <- (expr_to_of e1), <- (expr_to_of e2), e. reflexivity. Qed.

(** * Strings: their bytes *)

(** A byte of Lean's [UInt8] as an [ascii] character: its unsigned value. *)
Definition byte_of_lean (b : LUInt8) : Ascii.ascii :=
  Ascii.ascii_of_N
    (Lean.N_of_Nat (Lean.val _ (Bridge.ImportStep.toFin _ (Bridge.ImportStep.toBitVec1 b)))).

Lemma byte_of_lean_injective b1 b2 : byte_of_lean b1 = byte_of_lean b2 -> b1 = b2.
Proof.
  destruct b1 as [[[v1 h1]]], b2 as [[[v2 h2]]]. unfold byte_of_lean.
  cbn [Lean.val Bridge.ImportStep.toFin Bridge.ImportStep.toBitVec1].
  intro e. apply (f_equal Ascii.N_of_ascii) in e.
  pose proof (bitvec_lt_inv _ _ h1) as k1. pose proof (bitvec_lt_inv _ _ h2) as k2.
  change (Lean.N_of_Nat _) with 8%N in k1 at 2. change (Lean.N_of_Nat _) with 8%N in k2 at 2.
  change (2 ^ 8)%N with 256%N in k1, k2.
  rewrite !Ascii.N_ascii_embedding in e by assumption.
  f_equal. f_equal. apply fin_ext.
  rewrite <- (Nat_of_N_of_Nat v1), <- (Nat_of_N_of_Nat v2), e. reflexivity.
Qed.

(** A Lean [String] as the CompCert [string] of its UTF-8 bytes. *)
Definition string_of_lean (s : LString) : String.string :=
  String.string_of_list_ascii
    (list_of_lean byte_of_lean
       (Bridge.ImportStep.toList0 _ (Bridge.ImportStep.data (Bridge.ImportStep.toByteArray s)))).

(** Two Lean strings with the same bytes are equal: [String.isValidUTF8] is
    a proof, in [SProp]. *)
Lemma string_of_lean_injective s1 s2 : string_of_lean s1 = string_of_lean s2 -> s1 = s2.
Proof.
  destruct s1 as [[[l1]] p1], s2 as [[[l2]] p2]. unfold string_of_lean.
  cbn [Bridge.ImportStep.toList0 Bridge.ImportStep.data Bridge.ImportStep.toByteArray].
  intro e. apply (f_equal String.list_ascii_of_string) in e.
  rewrite !String.list_ascii_of_string_of_list_ascii in e.
  apply (list_of_lean_injective _ byte_of_lean_injective) in e. subst l2. reflexivity.
Qed.

(** * Signatures, memory chunks, [AST.typ] and external functions *)

(** [ExternalType] versus [AST.xtype]: the same 13 constructors. *)
Definition xtype_to_lean (x : xtype) : Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_ExternalType :=
  match x with
  | Xbool => Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_ExternalType_bool
  | Xint8signed => Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_ExternalType_int8Signed
  | Xint8unsigned => Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_ExternalType_int8Unsigned
  | Xint16signed => Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_ExternalType_int16Signed
  | Xint16unsigned => Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_ExternalType_int16Unsigned
  | Xint => Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_ExternalType_int
  | Xfloat => Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_ExternalType_float
  | Xlong => Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_ExternalType_long
  | Xsingle => Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_ExternalType_single
  | Xptr => Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_ExternalType_pointer
  | Xany32 => Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_ExternalType_any32
  | Xany64 => Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_ExternalType_any64
  | Xvoid => Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_ExternalType_void
  end.
Definition xtype_of_lean (x : Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_ExternalType) : xtype :=
  match x with
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_ExternalType_bool => Xbool
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_ExternalType_int8Signed => Xint8signed
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_ExternalType_int8Unsigned => Xint8unsigned
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_ExternalType_int16Signed => Xint16signed
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_ExternalType_int16Unsigned => Xint16unsigned
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_ExternalType_int => Xint
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_ExternalType_float => Xfloat
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_ExternalType_long => Xlong
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_ExternalType_single => Xsingle
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_ExternalType_pointer => Xptr
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_ExternalType_any32 => Xany32
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_ExternalType_any64 => Xany64
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_ExternalType_void => Xvoid
  end.
Lemma xtype_of_to x : xtype_of_lean (xtype_to_lean x) = x.
Proof. destruct x; reflexivity. Qed.
Lemma xtype_to_of x : xtype_to_lean (xtype_of_lean x) = x.
Proof. destruct x; reflexivity. Qed.
(** [MemoryChunk] versus [AST.memory_chunk]: the same 11 constructors. *)
Definition chunk_to_lean (x : memory_chunk) : Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_MemoryChunk :=
  match x with
  | Mbool => Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_MemoryChunk_bool
  | Mint8signed => Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_MemoryChunk_int8Signed
  | Mint8unsigned => Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_MemoryChunk_int8Unsigned
  | Mint16signed => Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_MemoryChunk_int16Signed
  | Mint16unsigned => Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_MemoryChunk_int16Unsigned
  | Mint32 => Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_MemoryChunk_int32
  | Mint64 => Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_MemoryChunk_int64
  | Mfloat32 => Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_MemoryChunk_float32
  | Mfloat64 => Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_MemoryChunk_float64
  | Many32 => Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_MemoryChunk_any32
  | Many64 => Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_MemoryChunk_any64
  end.
Definition chunk_of_lean (x : Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_MemoryChunk) : memory_chunk :=
  match x with
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_MemoryChunk_bool => Mbool
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_MemoryChunk_int8Signed => Mint8signed
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_MemoryChunk_int8Unsigned => Mint8unsigned
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_MemoryChunk_int16Signed => Mint16signed
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_MemoryChunk_int16Unsigned => Mint16unsigned
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_MemoryChunk_int32 => Mint32
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_MemoryChunk_int64 => Mint64
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_MemoryChunk_float32 => Mfloat32
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_MemoryChunk_float64 => Mfloat64
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_MemoryChunk_any32 => Many32
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_MemoryChunk_any64 => Many64
  end.
Lemma chunk_of_to x : chunk_of_lean (chunk_to_lean x) = x.
Proof. destruct x; reflexivity. Qed.
Lemma chunk_to_of x : chunk_to_lean (chunk_of_lean x) = x.
Proof. destruct x; reflexivity. Qed.
(** [LowType] versus [AST.typ]: the same 6 constructors. *)
Definition typ_to_lean (x : AST.typ) : Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_LowType :=
  match x with
  | AST.Tint => Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_LowType_int
  | AST.Tfloat => Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_LowType_float
  | AST.Tlong => Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_LowType_long
  | AST.Tsingle => Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_LowType_single
  | AST.Tany32 => Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_LowType_any32
  | AST.Tany64 => Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_LowType_any64
  end.
Definition typ_of_lean (x : Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_LowType) : AST.typ :=
  match x with
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_LowType_int => AST.Tint
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_LowType_float => AST.Tfloat
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_LowType_long => AST.Tlong
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_LowType_single => AST.Tsingle
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_LowType_any32 => AST.Tany32
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_LowType_any64 => AST.Tany64
  end.
Lemma typ_of_to x : typ_of_lean (typ_to_lean x) = x.
Proof. destruct x; reflexivity. Qed.
Lemma typ_to_of x : typ_to_lean (typ_of_lean x) = x.
Proof. destruct x; reflexivity. Qed.

Definition signature_to_lean (s : signature) : LSignature :=
  Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Signature_mk
    (list_to_lean xtype_to_lean (sig_args s)) (xtype_to_lean (sig_res s)) (cc_to_lean (sig_cc s)).
Definition signature_of_lean (s : LSignature) : signature :=
  mksignature (list_of_lean xtype_of_lean (Bridge.ImportStep.arguments s))
    (xtype_of_lean (Bridge.ImportStep.result s)) (cc_of_lean (Bridge.ImportStep.callingConvention s)).

Lemma signature_of_to s : signature_of_lean (signature_to_lean s) = s.
Proof.
  destruct s as [args res cc]. unfold signature_of_lean, signature_to_lean.
  cbn [Bridge.ImportStep.arguments Bridge.ImportStep.result Bridge.ImportStep.callingConvention].
  rewrite (list_of_to _ _ xtype_of_to), xtype_of_to, cc_of_to. reflexivity.
Qed.
Lemma signature_to_of s : signature_to_lean (signature_of_lean s) = s.
Proof.
  unfold signature_of_lean, signature_to_lean. cbn [sig_args sig_res sig_cc].
  rewrite (list_to_of _ _ xtype_to_of), xtype_to_of, cc_to_of. reflexivity.
Qed.
Lemma signature_of_lean_injective s1 s2 : signature_of_lean s1 = signature_of_lean s2 -> s1 = s2.
Proof. intro e. rewrite <- (signature_to_of s1), <- (signature_to_of s2), e. reflexivity. Qed.

Lemma chunk_of_lean_injective c1 c2 : chunk_of_lean c1 = chunk_of_lean c2 -> c1 = c2.
Proof. intro e. rewrite <- (chunk_to_of c1), <- (chunk_to_of c2), e. reflexivity. Qed.
Lemma typ_of_lean_injective t1 t2 : typ_of_lean t1 = typ_of_lean t2 -> t1 = t2.
Proof. intro e. rewrite <- (typ_to_of t1), <- (typ_to_of t2), e. reflexivity. Qed.

(** [ExternalFunction] versus [AST.external_function], constructor by constructor. *)
Definition ef_of_lean (e : LExternalFunction) : external_function :=
  match e with
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_ExternalFunction_external n sg =>
      EF_external (string_of_lean n) (signature_of_lean sg)
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_ExternalFunction_builtin n sg =>
      EF_builtin (string_of_lean n) (signature_of_lean sg)
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_ExternalFunction_runtime n sg =>
      EF_runtime (string_of_lean n) (signature_of_lean sg)
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_ExternalFunction_volatileLoad c =>
      EF_vload (chunk_of_lean c)
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_ExternalFunction_volatileStore c =>
      EF_vstore (chunk_of_lean c)
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_ExternalFunction_malloc =>
      EF_malloc
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_ExternalFunction_free =>
      EF_free
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_ExternalFunction_memcpy sz al =>
      EF_memcpy (Z_of_lean sz) (Z_of_lean al)
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_ExternalFunction_annotation k t args =>
      EF_annot (positive_of_lean k) (string_of_lean t) (list_of_lean typ_of_lean args)
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_ExternalFunction_annotationValue k t a =>
      EF_annot_val (positive_of_lean k) (string_of_lean t) (typ_of_lean a)
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_ExternalFunction_inlineAssembly t sg cl =>
      EF_inline_asm (string_of_lean t) (signature_of_lean sg) (list_of_lean string_of_lean cl)
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_ExternalFunction_debug k t args =>
      EF_debug (positive_of_lean k) (positive_of_lean t) (list_of_lean typ_of_lean args)
  end.

Ltac component_injective :=
  first
    [ reflexivity
    | apply positive_of_lean_injective; assumption
    | apply Z_of_lean_injective; assumption
    | apply string_of_lean_injective; assumption
    | apply signature_of_lean_injective; assumption
    | apply chunk_of_lean_injective; assumption
    | apply typ_of_lean_injective; assumption
    | apply (list_of_lean_injective _ typ_of_lean_injective); assumption
    | apply (list_of_lean_injective _ string_of_lean_injective); assumption
    | apply expr_of_lean_injective; assumption
    | apply typelist_of_lean_injective; assumption
    | apply (list_of_lean_injective _ expr_of_lean_injective); assumption
    | apply (option_of_lean_injective _ positive_of_lean_injective); assumption
    | apply (option_of_lean_injective _ expr_of_lean_injective); assumption
    | apply (option_of_lean_injective _ Z_of_lean_injective); assumption ].

(** [injection] splits an equality of signatures into one per field; with
    [signature_of_lean] opaque, these are equalities of fields of the images,
    which [signature_component_injective] recombines. *)
Ltac signature_component_injective :=
  match goal with
  | |- ?s1 = ?s2 :> LSignature =>
      apply signature_of_lean_injective;
      destruct (signature_of_lean s1) as [? ? [? ? ?]], (signature_of_lean s2) as [? ? [? ? ?]];
      cbn in *; congruence
  end.

Local Opaque signature_of_lean.
Lemma ef_of_lean_injective e1 e2 : ef_of_lean e1 = ef_of_lean e2 -> e1 = e2.
Proof.
  destruct e1, e2; cbn [ef_of_lean]; intro e; try discriminate e; try reflexivity;
    injection e; intros; f_equal; first [component_injective | signature_component_injective].
Qed.
Local Transparent signature_of_lean.

(** * Statements *)

(** [Statement] and [LabeledStatements] versus [statement] and
    [labeled_statements], constructor by constructor. *)
Fixpoint stmt_of_lean (s : LStatement) : statement :=
  match s with
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Statement_skip =>
      Sskip
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Statement_assign l r =>
      Sassign (expr_of_lean l) (expr_of_lean r)
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Statement_setTemp x v =>
      Sset (positive_of_lean x) (expr_of_lean v)
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Statement_call r f args =>
      Scall (option_of_lean positive_of_lean r) (expr_of_lean f)
        (list_of_lean expr_of_lean args)
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Statement_builtin r ef tys args =>
      Sbuiltin (option_of_lean positive_of_lean r) (ef_of_lean ef)
        (typelist_of_lean tys) (list_of_lean expr_of_lean args)
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Statement_sequence a b =>
      Ssequence (stmt_of_lean a) (stmt_of_lean b)
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Statement_ifThenElse c a b =>
      Sifthenelse (expr_of_lean c) (stmt_of_lean a) (stmt_of_lean b)
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Statement_loop a b =>
      Sloop (stmt_of_lean a) (stmt_of_lean b)
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Statement_break =>
      Sbreak
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Statement_continue =>
      Scontinue
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Statement_return v =>
      Sreturn (option_of_lean expr_of_lean v)
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Statement_switch v cases =>
      Sswitch (expr_of_lean v) (labeled_of_lean cases)
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Statement_label x b =>
      Slabel (positive_of_lean x) (stmt_of_lean b)
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Statement_goto x =>
      Sgoto (positive_of_lean x)
  end
with labeled_of_lean (l : LLabeledStatements) : labeled_statements :=
  match l with
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_LabeledStatements_nil => LSnil
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_LabeledStatements_cons v b t =>
      LScons (option_of_lean Z_of_lean v) (stmt_of_lean b) (labeled_of_lean t)
  end.

Scheme lean_statement_ind := Induction for LStatement Sort Prop
  with lean_labeled_statements_ind := Induction for LLabeledStatements Sort Prop.
Combined Scheme lean_statement_mutind from lean_statement_ind, lean_labeled_statements_ind.

Lemma stmt_of_lean_injective_mutual :
  (forall s1 s2, stmt_of_lean s1 = stmt_of_lean s2 -> s1 = s2) /\
  (forall l1 l2, labeled_of_lean l1 = labeled_of_lean l2 -> l1 = l2).
Proof.
  apply lean_statement_mutind; intros;
    match goal with
    | e : stmt_of_lean _ = stmt_of_lean ?s2 |- _ => revert e; destruct s2
    | e : labeled_of_lean _ = labeled_of_lean ?l2 |- _ => revert e; destruct l2
    end;
    cbn [stmt_of_lean labeled_of_lean]; intro e; try discriminate e; try reflexivity;
    injection e; intros; f_equal;
    first
      [ component_injective
      | apply ef_of_lean_injective; assumption
      | match goal with IH : forall x, _ = _ -> ?a = x |- ?a = _ => apply IH; assumption end ].
Qed.

(** [stmt_of_lean] is injective. *)
Lemma stmt_of_lean_injective s1 s2 : stmt_of_lean s1 = stmt_of_lean s2 -> s1 = s2.
Proof. apply (proj1 stmt_of_lean_injective_mutual). Qed.

(** The external function of every [Sbuiltin] of a statement is the
    translation of a Lean external function. *)
Fixpoint builtins_from_lean (s : statement) : Prop :=
  match s with
  | Sbuiltin _ ef _ _ => exists e, ef_of_lean e = ef
  | Ssequence a b | Sifthenelse _ a b | Sloop a b => builtins_from_lean a /\ builtins_from_lean b
  | Sswitch _ l => labeled_builtins_from_lean l
  | Slabel _ b => builtins_from_lean b
  | _ => True
  end
with labeled_builtins_from_lean (l : labeled_statements) : Prop :=
  match l with
  | LSnil => True
  | LScons _ b t => builtins_from_lean b /\ labeled_builtins_from_lean t
  end.

Scheme clight_statement_ind := Induction for statement Sort Prop
  with clight_labeled_statements_ind := Induction for labeled_statements Sort Prop.
Combined Scheme clight_statement_mutind from clight_statement_ind, clight_labeled_statements_ind.

Lemma stmt_of_lean_surjective_mutual :
  (forall s, builtins_from_lean s -> exists u, stmt_of_lean u = s) /\
  (forall l, labeled_builtins_from_lean l -> exists u, labeled_of_lean u = l).
Proof.
  apply clight_statement_mutind; cbn [builtins_from_lean labeled_builtins_from_lean].
  - intros _. exists Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Statement_skip. reflexivity.
  - intros a b _. exists (Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Statement_assign (expr_to_lean a) (expr_to_lean b)).
    cbn [stmt_of_lean]. rewrite !expr_of_to. reflexivity.
  - intros x v _. exists (Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Statement_setTemp (positive_to_lean x) (expr_to_lean v)).
    cbn [stmt_of_lean]. rewrite positive_of_to, expr_of_to. reflexivity.
  - intros r f args _.
    exists (Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Statement_call (option_to_lean positive_to_lean r) (expr_to_lean f)
      (list_to_lean expr_to_lean args)).
    cbn [stmt_of_lean].
    rewrite (option_of_to _ _ positive_of_to), expr_of_to, (list_of_to _ _ expr_of_to).
    reflexivity.
  - intros r ef tys args [e <-].
    exists (Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Statement_builtin (option_to_lean positive_to_lean r) e (typelist_to_lean tys)
      (list_to_lean expr_to_lean args)).
    cbn [stmt_of_lean].
    rewrite (option_of_to _ _ positive_of_to), typelist_of_to, (list_of_to _ _ expr_of_to).
    reflexivity.
  - intros a IHa b IHb [ha hb]. destruct (IHa ha) as [ua <-], (IHb hb) as [ub <-].
    exists (Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Statement_sequence ua ub). reflexivity.
  - intros c a IHa b IHb [ha hb]. destruct (IHa ha) as [ua <-], (IHb hb) as [ub <-].
    exists (Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Statement_ifThenElse (expr_to_lean c) ua ub).
    cbn [stmt_of_lean]. rewrite expr_of_to. reflexivity.
  - intros a IHa b IHb [ha hb]. destruct (IHa ha) as [ua <-], (IHb hb) as [ub <-].
    exists (Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Statement_loop ua ub). reflexivity.
  - intros _. exists Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Statement_break. reflexivity.
  - intros _. exists Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Statement_continue. reflexivity.
  - intros v _. exists (Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Statement_return (option_to_lean expr_to_lean v)).
    cbn [stmt_of_lean]. rewrite (option_of_to _ _ expr_of_to). reflexivity.
  - intros v l IHl hl. destruct (IHl hl) as [ul <-].
    exists (Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Statement_switch (expr_to_lean v) ul).
    cbn [stmt_of_lean]. rewrite expr_of_to. reflexivity.
  - intros x b IHb hb. destruct (IHb hb) as [ub <-].
    exists (Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Statement_label (positive_to_lean x) ub).
    cbn [stmt_of_lean]. rewrite positive_of_to. reflexivity.
  - intros x _. exists (Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Statement_goto (positive_to_lean x)).
    cbn [stmt_of_lean]. rewrite positive_of_to. reflexivity.
  - intros _. exists Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_LabeledStatements_nil. reflexivity.
  - intros v b IHb t IHt [hb ht]. destruct (IHb hb) as [ub <-], (IHt ht) as [ut <-].
    exists (Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_LabeledStatements_cons (option_to_lean Z_to_lean v) ub ut).
    cbn [labeled_of_lean]. rewrite (option_of_to _ _ Z_of_to). reflexivity.
Qed.

(** Every CompCert statement whose [Sbuiltin] external functions are
    translations of Lean ones is the translation of a Lean statement. *)
Lemma stmt_of_lean_surjective s : builtins_from_lean s -> exists u, stmt_of_lean u = s.
Proof. apply (proj1 stmt_of_lean_surjective_mutual). Qed.
