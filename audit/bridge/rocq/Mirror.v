(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** L5 (README.md, the L table): the agreement of the
    imported Lean types with the mirror types that the exporter prints.

    audit/compcert/LeanClightRepresentation.v has, for each syntax type of
    the Lean model, a mirror datatype in the module [LeanClight] and its
    map [LeanClight.to_X] into CompCert's syntax; the run files of
    audit/compcert print programs as mirror values.  Here, for the type
    [Clight.CType]:

    - [mirror_ctype]: CompCert's [type] into the mirror [LeanClight.ctype],
      with [to_mirror_ctype]: [LeanClight.to_ctype (mirror_ctype t) = t];
    - [ctype_mirror_of_lean]: the imported Lean [CType] into the mirror,
      through [type_of_lean] (Types.v);
    - [to_ctype_mirror_of_lean] (L5 at [CType]):
      [LeanClight.to_ctype (ctype_mirror_of_lean x) = type_of_lean x], and
      [ctype_mirror_of_lean_injective]: the mirror of an imported type
      determines it ([type_of_lean] is a bijection, T).

    and the same for [Clight.Expr]: [mirror_expr] with [to_mirror_expr],
    [expr_mirror_of_lean] through [expr_of_lean] (Expr.v),
    [to_expr_mirror_of_lean] (L5 at [Expr]) and
    [expr_mirror_of_lean_injective].  The constants are mirrored by their
    bits ([Int.unsigned], [Int64.unsigned], [Float.to_bits],
    [Float32.to_bits]), which [LeanClight.to_expr] maps back with
    [Int.repr], [Int64.repr], [Float.of_bits] and [Float32.of_bits].

    The same for statements ([mirror_stmt] and [mirror_labeled], with
    [mirror_ef] for the external functions of [Sbuiltin]), functions,
    fundefs and initialisers: [to_statement_mirror_of_lean],
    [to_function_mirror_of_lean], [to_fundef_mirror_of_lean] and
    [to_init_data_mirror_of_lean], through [stmt_of_lean] (Stmt.v),
    [function_of_lean], [fundef_of_lean] (Function.v) and
    [init_data_of_lean] (Program.v).  An address offset is mirrored by
    [Ptrofs.unsigned], which [LeanClight.to_init_data] maps back with
    [Ptrofs.repr].  Then global variables, global
    definitions, composite definitions and programs:
    [make_program_mirror_of_lean] says that [LeanClight.make_program] of
    [program_input_mirror_of_lean u] is [program_of_lean u] (Program.v).
    So a run file that prints a mirror program equal to
    [program_input_mirror_of_lean u] hands CompCert [program_of_lean u];
    that the printed program is that value is still to be checked in the
    run file. *)
From Stdlib Require Import ZArith NArith List.
From compcert Require Import Coqlib Integers Floats AST Ctypes Cop Clight.
From LeanImport Require Lean.
Require Bridge.ImportStep.
Require Import Bridge.Types Bridge.Expr Bridge.Stmt Bridge.Function Bridge.Program.
Require Bridge.LeanClightRepresentation.

Module M := Bridge.LeanClightRepresentation.LeanClight.

Fixpoint mirror_positive (p : positive) : M.positive :=
  match p with
  | xH => M.positive_one
  | xO q => M.positive_bit0 (mirror_positive q)
  | xI q => M.positive_bit1 (mirror_positive q)
  end.

Lemma to_mirror_positive p : M.to_positive (mirror_positive p) = p.
Proof. induction p; cbn; congruence. Qed.

Definition mirror_signedness (s : signedness) : M.signedness :=
  match s with Signed => M.signed | Unsigned => M.unsigned end.

Lemma to_mirror_signedness s : M.to_signedness (mirror_signedness s) = s.
Proof. destruct s; reflexivity. Qed.

Definition mirror_intsize (s : intsize) : M.intsize :=
  match s with I8 => M.intsize_i8 | I16 => M.intsize_i16 | I32 => M.intsize_i32 | IBool => M.intsize_ibool end.

Lemma to_mirror_intsize s : M.to_intsize (mirror_intsize s) = s.
Proof. destruct s; reflexivity. Qed.

Definition mirror_floatsize (s : floatsize) : M.floatsize :=
  match s with F32 => M.floatsize_f32 | F64 => M.floatsize_f64 end.

Lemma to_mirror_floatsize s : M.to_floatsize (mirror_floatsize s) = s.
Proof. destruct s; reflexivity. Qed.

Definition mirror_attr (a : attr) : M.attr :=
  M.make_attr (attr_volatile a) (option_map N.to_nat (attr_alignas a)).

Lemma to_mirror_attr a : M.to_attr (mirror_attr a) = a.
Proof.
  destruct a as [v [n|]]; unfold M.to_attr, mirror_attr; cbn; [rewrite N2Nat.id|]; reflexivity.
Qed.

Definition mirror_cc (c : calling_convention) : M.calling_convention :=
  M.make_calling_convention (cc_vararg c) (cc_unproto c) (cc_structret c).

Lemma to_mirror_cc c : M.to_calling_convention (mirror_cc c) = c.
Proof. destruct c; reflexivity. Qed.

Fixpoint mirror_ctype (t : type) : M.ctype :=
  match t with
  | Tvoid => M.ctype_void
  | Tint sz sg a => M.ctype_int (mirror_intsize sz) (mirror_signedness sg) (mirror_attr a)
  | Tlong sg a => M.ctype_long (mirror_signedness sg) (mirror_attr a)
  | Tfloat sz a => M.ctype_float (mirror_floatsize sz) (mirror_attr a)
  | Tpointer e a => M.ctype_pointer (mirror_ctype e) (mirror_attr a)
  | Tarray e n a => M.ctype_array (mirror_ctype e) n (mirror_attr a)
  | Tfunction args res cc =>
      M.ctype_function
        ((fix go (l : list type) : list M.ctype :=
            match l with nil => nil | cons x xs => cons (mirror_ctype x) (go xs) end) args)
        (mirror_ctype res) (mirror_cc cc)
  | Tstruct id a => M.ctype_struct (mirror_positive id) (mirror_attr a)
  | Tunion id a => M.ctype_union (mirror_positive id) (mirror_attr a)
  end.

(** [LeanClight.to_ctype] is a left inverse of [mirror_ctype] (nested
    induction, as [type_of_to] in Types.v). *)
Fixpoint to_mirror_ctype (t : type) : M.to_ctype (mirror_ctype t) = t.
Proof.
  destruct t as [| | | | | |args res cc| |]; cbn [mirror_ctype M.to_ctype];
    rewrite ?to_mirror_intsize, ?to_mirror_signedness, ?to_mirror_floatsize, ?to_mirror_attr,
      ?to_mirror_positive, ?to_mirror_cc; try reflexivity;
    try (f_equal; apply to_mirror_ctype).
  f_equal; [| apply to_mirror_ctype].
  induction args as [|x xs IH]; [reflexivity|].
  cbn [List.map]. rewrite to_mirror_ctype. f_equal. exact IH.
Qed.

(** The mirror of an imported Lean [CType]. *)
Definition ctype_mirror_of_lean (x : Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_CType) : M.ctype := mirror_ctype (type_of_lean x).

(** L5 at [CType]. *)
Theorem to_ctype_mirror_of_lean (x : Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_CType) : M.to_ctype (ctype_mirror_of_lean x) = type_of_lean x.
Proof. exact (to_mirror_ctype (type_of_lean x)). Qed.

Corollary ctype_mirror_of_lean_injective (x y : Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_CType) :
  ctype_mirror_of_lean x = ctype_mirror_of_lean y -> x = y.
Proof.
  intros E. apply (f_equal M.to_ctype) in E. rewrite !to_ctype_mirror_of_lean in E.
  rewrite <- (type_to_of x), <- (type_to_of y), E. reflexivity.
Qed.

(** * Expressions *)

Definition mirror_unop (o : Cop.unary_operation) : M.unary_operation :=
  match o with
  | Onotbool => M.unary_not_bool
  | Onotint => M.unary_not_int
  | Oneg => M.unary_neg
  | Oabsfloat => M.unary_abs_float
  end.

Lemma to_mirror_unop o : M.to_unary_operation (mirror_unop o) = o.
Proof. destruct o; reflexivity. Qed.

Definition mirror_binop (o : Cop.binary_operation) : M.binary_operation :=
  match o with
  | Oadd => M.binary_add
  | Osub => M.binary_sub
  | Omul => M.binary_mul
  | Odiv => M.binary_div
  | Omod => M.binary_mod
  | Oand => M.binary_and
  | Oor => M.binary_or
  | Oxor => M.binary_xor
  | Oshl => M.binary_shift_left
  | Oshr => M.binary_shift_right
  | Oeq => M.binary_equal
  | One => M.binary_not_equal
  | Olt => M.binary_less
  | Ogt => M.binary_greater
  | Ole => M.binary_less_equal
  | Oge => M.binary_greater_equal
  end.

Lemma to_mirror_binop o : M.to_binary_operation (mirror_binop o) = o.
Proof. destruct o; reflexivity. Qed.

Fixpoint mirror_expr (e : Clight.expr) : M.expr :=
  match e with
  | Econst_int i t => M.expr_const_int (Int.unsigned i) (mirror_ctype t)
  | Econst_float f t => M.expr_const_float (Int64.unsigned (Float.to_bits f)) (mirror_ctype t)
  | Econst_single f t => M.expr_const_single (Int.unsigned (Float32.to_bits f)) (mirror_ctype t)
  | Econst_long i t => M.expr_const_long (Int64.unsigned i) (mirror_ctype t)
  | Evar x t => M.expr_variable (mirror_positive x) (mirror_ctype t)
  | Etempvar x t => M.expr_temp_variable (mirror_positive x) (mirror_ctype t)
  | Ederef a t => M.expr_dereference (mirror_expr a) (mirror_ctype t)
  | Eaddrof a t => M.expr_address_of (mirror_expr a) (mirror_ctype t)
  | Eunop o a t => M.expr_unary (mirror_unop o) (mirror_expr a) (mirror_ctype t)
  | Ebinop o a b t => M.expr_binary (mirror_binop o) (mirror_expr a) (mirror_expr b) (mirror_ctype t)
  | Ecast a t => M.expr_cast (mirror_expr a) (mirror_ctype t)
  | Efield a x t => M.expr_field (mirror_expr a) (mirror_positive x) (mirror_ctype t)
  | Esizeof t' t => M.expr_size_of (mirror_ctype t') (mirror_ctype t)
  | Ealignof t' t => M.expr_align_of (mirror_ctype t') (mirror_ctype t)
  end.

(** [LeanClight.to_expr] is a left inverse of [mirror_expr]. *)
Lemma to_mirror_expr e : M.to_expr (mirror_expr e) = e.
Proof.
  induction e; cbn [mirror_expr M.to_expr];
    rewrite ?to_mirror_ctype, ?to_mirror_positive, ?to_mirror_unop, ?to_mirror_binop,
      ?Int.repr_unsigned, ?Int64.repr_unsigned, ?Float.of_to_bits, ?Float32.of_to_bits;
    congruence.
Qed.

(** The mirror of an imported Lean [Expr]. *)
Definition expr_mirror_of_lean (x : Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Expr) : M.expr :=
  mirror_expr (expr_of_lean x).

(** L5 at [Expr]. *)
Theorem to_expr_mirror_of_lean (x : Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Expr) :
  M.to_expr (expr_mirror_of_lean x) = expr_of_lean x.
Proof. exact (to_mirror_expr (expr_of_lean x)). Qed.

Corollary expr_mirror_of_lean_injective (x y : Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Expr) :
  expr_mirror_of_lean x = expr_mirror_of_lean y -> x = y.
Proof.
  intros E. apply (f_equal M.to_expr) in E. rewrite !to_expr_mirror_of_lean in E.
  rewrite <- (expr_to_of x), <- (expr_to_of y), E. reflexivity.
Qed.

(** * Statements, functions and fundefs *)

Lemma to_mirror_map {A B : Type} (f : A -> B) (g : B -> A) (H : forall x, g (f x) = x) l :
  List.map g (List.map f l) = l.
Proof. induction l; cbn; congruence. Qed.

Lemma to_mirror_option {A B : Type} (f : A -> B) (g : B -> A) (H : forall x, g (f x) = x) o :
  option_map g (option_map f o) = o.
Proof. destruct o; cbn; congruence. Qed.

Definition mirror_typ (t : AST.typ) : M.low_type :=
  match t with
  | AST.Tint => M.low_int
  | AST.Tfloat => M.low_float
  | AST.Tlong => M.low_long
  | AST.Tsingle => M.low_single
  | AST.Tany32 => M.low_any32
  | AST.Tany64 => M.low_any64
  end.

Lemma to_mirror_typ t : M.to_low_type (mirror_typ t) = t.
Proof. destruct t; reflexivity. Qed.

Definition mirror_xtype (t : AST.xtype) : M.external_type :=
  match t with
  | Xbool => M.external_bool
  | Xint8signed => M.external_int8_signed
  | Xint8unsigned => M.external_int8_unsigned
  | Xint16signed => M.external_int16_signed
  | Xint16unsigned => M.external_int16_unsigned
  | Xint => M.external_int
  | Xfloat => M.external_float
  | Xlong => M.external_long
  | Xsingle => M.external_single
  | Xptr => M.external_pointer
  | Xany32 => M.external_any32
  | Xany64 => M.external_any64
  | Xvoid => M.external_void
  end.

Lemma to_mirror_xtype t : M.to_external_type (mirror_xtype t) = t.
Proof. destruct t; reflexivity. Qed.

Definition mirror_signature (sg : AST.signature) : M.signature :=
  M.make_signature (List.map mirror_xtype (sig_args sg)) (mirror_xtype (sig_res sg)) (mirror_cc (sig_cc sg)).

Lemma to_mirror_signature sg : M.to_signature (mirror_signature sg) = sg.
Proof.
  destruct sg as [a r c]. unfold M.to_signature, mirror_signature; cbn.
  rewrite (to_mirror_map _ _ to_mirror_xtype), to_mirror_xtype, to_mirror_cc. reflexivity.
Qed.

Definition mirror_chunk (c : AST.memory_chunk) : M.memory_chunk :=
  match c with
  | Mbool => M.chunk_bool
  | Mint8signed => M.chunk_int8_signed
  | Mint8unsigned => M.chunk_int8_unsigned
  | Mint16signed => M.chunk_int16_signed
  | Mint16unsigned => M.chunk_int16_unsigned
  | Mint32 => M.chunk_int32
  | Mint64 => M.chunk_int64
  | Mfloat32 => M.chunk_float32
  | Mfloat64 => M.chunk_float64
  | Many32 => M.chunk_any32
  | Many64 => M.chunk_any64
  end.

Lemma to_mirror_chunk c : M.to_memory_chunk (mirror_chunk c) = c.
Proof. destruct c; reflexivity. Qed.

Definition mirror_ef (ef : AST.external_function) : M.external_function :=
  match ef with
  | EF_external n sg => M.external_function_external n (mirror_signature sg)
  | EF_builtin n sg => M.external_function_builtin n (mirror_signature sg)
  | EF_runtime n sg => M.external_function_runtime n (mirror_signature sg)
  | EF_vload c => M.external_function_volatile_load (mirror_chunk c)
  | EF_vstore c => M.external_function_volatile_store (mirror_chunk c)
  | EF_malloc => M.external_function_malloc
  | EF_free => M.external_function_free
  | EF_memcpy sz al => M.external_function_memcpy sz al
  | EF_annot k t l => M.external_function_annotation (mirror_positive k) t (List.map mirror_typ l)
  | EF_annot_val k t a => M.external_function_annotation_value (mirror_positive k) t (mirror_typ a)
  | EF_inline_asm t sg cl => M.external_function_inline_assembly t (mirror_signature sg) cl
  | EF_debug k t l => M.external_function_debug (mirror_positive k) (mirror_positive t) (List.map mirror_typ l)
  end.

Lemma to_mirror_ef ef : M.to_external_function (mirror_ef ef) = ef.
Proof.
  destruct ef; cbn [mirror_ef M.to_external_function];
    rewrite ?to_mirror_signature, ?to_mirror_chunk, ?to_mirror_positive, ?to_mirror_typ,
      ?(to_mirror_map _ _ to_mirror_typ); reflexivity.
Qed.

Fixpoint mirror_stmt (s : Clight.statement) : M.statement :=
  match s with
  | Sskip => M.statement_skip
  | Sassign a b => M.statement_assign (mirror_expr a) (mirror_expr b)
  | Sset x a => M.statement_set_temp (mirror_positive x) (mirror_expr a)
  | Scall o a l => M.statement_call (option_map mirror_positive o) (mirror_expr a) (List.map mirror_expr l)
  | Sbuiltin o ef tys l =>
      M.statement_builtin (option_map mirror_positive o) (mirror_ef ef) (List.map mirror_ctype tys)
        (List.map mirror_expr l)
  | Ssequence a b => M.statement_sequence (mirror_stmt a) (mirror_stmt b)
  | Sifthenelse c a b => M.statement_if_then_else (mirror_expr c) (mirror_stmt a) (mirror_stmt b)
  | Sloop a b => M.statement_loop (mirror_stmt a) (mirror_stmt b)
  | Sbreak => M.statement_break
  | Scontinue => M.statement_continue
  | Sreturn o => M.statement_return (option_map mirror_expr o)
  | Sswitch a ls => M.statement_switch (mirror_expr a) (mirror_labeled ls)
  | Slabel x a => M.statement_label (mirror_positive x) (mirror_stmt a)
  | Sgoto x => M.statement_goto (mirror_positive x)
  end
with mirror_labeled (ls : Clight.labeled_statements) : M.labeled_statements :=
  match ls with
  | LSnil => M.labeled_statements_nil
  | LScons o a t => M.labeled_statements_cons o (mirror_stmt a) (mirror_labeled t)
  end.

(** [LeanClight.to_statement] is a left inverse of [mirror_stmt]. *)
Fixpoint to_mirror_stmt (s : Clight.statement) : M.to_statement (mirror_stmt s) = s
with to_mirror_labeled (ls : Clight.labeled_statements) : M.to_labeled_statements (mirror_labeled ls) = ls.
Proof.
  - destruct s; cbn [mirror_stmt M.to_statement];
      rewrite ?to_mirror_expr, ?to_mirror_positive, ?to_mirror_ef,
        ?(to_mirror_option _ _ to_mirror_positive), ?(to_mirror_option _ _ to_mirror_expr),
        ?(to_mirror_map _ _ to_mirror_expr), ?(to_mirror_map _ _ to_mirror_ctype);
      try reflexivity; f_equal; auto.
  - destruct ls; cbn [mirror_labeled M.to_labeled_statements]; [reflexivity|]. f_equal; auto.
Qed.

Definition mirror_typed_ident (p : AST.ident * type) : M.ident * M.ctype :=
  (mirror_positive (fst p), mirror_ctype (snd p)).

Lemma to_mirror_typed_ident p : M.to_typed_ident (mirror_typed_ident p) = p.
Proof.
  destruct p. unfold M.to_typed_ident, mirror_typed_ident; cbn.
  rewrite to_mirror_positive, to_mirror_ctype. reflexivity.
Qed.

Definition mirror_function (f : Clight.function) : M.function :=
  M.make_function (mirror_ctype (fn_return f)) (mirror_cc (fn_callconv f))
    (List.map mirror_typed_ident (fn_params f)) (List.map mirror_typed_ident (fn_vars f))
    (List.map mirror_typed_ident (fn_temps f)) (mirror_stmt (fn_body f)).

Lemma to_mirror_function f : M.to_function (mirror_function f) = f.
Proof.
  destruct f. unfold M.to_function, mirror_function; cbn.
  rewrite to_mirror_ctype, to_mirror_cc, !(to_mirror_map _ _ to_mirror_typed_ident), to_mirror_stmt.
  reflexivity.
Qed.

Definition mirror_fundef (fd : Clight.fundef) : M.fundef :=
  match fd with
  | Internal f => M.fundef_internal (mirror_function f)
  | External ef tys ty cc =>
      M.fundef_external (mirror_ef ef) (List.map mirror_ctype tys) (mirror_ctype ty) (mirror_cc cc)
  end.

Lemma to_mirror_fundef fd : M.to_fundef (mirror_fundef fd) = fd.
Proof.
  destruct fd; cbn [mirror_fundef M.to_fundef].
  - rewrite to_mirror_function. reflexivity.
  - rewrite to_mirror_ef, (to_mirror_map _ _ to_mirror_ctype), to_mirror_ctype, to_mirror_cc. reflexivity.
Qed.

(** The mirrors of an imported Lean [Statement], [Function] and [Fundef]. *)
Definition stmt_mirror_of_lean (x : Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Statement) : M.statement :=
  mirror_stmt (stmt_of_lean x).

Definition function_mirror_of_lean (x : Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Function) : M.function :=
  mirror_function (function_of_lean x).

Definition fundef_mirror_of_lean (x : Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Fundef) : M.fundef :=
  mirror_fundef (fundef_of_lean x).

(** L5 at [Statement], [Function] and [Fundef]. *)
Theorem to_statement_mirror_of_lean (x : Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Statement) :
  M.to_statement (stmt_mirror_of_lean x) = stmt_of_lean x.
Proof. exact (to_mirror_stmt (stmt_of_lean x)). Qed.

Theorem to_function_mirror_of_lean (x : Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Function) :
  M.to_function (function_mirror_of_lean x) = function_of_lean x.
Proof. exact (to_mirror_function (function_of_lean x)). Qed.

Theorem to_fundef_mirror_of_lean (x : Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Fundef) :
  M.to_fundef (fundef_mirror_of_lean x) = fundef_of_lean x.
Proof. exact (to_mirror_fundef (fundef_of_lean x)). Qed.

(** * Initialisers *)

Definition mirror_init_data (d : AST.init_data) : M.init_data :=
  match d with
  | Init_int8 i => M.init_int8 (Int.unsigned i)
  | Init_int16 i => M.init_int16 (Int.unsigned i)
  | Init_int32 i => M.init_int32 (Int.unsigned i)
  | Init_int64 i => M.init_int64 (Int64.unsigned i)
  | Init_float32 f => M.init_float32 (Int.unsigned (Float32.to_bits f))
  | Init_float64 f => M.init_float64 (Int64.unsigned (Float.to_bits f))
  | Init_space n => M.init_space n
  | Init_addrof x ofs => M.init_address_of (mirror_positive x) (Ptrofs.unsigned ofs)
  end.

Lemma to_mirror_init_data d : M.to_init_data (mirror_init_data d) = d.
Proof.
  destruct d; cbn [mirror_init_data M.to_init_data];
    rewrite ?to_mirror_positive, ?Int.repr_unsigned, ?Int64.repr_unsigned, ?Ptrofs.repr_unsigned,
      ?Float.of_to_bits, ?Float32.of_to_bits; reflexivity.
Qed.

Definition init_data_mirror_of_lean (x : Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_InitData) : M.init_data :=
  mirror_init_data (init_data_of_lean x).

(** L5 at [InitData]. *)
Theorem to_init_data_mirror_of_lean (x : Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_InitData) :
  M.to_init_data (init_data_mirror_of_lean x) = init_data_of_lean x.
Proof. exact (to_mirror_init_data (init_data_of_lean x)). Qed.

(** * Global variables, definitions and programs *)

Definition mirror_globvar (v : globvar type) : M.globvar :=
  M.make_globvar (mirror_ctype (gvar_info v)) (List.map mirror_init_data (gvar_init v))
    (gvar_readonly v) (gvar_volatile v).

Lemma to_mirror_globvar v : M.to_globvar (mirror_globvar v) = v.
Proof.
  destruct v. unfold M.to_globvar, mirror_globvar; cbn.
  rewrite to_mirror_ctype, (to_mirror_map _ _ to_mirror_init_data). reflexivity.
Qed.

Definition mirror_globdef (d : globdef Clight.fundef type) : M.globdef :=
  match d with
  | Gfun f => M.globdef_function (mirror_fundef f)
  | Gvar v => M.globdef_variable (mirror_globvar v)
  end.

Lemma to_mirror_globdef d : M.to_globdef (mirror_globdef d) = d.
Proof. destruct d; cbn [mirror_globdef M.to_globdef]; rewrite ?to_mirror_fundef, ?to_mirror_globvar; reflexivity. Qed.

Definition mirror_struct_or_union (s : struct_or_union) : M.struct_or_union :=
  match s with Struct => M.struct_kind | Union => M.union_kind end.

Lemma to_mirror_struct_or_union s : M.to_struct_or_union (mirror_struct_or_union s) = s.
Proof. destruct s; reflexivity. Qed.

Definition mirror_member (m : member) : M.member :=
  match m with
  | Member_plain x t => M.member_plain (mirror_positive x) (mirror_ctype t)
  | Member_bitfield x sz sg a w p =>
      M.member_bitfield (mirror_positive x) (mirror_intsize sz) (mirror_signedness sg) (mirror_attr a) w p
  end.

Lemma to_mirror_member m : M.to_member (mirror_member m) = m.
Proof.
  destruct m; cbn [mirror_member M.to_member];
    rewrite ?to_mirror_positive, ?to_mirror_ctype, ?to_mirror_intsize, ?to_mirror_signedness, ?to_mirror_attr;
    reflexivity.
Qed.

Definition mirror_composite (c : composite_definition) : M.composite_definition :=
  match c with
  | Composite x su ms a =>
      M.make_composite_definition (mirror_positive x) (mirror_struct_or_union su) (List.map mirror_member ms)
        (mirror_attr a)
  end.

Lemma to_mirror_composite c : M.to_composite_definition (mirror_composite c) = c.
Proof.
  destruct c. unfold M.to_composite_definition, mirror_composite; cbn.
  rewrite to_mirror_positive, to_mirror_struct_or_union, (to_mirror_map _ _ to_mirror_member), to_mirror_attr.
  reflexivity.
Qed.

Definition mirror_definition (e : AST.ident * globdef Clight.fundef type) : M.ident * M.globdef :=
  (mirror_positive (fst e), mirror_globdef (snd e)).

Lemma to_mirror_definition e : M.to_definition (mirror_definition e) = e.
Proof.
  destruct e. unfold M.to_definition, mirror_definition; cbn.
  rewrite to_mirror_positive, to_mirror_globdef. reflexivity.
Qed.

(** The mirror of an imported Lean [ProgramInput]: its four fields
    translated by [program_of_lean] (Program.v) and mirrored back. *)
Definition program_input_mirror_of_lean (u : Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_ProgramInput) :
    M.program_input :=
  M.make_program_input
    (List.map mirror_composite (list_of_lean composite_of_lean (Bridge.ImportStep.compositeTypes u)))
    (List.map mirror_definition (list_of_lean entry_of_lean (Bridge.ImportStep.definitions u)))
    (List.map mirror_positive (list_of_lean positive_of_lean (Bridge.ImportStep.publicNames u)))
    (mirror_positive (positive_of_lean (Bridge.ImportStep.main u))).

(** L5 at [ProgramInput]: [LeanClight.make_program] of the mirror is
    [program_of_lean] of the imported input. *)
Theorem make_program_mirror_of_lean (u : Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_ProgramInput) :
  M.make_program (program_input_mirror_of_lean u) = program_of_lean u.
Proof.
  unfold M.make_program, M.translated_program_types, M.translated_program_definitions,
    M.translated_program_public, M.translated_program_main, program_input_mirror_of_lean, program_of_lean.
  cbn [M.program_composite_types M.program_definitions M.program_public_names M.program_main].
  rewrite (to_mirror_map _ _ to_mirror_composite), (to_mirror_map _ _ to_mirror_definition),
    (to_mirror_map _ _ to_mirror_positive), to_mirror_positive.
  reflexivity.
Qed.

Print Assumptions to_ctype_mirror_of_lean.
Print Assumptions ctype_mirror_of_lean_injective.
Print Assumptions to_expr_mirror_of_lean.
Print Assumptions expr_mirror_of_lean_injective.
Print Assumptions to_statement_mirror_of_lean.
Print Assumptions to_function_mirror_of_lean.
Print Assumptions to_fundef_mirror_of_lean.
Print Assumptions to_init_data_mirror_of_lean.
Print Assumptions make_program_mirror_of_lean.
