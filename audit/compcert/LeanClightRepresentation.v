(* Copyright (c) 2026 Robert Joseph George. All rights reserved.
   SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
   This file transcribes datatype definitions of CompCert 3.18 (common/AST.v, cfrontend/Ctypes.v,
   cfrontend/Cop.v, cfrontend/Clight.v), Copyright Institut National de Recherche en Informatique
   et en Automatique (INRIA). It imports CompCert modules that INRIA distributes only under the
   INRIA Non-Commercial License Agreement (Asm, Compiler), so it is distributed under that
   agreement; see LICENSES/LicenseRef-INRIA-NC-CompCert.txt and NOTICE.
   Authors: Robert Joseph George *)
(*
  The Rocq form of LeanCodegen's Lean transcription of the CompCert 3.18 Clight
  datatypes, one constructor for each of CompCert's, and its translation to CompCert's own
  datatypes.

  This file is tested against:

    tag:    v3.18
    commit: 14d616046360a0b2611ebdfc2f98368af402e1f7
    Rocq:   9.2.0
*)

From Coq Require Import String.
From Coq Require Import ZArith.
Require Import Coqlib.
Require Import Errors.
Require Import AST.
Require Import Integers.
Require Import Floats.
Require Import Ctypes.
Require Import Cop.
Require Import Clight.
Require Import Asm.
Require Import Compiler.
Require Import BackendCertificateSemantics.

Import ListNotations.

Module LeanClight.

(** Lean's mirrored positive identifier datatype. *)
Inductive positive : Type :=
  | positive_one
  | positive_bit0 (rest: positive)
  | positive_bit1 (rest: positive).

Fixpoint to_positive (value: positive) : BinNums.positive :=
  match value with
  | positive_one => xH
  | positive_bit0 rest => xO (to_positive rest)
  | positive_bit1 rest => xI (to_positive rest)
  end.

Definition ident := positive.

Inductive signedness : Type :=
  | signed
  | unsigned.

Definition to_signedness (value: signedness) : Ctypes.signedness :=
  match value with
  | signed => Ctypes.Signed
  | unsigned => Ctypes.Unsigned
  end.

Inductive intsize : Type :=
  | intsize_i8
  | intsize_i16
  | intsize_i32
  | intsize_ibool.

Definition to_intsize (value: intsize) : Ctypes.intsize :=
  match value with
  | intsize_i8 => Ctypes.I8
  | intsize_i16 => Ctypes.I16
  | intsize_i32 => Ctypes.I32
  | intsize_ibool => Ctypes.IBool
  end.

Inductive floatsize : Type :=
  | floatsize_f32
  | floatsize_f64.

Definition to_floatsize (value: floatsize) : Ctypes.floatsize :=
  match value with
  | floatsize_f32 => Ctypes.F32
  | floatsize_f64 => Ctypes.F64
  end.

Record attr : Type := make_attr {
  attr_volatile: bool;
  attr_align_as: option nat
}.

Definition to_attr (value: attr) : Ctypes.attr :=
  Ctypes.mk_attr
    value.(attr_volatile)
    (option_map N.of_nat value.(attr_align_as)).

Record calling_convention : Type := make_calling_convention {
  calling_convention_vararg: option Z;
  calling_convention_unprototyped: bool;
  calling_convention_struct_return: bool
}.

Definition to_calling_convention
    (value: calling_convention) : AST.calling_convention :=
  AST.mkcallconv
    value.(calling_convention_vararg)
    value.(calling_convention_unprototyped)
    value.(calling_convention_struct_return).

Inductive ctype : Type :=
  | ctype_void
  | ctype_int (size: intsize) (sign: signedness) (attributes: attr)
  | ctype_long (sign: signedness) (attributes: attr)
  | ctype_float (size: floatsize) (attributes: attr)
  | ctype_pointer (element: ctype) (attributes: attr)
  | ctype_array (element: ctype) (length: Z) (attributes: attr)
  | ctype_function
      (arguments: list ctype)
      (result: ctype)
      (convention: calling_convention)
  | ctype_struct (name: ident) (attributes: attr)
  | ctype_union (name: ident) (attributes: attr).

Fixpoint to_ctype (value: ctype) : Ctypes.type :=
  match value with
  | ctype_void =>
      Ctypes.Tvoid
  | ctype_int size sign attributes =>
      Ctypes.Tint
        (to_intsize size)
        (to_signedness sign)
        (to_attr attributes)
  | ctype_long sign attributes =>
      Ctypes.Tlong (to_signedness sign) (to_attr attributes)
  | ctype_float size attributes =>
      Ctypes.Tfloat (to_floatsize size) (to_attr attributes)
  | ctype_pointer element attributes =>
      Ctypes.Tpointer (to_ctype element) (to_attr attributes)
  | ctype_array element length attributes =>
      Ctypes.Tarray (to_ctype element) length (to_attr attributes)
  | ctype_function arguments result convention =>
      Ctypes.Tfunction
        (List.map to_ctype arguments)
        (to_ctype result)
        (to_calling_convention convention)
  | ctype_struct name attributes =>
      Ctypes.Tstruct (to_positive name) (to_attr attributes)
  | ctype_union name attributes =>
      Ctypes.Tunion (to_positive name) (to_attr attributes)
  end.

Inductive unary_operation : Type :=
  | unary_not_bool
  | unary_not_int
  | unary_neg
  | unary_abs_float.

Definition to_unary_operation
    (value: unary_operation) : Cop.unary_operation :=
  match value with
  | unary_not_bool => Cop.Onotbool
  | unary_not_int => Cop.Onotint
  | unary_neg => Cop.Oneg
  | unary_abs_float => Cop.Oabsfloat
  end.

Inductive binary_operation : Type :=
  | binary_add
  | binary_sub
  | binary_mul
  | binary_div
  | binary_mod
  | binary_and
  | binary_or
  | binary_xor
  | binary_shift_left
  | binary_shift_right
  | binary_equal
  | binary_not_equal
  | binary_less
  | binary_greater
  | binary_less_equal
  | binary_greater_equal.

Definition to_binary_operation
    (value: binary_operation) : Cop.binary_operation :=
  match value with
  | binary_add => Cop.Oadd
  | binary_sub => Cop.Osub
  | binary_mul => Cop.Omul
  | binary_div => Cop.Odiv
  | binary_mod => Cop.Omod
  | binary_and => Cop.Oand
  | binary_or => Cop.Oor
  | binary_xor => Cop.Oxor
  | binary_shift_left => Cop.Oshl
  | binary_shift_right => Cop.Oshr
  | binary_equal => Cop.Oeq
  | binary_not_equal => Cop.One
  | binary_less => Cop.Olt
  | binary_greater => Cop.Ogt
  | binary_less_equal => Cop.Ole
  | binary_greater_equal => Cop.Oge
  end.

Inductive expr : Type :=
  | expr_const_int (bits: Z) (result_type: ctype)
  | expr_const_float (bits: Z) (result_type: ctype)
  | expr_const_single (bits: Z) (result_type: ctype)
  | expr_const_long (bits: Z) (result_type: ctype)
  | expr_variable (name: ident) (result_type: ctype)
  | expr_temp_variable (name: ident) (result_type: ctype)
  | expr_dereference (pointer: expr) (result_type: ctype)
  | expr_address_of (value: expr) (result_type: ctype)
  | expr_unary
      (operation: unary_operation)
      (value: expr)
      (result_type: ctype)
  | expr_binary
      (operation: binary_operation)
      (lhs rhs: expr)
      (result_type: ctype)
  | expr_cast (value: expr) (result_type: ctype)
  | expr_field (value: expr) (name: ident) (result_type: ctype)
  | expr_size_of (measured_type result_type: ctype)
  | expr_align_of (measured_type result_type: ctype).

Fixpoint to_expr (value: expr) : Clight.expr :=
  match value with
  | expr_const_int bits result_type =>
      Clight.Econst_int (Int.repr bits) (to_ctype result_type)
  | expr_const_float bits result_type =>
      Clight.Econst_float
        (Float.of_bits (Int64.repr bits))
        (to_ctype result_type)
  | expr_const_single bits result_type =>
      Clight.Econst_single
        (Float32.of_bits (Int.repr bits))
        (to_ctype result_type)
  | expr_const_long bits result_type =>
      Clight.Econst_long (Int64.repr bits) (to_ctype result_type)
  | expr_variable name result_type =>
      Clight.Evar (to_positive name) (to_ctype result_type)
  | expr_temp_variable name result_type =>
      Clight.Etempvar (to_positive name) (to_ctype result_type)
  | expr_dereference pointer result_type =>
      Clight.Ederef (to_expr pointer) (to_ctype result_type)
  | expr_address_of nested result_type =>
      Clight.Eaddrof (to_expr nested) (to_ctype result_type)
  | expr_unary operation nested result_type =>
      Clight.Eunop
        (to_unary_operation operation)
        (to_expr nested)
        (to_ctype result_type)
  | expr_binary operation lhs rhs result_type =>
      Clight.Ebinop
        (to_binary_operation operation)
        (to_expr lhs)
        (to_expr rhs)
        (to_ctype result_type)
  | expr_cast nested result_type =>
      Clight.Ecast (to_expr nested) (to_ctype result_type)
  | expr_field nested name result_type =>
      Clight.Efield
        (to_expr nested)
        (to_positive name)
        (to_ctype result_type)
  | expr_size_of measured_type result_type =>
      Clight.Esizeof (to_ctype measured_type) (to_ctype result_type)
  | expr_align_of measured_type result_type =>
      Clight.Ealignof (to_ctype measured_type) (to_ctype result_type)
  end.

Inductive low_type : Type :=
  | low_int
  | low_float
  | low_long
  | low_single
  | low_any32
  | low_any64.

Definition to_low_type (value: low_type) : AST.typ :=
  match value with
  | low_int => AST.Tint
  | low_float => AST.Tfloat
  | low_long => AST.Tlong
  | low_single => AST.Tsingle
  | low_any32 => AST.Tany32
  | low_any64 => AST.Tany64
  end.

Inductive external_type : Type :=
  | external_bool
  | external_int8_signed
  | external_int8_unsigned
  | external_int16_signed
  | external_int16_unsigned
  | external_int
  | external_float
  | external_long
  | external_single
  | external_pointer
  | external_any32
  | external_any64
  | external_void.

Definition to_external_type (value: external_type) : AST.xtype :=
  match value with
  | external_bool => AST.Xbool
  | external_int8_signed => AST.Xint8signed
  | external_int8_unsigned => AST.Xint8unsigned
  | external_int16_signed => AST.Xint16signed
  | external_int16_unsigned => AST.Xint16unsigned
  | external_int => AST.Xint
  | external_float => AST.Xfloat
  | external_long => AST.Xlong
  | external_single => AST.Xsingle
  | external_pointer => AST.Xptr
  | external_any32 => AST.Xany32
  | external_any64 => AST.Xany64
  | external_void => AST.Xvoid
  end.

Record signature : Type := make_signature {
  signature_arguments: list external_type;
  signature_result: external_type;
  signature_calling_convention: calling_convention
}.

Definition to_signature (value: signature) : AST.signature :=
  AST.mksignature
    (List.map to_external_type value.(signature_arguments))
    (to_external_type value.(signature_result))
    (to_calling_convention value.(signature_calling_convention)).

Inductive memory_chunk : Type :=
  | chunk_bool
  | chunk_int8_signed
  | chunk_int8_unsigned
  | chunk_int16_signed
  | chunk_int16_unsigned
  | chunk_int32
  | chunk_int64
  | chunk_float32
  | chunk_float64
  | chunk_any32
  | chunk_any64.

Definition to_memory_chunk (value: memory_chunk) : AST.memory_chunk :=
  match value with
  | chunk_bool => AST.Mbool
  | chunk_int8_signed => AST.Mint8signed
  | chunk_int8_unsigned => AST.Mint8unsigned
  | chunk_int16_signed => AST.Mint16signed
  | chunk_int16_unsigned => AST.Mint16unsigned
  | chunk_int32 => AST.Mint32
  | chunk_int64 => AST.Mint64
  | chunk_float32 => AST.Mfloat32
  | chunk_float64 => AST.Mfloat64
  | chunk_any32 => AST.Many32
  | chunk_any64 => AST.Many64
  end.

Inductive external_function : Type :=
  | external_function_external (name: string) (function_signature: signature)
  | external_function_builtin (name: string) (function_signature: signature)
  | external_function_runtime (name: string) (function_signature: signature)
  | external_function_volatile_load (chunk: memory_chunk)
  | external_function_volatile_store (chunk: memory_chunk)
  | external_function_malloc
  | external_function_free
  | external_function_memcpy (size alignment: Z)
  | external_function_annotation
      (kind: positive)
      (text: string)
      (arguments: list low_type)
  | external_function_annotation_value
      (kind: positive)
      (text: string)
      (argument: low_type)
  | external_function_inline_assembly
      (text: string)
      (function_signature: signature)
      (clobbers: list string)
  | external_function_debug
      (kind: positive)
      (text: ident)
      (arguments: list low_type).

Definition to_external_function
    (value: external_function) : AST.external_function :=
  match value with
  | external_function_external name function_signature =>
      AST.EF_external name (to_signature function_signature)
  | external_function_builtin name function_signature =>
      AST.EF_builtin name (to_signature function_signature)
  | external_function_runtime name function_signature =>
      AST.EF_runtime name (to_signature function_signature)
  | external_function_volatile_load chunk =>
      AST.EF_vload (to_memory_chunk chunk)
  | external_function_volatile_store chunk =>
      AST.EF_vstore (to_memory_chunk chunk)
  | external_function_malloc =>
      AST.EF_malloc
  | external_function_free =>
      AST.EF_free
  | external_function_memcpy size alignment =>
      AST.EF_memcpy size alignment
  | external_function_annotation kind text arguments =>
      AST.EF_annot
        (to_positive kind)
        text
        (List.map to_low_type arguments)
  | external_function_annotation_value kind text argument =>
      AST.EF_annot_val
        (to_positive kind)
        text
        (to_low_type argument)
  | external_function_inline_assembly
      text function_signature clobbers =>
      AST.EF_inline_asm
        text
        (to_signature function_signature)
        clobbers
  | external_function_debug kind text arguments =>
      AST.EF_debug
        (to_positive kind)
        (to_positive text)
        (List.map to_low_type arguments)
  end.

Inductive statement : Type :=
  | statement_skip
  | statement_assign (lhs rhs: expr)
  | statement_set_temp (name: ident) (value: expr)
  | statement_call
      (result: option ident)
      (function: expr)
      (arguments: list expr)
  | statement_builtin
      (result: option ident)
      (function: external_function)
      (type_arguments: list ctype)
      (arguments: list expr)
  | statement_sequence (first second: statement)
  | statement_if_then_else
      (condition: expr)
      (then_branch else_branch: statement)
  | statement_loop (body increment: statement)
  | statement_break
  | statement_continue
  | statement_return (value: option expr)
  | statement_switch
      (discriminant: expr)
      (cases: labeled_statements)
  | statement_label (name: ident) (body: statement)
  | statement_goto (name: ident)

with labeled_statements : Type :=
  | labeled_statements_nil
  | labeled_statements_cons
      (value: option Z)
      (body: statement)
      (tail: labeled_statements).

Fixpoint to_statement (value: statement) : Clight.statement :=
  match value with
  | statement_skip =>
      Clight.Sskip
  | statement_assign lhs rhs =>
      Clight.Sassign (to_expr lhs) (to_expr rhs)
  | statement_set_temp name nested =>
      Clight.Sset (to_positive name) (to_expr nested)
  | statement_call result function arguments =>
      Clight.Scall
        (option_map to_positive result)
        (to_expr function)
        (List.map to_expr arguments)
  | statement_builtin result function type_arguments arguments =>
      Clight.Sbuiltin
        (option_map to_positive result)
        (to_external_function function)
        (List.map to_ctype type_arguments)
        (List.map to_expr arguments)
  | statement_sequence first second =>
      Clight.Ssequence (to_statement first) (to_statement second)
  | statement_if_then_else condition then_branch else_branch =>
      Clight.Sifthenelse
        (to_expr condition)
        (to_statement then_branch)
        (to_statement else_branch)
  | statement_loop body increment =>
      Clight.Sloop (to_statement body) (to_statement increment)
  | statement_break =>
      Clight.Sbreak
  | statement_continue =>
      Clight.Scontinue
  | statement_return nested =>
      Clight.Sreturn (option_map to_expr nested)
  | statement_switch discriminant cases =>
      Clight.Sswitch
        (to_expr discriminant)
        (to_labeled_statements cases)
  | statement_label name body =>
      Clight.Slabel (to_positive name) (to_statement body)
  | statement_goto name =>
      Clight.Sgoto (to_positive name)
  end

with to_labeled_statements
    (value: labeled_statements) : Clight.labeled_statements :=
  match value with
  | labeled_statements_nil =>
      Clight.LSnil
  | labeled_statements_cons label body tail =>
      Clight.LScons
        label
        (to_statement body)
        (to_labeled_statements tail)
  end.

Record function : Type := make_function {
  function_return_type: ctype;
  function_calling_convention: calling_convention;
  function_parameters: list (ident * ctype);
  function_variables: list (ident * ctype);
  function_temporaries: list (ident * ctype);
  function_body: statement
}.

Definition to_typed_ident
    (value: ident * ctype) : AST.ident * Ctypes.type :=
  (to_positive (fst value), to_ctype (snd value)).

Definition to_function (value: function) : Clight.function :=
  Clight.mkfunction
    (to_ctype value.(function_return_type))
    (to_calling_convention value.(function_calling_convention))
    (List.map to_typed_ident value.(function_parameters))
    (List.map to_typed_ident value.(function_variables))
    (List.map to_typed_ident value.(function_temporaries))
    (to_statement value.(function_body)).

Inductive fundef : Type :=
  | fundef_internal (body: function)
  | fundef_external
      (function: external_function)
      (arguments: list ctype)
      (result: ctype)
      (convention: calling_convention).

Definition to_fundef
    (value: fundef) : Ctypes.fundef Clight.function :=
  match value with
  | fundef_internal body =>
      Ctypes.Internal (to_function body)
  | fundef_external function arguments result convention =>
      Ctypes.External
        (to_external_function function)
        (List.map to_ctype arguments)
        (to_ctype result)
        (to_calling_convention convention)
  end.

Inductive init_data : Type :=
  | init_int8 (bits: Z)
  | init_int16 (bits: Z)
  | init_int32 (bits: Z)
  | init_int64 (bits: Z)
  | init_float32 (bits: Z)
  | init_float64 (bits: Z)
  | init_space (bytes: Z)
  | init_address_of (name: ident) (offset: Z).

Definition to_init_data (value: init_data) : AST.init_data :=
  match value with
  | init_int8 bits =>
      AST.Init_int8 (Int.repr bits)
  | init_int16 bits =>
      AST.Init_int16 (Int.repr bits)
  | init_int32 bits =>
      AST.Init_int32 (Int.repr bits)
  | init_int64 bits =>
      AST.Init_int64 (Int64.repr bits)
  | init_float32 bits =>
      AST.Init_float32 (Float32.of_bits (Int.repr bits))
  | init_float64 bits =>
      AST.Init_float64 (Float.of_bits (Int64.repr bits))
  | init_space bytes =>
      AST.Init_space bytes
  | init_address_of name offset =>
      AST.Init_addrof (to_positive name) (Ptrofs.repr offset)
  end.

Record globvar : Type := make_globvar {
  globvar_info: ctype;
  globvar_initializers: list init_data;
  globvar_readonly: bool;
  globvar_volatile: bool
}.

Definition to_globvar (value: globvar) : AST.globvar Ctypes.type :=
  AST.mkglobvar
    (to_ctype value.(globvar_info))
    (List.map to_init_data value.(globvar_initializers))
    value.(globvar_readonly)
    value.(globvar_volatile).

Inductive globdef : Type :=
  | globdef_function (definition: fundef)
  | globdef_variable (definition: globvar).

Definition to_globdef
    (value: globdef) :
    AST.globdef (Ctypes.fundef Clight.function) Ctypes.type :=
  match value with
  | globdef_function definition =>
      AST.Gfun (to_fundef definition)
  | globdef_variable definition =>
      AST.Gvar (to_globvar definition)
  end.

Inductive struct_or_union : Type :=
  | struct_kind
  | union_kind.

Definition to_struct_or_union
    (value: struct_or_union) : Ctypes.struct_or_union :=
  match value with
  | struct_kind => Ctypes.Struct
  | union_kind => Ctypes.Union
  end.

Inductive member : Type :=
  | member_plain (name: ident) (member_type: ctype)
  | member_bitfield
      (name: ident)
      (size: intsize)
      (sign: signedness)
      (attributes: attr)
      (width: Z)
      (padding: bool).

Definition to_member (value: member) : Ctypes.member :=
  match value with
  | member_plain name member_type =>
      Ctypes.Member_plain
        (to_positive name)
        (to_ctype member_type)
  | member_bitfield name size sign attributes width padding =>
      Ctypes.Member_bitfield
        (to_positive name)
        (to_intsize size)
        (to_signedness sign)
        (to_attr attributes)
        width
        padding
  end.

Record composite_definition : Type := make_composite_definition {
  composite_name: ident;
  composite_kind: struct_or_union;
  composite_members: list member;
  composite_attr: attr
}.

Definition to_composite_definition
    (value: composite_definition) : Ctypes.composite_definition :=
  Ctypes.Composite
    (to_positive value.(composite_name))
    (to_struct_or_union value.(composite_kind))
    (List.map to_member value.(composite_members))
    (to_attr value.(composite_attr)).

Definition to_definition
    (value: ident * globdef) :
    AST.ident *
      AST.globdef (Ctypes.fundef Clight.function) Ctypes.type :=
  (to_positive (fst value), to_globdef (snd value)).

Record program_input : Type := make_program_input {
  program_composite_types: list composite_definition;
  program_definitions: list (ident * globdef);
  program_public_names: list ident;
  program_main: ident
}.

Definition translated_program_types
    (input: program_input) : list Ctypes.composite_definition :=
  List.map to_composite_definition input.(program_composite_types).

Definition translated_program_definitions
    (input: program_input) :
    list
      (AST.ident *
        AST.globdef (Ctypes.fundef Clight.function) Ctypes.type) :=
  List.map to_definition input.(program_definitions).

Definition translated_program_public
    (input: program_input) : list AST.ident :=
  List.map to_positive input.(program_public_names).

Definition translated_program_main
    (input: program_input) : AST.ident :=
  to_positive input.(program_main).

Definition make_program
    (input: program_input) : res Clight.program :=
  Ctypes.make_program
    (translated_program_types input)
    (translated_program_definitions input)
    (translated_program_public input)
    (translated_program_main input).

(**
  The bridge invokes CompCert's constructor on exactly the four translated
  input fields. The resulting [Clight.program] additionally carries the
  checked composite environment and its consistency proof.
*)
Theorem make_program_eq:
  forall input,
  make_program input =
    Ctypes.make_program
      (translated_program_types input)
      (translated_program_definitions input)
      (translated_program_public input)
      (translated_program_main input).
Proof.
  reflexivity.
Qed.

(**
  One translated Lean program input and one successful backend compilation
  construct the exact counted simulation certificate.
*)
Theorem make_program_backend_certificate:
  forall input program assembly,
  make_program input = OK program ->
  Compiler.transf_clight_program program = OK assembly ->
  lean_forward_simulation
    (Clight.semantics1 program)
    (Asm.semantics assembly).
Proof.
  intros input program assembly Hmake Hcompile.
  apply lean_make_program_transf_clight_program_certificate
    with
      (types := translated_program_types input)
      (defs := translated_program_definitions input)
      (public := translated_program_public input)
      (main := translated_program_main input)
      (p := program).
  - exact Hmake.
  - exact Hcompile.
Qed.

(**
  The same translated input preserves every finite terminating Clight trace
  and result through the compiled assembly semantics.
*)
Theorem make_program_backend_preserves_termination:
  forall input program assembly t result,
  make_program input = OK program ->
  Compiler.transf_clight_program program = OK assembly ->
  lean_terminates (Clight.semantics1 program) t result ->
  lean_terminates (Asm.semantics assembly) t result.
Proof.
  intros input program assembly t result Hmake Hcompile Htermination.
  apply
    (lean_forward_simulation_preserves_termination
      (Clight.semantics1 program)
      (Asm.semantics assembly)
      (make_program_backend_certificate
        input program assembly Hmake Hcompile)
      t result).
  exact Htermination.
Qed.

End LeanClight.
