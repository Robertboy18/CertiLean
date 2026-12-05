/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.CompCert.V318.Clight

/-!
# Rocq encoding for the CompCert 3.18 Clight boundary

This module renders every constructor of the Lean-side Clight mirror as a
closed Rocq term of the Rocq-side Clight representation.
Strings are transported as their exact UTF-8 bytes, and fixed-width values are
transported as nonnegative bit-pattern numerals.
-/

namespace LeanCodegen.CompCert.V318.RocqEncoding

open LeanCodegen.CompCert.V318
open Clight

private def application (head : String) (arguments : List String) : String :=
  "(" ++ String.intercalate " " (head :: arguments) ++ ")"

private def renderBool : Bool → String
  | false => "false"
  | true => "true"

private def renderNat (value : Nat) : String :=
  "(" ++ toString value ++ "%nat)"

private def renderInt (value : Int) : String :=
  "(" ++ toString value ++ "%Z)"

private def renderUInt32 (value : UInt32) : String :=
  renderInt (Int.ofNat value.toNat)

private def renderUInt64 (value : UInt64) : String :=
  renderInt (Int.ofNat value.toNat)

private def renderList (render : α → String) : List α → String
  | [] => "nil"
  | head :: tail =>
      application "cons" [render head, renderList render tail]

private def renderOption (render : α → String) : Option α → String
  | none => "None"
  | some value => application "Some" [render value]

private def renderPair
    (renderFirst : α → String)
    (renderSecond : β → String)
    (value : α × β) :
    String :=
  application "pair" [renderFirst value.1, renderSecond value.2]

private def byteBit (value : UInt8) (index : Nat) : Bool :=
  value.toNat / (2 ^ index) % 2 == 1

private def renderAscii (value : UInt8) : String :=
  application "Ascii.Ascii" <|
    (List.range 8).map fun index =>
      renderBool (byteBit value index)

private def renderUtf8Bytes : List UInt8 → String
  | [] =>
      "String.EmptyString"
  | head :: tail =>
      application "String.String"
        [renderAscii head, renderUtf8Bytes tail]

/--
Render a Lean string as the explicit byte-string representation used by Rocq.
This deliberately exposes the UTF-8 conversion instead of relying on literal
escaping or locale-sensitive tooling.
-/
def renderString (value : String) : String :=
  renderUtf8Bytes value.toUTF8.data.toList

def renderPositive : Positive → String
  | .one =>
      "LeanClight.positive_one"
  | .bit0 rest =>
      application "LeanClight.positive_bit0" [renderPositive rest]
  | .bit1 rest =>
      application "LeanClight.positive_bit1" [renderPositive rest]

def renderSignedness : Signedness → String
  | .signed =>
      "LeanClight.signed"
  | .unsigned =>
      "LeanClight.unsigned"

def renderIntSize : IntSize → String
  | .i8 =>
      "LeanClight.intsize_i8"
  | .i16 =>
      "LeanClight.intsize_i16"
  | .i32 =>
      "LeanClight.intsize_i32"
  | .ibool =>
      "LeanClight.intsize_ibool"

def renderFloatSize : FloatSize → String
  | .f32 =>
      "LeanClight.floatsize_f32"
  | .f64 =>
      "LeanClight.floatsize_f64"

def renderAttr (value : Attr) : String :=
  application "LeanClight.make_attr"
    [renderBool value.volatile, renderOption renderNat value.alignAs]

def renderCallingConvention
    (value : CallingConvention) :
    String :=
  application "LeanClight.make_calling_convention"
    [renderOption renderInt value.varArg,
      renderBool value.unprototyped,
      renderBool value.structReturn]

mutual

  def renderCType : CType → String
    | .void =>
        "LeanClight.ctype_void"
    | .int size signedness attr =>
        application "LeanClight.ctype_int"
          [renderIntSize size, renderSignedness signedness, renderAttr attr]
    | .long signedness attr =>
        application "LeanClight.ctype_long"
          [renderSignedness signedness, renderAttr attr]
    | .float size attr =>
        application "LeanClight.ctype_float"
          [renderFloatSize size, renderAttr attr]
    | .pointer element attr =>
        application "LeanClight.ctype_pointer"
          [renderCType element, renderAttr attr]
    | .array element length attr =>
        application "LeanClight.ctype_array"
          [renderCType element, renderInt length, renderAttr attr]
    | .function arguments result convention =>
        application "LeanClight.ctype_function"
          [renderCTypeList arguments,
            renderCType result,
            renderCallingConvention convention]
    | .struct name attr =>
        application "LeanClight.ctype_struct"
          [renderPositive name, renderAttr attr]
    | .union name attr =>
        application "LeanClight.ctype_union"
          [renderPositive name, renderAttr attr]

  def renderCTypeList : List CType → String
    | [] =>
        "nil"
    | head :: tail =>
        application "cons"
          [renderCType head, renderCTypeList tail]

end

def renderUnaryOperation : UnaryOperation → String
  | .notBool =>
      "LeanClight.unary_not_bool"
  | .notInt =>
      "LeanClight.unary_not_int"
  | .neg =>
      "LeanClight.unary_neg"
  | .absFloat =>
      "LeanClight.unary_abs_float"

def renderBinaryOperation : BinaryOperation → String
  | .add =>
      "LeanClight.binary_add"
  | .sub =>
      "LeanClight.binary_sub"
  | .mul =>
      "LeanClight.binary_mul"
  | .div =>
      "LeanClight.binary_div"
  | .mod =>
      "LeanClight.binary_mod"
  | .and =>
      "LeanClight.binary_and"
  | .or =>
      "LeanClight.binary_or"
  | .xor =>
      "LeanClight.binary_xor"
  | .shiftLeft =>
      "LeanClight.binary_shift_left"
  | .shiftRight =>
      "LeanClight.binary_shift_right"
  | .equal =>
      "LeanClight.binary_equal"
  | .notEqual =>
      "LeanClight.binary_not_equal"
  | .less =>
      "LeanClight.binary_less"
  | .greater =>
      "LeanClight.binary_greater"
  | .lessEqual =>
      "LeanClight.binary_less_equal"
  | .greaterEqual =>
      "LeanClight.binary_greater_equal"

def renderExpr : Expr → String
  | .constInt bits type =>
      application "LeanClight.expr_const_int"
        [renderUInt32 bits, renderCType type]
  | .constFloat bits type =>
      application "LeanClight.expr_const_float"
        [renderUInt64 bits, renderCType type]
  | .constSingle bits type =>
      application "LeanClight.expr_const_single"
        [renderUInt32 bits, renderCType type]
  | .constLong bits type =>
      application "LeanClight.expr_const_long"
        [renderUInt64 bits, renderCType type]
  | .variable name type =>
      application "LeanClight.expr_variable"
        [renderPositive name, renderCType type]
  | .tempVariable name type =>
      application "LeanClight.expr_temp_variable"
        [renderPositive name, renderCType type]
  | .dereference pointer type =>
      application "LeanClight.expr_dereference"
        [renderExpr pointer, renderCType type]
  | .addressOf value type =>
      application "LeanClight.expr_address_of"
        [renderExpr value, renderCType type]
  | .unary operation value type =>
      application "LeanClight.expr_unary"
        [renderUnaryOperation operation,
          renderExpr value,
          renderCType type]
  | .binary operation left right type =>
      application "LeanClight.expr_binary"
        [renderBinaryOperation operation,
          renderExpr left,
          renderExpr right,
          renderCType type]
  | .cast value type =>
      application "LeanClight.expr_cast"
        [renderExpr value, renderCType type]
  | .field value name type =>
      application "LeanClight.expr_field"
        [renderExpr value, renderPositive name, renderCType type]
  | .sizeOf measuredType resultType =>
      application "LeanClight.expr_size_of"
        [renderCType measuredType, renderCType resultType]
  | .alignOf measuredType resultType =>
      application "LeanClight.expr_align_of"
        [renderCType measuredType, renderCType resultType]

def renderLowType : LowType → String
  | .int =>
      "LeanClight.low_int"
  | .float =>
      "LeanClight.low_float"
  | .long =>
      "LeanClight.low_long"
  | .single =>
      "LeanClight.low_single"
  | .any32 =>
      "LeanClight.low_any32"
  | .any64 =>
      "LeanClight.low_any64"

def renderExternalType : ExternalType → String
  | .bool =>
      "LeanClight.external_bool"
  | .int8Signed =>
      "LeanClight.external_int8_signed"
  | .int8Unsigned =>
      "LeanClight.external_int8_unsigned"
  | .int16Signed =>
      "LeanClight.external_int16_signed"
  | .int16Unsigned =>
      "LeanClight.external_int16_unsigned"
  | .int =>
      "LeanClight.external_int"
  | .float =>
      "LeanClight.external_float"
  | .long =>
      "LeanClight.external_long"
  | .single =>
      "LeanClight.external_single"
  | .pointer =>
      "LeanClight.external_pointer"
  | .any32 =>
      "LeanClight.external_any32"
  | .any64 =>
      "LeanClight.external_any64"
  | .void =>
      "LeanClight.external_void"

def renderSignature (value : Signature) : String :=
  application "LeanClight.make_signature"
    [renderList renderExternalType value.arguments,
      renderExternalType value.result,
      renderCallingConvention value.callingConvention]

def renderMemoryChunk : MemoryChunk → String
  | .bool =>
      "LeanClight.chunk_bool"
  | .int8Signed =>
      "LeanClight.chunk_int8_signed"
  | .int8Unsigned =>
      "LeanClight.chunk_int8_unsigned"
  | .int16Signed =>
      "LeanClight.chunk_int16_signed"
  | .int16Unsigned =>
      "LeanClight.chunk_int16_unsigned"
  | .int32 =>
      "LeanClight.chunk_int32"
  | .int64 =>
      "LeanClight.chunk_int64"
  | .float32 =>
      "LeanClight.chunk_float32"
  | .float64 =>
      "LeanClight.chunk_float64"
  | .any32 =>
      "LeanClight.chunk_any32"
  | .any64 =>
      "LeanClight.chunk_any64"

def renderExternalFunction : ExternalFunction → String
  | .external name signature =>
      application "LeanClight.external_function_external"
        [renderString name, renderSignature signature]
  | .builtin name signature =>
      application "LeanClight.external_function_builtin"
        [renderString name, renderSignature signature]
  | .runtime name signature =>
      application "LeanClight.external_function_runtime"
        [renderString name, renderSignature signature]
  | .volatileLoad chunk =>
      application "LeanClight.external_function_volatile_load"
        [renderMemoryChunk chunk]
  | .volatileStore chunk =>
      application "LeanClight.external_function_volatile_store"
        [renderMemoryChunk chunk]
  | .malloc =>
      "LeanClight.external_function_malloc"
  | .free =>
      "LeanClight.external_function_free"
  | .memcpy size alignment =>
      application "LeanClight.external_function_memcpy"
        [renderInt size, renderInt alignment]
  | .annotation kind text arguments =>
      application "LeanClight.external_function_annotation"
        [renderPositive kind,
          renderString text,
          renderList renderLowType arguments]
  | .annotationValue kind text argument =>
      application "LeanClight.external_function_annotation_value"
        [renderPositive kind, renderString text, renderLowType argument]
  | .inlineAssembly text signature clobbers =>
      application "LeanClight.external_function_inline_assembly"
        [renderString text,
          renderSignature signature,
          renderList renderString clobbers]
  | .debug kind text arguments =>
      application "LeanClight.external_function_debug"
        [renderPositive kind,
          renderPositive text,
          renderList renderLowType arguments]

mutual

  def renderStatement : Statement → String
    | .skip =>
        "LeanClight.statement_skip"
    | .assign left right =>
        application "LeanClight.statement_assign"
          [renderExpr left, renderExpr right]
    | .setTemp name value =>
        application "LeanClight.statement_set_temp"
          [renderPositive name, renderExpr value]
    | .call result function arguments =>
        application "LeanClight.statement_call"
          [renderOption renderPositive result,
            renderExpr function,
            renderList renderExpr arguments]
    | .builtin result function typeArguments arguments =>
        application "LeanClight.statement_builtin"
          [renderOption renderPositive result,
            renderExternalFunction function,
            renderList renderCType typeArguments,
            renderList renderExpr arguments]
    | .sequence first second =>
        application "LeanClight.statement_sequence"
          [renderStatement first, renderStatement second]
    | .ifThenElse condition thenBranch elseBranch =>
        application "LeanClight.statement_if_then_else"
          [renderExpr condition,
            renderStatement thenBranch,
            renderStatement elseBranch]
    | .loop body increment =>
        application "LeanClight.statement_loop"
          [renderStatement body, renderStatement increment]
    | .break =>
        "LeanClight.statement_break"
    | .continue =>
        "LeanClight.statement_continue"
    | .return value =>
        application "LeanClight.statement_return"
          [renderOption renderExpr value]
    | .switch discriminant cases =>
        application "LeanClight.statement_switch"
          [renderExpr discriminant, renderLabeledStatements cases]
    | .label name body =>
        application "LeanClight.statement_label"
          [renderPositive name, renderStatement body]
    | .goto name =>
        application "LeanClight.statement_goto"
          [renderPositive name]

  def renderLabeledStatements : LabeledStatements → String
    | .nil =>
        "LeanClight.labeled_statements_nil"
    | .cons value body tail =>
        application "LeanClight.labeled_statements_cons"
          [renderOption renderInt value,
            renderStatement body,
            renderLabeledStatements tail]

end

def renderFunction (value : Function) : String :=
  application "LeanClight.make_function"
    [renderCType value.returnType,
      renderCallingConvention value.callingConvention,
      renderList
        (renderPair renderPositive renderCType)
        value.parameters,
      renderList
        (renderPair renderPositive renderCType)
        value.variables,
      renderList
        (renderPair renderPositive renderCType)
        value.temporaries,
      renderStatement value.body]

def renderFundef : Fundef → String
  | .internal function =>
      application "LeanClight.fundef_internal"
        [renderFunction function]
  | .external function arguments result callingConvention =>
      application "LeanClight.fundef_external"
        [renderExternalFunction function,
          renderList renderCType arguments,
          renderCType result,
          renderCallingConvention callingConvention]

def renderInitData : InitData → String
  | .int8 bits =>
      application "LeanClight.init_int8" [renderUInt32 bits]
  | .int16 bits =>
      application "LeanClight.init_int16" [renderUInt32 bits]
  | .int32 bits =>
      application "LeanClight.init_int32" [renderUInt32 bits]
  | .int64 bits =>
      application "LeanClight.init_int64" [renderUInt64 bits]
  | .float32 bits =>
      application "LeanClight.init_float32" [renderUInt32 bits]
  | .float64 bits =>
      application "LeanClight.init_float64" [renderUInt64 bits]
  | .space bytes =>
      application "LeanClight.init_space" [renderInt bytes]
  | .addressOf name offset =>
      application "LeanClight.init_address_of"
        [renderPositive name, renderInt offset]

def renderGlobVar (value : GlobVar CType) : String :=
  application "LeanClight.make_globvar"
    [renderCType value.info,
      renderList renderInitData value.initializers,
      renderBool value.readonly,
      renderBool value.volatile]

def renderGlobDef : GlobDef → String
  | .function definition =>
      application "LeanClight.globdef_function"
        [renderFundef definition]
  | .variable definition =>
      application "LeanClight.globdef_variable"
        [renderGlobVar definition]

def renderStructOrUnion : StructOrUnion → String
  | .struct =>
      "LeanClight.struct_kind"
  | .union =>
      "LeanClight.union_kind"

def renderMember : Member → String
  | .plain name type =>
      application "LeanClight.member_plain"
        [renderPositive name, renderCType type]
  | .bitfield name size signedness attr width padding =>
      application "LeanClight.member_bitfield"
        [renderPositive name,
          renderIntSize size,
          renderSignedness signedness,
          renderAttr attr,
          renderInt width,
          renderBool padding]

def renderCompositeDefinition
    (value : CompositeDefinition) :
    String :=
  application "LeanClight.make_composite_definition"
    [renderPositive value.name,
      renderStructOrUnion value.kind,
      renderList renderMember value.members,
      renderAttr value.attr]

/--
Render the exact four fields consumed by the Rocq bridge's
`LeanClight.make_program`.
-/
def renderProgramInput (value : ProgramInput) : String :=
  application "LeanClight.make_program_input"
    [renderList renderCompositeDefinition value.compositeTypes,
      renderList
        (renderPair renderPositive renderGlobDef)
        value.definitions,
      renderList renderPositive value.publicNames,
      renderPositive value.main]

/--
Emit a complete Rocq source file whose `leancodegen_program_input` definition can be
passed directly to `LeanClight.make_program`.
-/
def renderProgramFile (value : ProgramInput) : String :=
  "From Coq Require Import ZArith.\n" ++
    "Require Import Errors Clight Asm Compiler.\n" ++
    "Require Import BackendCertificateSemantics.\n" ++
    "Require Import LeanClightRepresentation.\n\n" ++
    "Definition leancodegen_program_input : LeanClight.program_input :=\n  " ++
    renderProgramInput value ++ ".\n\n" ++
    "Definition leancodegen_make_program_result :=\n  " ++
    "LeanClight.make_program leancodegen_program_input.\n"

/--
Emit the proof portion of the Rocq backend artifact.

The generated file computes acceptance by CompCert's real `Ctypes.make_program`,
retains the accepted `Clight.program`, and specializes the checked backend
simulation and termination theorems to that exact program. Successful execution
of `Compiler.transf_clight_program` remains an explicit premise because the
extracted allocator and linearizer are outside Rocq reduction.
-/
def renderBackendCertificateProofs : String :=
  "\nDefinition leancodegen_source :\n" ++
    "  { program : Clight.program |\n" ++
    "    LeanClight.make_program leancodegen_program_input = OK program }.\n" ++
    "Proof.\n" ++
    "  vm_compute.\n" ++
    "  eexists.\n" ++
    "  reflexivity.\n" ++
    "Defined.\n\n" ++
    "Definition leancodegen_source_program : Clight.program :=\n" ++
    "  proj1_sig leancodegen_source.\n\n" ++
    "Definition leancodegen_compile_result : res Asm.program :=\n" ++
    "  Compiler.transf_clight_program leancodegen_source_program.\n\n" ++
    "Theorem leancodegen_backend_certificate :\n" ++
    "  forall assembly,\n" ++
    "    leancodegen_compile_result = OK assembly ->\n" ++
    "    lean_forward_simulation\n" ++
    "      (Clight.semantics1 leancodegen_source_program)\n" ++
    "      (Asm.semantics assembly).\n" ++
    "Proof.\n" ++
    "  intros assembly Hcompile.\n" ++
    "  exact\n" ++
    "    (LeanClight.make_program_backend_certificate\n" ++
    "      leancodegen_program_input leancodegen_source_program assembly\n" ++
    "      (proj2_sig leancodegen_source) Hcompile).\n" ++
    "Qed.\n\n" ++
    "Theorem leancodegen_backend_preserves_termination :\n" ++
    "  forall assembly trace result,\n" ++
    "    leancodegen_compile_result = OK assembly ->\n" ++
    "    lean_terminates\n" ++
    "      (Clight.semantics1 leancodegen_source_program) trace result ->\n" ++
    "    lean_terminates (Asm.semantics assembly) trace result.\n" ++
    "Proof.\n" ++
    "  intros assembly trace result Hcompile Htermination.\n" ++
    "  exact\n" ++
    "    (LeanClight.make_program_backend_preserves_termination\n" ++
    "      leancodegen_program_input leancodegen_source_program assembly trace result\n" ++
    "      (proj2_sig leancodegen_source) Hcompile Htermination).\n" ++
    "Qed.\n"

/--
Emit one closed Rocq artifact for an exact Lean-side `Clight.ProgramInput`,
including CompCert program construction and the specialized backend theorems.
-/
def renderBackendCertificateFile (value : ProgramInput) : String :=
  renderProgramFile value ++ renderBackendCertificateProofs

end LeanCodegen.CompCert.V318.RocqEncoding
