/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Rows.Inline.Callees
public import CertiLean.Source.Claim.ScalarArray

/-!
# The Clight bodies of the functions that read arrays, strings and scalar arrays

CompCert 3.18 Clight of the `static inline` functions of `lean.h` (Lean 4.37.0) that read an object
and return a word, before `SimplLocals`, at the names of the generated C. The docstring of each one
has its C text. An `assert` gives no statement, since release builds define `NDEBUG`.

* `straight`: a function whose body is `return value;`, after the calls that C evaluates for
  `value`, in order. Each call has a temporary of the front end, `_t'1`, `_t'2` and so on.
* `Shape`: the three object structures with a size. `Shape.cast` is `lean_to_array`,
  `lean_to_sarray` or `lean_to_string`, `Shape.word` the functions that return `m_size` or
  `m_length`, and `Shape.cptr` those that return a pointer to `m_data`.
* `index`: the C expression `e[i]`, which is `*(e + i)`.
* The functions of arrays, of scalar arrays (`ByteArray`, `FloatArray`) and of strings.

This module holds definitions only. `CertiLean.Contract.Rows.Inline.ObjectReads` states what the
functions return.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.ObjectBody

open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.CompCert.V318.Clight (Expr CType Statement noAttr)

local notation "cName" => LP64ClightContext.sourceIdentifier

/-- `lean_object *`. -/
abbrev object : CType := objectPointer

/-- `size_t`. -/
abbrev size : CType := ScalarClight.uint64Type

/-- A pointer to the unsigned bytes of an object. -/
abbrev bytePointer : CType := .pointer ScalarClight.uint8Type noAttr

/-- Read a temporary declared as C's `size_t`. -/
def sizeTemp (name : Clight.Ident) : Expr := .tempVariable name size

/-- `char`, which is signed on x86-64. -/
abbrev char : CType := .int .i8 .signed noAttr

/-- The variable `name` of type `type`. -/
abbrev var (name : String) (type : CType) : Expr := .variable (cName name) type

/-- Object arguments of binary header functions, in their declared order. -/
def arg1 : Expr := var "a1" object
@[inherit_doc arg1] def arg2 : Expr := var "a2" object

/-- The temporaries `_t'1` to `_t'8` of the front end. -/
abbrev t1 : Clight.Ident := cName "_t'1"
@[inherit_doc t1] abbrev t2 : Clight.Ident := cName "_t'2"
@[inherit_doc t1] abbrev t3 : Clight.Ident := cName "_t'3"
@[inherit_doc t1] abbrev t4 : Clight.Ident := cName "_t'4"
@[inherit_doc t1] abbrev t5 : Clight.Ident := cName "_t'5"
@[inherit_doc t1] abbrev t6 : Clight.Ident := cName "_t'6"
@[inherit_doc t1] abbrev t7 : Clight.Ident := cName "_t'7"
@[inherit_doc t1] abbrev t8 : Clight.Ident := cName "_t'8"

/-- The call `temporary = name(arguments)` of a function with a body. -/
structure Called where
  /-- The temporary that takes the result. -/
  temporary : Clight.Ident
  /-- The name of the function. -/
  name : Clight.Ident
  /-- Its body. -/
  function : Clight.Function
  /-- The arguments. -/
  arguments : List Expr

/-- The statement of a call. -/
def Called.statement (call : Called) : Statement :=
  .call (some call.temporary) (.variable call.name (ClightSemantics.functionType call.function))
    call.arguments

/-- `static inline returns f(parameters) { return value; }`, where `calls` are the calls that
`value` contains. The temporaries are newest first, as in `fn_temps`. -/
def straight (returns : CType) (parameters : List (Clight.Ident × CType)) (calls : List Called)
    (value : Expr) : Clight.Function where
  returnType := returns
  callingConvention := Clight.defaultCallingConvention
  parameters := parameters
  variables := []
  temporaries := (calls.map fun call => (call.temporary, call.function.returnType)).reverse
  body := .sequence (Statement.makeSeq (calls.map Called.statement)) (.return (some value))

/-- The body of `lean_unbox`. -/
abbrev unbox : Clight.Function :=
  GeneratedMain.Clight1Header.unboxFunction
    Concrete.Program.GeneratedMainInlineHeader.identifiers

/-- The body of `lean_box`. -/
abbrev box : Clight.Function :=
  Clight1.InitializationHeader.boxFunction LP64ClightContext.context
    NatArithRun.lp64InitializationIds

/-! ## The object structures -/

/-- The object structures with a size: `lean_array_object`, `lean_sarray_object` and
`lean_string_object`. -/
inductive Shape
  | array
  | sarray
  | string

namespace Shape

/-- The name of the structure. -/
def struct : Shape → String
  | .array => "lean_array_object"
  | .sarray => "lean_sarray_object"
  | .string => "lean_string_object"

/-- The structure. -/
def type (shape : Shape) : CType := .struct (cName shape.struct) noAttr

/-- A pointer to the structure. -/
def pointer (shape : Shape) : CType := .pointer shape.type noAttr

/-- The name of the cast function. -/
def castName : Shape → String
  | .array => "lean_to_array"
  | .sarray => "lean_to_sarray"
  | .string => "lean_to_string"

/-- `lean_array_object * lean_to_array(lean_object * o) { return (lean_array_object*)(o); }`, and
the same for the other two structures. -/
def cast (shape : Shape) : Clight.Function :=
  straight shape.pointer [(cName "o", object)] [] (.cast (var "o" object) shape.pointer)

/-- The call `_t'1 = lean_to_array(o)`. -/
def called (shape : Shape) (temporary : Clight.Ident := t1) (argument : Expr := var "o" object) :
    Called :=
  ⟨temporary, cName shape.castName, shape.cast, [argument]⟩

/-- The field `lean_to_array(o)->name`, after the call. -/
def member (shape : Shape) (name : String) (type : CType) (temporary : Clight.Ident := t1) :
    Expr :=
  .field (.dereference (.tempVariable temporary shape.pointer) shape.type) (cName name) type

/-- `size_t f(b_lean_obj_arg o) { return lean_to_array(o)->field; }`: `lean_array_size`,
`lean_sarray_size` and `lean_string_size` with `m_size`, `lean_string_len` with `m_length`. -/
def word (shape : Shape) (field : String) : Clight.Function :=
  straight size [(cName "o", object)] [shape.called] (shape.member field size)

/-- `uint8_t * lean_sarray_cptr(lean_object * o) { return lean_to_sarray(o)->m_data; }` and
`char const * lean_string_cstr(b_lean_obj_arg o) { return lean_to_string(o)->m_data; }`. -/
def cptr (shape : Shape) (element : CType) : Clight.Function :=
  straight (.pointer element noAttr) [(cName "o", object)] [shape.called]
    (shape.member "m_data" (.array element 0 noAttr))

end Shape

/-- `e[i]`, that is `*(e + i)`. -/
def index (e i : Expr) (element : CType) : Expr :=
  .dereference (.binary .add e i (.pointer element noAttr)) element

/-! ## Forms that several functions have -/

/-- `lean_obj_res f(b_lean_obj_arg a) { return lean_box(g(a)); }`: `lean_array_get_size`,
`lean_byte_array_size` and `lean_float_array_size` with their size functions, `lean_string_length`
with `lean_string_len`. -/
def boxed (parameter name : String) (function : Clight.Function) : Clight.Function :=
  straight object [(cName parameter, object)]
    [⟨t1, cName name, function, [var parameter object]⟩,
      ⟨t2, Inline.box.1, box, [.tempVariable t1 size]⟩]
    (.tempVariable t2 object)

/-- `T f(b_lean_obj_arg a, b_lean_obj_arg i) { return g(a, lean_unbox(i)); }`:
`lean_array_fget_borrowed`, `lean_byte_array_fget` and `lean_float_array_fget`. -/
def unboxed (name : String) (function : Clight.Function) : Clight.Function :=
  straight function.returnType [(cName "a", object), (cName "i", object)]
    [⟨t1, Inline.unbox.1, unbox, [var "i" object]⟩,
      ⟨t2, cName name, function, [var "a" object, .tempVariable t1 size]⟩]
    (.tempVariable t2 function.returnType)

/-! ## Arrays -/

/-- `b_lean_obj_res lean_array_get_core(b_lean_obj_arg o, size_t i) {
return lean_to_array(o)->m_data[i]; }`. -/
def arrayGetCore : Clight.Function :=
  straight object [(cName "o", object), (cName "i", size)] [Shape.array.called]
    (index (Shape.array.member "m_data" (.array object 0 noAttr)) (var "i" size) object)

/-- `b_lean_obj_res lean_array_uget_borrowed(b_lean_obj_arg a, size_t i) {
return lean_array_get_core(a, i); }`. -/
def arrayUgetBorrowed : Clight.Function :=
  straight object [(cName "a", object), (cName "i", size)]
    [⟨t1, cName "lean_array_get_core", arrayGetCore, [var "a" object, var "i" size]⟩]
    (.tempVariable t1 object)

/-! ## Scalar arrays -/

/-- The elements of `ByteArray` and `FloatArray`. -/
def element : CertiLean.Source.Model.ScalarKind → CType
  | .byte => ScalarClight.uint8Type
  | .float => ScalarClight.float64Type

/-- The call `_t'1 = lean_sarray_cptr(a)`. -/
def bytesCalled (parameter : String) : Called :=
  ⟨t1, cName "lean_sarray_cptr", Shape.sarray.cptr ScalarClight.uint8Type, [var parameter object]⟩

/-- `double * lean_float_array_cptr(b_lean_obj_arg a) { return (double*)(lean_sarray_cptr(a)); }`. -/
def floatData : Clight.Function :=
  straight (.pointer ScalarClight.float64Type noAttr) [(cName "a", object)] [bytesCalled "a"]
    (.cast (.tempVariable t1 (.pointer ScalarClight.uint8Type noAttr))
      (.pointer ScalarClight.float64Type noAttr))

/-- `uint8_t lean_byte_array_uget(b_lean_obj_arg a, size_t i) { return lean_sarray_cptr(a)[i]; }`
and `double lean_float_array_uget(b_lean_obj_arg a, size_t i) {
return lean_float_array_cptr(a)[i]; }`. -/
def scalarUget (kind : CertiLean.Source.Model.ScalarKind) : Clight.Function :=
  straight (element kind) [(cName "a", object), (cName "i", size)]
    [match kind with
      | .byte => bytesCalled "a"
      | .float => ⟨t1, cName "lean_float_array_cptr", floatData, [var "a" object]⟩]
    (index (.tempVariable t1 (.pointer (element kind) noAttr)) (var "i" size) (element kind))

/-- The C name of `scalarUget`. -/
def scalarUgetName : CertiLean.Source.Model.ScalarKind → String
  | .byte => "lean_byte_array_uget"
  | .float => "lean_float_array_uget"

/-! ## Strings -/

/-- `lean_obj_res lean_string_utf8_byte_size(b_lean_obj_arg s) {
return lean_box(lean_string_size(s) - 1); }`. -/
def stringByteSize : Clight.Function :=
  straight object [(cName "s", object)]
    [⟨t1, cName "lean_string_size", Shape.string.word "m_size", [var "s" object]⟩,
      ⟨t2, Inline.box.1, box,
        [.binary .sub (.tempVariable t1 size) (.constInt 1 ScalarClight.signedIntType) size]⟩]
    (.tempVariable t2 object)

/-- The call `_t'1 = lean_string_cstr(s)`. -/
def charsCalled : Called :=
  ⟨t1, cName "lean_string_cstr", Shape.string.cptr char, [var "s" object]⟩

/-- `uint8_t lean_string_uget_byte_fast(b_lean_obj_arg s, size_t i) {
return (uint8_t)lean_string_cstr(s)[i]; }`. -/
def stringUgetByte : Clight.Function :=
  straight ScalarClight.uint8Type [(cName "s", object), (cName "i", size)] [charsCalled]
    (.cast (index (.tempVariable t1 (.pointer char noAttr)) (var "i" size) char)
      ScalarClight.uint8Type)

/-- `uint8_t lean_string_get_byte_fast(b_lean_obj_arg s, b_lean_obj_arg i) {
char const * str = lean_string_cstr(s); size_t idx = lean_unbox(i); return str[idx]; }`. -/
def stringGetByte : Clight.Function where
  returnType := ScalarClight.uint8Type
  callingConvention := Clight.defaultCallingConvention
  parameters := [(cName "s", object), (cName "i", object)]
  variables := [(cName "str", .pointer char noAttr), (cName "idx", size)]
  temporaries := [(t2, size), (t1, .pointer char noAttr)]
  body :=
    .sequence (.sequence (Statement.makeSeq [charsCalled.statement])
      (.assign (var "str" (.pointer char noAttr)) (.tempVariable t1 (.pointer char noAttr)))) <|
    .sequence (.sequence
      (Statement.makeSeq [(Called.mk t2 Inline.unbox.1 unbox [var "i" object]).statement])
      (.assign (var "idx" size) (.tempVariable t2 size))) <|
    .sequence (Statement.makeSeq [])
      (.return (some (index (var "str" (.pointer char noAttr)) (var "idx" size) char)))

/-- `uint8_t lean_string_utf8_at_end(b_lean_obj_arg s, b_lean_obj_arg i) {
return !lean_is_scalar(i) || lean_unbox(i) >= lean_string_size(s) - 1; }`. -/
def stringAtEnd : Clight.Function where
  returnType := ScalarClight.uint8Type
  callingConvention := Clight.defaultCallingConvention
  parameters := [(cName "s", object), (cName "i", object)]
  variables := []
  temporaries := [(t4, size), (t3, size), (t2, ScalarClight.uint8Type),
    (t1, ScalarClight.signedIntType)]
  body :=
    .sequence (Statement.makeSeq [
        .call (some t2) (.variable Inline.isScalar.1
          (.function [object] ScalarClight.uint8Type Clight.defaultCallingConvention))
          [var "i" object],
        .ifThenElse (.unary .notBool (.tempVariable t2 ScalarClight.uint8Type)
            ScalarClight.signedIntType)
          (.setTemp t1 ScalarClight.one)
          (Statement.makeSeq [
            (Called.mk t3 Inline.unbox.1 unbox [var "i" object]).statement,
            (Called.mk t4 (cName "lean_string_size") (Shape.string.word "m_size")
              [var "s" object]).statement,
            .setTemp t1 (.cast (.binary .greaterEqual (.tempVariable t3 size)
              (.binary .sub (.tempVariable t4 size) (.constInt 1 ScalarClight.signedIntType) size)
              ScalarClight.signedIntType) ScalarClight.boolType)])])
      (.return (some (.tempVariable t1 ScalarClight.signedIntType)))

end CertiLean.Tactic.Header.Inline.ObjectBody
