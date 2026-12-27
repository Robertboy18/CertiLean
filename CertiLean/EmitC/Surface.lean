/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Base.Utf8
public import CertiLean.CompCert.V318.Clight

/-!
# Typed surface C used by the emitter proof

Lean's C backend emits nested calls in expressions, while CompCert
Clight represents calls as statements. This module records the emitted C
structure before call extraction. It deliberately has no constructor for raw C
text. Inline extern patterns must therefore be parsed into this syntax and
accompanied by a rendering certificate at the emitter boundary.
-/

@[expose] public section

namespace CertiLean.EmitC.Surface

open CertiLean.CompCert.V318

/-- The C types of the surface syntax: `void`, `bool`, the integer and floating types, `lean_object`, named types,
pointers, arrays with an optional length, and prototyped and unprototyped function types. -/
inductive CType where
  | void
  | bool
  | char (signedness : Clight.Signedness)
  | int (signedness : Clight.Signedness)
  | long (signedness : Clight.Signedness)
  | longLong (signedness : Clight.Signedness)
  | uint8
  | uint16
  | uint32
  | uint64
  | size
  | float32
  | float64
  | leanObject
  | named (name : String)
  | pointer (element : CType)
  | array (element : CType) (length : Option Nat)
  | function (result : CType) (arguments : List CType)
  /--
  The type `result ()` of a function declared with the empty parameter clause `()`, a
  declaration without a prototype (C11 6.7.6.3:14). CompCert gives such a function and the
  calls through this type the unprototyped calling convention (`cc_unproto`).
  -/
  | unprototypedFunction (result : CType)
  deriving Repr

/-
The comparison behind `DecidableEq CType`, by structural recursion on the left type (no
well-founded recursion, so a kernel evaluation of a comparison unfolds only `CType.rec` and
`List.rec`). The patterns are those of the earlier well-founded definition, so the matcher keeps its
name; it compiles to plain `casesOn` (`backward.match.sparseCases false`: no sparse case auxiliaries,
whose side conditions `Nat.hasNotBit` evaluate `Nat.land`, a well-founded definition). A named type
compares the UTF-8 bytes of the two names as lists of bytes rather than deciding the equality of the
two strings (`String.toByteArray_inj`).
-/
set_option backward.match.sparseCases false in
mutual

  private def CType.structuralEq : CType → CType → Bool
    | .void, .void
    | .bool, .bool
    | .uint8, .uint8
    | .uint16, .uint16
    | .uint32, .uint32
    | .uint64, .uint64
    | .size, .size
    | .float32, .float32
    | .float64, .float64
    | .leanObject, .leanObject =>
        true
    | .char left, .char right
    | .int left, .int right
    | .long left, .long right
    | .longLong left, .longLong right =>
        decide (left = right)
    | .named left, .named right =>
        decide (left.toByteArray.data.toList = right.toByteArray.data.toList)
    | .pointer left, .pointer right =>
        CType.structuralEq left right
    | .array leftElement leftLength,
        .array rightElement rightLength =>
        CType.structuralEq leftElement rightElement &&
          decide (leftLength = rightLength)
    | .function leftResult leftArguments,
        .function rightResult rightArguments =>
        CType.structuralEq leftResult rightResult &&
          CTypeList.structuralEq leftArguments rightArguments
    | .unprototypedFunction leftResult, .unprototypedFunction rightResult =>
        CType.structuralEq leftResult rightResult
    | _, _ =>
        false

  termination_by structural left => left

  private def CTypeList.structuralEq :
      List CType → List CType → Bool
    | [], [] =>
        true
    | left :: leftTail, right :: rightTail =>
        CType.structuralEq left right &&
          CTypeList.structuralEq leftTail rightTail
    | _, _ =>
        false
  termination_by structural left => left

end

/-- Two strings with the same lists of UTF-8 bytes are equal. -/
private theorem CType.name_eq_of_bytes_eq {left right : String}
    (equality : left.toByteArray.data.toList = right.toByteArray.data.toList) :
    left = right :=
  String.toByteArray_inj.mp (congrArg (fun bytes => ByteArray.mk (Array.mk bytes)) equality)

mutual

  private theorem CType.eq_of_structuralEq :
      ∀ left right : CType, CType.structuralEq left right = true → left = right
    | .void, right, equality
    | .bool, right, equality
    | .uint8, right, equality
    | .uint16, right, equality
    | .uint32, right, equality
    | .uint64, right, equality
    | .size, right, equality
    | .float32, right, equality
    | .float64, right, equality
    | .leanObject, right, equality => by
        cases right <;> simp_all [CType.structuralEq]
    | .char left, right, equality
    | .int left, right, equality
    | .long left, right, equality
    | .longLong left, right, equality => by
        cases right <;> simp_all [CType.structuralEq]
    | .named left, right, equality => by
        cases right with
        | named right =>
            simp only [CType.structuralEq, decide_eq_true_eq] at equality
            rw [CType.name_eq_of_bytes_eq equality]
        | _ => simp [CType.structuralEq] at equality
    | .pointer left, right, equality => by
        cases right with
        | pointer right =>
            simp only [CType.structuralEq] at equality
            rw [CType.eq_of_structuralEq left right equality]
        | _ => simp [CType.structuralEq] at equality
    | .array leftElement leftLength, right, equality => by
        cases right with
        | array rightElement rightLength =>
            simp only [CType.structuralEq, Bool.and_eq_true, decide_eq_true_eq] at equality
            rw [CType.eq_of_structuralEq leftElement rightElement equality.1, equality.2]
        | _ => simp [CType.structuralEq] at equality
    | .function leftResult leftArguments, right, equality => by
        cases right with
        | function rightResult rightArguments =>
            simp only [CType.structuralEq, Bool.and_eq_true] at equality
            rw [CType.eq_of_structuralEq leftResult rightResult equality.1,
              CTypeList.eq_of_structuralEq leftArguments rightArguments equality.2]
        | _ => simp [CType.structuralEq] at equality
    | .unprototypedFunction leftResult, right, equality => by
        cases right with
        | unprototypedFunction rightResult =>
            simp only [CType.structuralEq] at equality
            rw [CType.eq_of_structuralEq leftResult rightResult equality]
        | _ => simp [CType.structuralEq] at equality
  termination_by structural left => left

  private theorem CTypeList.eq_of_structuralEq :
      ∀ left right : List CType, CTypeList.structuralEq left right = true → left = right
    | [], [], _ => rfl
    | [], _ :: _, equality => by
        simp [CTypeList.structuralEq] at equality
    | _ :: _, [], equality => by
        simp [CTypeList.structuralEq] at equality
    | left :: leftTail, right :: rightTail, equality => by
        simp only [CTypeList.structuralEq, Bool.and_eq_true] at equality
        rw [CType.eq_of_structuralEq left right equality.1,
          CTypeList.eq_of_structuralEq leftTail rightTail equality.2]
  termination_by structural left => left

end

mutual

  private theorem CType.structuralEq_refl :
      ∀ type, CType.structuralEq type type = true
    | .void
    | .bool
    | .uint8
    | .uint16
    | .uint32
    | .uint64
    | .size
    | .float32
    | .float64
    | .leanObject =>
        by simp [CType.structuralEq]
    | .char signedness
    | .int signedness
    | .long signedness
    | .longLong signedness => by
        simp [CType.structuralEq]
    | .named name => by
        simp [CType.structuralEq]
    | .pointer element => by
        simp only [CType.structuralEq]
        exact CType.structuralEq_refl element
    | .array element length => by
        simp only [CType.structuralEq, CType.structuralEq_refl element, Bool.true_and,
          decide_true]
    | .function result arguments => by
        simp only [CType.structuralEq, CType.structuralEq_refl result,
          CTypeList.structuralEq_refl arguments, Bool.and_self]
    | .unprototypedFunction result => by
        simp only [CType.structuralEq]
        exact CType.structuralEq_refl result
  termination_by structural type => type

  private theorem CTypeList.structuralEq_refl :
      ∀ types, CTypeList.structuralEq types types = true
    | [] => by
        simp [CTypeList.structuralEq]
    | type :: types => by
        simp only [CTypeList.structuralEq, CType.structuralEq_refl type,
          CTypeList.structuralEq_refl types, Bool.and_self]
  termination_by structural types => types

end

/-- Decidable equality of `CType`, decided by a structural comparison of the two types. -/
@[no_expose] instance : DecidableEq CType := fun left right =>
  match equality : CType.structuralEq left right with
  | true =>
      isTrue (CType.eq_of_structuralEq left right equality)
  | false =>
      isFalse fun same => by
        subst right
        rw [CType.structuralEq_refl] at equality
        contradiction

/-- The C type `lean_object*`. -/
def CType.leanObjectPointer : CType :=
  .pointer .leanObject

/-- The C type `void*`. -/
def CType.voidPointer : CType :=
  .pointer .void

/-- Array-to-pointer decay of an argument type: an array of `element` becomes a pointer to `element`, and every other
type is unchanged. -/
def CType.decayArgument : CType → CType
  | .array element _ => .pointer element
  | type => type

/-- The C text of a type without a declarator name: a pointer appends `*`, an array `[]` or `[n]`, and a function type
its argument types in parentheses (`()` for an unprototyped one). -/
def CType.render : CType → String
  | .void => "void"
  | .bool => "bool"
  | .char .signed => "signed char"
  | .char .unsigned => "unsigned char"
  | .int .signed => "int"
  | .int .unsigned => "unsigned int"
  | .long .signed => "long"
  | .long .unsigned => "unsigned long"
  | .longLong .signed => "long long"
  | .longLong .unsigned => "unsigned long long"
  | .uint8 => "uint8_t"
  | .uint16 => "uint16_t"
  | .uint32 => "uint32_t"
  | .uint64 => "uint64_t"
  | .size => "size_t"
  | .float32 => "float"
  | .float64 => "double"
  | .leanObject => "lean_object"
  | .named name => name
  | .pointer element => element.render ++ "*"
  | .array element none => element.render ++ "[]"
  | .array element (some length) => element.render ++ "[" ++ toString length ++ "]"
  | .function result arguments =>
      result.render ++ "(" ++
        String.intercalate ", " (arguments.map CType.render) ++ ")"
  | .unprototypedFunction result =>
      result.render ++ "()"

/-- The suffix of a decimal C integer token: none, `u`, or `ULL`. -/
inductive IntegerSuffix where
  | none
  | unsigned
  | unsignedLongLong
  deriving Repr

/-- The C text of an integer suffix: empty, `u`, or `ULL`. -/
def IntegerSuffix.render : IntegerSuffix → String
  | .none => ""
  | .unsigned => "u"
  | .unsignedLongLong => "ULL"

/--
The target widths that determine the type of a decimal C integer token.

The emitter uses unsuffixed, `u`, and `ULL` decimal constants.
Their types are selected from the C integer ranks by representability, not by
the destination type of an assignment or call.
-/
structure IntegerModel where
  intBits : Nat
  longBits : Nat
  longLongBits : Nat
  deriving DecidableEq

/-- An integer model is valid when `int` has a positive width and the widths of `int`, `long` and `long long` are
nondecreasing. -/
def IntegerModel.Valid (model : IntegerModel) : Prop :=
  0 < model.intBits ∧
    model.intBits ≤ model.longBits ∧
    model.longBits ≤ model.longLongBits

/-- The integer widths of LP64 (`int` 32 bits, `long` and `long long` 64). -/
def IntegerModel.lp64 : IntegerModel where
  intBits := 32
  longBits := 64
  longLongBits := 64

/-- The integer widths of ILP32 (`int` and `long` 32 bits, `long long` 64), which LLP64 shares:
the two targets differ only in the pointer width (`TargetModel.ilp32`, `TargetModel.llp64`). -/
def IntegerModel.ilp32 : IntegerModel where
  intBits := 32
  longBits := 32
  longLongBits := 64

/-- A C target: its integer widths, its pointer width in bits, and the signedness of plain `char`. -/
structure TargetModel where
  integers : IntegerModel
  pointerBits : Nat
  charSignedness : Clight.Signedness
  deriving DecidableEq

/-- A target model is valid when its integer model is valid (`IntegerModel.Valid`) and its pointers are 32 or 64 bits
wide. -/
def TargetModel.Valid (target : TargetModel) : Prop :=
  target.integers.Valid ∧
    (target.pointerBits = 32 ∨ target.pointerBits = 64)

/-- The LP64 target: the `IntegerModel.lp64` widths, 64-bit pointers, and signed `char`. -/
def TargetModel.lp64 : TargetModel where
  integers := .lp64
  pointerBits := 64
  charSignedness := .signed

/-- The LLP64 target: the `IntegerModel.ilp32` widths, 64-bit pointers, and signed `char`. -/
def TargetModel.llp64 : TargetModel where
  integers := .ilp32
  pointerBits := 64
  charSignedness := .signed

/-- The ILP32 target: the `IntegerModel.ilp32` widths, 32-bit pointers, and signed `char`. -/
def TargetModel.ilp32 : TargetModel where
  integers := .ilp32
  pointerBits := 32
  charSignedness := .signed

/-- Whether the nonnegative `value` is representable in a signed integer type of width `bits`, that is, `0 < bits` and
`value < 2 ^ (bits - 1)`. -/
def fitsSignedDecimal (bits value : Nat) : Bool :=
  0 < bits && value < 2 ^ (bits - 1)

/-- Whether `value` is representable in an unsigned integer type of width `bits`, that is, `value < 2 ^ bits`. -/
def fitsUnsignedDecimal (bits value : Nat) : Bool :=
  value < 2 ^ bits

/--
Compute the C type assigned to a nonnegative decimal integer token.

This is the decimal-literal candidate order from C. The emitter does not
produce hexadecimal or octal integer tokens.
-/
def integerLiteralType (model : IntegerModel) (value : Nat) :
    IntegerSuffix → Option CType
  | .none =>
      if fitsSignedDecimal model.intBits value then
        some (.int .signed)
      else if fitsSignedDecimal model.longBits value then
        some (.long .signed)
      else if fitsSignedDecimal model.longLongBits value then
        some (.longLong .signed)
      else
        none
  | .unsigned =>
      if fitsUnsignedDecimal model.intBits value then
        some (.int .unsigned)
      else if fitsUnsignedDecimal model.longBits value then
        some (.long .unsigned)
      else if fitsUnsignedDecimal model.longLongBits value then
        some (.longLong .unsigned)
      else
        none
  | .unsignedLongLong =>
      if fitsUnsignedDecimal model.longLongBits value then
        some (.longLong .unsigned)
      else
        none

/-- The C prefix unary operators of the surface syntax: `!`, `~` and `-`. -/
inductive UnaryOperation where
  | logicalNot
  | bitwiseNot
  | negate
  deriving Repr

/-- The C text of a unary operator. -/
def UnaryOperation.render : UnaryOperation → String
  | .logicalNot => "!"
  | .bitwiseNot => "~"
  | .negate => "-"

/-- The C binary operators of the surface syntax: arithmetic, shift, bitwise, comparison and logical operators. -/
inductive BinaryOperation where
  | add
  | subtract
  | multiply
  | divide
  | modulo
  | shiftLeft
  | shiftRight
  | bitwiseAnd
  | bitwiseOr
  | bitwiseXor
  | equal
  | notEqual
  | less
  | lessEqual
  | greater
  | greaterEqual
  | logicalAnd
  | logicalOr
  deriving Repr

/-- The C text of a binary operator. -/
def BinaryOperation.render : BinaryOperation → String
  | .add => "+"
  | .subtract => "-"
  | .multiply => "*"
  | .divide => "/"
  | .modulo => "%"
  | .shiftLeft => "<<"
  | .shiftRight => ">>"
  | .bitwiseAnd => "&"
  | .bitwiseOr => "|"
  | .bitwiseXor => "^"
  | .equal => "=="
  | .notEqual => "!="
  | .less => "<"
  | .lessEqual => "<="
  | .greater => ">"
  | .greaterEqual => ">="
  | .logicalAnd => "&&"
  | .logicalOr => "||"

/--
Typed C expressions accepted at the verified emitter boundary.

`local` and `global` are distinct because Clight resolves them through
different environments. `parenthesized` retains syntax that affects exact
emitter-output validation but has no semantic effect.
-/
inductive Expr where
  | local (name : String) (type : CType)
  | global (name : String) (type : CType)
  | integer (value : Nat) (suffix : IntegerSuffix) (type : CType)
  | string (value : String) (charSignedness : Clight.Signedness)
  | call (function : Expr) (arguments : List Expr) (type : CType)
  | cast (type : CType) (value : Expr)
  | addressOf (value : Expr) (type : CType)
  | unary (operation : UnaryOperation) (value : Expr) (type : CType)
  | binary
      (operation : BinaryOperation)
      (left right : Expr)
      (type : CType)
  | binaryCompact
      (operation : BinaryOperation)
      (left right : Expr)
      (type : CType)
  | sizeOf (measured : CType) (type : CType)
  | subscript (array index : Expr) (type : CType)
  | parenthesized (value : Expr)
  deriving Repr

/-- The C type of an expression: the type it records (the target type for a cast), a pointer to `char` of the recorded
signedness for a string literal, and the type of the inner expression for `parenthesized`. -/
def Expr.typeOf : Expr → CType
  | .local _ type
  | .global _ type
  | .integer _ _ type
  | .call _ _ type
  | .cast type _
  | .addressOf _ type
  | .unary _ _ type
  | .binary _ _ _ type
  | .binaryCompact _ _ _ type
  | .sizeOf _ type
  | .subscript _ _ type => type
  | .string _ charSignedness => .pointer (.char charSignedness)
  | .parenthesized value => value.typeOf

private def toDigit (value : Nat) : String :=
  String.singleton value.digitChar

/-- The exact string-literal escaping algorithm in Lean 4.37.0 `LCNF.EmitC`. -/
@[no_expose] def quoteString (value : String) : String :=
  let quoted := value.foldl
    (fun quoted character =>
      quoted ++
        if character == '\n' then "\\n"
        else if character == '\r' then "\\r"
        else if character == '\t' then "\\t"
        else if character == '\\' then "\\\\"
        else if character == '\"' then "\\\""
        else if character == '?' then "\\?"
        else if character.toNat <= 31 then
          let code := character.toNat
          "\\" ++ toDigit (code / 64) ++
            toDigit ((code / 8) % 8) ++ toDigit (code % 8)
        else
          String.singleton character)
    "\""
  quoted ++ "\""

/-- The C text of an expression. `binary` puts a space on each side of the operator and `binaryCompact` does not;
parentheses appear only around call arguments, cast types, `sizeof` operands and `parenthesized` expressions. -/
def Expr.render : Expr → String
  | .local name _
  | .global name _ => name
  | .integer value suffix _ => toString value ++ suffix.render
  | .string value _ => quoteString value
  | .call function arguments _ =>
      function.render ++ "(" ++
        String.intercalate ", " (arguments.map Expr.render) ++ ")"
  | .cast type value => "(" ++ type.render ++ ")" ++ value.render
  | .addressOf value _ => "&" ++ value.render
  | .unary operation value _ => operation.render ++ value.render
  | .binary operation left right _ =>
      left.render ++ " " ++ operation.render ++ " " ++ right.render
  | .binaryCompact operation left right _ =>
      left.render ++ operation.render ++ right.render
  | .sizeOf measured _ => "sizeof(" ++ measured.render ++ ")"
  | .subscript array index _ =>
      array.render ++ "[" ++ index.render ++ "]"
  | .parenthesized value => "(" ++ value.render ++ ")"

/--
The punctuation of a brace-enclosed initializer list other than the `{a, b}` of
`Initializer.list`. Lean 4.37's `emitGroundDecl` prints both for the static object
literals of simple ground declarations.
-/
inductive ListLayout where
  /-- `{a,b}`: the elements are separated by a bare comma. -/
  | packed
  /--
  `{a, b }`: the elements are separated by a comma and a space, and a space precedes the
  closing brace.
  -/
  | padded
  deriving Repr

/-- C initializers: an expression, a brace-enclosed list printed as `{a, b}`, a designated initializer `.field = value`,
or a brace-enclosed list printed in a given `ListLayout`. -/
inductive Initializer where
  | expression (value : Expr)
  | list (values : List Initializer)
  | designated (field : String) (value : Initializer)
  /-- A brace-enclosed list printed in `layout`. -/
  | listWith (layout : ListLayout) (values : List Initializer)
  deriving Repr

/-- The C text of an initializer. A `list` separates its elements by a comma and a space; a `listWith` uses the
punctuation of its `ListLayout`. -/
def Initializer.render : Initializer → String
  | .expression value => value.render
  | .list values =>
      "{" ++ String.intercalate ", " (values.map Initializer.render) ++ "}"
  | .designated field value => "." ++ field ++ " = " ++ value.render
  | .listWith .packed values =>
      "{" ++ String.intercalate "," (values.map Initializer.render) ++ "}"
  | .listWith .padded values =>
      "{" ++ String.intercalate ", " (values.map Initializer.render) ++ " }"

/-- A `list` of `expression` initializers renders as the rendered expressions separated by a comma and a space, in
braces. -/
@[simp] theorem Initializer.expressionList_render
    (values : List Expr) :
    (Initializer.list
      (values.map Initializer.expression)).render =
        "{" ++ String.intercalate ", "
          (values.map Expr.render) ++ "}" := by
  simp only [Initializer.render, List.map_map, Function.comp_def]

/-- The storage class of a declaration statement: automatic (no specifier), `static`, or `extern`. -/
inductive StorageClass where
  | automatic
  | static
  | extern
  deriving Repr, DecidableEq

/-- The storage-class specifier text of a declaration: empty for `automatic`, else `static` or `extern` followed by a
space. -/
def StorageClass.render : StorageClass → String
  | .automatic => ""
  | .static => "static "
  | .extern => "extern "

/--
The emitter uses two distinct layouts for conditionals. Runtime
conditionals keep the opening brace on the condition line, while case
conditionals place each generated code block on the following line.
-/
inductive IfStyle where
  | compact
  | code
  deriving Repr

/--
Statements needed by generated function bodies. Switch arms use `none` for a
default label. Their bodies are lists because emitted alternatives do not add
an inner C block.
-/
inductive Statement where
  | skip
  | expression (value : Expr)
  | assign (left right : Expr)
  | declare
      (storage : StorageClass)
      (type : CType)
      (name : String)
      (initializer : Option Initializer)
  | block (body : List Statement)
  | codeBlock (body : List Statement)
  | sequence (body : List Statement)
  | ifThenElse
      (style : IfStyle)
      (condition : Expr)
      (thenBranch elseBranch : Statement)
  | switch
      (discriminant : Expr)
      (arms : List (Option Nat × List Statement))
  | whileLoop (condition : Expr) (body : Statement)
  | return (value : Option Expr)
  | goto (label : String)
  | label (name : String) (body : List Statement)
  deriving Repr

/-- A C function parameter: its type and its name, if it has one. -/
structure Parameter where
  type : CType
  name : Option String
  deriving Repr

section ByteComparisons

attribute [local instance high] CertiLean.EmitC.Utf8.decEq
attribute [-instance] String.instLinearOrderPackage

/- The derived decidable equality of parameters compares their names by their UTF-8 bytes (`EmitC.Utf8.decEq`, which is
`instDecidableEqString` by `EmitC.Utf8.decEq_eq`), so that a kernel evaluation of an entry check does not decide
`String.decEq`. -/
deriving instance DecidableEq for Parameter

end ByteComparisons

/--
The two empty C parameter clauses emitted by Lean.

`void` is a prototype with no parameters. `unspecified` is the legacy empty
clause `()`, which emission uses when a nonempty LCNF parameter
array becomes empty after filtering compiler-only parameters.
-/
inductive EmptyParameterStyle where
  | void
  | unspecified
  deriving Repr, DecidableEq

/-- A definition in the pinned `lean.h` whose plain redeclaration inherits internal linkage. -/
inductive HeaderFunction where
  | objectTagNat
  deriving Repr, DecidableEq

/-- The C name of a `lean.h` function: `lean_obj_tag_nat` for `objectTagNat`. -/
def HeaderFunction.symbol : HeaderFunction → String
  | .objectTagNat => "lean_obj_tag_nat"

/-- The `lean.h` function named `name`, found by comparing UTF-8 bytes: `objectTagNat` for `lean_obj_tag_nat`, and
`none` for any other name. -/
def HeaderFunction.lookup (name : String) : Option HeaderFunction :=
  if Utf8.bytes name = utf8_bytes% "lean_obj_tag_nat" then some .objectTagNat else none

/-- The linkage of a top-level C item, printed by `Linkage.render`: no specifier (`plain`), `static` (`internal`),
`LEAN_EXPORT` (`exported`) or `extern` (`external`). `fromHeader` records the visible definition of a function prototype
with no printed storage class. -/
inductive Linkage where
  | plain
  | internal
  | exported
  | external
  | fromHeader (row : HeaderFunction)
  deriving Repr, DecidableEq

/-- Linkage of an unadorned extern prototype in the generated file after its `lean.h` include. -/
def Linkage.afterHeader (name : String) : Linkage :=
  match HeaderFunction.lookup name with
  | some row => .fromHeader row
  | none => .plain

/-- A C function declaration: its linkage, result type, name, parameters, and the empty parameter clause printed when it
has no parameters. -/
structure FunctionDeclaration where
  linkage : Linkage
  result : CType
  name : String
  parameters : List Parameter
  emptyParameterStyle : EmptyParameterStyle := .unspecified
  deriving Repr

section ByteComparisons

attribute [local instance high] CertiLean.EmitC.Utf8.decEq
attribute [-instance] String.instLinearOrderPackage

/- The derived decidable equality of function declarations compares their names by their UTF-8 bytes
(`EmitC.Utf8.decEq`, which is `instDecidableEqString` by `EmitC.Utf8.decEq_eq`) and their parameters by the decidable
equality of parameters above, so that a kernel evaluation of an entry check (`ToClight.redeclares`) does not decide
`String.decEq`. -/
deriving instance DecidableEq for FunctionDeclaration

end ByteComparisons

/--
Whether a function declaration is a prototype. It is not exactly when it has no parameter and
the empty clause `()` (`EmptyParameterStyle.unspecified`), as Lean 4.37's EmitC prints
`void lean_initialize();` and `void lean_initialize_runtime_module();` (`emitInitFn`) and the
declaration of a function all of whose parameters it omits (`emitFnDeclAux`).
-/
def FunctionDeclaration.prototyped (declaration : FunctionDeclaration) : Bool :=
  match declaration.parameters, declaration.emptyParameterStyle with
  | [], .unspecified => false
  | _, _ => true

/-- A C function definition: its linkage, result type, name, parameters, the empty parameter clause printed when it has
no parameters, and its body statements. -/
structure FunctionDefinition where
  linkage : Linkage
  result : CType
  name : String
  parameters : List Parameter
  emptyParameterStyle : EmptyParameterStyle := .void
  body : List Statement
  deriving Repr

/-- A top-level C variable definition: its linkage, whether it is `const`, its type and name, and an optional
initializer. -/
structure GlobalDefinition where
  linkage : Linkage
  const : Bool
  type : CType
  name : String
  initializer : Option Initializer
  deriving Repr

/-- A top-level item of a C translation unit: an `#include`, an `#if` conditional with then and else items, a `#pragma`,
a function declaration, a function definition, or a global definition. -/
inductive ExternalItem where
  | include (header : String)
  | conditional (condition : String) (thenItems elseItems : List ExternalItem)
  | pragma (body : String)
  | functionDeclaration (declaration : FunctionDeclaration)
  | functionDefinition (definition : FunctionDefinition)
  | globalDefinition (definition : GlobalDefinition)
  deriving Repr

/-- A C translation unit, given by the list of its top-level items. -/
structure TranslationUnit where
  items : List ExternalItem

/-- The C declaration of `name` at `type`: the element type, `name` and `[]` or `[n]` for an array, and `type.render`
followed by a space and `name` for every other type. -/
def CType.renderDeclaration (type : CType) (name : String) : String :=
  match type with
  | .array element none =>
      element.render ++ " " ++ name ++ "[]"
  | .array element (some length) =>
      element.render ++ " " ++ name ++ "[" ++ toString length ++ "]"
  | _ =>
      type.render ++ " " ++ name

/-- The C text of a parameter: its declaration (`CType.renderDeclaration`) if it is named, else its type alone. -/
def Parameter.render (parameter : Parameter) : String :=
  match parameter.name with
  | some name => parameter.type.renderDeclaration name
  | none => parameter.type.render

/-- The C text of a parameter clause without the parentheses: the rendered parameters separated by a comma and a space
or, for no parameters, `void` or the empty text according to `emptyStyle`. -/
def renderParameters
    (parameters : List Parameter)
    (emptyStyle : EmptyParameterStyle) : String :=
  if parameters.isEmpty then
    match emptyStyle with
    | .void => "void"
    | .unspecified => ""
  else
    String.intercalate ", " (parameters.map Parameter.render)

private def Statement.renderDeclaration
    (storage : StorageClass)
    (type : CType)
    (name : String)
    (initializer : Option Initializer) : String :=
  storage.render ++ type.renderDeclaration name ++
    match initializer with
    | none => ";"
    | some value => " = " ++ value.render ++ ";"

private def Statement.renderCodeDeclarations :
    List Statement → String × List Statement
  | .declare .automatic type name none :: rest =>
      let (declarations, tail) := renderCodeDeclarations rest
      (type.renderDeclaration name ++ "; " ++ declarations, tail)
  | statements =>
      ("", statements)

private theorem Statement.renderCodeDeclarations_tail_size_le
    (statements : List Statement) :
    sizeOf (Statement.renderCodeDeclarations statements).2 ≤
      sizeOf statements := by
  induction statements with
  | nil =>
      simp [Statement.renderCodeDeclarations]
  | cons statement statements inductionHypothesis =>
      cases statement <;>
        simp [Statement.renderCodeDeclarations]
      case declare storage type name initializer =>
        cases storage <;> cases initializer <;>
          simp [Statement.renderCodeDeclarations] <;> omega

mutual

  /-- The C text of a statement. A `codeBlock` prints its leading automatic declarations without initializer on one
  line after the `{` and a newline; a `compact` conditional prints `if(c)` with no newline before either branch, a
  `code` conditional prints `if (c)` and `else` each followed by a newline; a `sequence` prints its statements without
  braces; a `label` prints `name:` and a newline before its body. -/
  @[no_expose] def Statement.render : Statement → String
    | .skip =>
        ";\n"
    | .expression value =>
        value.render ++ ";\n"
    | .assign left right =>
        left.render ++ " = " ++ right.render ++ ";\n"
    | .declare storage type name initializer =>
        renderDeclaration storage type name initializer ++ "\n"
    | .block body =>
        "{\n" ++ Statement.renderAll body ++ "}\n"
    | .codeBlock body =>
        let renderedDeclarations := renderCodeDeclarations body
        let declarations := renderedDeclarations.1
        let separator := if declarations.isEmpty then "" else "\n"
        "{\n" ++ declarations ++ separator ++
          Statement.renderAll renderedDeclarations.2 ++ "}\n"
    | .sequence body =>
        Statement.renderAll body
    | .ifThenElse .compact condition thenBranch elseBranch =>
        "if(" ++ condition.render ++ ")" ++ thenBranch.render ++
          "else" ++ elseBranch.render
    | .ifThenElse .code condition thenBranch elseBranch =>
        "if (" ++ condition.render ++ ")\n" ++ thenBranch.render ++
          "else\n" ++ elseBranch.render
    | .switch discriminant arms =>
        "switch(" ++ discriminant.render ++ ")\n{\n" ++
          Statement.renderArms arms ++ "}\n"
    | .whileLoop condition body =>
        "while (" ++ condition.render ++ ")" ++ body.render
    | .return none =>
        "return;\n"
    | .return (some value) =>
        "return " ++ value.render ++ ";\n"
    | .goto target =>
        "goto " ++ target ++ ";\n"
    | .label name body =>
        name ++ ":\n" ++ Statement.renderAll body

  termination_by statement => sizeOf statement
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | simpa [Nat.add_comm] using Nat.lt_succ_of_le
          (Statement.renderCodeDeclarations_tail_size_le body)

  /-- The C text of a list of statements: the concatenation of their renderings. -/
  @[no_expose] def Statement.renderAll : List Statement → String
    | [] => ""
    | statement :: statements =>
        statement.render ++ renderAll statements

  termination_by statements => sizeOf statements

  /-- The C text of the arms of a `switch`: each arm prints `case n:` (or `default: ` for `none`) and a newline,
  followed by its rendered body statements. -/
  @[no_expose] def Statement.renderArms :
      List (Option Nat × List Statement) → String
    | [] =>
        ""
    | (some value, body) :: arms =>
        "case " ++ toString value ++ ":\n" ++
          Statement.renderAll body ++ Statement.renderArms arms
    | (none, body) :: arms =>
        "default: \n" ++
          Statement.renderAll body ++ Statement.renderArms arms

  termination_by arms => sizeOf arms
  decreasing_by all_goals decreasing_tactic

end

/--
The declaration prefix collected by the emitter for a generated
code block.
-/
def Statement.codeDeclarations
    (declarations : List (CType × String)) : List Statement :=
  declarations.map fun (type, name) =>
    .declare .automatic type name none

/--
The compact text used for the declaration prefix of a generated code block.
-/
def Statement.renderCodeDeclarationList :
    List (CType × String) → String
  | [] =>
      ""
  | (type, name) :: declarations =>
      type.renderDeclaration name ++ "; " ++
        Statement.renderCodeDeclarationList declarations

/--
The remaining body does not begin with another declaration that the code-block
renderer would fold into its declaration prefix.
-/
def Statement.noCodeDeclarationPrefix : List Statement → Prop
  | .declare .automatic _ _ none :: _ => False
  | _ => True

private theorem Statement.renderCodeDeclarations_body
    {body : List Statement}
    (hbody : Statement.noCodeDeclarationPrefix body) :
    Statement.renderCodeDeclarations body = ("", body) := by
  cases body with
  | nil =>
      rfl
  | cons statement statements =>
      cases statement <;> try rfl
      case declare storage type name initializer =>
        cases storage <;> cases initializer <;>
          simp_all [Statement.noCodeDeclarationPrefix,
            Statement.renderCodeDeclarations]

private theorem Statement.renderCodeDeclarations_codeDeclarations
    (declarations : List (CType × String))
    {body : List Statement}
    (hbody : Statement.noCodeDeclarationPrefix body) :
    Statement.renderCodeDeclarations
        (Statement.codeDeclarations declarations ++ body) =
      (Statement.renderCodeDeclarationList declarations, body) := by
  induction declarations with
  | nil =>
      simpa [Statement.codeDeclarations,
        Statement.renderCodeDeclarationList] using
        Statement.renderCodeDeclarations_body hbody
  | cons declaration declarations inductionHypothesis =>
      rcases declaration with ⟨type, name⟩
      change
        Statement.renderCodeDeclarations
            (Statement.declare .automatic type name none ::
              (Statement.codeDeclarations declarations ++ body)) =
          (type.renderDeclaration name ++ "; " ++
              Statement.renderCodeDeclarationList declarations,
            body)
      simp only [Statement.renderCodeDeclarations]
      rw [inductionHypothesis]

/-- If `body` satisfies `noCodeDeclarationPrefix`, the code block of `codeDeclarations declarations ++ body` renders as
`{`, a newline, `renderCodeDeclarationList declarations`, a newline if `declarations` is nonempty, `renderAll body`, `}`
and a newline. -/
theorem Statement.codeBlock_codeDeclarations_render
    (declarations : List (CType × String))
    (body : List Statement)
    (hbody : Statement.noCodeDeclarationPrefix body) :
    (Statement.codeBlock
      (Statement.codeDeclarations declarations ++ body)).render =
        "{\n" ++
          Statement.renderCodeDeclarationList declarations ++
          (if declarations.isEmpty then "" else "\n") ++
          Statement.renderAll body ++ "}\n" := by
  rw [Statement.render.eq_6,
    Statement.renderCodeDeclarations_codeDeclarations
      declarations hbody]
  cases declarations <;>
    simp [Statement.renderCodeDeclarationList]

/-- A `declare` statement renders as its storage-class specifier, the declaration of `name` at `type`, the initializer
after an equals sign if there is one, a semicolon and a newline. -/
@[simp] theorem Statement.declare_render
    (storage : StorageClass)
    (type : CType)
    (name : String)
    (initializer : Option Initializer) :
    (Statement.declare storage type name initializer).render =
      storage.render ++ type.renderDeclaration name ++
        (match initializer with
        | none => ";"
        | some value => " = " ++ value.render ++ ";") ++
        "\n" := by
  rw [Statement.render.eq_4]
  rfl

/-- The linkage prefix of a top-level C item: empty for `plain` and `fromHeader`, else `static`, `LEAN_EXPORT` or
`extern` followed by a space. -/
def Linkage.render : Linkage → String
  | .plain => ""
  | .fromHeader _ => ""
  | .internal => "static "
  | .exported => "LEAN_EXPORT "
  | .external => "extern "

/-- The linkage `afterHeader name` of an unadorned prototype renders as the empty prefix, for every `name`. -/
@[simp] theorem Linkage.afterHeader_render (name : String) : (afterHeader name).render = "" := by
  unfold afterHeader
  split <;> rfl

/-- The C text of a function declaration: the linkage prefix, result type, name, parenthesized parameter clause, a
semicolon and a newline. -/
def FunctionDeclaration.render
    (declaration : FunctionDeclaration) : String :=
  declaration.linkage.render ++
    declaration.result.render ++ " " ++ declaration.name ++
    "(" ++ renderParameters declaration.parameters
      declaration.emptyParameterStyle ++ ");\n"

/-- The C text of a function definition: the linkage prefix, result type, name, parenthesized parameter clause, `{` and
a newline, the rendered body statements, `}` and a newline. -/
def FunctionDefinition.render (definition : FunctionDefinition) : String :=
  definition.linkage.render ++
    definition.result.render ++ " " ++ definition.name ++
    "(" ++ renderParameters definition.parameters
      definition.emptyParameterStyle ++ "){\n" ++
    Statement.renderAll definition.body ++ "}\n"

/-- The C text of a global definition: the linkage prefix, `const` if it is constant, the declaration of its name, the
initializer after an equals sign if there is one, a semicolon and a newline. -/
def GlobalDefinition.render (definition : GlobalDefinition) : String :=
  definition.linkage.render ++
    (if definition.const then "const " else "") ++
    definition.type.renderDeclaration definition.name ++
    match definition.initializer with
    | none => ";\n"
    | some initializer => " = " ++ initializer.render ++ ";\n"

mutual

  /-- The C text of a top-level item: `#include <header>` and a newline; for a conditional, `#if condition`, the then
  items, `#else` and the else items when there are else items, and `#endif`, each directive on its own line;
  `#pragma body` and a newline; or the rendering of the function declaration, function definition or global
  definition. -/
  def ExternalItem.render : ExternalItem → String
    | .include header =>
        "#include <" ++ header ++ ">\n"
    | .conditional condition thenItems elseItems =>
        "#if " ++ condition ++ "\n" ++
          ExternalItem.renderAll thenItems ++
          (if elseItems.isEmpty then
            ""
          else
            "#else\n" ++ ExternalItem.renderAll elseItems) ++
          "#endif\n"
    | .pragma body =>
        "#pragma " ++ body ++ "\n"
    | .functionDeclaration declaration =>
        declaration.render
    | .functionDefinition definition =>
        definition.render
    | .globalDefinition definition =>
        definition.render

  termination_by item =>
    2 * sizeOf item
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

  /-- The C text of a list of top-level items: the concatenation of their renderings. -/
  def ExternalItem.renderAll : List ExternalItem → String
    | [] => ""
    | item :: items =>
        item.render ++ renderAll items

  termination_by items =>
    2 * sizeOf items + 1
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

end

/-- The C text of a translation unit: the concatenated renderings of its items. -/
def TranslationUnit.render (unit : TranslationUnit) : String :=
  ExternalItem.renderAll unit.items

/--
An inline extern expansion may enter the verified boundary only after it has
been parsed as a typed surface expression and shown to render to the exact text
produced by Lean's public extern-pattern expander.
-/
structure InlineExpansion (expanded : String) where
  expression : Expr
  renders : expression.render = expanded

end CertiLean.EmitC.Surface

/- Realized here, once, for the modules that use them (each would otherwise realize its own copy): the equation
lemmas of the definitions below (`eq_<n>`, with the `else_eq` lemmas of their `_sparseCasesOn_<n>` definitions) and
the `eq_def` lemmas below. -/
attribute [local simp] CertiLean.EmitC.Surface.CType.decayArgument CertiLean.EmitC.Surface.Expr.typeOf
  CertiLean.EmitC.Surface.Expr.typeOf.eq_def CertiLean.EmitC.Surface.IntegerModel.Valid
  CertiLean.EmitC.Surface.IntegerModel.lp64 CertiLean.EmitC.Surface.TargetModel.Valid
  CertiLean.EmitC.Surface.TargetModel.lp64 CertiLean.EmitC.Surface.fitsUnsignedDecimal
