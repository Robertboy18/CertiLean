/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Base.LoweringCases
public import CertiLean.EmitC.Header.Constants
public import CertiLean.EmitC.Mangle
public import CertiLean.EmitC.NameBytes
public import CertiLean.EmitC.Surface
public import CertiLean.Impure.Ready
public import Lean.Compiler.LCNF.SimpleGroundExpr

/-!
# The transparent C emitter: contexts, names, types, calls and literals

The first part of `Direct`, the function-body part of Lean 4.37's `LCNF.EmitC` written as
exhaustive pure functions over the real `Code .impure` syntax (`CertiLean.EmitC.Direct`): the
Surface-C types, the resolution context `Direct.Context` with its `FunctionInfo` records, the
emitter errors `Error`, binder names and their separation from reserved names, impure
types (`ofImpureType`), box, unbox and scalar-field helper names, runtime calls with their
prototypes, literals and locals (`Context.local`, `Context.objectLocal`), arguments, scalar
offsets, constructor allocation, function references (`requireFunction`), argument filtering and
the binder assignment. `Direct.Body` and `Direct.Ground` build on it.
-/

@[expose] public section

/-!
### Direct construction of surface C from impure LCNF

This module is a transparent, exhaustive counterpart of the function-body
portion of Lean 4.37.0's `LCNF.EmitC`. It consumes the actual
`Code .impure` syntax. Environment-dependent decisions are supplied through a
resolution context so they can later be checked against the environment used
by the public `emitCForDecls` entry point.
-/

namespace CertiLean.EmitC.Direct

open Lean
open Lean.Compiler.LCNF

/-- The Surface-C types, `Surface.CType`. -/
abbrev SType := Surface.CType
/-- The Surface-C expressions, `Surface.Expr`. -/
abbrev SExpr := Surface.Expr
/-- The Surface-C statements, `Surface.Statement`. -/
abbrev SStatement := Surface.Statement

/-- How a declaration is referenced (`referenceMode`) or declared (`declarationMode`) in C: as an ordinary
declaration, as a simple ground value, or as a closed term read through a once cell. -/
inductive ReferenceMode where
  | ordinary
  | simpleGround
  | closedTerm
  deriving Repr, DecidableEq

/-- How a full application of a declaration is emitted: as an ordinary call of the declaration, as a call of the C
function `cName` of a standard `extern`, or by expanding the inline `extern` pattern `pattern`. -/
inductive CallMode where
  | ordinary
  | standardExtern (cName : String)
  | inlineExtern (pattern : String)

/-- What the emitter needs about one declaration: its impure signature, its C names (`cName`, `declarationCName`,
`initName`), its reference, declaration and call modes, and the environment facts that select its emitted form. -/
structure FunctionInfo where
  signature : Signature .impure
  cName : String
  declarationCName : String
  initName : String
  referenceMode : ReferenceMode
  declarationMode : ReferenceMode
  callMode : CallMode
  hasInitAttribute : Bool := false
  boxedName : Bool := false
  declarationIsExternal : Bool := false
  declarationOmitsErased : Bool := false
  /--
  `getSimpleGroundExpr` at the declaration: the static value `emitGroundDecl` prints for a
  simple ground declaration.
  -/
  groundValue : Option SimpleGroundExpr := none
  /-- `isClosedTermName` at the declaration. -/
  closedTermName : Bool := false

/-- The resolution context of the emitter: the C names and impure types of locals, the declarations and join points
in scope, the current function and its parameters, `closureMaxArgs`, the target model (with its validity proof), and
the certified expansions of inline `extern` patterns. -/
structure Context where
  localName : FVarId → Option String
  localType : FVarId → Option Lean.Expr
  functionInfo : Name → Option FunctionInfo
  joinInfo : FVarId → Option (FunDecl .impure)
  currentFunction : Name
  currentParameters : Array (Param .impure)
  closureMaxArgs : Nat
  target : Surface.TargetModel
  targetValid : target.Valid
  inlineExpansion :
    (functionName : Name) →
    (pattern : String) →
    (arguments : List SExpr) →
    Option
      (Surface.InlineExpansion
        (Lean.expandExternPattern pattern
          (arguments.map Surface.Expr.render)))

/-- The errors of the transparent emitter. -/
inductive Error where
  | missingLocal (fvarId : FVarId)
  | unsupportedType (type : Lean.Expr)
  | missingFunction (name : Name)
  | functionNameMismatch (expected actual : Name)
  | argumentArity (name : Name) (expected actual : Nat)
  | missingJoin (fvarId : FVarId)
  | jumpArity (expected actual : Nat)
  | emptyClosureApplication
  | unsupportedScalarProjection (type : Lean.Expr)
  | unsupportedScalarUpdate (type : Lean.Expr)
  | missingInlineExpansion (name : Name) (pattern : String)
  | decrementCount (count : Nat)
  | boxedVoidParameter (name : Name)
  /-- The declaration is simple ground, but the environment gives it no static value. -/
  | missingGroundValue (name : Name)
  /-- The chain of `SimpleGroundExpr.reference`s from the declaration exceeds `groundReferenceFuel`. -/
  | groundReferenceChain (name : Name)
  /-- The ground value of the declaration is `nameMkStr` of no components. -/
  | emptyGroundName (name : Name)
  | integerLiteralOutOfRange
      (value : Nat)
      (suffix : Surface.IntegerSuffix)
  deriving Repr

/--
The C name of an LCNF binder, `name.mangle (pre := "v_")` (`binderName_eq`, `Mangle.name_eq`), as the string of the
characters `Mangle.nameCharacters`. The kernel compares such a string with a string literal character by character in a few
steps for each.
-/
def binderName (name : Name) : String :=
  String.ofList ('v' :: '_' :: Mangle.nameCharacters name)

/-- `binderName` is the mangled name with the prefix `v_`. -/
theorem binderName_eq (name : Name) : binderName name = Mangle.name name "v_" := by
  rw [binderName, Mangle.name, Mangle.nameAux_eq_ofList, show ("v_" : String) = String.ofList ['v', '_'] from rfl,
    ← String.ofList_append]
  rfl

/-- A generated LCNF binder name starts with `v`, so it differs from every string that does not. -/
theorem binderName_ne_of_head {name : Name} {value : String}
    (head : value.toList.head? ≠ some 'v') :
    binderName name ≠ value := by
  rintro rfl
  exact head (by simp [binderName_eq, Mangle.name])

/--
Generated LCNF binder names cannot collide with the boxed calling-convention
parameter.
-/
theorem binderName_ne_boxedArguments (name : Name) :
    binderName name ≠ "_args" :=
  binderName_ne_of_head (by simp)

/--
Generated LCNF binder names cannot collide with the function-body entry
label reserved by the emitter.
-/
theorem binderName_ne_start (name : Name) :
    binderName name ≠ "_start" :=
  binderName_ne_of_head (by simp)

/--
Generated LCNF binder names cannot collide with the indexed locals used by
the buffered self-tail-call pass.
-/
theorem binderName_ne_tailTemporary (name : Name) (index : Nat) :
    binderName name ≠ "_tmp_" ++ toString index :=
  binderName_ne_of_head (by simp)

/-- The Surface-C type of an impure LCNF type: the scalar C type of a float or fixed-width unsigned type,
`lean_object *` for object, tagged, `tobject`, erased and void types, and `none` otherwise.
The supported type is found by the UTF-8 bytes of the name (`Correspondence.SupportedType.ofExpr?`), so an evaluation
compares no strings. -/
def ofImpureType? : Lean.Expr → Option SType := fun type =>
  match Correspondence.SupportedType.ofExpr? type with
  | some .float => some .float64
  | some .float32 => some .float32
  | some .uint8 => some .uint8
  | some .uint16 => some .uint16
  | some .uint32 => some .uint32
  | some .uint64 => some .uint64
  | some .usize => some .size
  | some .object
  | some .tagged
  | some .tobject
  | some .erased
  | some .void => some .leanObjectPointer
  | _ => none

/-- The Surface-C type of an impure LCNF type, `ofImpureType?` with an `unsupportedType` error for the other types. -/
def ofImpureType (type : Lean.Expr) : Except Error SType :=
  match ofImpureType? type with
  | some result => .ok result
  | none => .error (.unsupportedType type)

/--
Every successful impure-type emission selects one of the scalar or pointer
Surface C types handled explicitly by the emitter.
-/
theorem ofImpureType_result_cases
    {type : Lean.Expr}
    {surfaceType : SType}
    (emitted :
      ofImpureType type = .ok surfaceType) :
    surfaceType = .float64 ∨
      surfaceType = .float32 ∨
      surfaceType = .uint8 ∨
      surfaceType = .uint16 ∨
      surfaceType = .uint32 ∨
      surfaceType = .uint64 ∨
      surfaceType = .size ∨
      surfaceType = .leanObjectPointer := by
  -- Over `ofImpureType?`'s own match, not the `ImpureType` patterns, whose match equations stay out of the closure.
  unfold ofImpureType ofImpureType? at emitted
  supported_cases at emitted <;> cases emitted <;> simp

/-- The name of the `lean.h` boxing helper for a value of the given impure type: the `usize`, `uint32`, `uint64`,
`float` and `float32` variants, else `lean_box`.
The supported type is found by the UTF-8 bytes of the name (`Correspondence.SupportedType.ofExpr?`), so an evaluation
compares no strings; `boxOperationName_eq` is the match on the `ImpureType` patterns. -/
def boxOperationName : Lean.Expr → String := fun type =>
  match Correspondence.SupportedType.ofExpr? type with
  | some .usize => "lean_box_usize"
  | some .uint32 => "lean_box_uint32"
  | some .uint64 => "lean_box_uint64"
  | some .float => "lean_box_float"
  | some .float32 => "lean_box_float32"
  | _ => "lean_box"

/-- `boxOperationName` is the match of its type on the `ImpureType` patterns: the supported type of
`Correspondence.SupportedType.ofExpr?` is the one whose expression it is (`ofExpr?_eq_some_iff`), and an expression
with none is none of the patterns. -/
theorem boxOperationName_eq (type : Lean.Expr) :
    boxOperationName type =
      match type with
      | ImpureType.usize => "lean_box_usize"
      | ImpureType.uint32 => "lean_box_uint32"
      | ImpureType.uint64 => "lean_box_uint64"
      | ImpureType.float => "lean_box_float"
      | ImpureType.float32 => "lean_box_float32"
      | _ => "lean_box" := by
  supported_eq boxOperationName

/-- The name of the `lean.h` unboxing helper for a value of the given impure type: the `usize`, `uint32`, `uint64`,
`float` and `float32` variants, else `lean_unbox`.
The supported type is found by the UTF-8 bytes of the name (`Correspondence.SupportedType.ofExpr?`), so an evaluation
compares no strings; `unboxOperationName_eq` is the match on the `ImpureType` patterns. -/
def unboxOperationName : Lean.Expr → String := fun type =>
  match Correspondence.SupportedType.ofExpr? type with
  | some .usize => "lean_unbox_usize"
  | some .uint32 => "lean_unbox_uint32"
  | some .uint64 => "lean_unbox_uint64"
  | some .float => "lean_unbox_float"
  | some .float32 => "lean_unbox_float32"
  | _ => "lean_unbox"

/-- `unboxOperationName` is the match of its type on the `ImpureType` patterns: the supported type of
`Correspondence.SupportedType.ofExpr?` is the one whose expression it is (`ofExpr?_eq_some_iff`), and an expression
with none is none of the patterns. -/
theorem unboxOperationName_eq (type : Lean.Expr) :
    unboxOperationName type =
      match type with
      | ImpureType.usize => "lean_unbox_usize"
      | ImpureType.uint32 => "lean_unbox_uint32"
      | ImpureType.uint64 => "lean_unbox_uint64"
      | ImpureType.float => "lean_unbox_float"
      | ImpureType.float32 => "lean_unbox_float32"
      | _ => "lean_unbox" := by
  supported_eq unboxOperationName

/-- The exact `lean.h` formal parameter selected by each boxing
operation. `UInt8` and `UInt16` use the generic `lean_box(size_t)` helper.
The supported type is found by the UTF-8 bytes of the name (`Correspondence.SupportedType.ofExpr?`), so an evaluation
compares no strings; `boxOperationParameterTypes_eq` is the match on the `ImpureType` patterns. -/
def boxOperationParameterTypes : Lean.Expr → List SType := fun type =>
  match Correspondence.SupportedType.ofExpr? type with
  | some .usize => [.size]
  | some .uint32 => [.uint32]
  | some .uint64 => [.uint64]
  | some .float => [.float64]
  | some .float32 => [.float32]
  | _ => [.size]

/-- `boxOperationParameterTypes` is the match of its type on the `ImpureType` patterns: the supported type of
`Correspondence.SupportedType.ofExpr?` is the one whose expression it is (`ofExpr?_eq_some_iff`), and an expression
with none is none of the patterns. -/
theorem boxOperationParameterTypes_eq (type : Lean.Expr) :
    boxOperationParameterTypes type =
      match type with
      | ImpureType.usize => [.size]
      | ImpureType.uint32 => [.uint32]
      | ImpureType.uint64 => [.uint64]
      | ImpureType.float => [.float64]
      | ImpureType.float32 => [.float32]
      | _ => [.size] := by
  supported_eq boxOperationParameterTypes

/-- The exact `lean.h` result type selected by each unboxing
operation. `UInt8` and `UInt16` use `lean_unbox`, whose result is `size_t`;
the generated assignment performs the standard C conversion to the narrower
destination type.
The supported type is found by the UTF-8 bytes of the name (`Correspondence.SupportedType.ofExpr?`), so an evaluation
compares no strings; `unboxOperationResultType_eq` is the match on the `ImpureType` patterns. -/
def unboxOperationResultType : Lean.Expr → SType := fun type =>
  match Correspondence.SupportedType.ofExpr? type with
  | some .usize => .size
  | some .uint32 => .uint32
  | some .uint64 => .uint64
  | some .float => .float64
  | some .float32 => .float32
  | _ => .size

/-- `unboxOperationResultType` is the match of its type on the `ImpureType` patterns: the supported type of
`Correspondence.SupportedType.ofExpr?` is the one whose expression it is (`ofExpr?_eq_some_iff`), and an expression
with none is none of the patterns. -/
theorem unboxOperationResultType_eq (type : Lean.Expr) :
    unboxOperationResultType type =
      match type with
      | ImpureType.usize => .size
      | ImpureType.uint32 => .uint32
      | ImpureType.uint64 => .uint64
      | ImpureType.float => .float64
      | ImpureType.float32 => .float32
      | _ => .size := by
  supported_eq unboxOperationResultType

/-- The result type of an unbox operation is never `void`. -/
@[simp] theorem unboxOperationResultType_ne_void
    (type : Lean.Expr) :
    unboxOperationResultType type ≠ .void := by
  simp only [unboxOperationResultType]
  split <;> simp

/-- The name of the `lean_ctor_get_*` helper that reads a scalar constructor field of the given float or fixed-width
unsigned type other than `usize`, or `none` for any other type.
The supported type is found by the UTF-8 bytes of the name (`Correspondence.SupportedType.ofExpr?`), so an evaluation
compares no strings; `scalarProjectionName?_eq` is the match on the `ImpureType` patterns. -/
def scalarProjectionName? : Lean.Expr → Option String := fun type =>
  match Correspondence.SupportedType.ofExpr? type with
  | some .float => some "lean_ctor_get_float"
  | some .float32 => some "lean_ctor_get_float32"
  | some .uint8 => some "lean_ctor_get_uint8"
  | some .uint16 => some "lean_ctor_get_uint16"
  | some .uint32 => some "lean_ctor_get_uint32"
  | some .uint64 => some "lean_ctor_get_uint64"
  | _ => none

/-- `scalarProjectionName?` is the match of its type on the `ImpureType` patterns: the supported type of
`Correspondence.SupportedType.ofExpr?` is the one whose expression it is (`ofExpr?_eq_some_iff`), and an expression
with none is none of the patterns. -/
theorem scalarProjectionName?_eq (type : Lean.Expr) :
    scalarProjectionName? type =
      match type with
      | ImpureType.float => some "lean_ctor_get_float"
      | ImpureType.float32 => some "lean_ctor_get_float32"
      | ImpureType.uint8 => some "lean_ctor_get_uint8"
      | ImpureType.uint16 => some "lean_ctor_get_uint16"
      | ImpureType.uint32 => some "lean_ctor_get_uint32"
      | ImpureType.uint64 => some "lean_ctor_get_uint64"
      | _ => none := by
  supported_eq scalarProjectionName?

/-- The name of the `lean_ctor_set_*` helper that writes a scalar constructor field of the given float or fixed-width
unsigned type other than `usize`, or `none` for any other type.
The supported type is found by the UTF-8 bytes of the name (`Correspondence.SupportedType.ofExpr?`), so an evaluation
compares no strings; `scalarUpdateName?_eq` is the match on the `ImpureType` patterns. -/
def scalarUpdateName? : Lean.Expr → Option String := fun type =>
  match Correspondence.SupportedType.ofExpr? type with
  | some .float => some "lean_ctor_set_float"
  | some .float32 => some "lean_ctor_set_float32"
  | some .uint8 => some "lean_ctor_set_uint8"
  | some .uint16 => some "lean_ctor_set_uint16"
  | some .uint32 => some "lean_ctor_set_uint32"
  | some .uint64 => some "lean_ctor_set_uint64"
  | _ => none

/-- `scalarUpdateName?` is the match of its type on the `ImpureType` patterns: the supported type of
`Correspondence.SupportedType.ofExpr?` is the one whose expression it is (`ofExpr?_eq_some_iff`), and an expression
with none is none of the patterns. -/
theorem scalarUpdateName?_eq (type : Lean.Expr) :
    scalarUpdateName? type =
      match type with
      | ImpureType.float => some "lean_ctor_set_float"
      | ImpureType.float32 => some "lean_ctor_set_float32"
      | ImpureType.uint8 => some "lean_ctor_set_uint8"
      | ImpureType.uint16 => some "lean_ctor_set_uint16"
      | ImpureType.uint32 => some "lean_ctor_set_uint32"
      | ImpureType.uint64 => some "lean_ctor_set_uint64"
      | _ => none := by
  supported_eq scalarUpdateName?

/-- The exact `lean.h` formal parameter types for scalar constructor updates.
This metadata does not affect rendered C, but it fixes the conversions seen by
the checked Clight lowering to the declaration parsed from the pinned header.
The supported type is found by the UTF-8 bytes of the name (`Correspondence.SupportedType.ofExpr?`), so an evaluation
compares no strings; `scalarUpdateParameterTypes_eq` is the match on the `ImpureType` patterns. -/
def scalarUpdateParameterTypes : Lean.Expr → List SType := fun type =>
  match Correspondence.SupportedType.ofExpr? type with
  | some .float => [.leanObjectPointer, .int .unsigned, .float64]
  | some .float32 => [.leanObjectPointer, .int .unsigned, .float32]
  | some .uint8 => [.leanObjectPointer, .int .unsigned, .uint8]
  | some .uint16 => [.leanObjectPointer, .int .unsigned, .uint16]
  | some .uint32 => [.leanObjectPointer, .int .unsigned, .uint32]
  | some .uint64 => [.leanObjectPointer, .int .unsigned, .uint64]
  | _ => []

/-- `scalarUpdateParameterTypes` is the match of its type on the `ImpureType` patterns: the supported type of
`Correspondence.SupportedType.ofExpr?` is the one whose expression it is (`ofExpr?_eq_some_iff`), and an expression
with none is none of the patterns. -/
theorem scalarUpdateParameterTypes_eq (type : Lean.Expr) :
    scalarUpdateParameterTypes type =
      match type with
      | ImpureType.float => [.leanObjectPointer, .int .unsigned, .float64]
      | ImpureType.float32 => [.leanObjectPointer, .int .unsigned, .float32]
      | ImpureType.uint8 => [.leanObjectPointer, .int .unsigned, .uint8]
      | ImpureType.uint16 => [.leanObjectPointer, .int .unsigned, .uint16]
      | ImpureType.uint32 => [.leanObjectPointer, .int .unsigned, .uint32]
      | ImpureType.uint64 => [.leanObjectPointer, .int .unsigned, .uint64]
      | _ => [] := by
  supported_eq scalarUpdateParameterTypes

/-- Whether an impure type is represented as `lean_object *`: object, tagged, `tobject`, erased or void.
The supported type is found by the UTF-8 bytes of the name (`Correspondence.SupportedType.ofExpr?`), so an evaluation
compares no strings. -/
def isObjectType : Lean.Expr → Bool := fun type =>
  match Correspondence.SupportedType.ofExpr? type with
  | some .object
  | some .tagged
  | some .tobject
  | some .erased
  | some .void => true
  | _ => false

/-- An impure type with `isObjectType` translates to `lean_object *` under `ofImpureType`. -/
theorem ofImpureType_of_isObjectType
    (type : Lean.Expr)
    (hobject : isObjectType type = true) :
    ofImpureType type = .ok .leanObjectPointer := by
  -- Over the functions' own matches, not their `_eq` theorems, whose match equations stay out of the closure.
  unfold isObjectType at hobject
  unfold ofImpureType ofImpureType?
  supported_cases at hobject <;> first | rfl | cases hobject

/-- The name of the `lean.h` once read (`lean_obj_once`, `lean_uint8_once`, ...) of a closed term of the given impure
type, or `none` for a type without one.
The supported type is found by the UTF-8 bytes of the name (`Correspondence.SupportedType.ofExpr?`), so an evaluation
compares no strings; `closedTermReadName_eq` is the match on the `ImpureType` patterns. -/
def closedTermReadName : Lean.Expr → Option String := fun type =>
  match Correspondence.SupportedType.ofExpr? type with
  | some .float => some "lean_float_once"
  | some .float32 => some "lean_float32_once"
  | some .uint8 => some "lean_uint8_once"
  | some .uint16 => some "lean_uint16_once"
  | some .uint32 => some "lean_uint32_once"
  | some .uint64 => some "lean_uint64_once"
  | some .usize => some "lean_usize_once"
  | some .object
  | some .tobject
  | some .tagged
  | some .void => some "lean_obj_once"
  | _ => none

/-- `closedTermReadName` is the match of its type on the `ImpureType` patterns: the supported type of
`Correspondence.SupportedType.ofExpr?` is the one whose expression it is (`ofExpr?_eq_some_iff`), and an expression
with none is none of the patterns. -/
theorem closedTermReadName_eq (type : Lean.Expr) :
    closedTermReadName type =
      match type with
      | ImpureType.float => some "lean_float_once"
      | ImpureType.float32 => some "lean_float32_once"
      | ImpureType.uint8 => some "lean_uint8_once"
      | ImpureType.uint16 => some "lean_uint16_once"
      | ImpureType.uint32 => some "lean_uint32_once"
      | ImpureType.uint64 => some "lean_uint64_once"
      | ImpureType.usize => some "lean_usize_once"
      | ImpureType.object
      | ImpureType.tobject
      | ImpureType.tagged
      | ImpureType.void => some "lean_obj_once"
      | _ => none := by
  supported_eq closedTermReadName

/-- The global function expression of the runtime function `name` with result type `result`, whose parameter types
are the decayed types of `arguments`. -/
def runtimeFunction (name : String) (result : SType)
    (arguments : List SExpr) : SExpr :=
  .global name
    (.function result
      (arguments.map fun argument =>
        argument.typeOf.decayArgument))

/-- A call of the runtime function `name` with result type `result` on `arguments`, with parameter types inferred
from the arguments (`runtimeFunction`). -/
def runtimeCall (name : String) (result : SType)
    (arguments : List SExpr) : SExpr :=
  .call (runtimeFunction name result arguments) arguments result

/-- The C type of the extern function that a call with `arguments` names. The module declares the function itself
(`emitDeclarationItems`), and without parameters its declaration `T f();` is no prototype. -/
def externFunctionType (result : SType) : List SExpr → SType
  | [] => .unprototypedFunction result
  | arguments => .function result (arguments.map fun argument => argument.typeOf.decayArgument)

/-- The global function expression of the extern function `name` in a call with `arguments`. -/
def externFunction (name : String) (result : SType) (arguments : List SExpr) : SExpr :=
  .global name (externFunctionType result arguments)

/-- A call of the extern function `name` with result type `result` on `arguments`. -/
def externCall (name : String) (result : SType) (arguments : List SExpr) : SExpr :=
  .call (externFunction name result arguments) arguments result

/--
Construct a runtime function expression from its declared C prototype rather
than inferring formal parameter types from the actual argument expressions.
-/
def runtimeFunctionWithPrototype
    (name : String)
    (result : SType)
    (parameterTypes : List SType) : SExpr :=
  .global name (.function result parameterTypes)

/--
Construct a runtime call whose function expression carries the declaration
from `lean/lean.h`. The parameter types are not rendered, but they determine
the formal argument conversions in the checked Clight lowering.
-/
def runtimeCallWithPrototype
    (name : String)
    (result : SType)
    (parameterTypes : List SType)
    (arguments : List SExpr) : SExpr :=
  .call
    (runtimeFunctionWithPrototype name result parameterTypes)
    arguments result

/--
The parameter types that `lean.h` (lines 3821-3889) declares for the once reads `lean_obj_once`,
`lean_uint8_once`, ..., `lean_float_once` of a closed term whose value has the C type `result`:
`result *loc`, `lean_once_cell_t *tok` and `result (*init)(void)`. The `init` argument is the
function designator `_init_c`, which C converts to this pointer type at the call; the prototype is
the declared one, not the one inferred from the argument types (`runtimeCall` would give `init` the
function type).
-/
def onceParameterTypes (result : SType) : List SType :=
  [.pointer result, .pointer (.named "lean_once_cell_t"), .pointer (.function result [])]

/-- The parameter `size_t` of `lean_box`. -/
def boxParameterTypes : List SType :=
  [.size]

/-- The call `lean_box(argument)`, with the `lean.h` prototype of `lean_box`. -/
def boxCall (argument : SExpr) : SExpr :=
  runtimeCallWithPrototype
    "lean_box" .leanObjectPointer boxParameterTypes [argument]

/-- The parameters `(lean_object *, uint8_t)` of `lean_ctor_set_tag`. -/
def setTagParameterTypes : List SType :=
  [.leanObjectPointer, .uint8]

/--
The parameters `(lean_object *, unsigned, lean_object *)` of the `lean.h` field setters
`lean_ctor_set` and `lean_closure_set`.
-/
def objectSetParameterTypes : List SType :=
  [.leanObjectPointer, .int .unsigned, .leanObjectPointer]

/-- The parameters `(unsigned, unsigned, unsigned)` of `lean_alloc_ctor`. -/
def allocCtorParameterTypes : List SType :=
  [.int .unsigned, .int .unsigned, .int .unsigned]

/-- The parameters `(void *, unsigned, unsigned)` of `lean_alloc_closure`. -/
def allocClosureParameterTypes : List SType :=
  [.voidPointer, .int .unsigned, .int .unsigned]

/-- The parameters `(lean_object *, unsigned, size_t)` of `lean_ctor_set_usize`. -/
def usizeSetParameterTypes : List SType :=
  [.leanObjectPointer, .int .unsigned, .size]

/--
The parameters `(lean_object *, unsigned)` of `lean_ctor_get`, `lean_ctor_get_usize`, the other
field getters and `lean_dec_ref_known`.
-/
def objectIndexParameterTypes : List SType :=
  [.leanObjectPointer, .int .unsigned]

/-- The parameters `(lean_object *, uint32_t)` of `lean_ctor_release`. -/
def ctorReleaseParameterTypes : List SType :=
  [.leanObjectPointer, .uint32]

/--
The one parameter `lean_object *` of the `lean.h` helpers that take one object: the unboxing
helpers, `lean_is_exclusive`, `lean_is_scalar`, `lean_dec`, `lean_dec_ref` and
`lean_del_object`.
-/
def objectParameterTypes : List SType :=
  [.leanObjectPointer]

/-- The parameter `unsigned` of `lean_unsigned_to_nat`. -/
def unsignedToNatParameterTypes : List SType :=
  [.int .unsigned]

/-- The parameter of `lean_cstr_to_nat`: a pointer to `char` with the signedness of the target. -/
def cstrToNatParameterTypes (context : Context) : List SType :=
  [.pointer (.char context.target.charSignedness)]

/-- The parameters of `lean_mk_string_unchecked`: a pointer to `char` with the signedness of the target, then two
`size_t`. -/
def mkStringUncheckedParameterTypes
    (context : Context) : List SType :=
  [.pointer (.char context.target.charSignedness), .size, .size]

/--
The exact `lean.h` formal parameter types for the array-taking closure
application helper. These annotations do not affect emitted C text, but they
fix the ordinary C conversions seen by checked Clight lowering.
-/
def closureApplicationManyParameterTypes : List SType :=
  [.leanObjectPointer, .uint32, .pointer .leanObjectPointer]

/-- The integer literal `value` with suffix `suffix`, typed by the integer model of the target; fails with
`integerLiteralOutOfRange` if no type of the target fits. -/
def integerLiteral (context : Context) (value : Nat)
    (suffix : Surface.IntegerSuffix) : Except Error SExpr := do
  let some type :=
      Surface.integerLiteralType context.target.integers value suffix
    | throw (.integerLiteralOutOfRange value suffix)
  return .integer value suffix type

/-- The unsuffixed integer literal `value` (`integerLiteral` with suffix `none`). -/
def natLiteral (context : Context) (value : Nat) : Except Error SExpr :=
  integerLiteral context value .none

/-- A successfully emitted natural literal has the exact integer-expression shape. -/
theorem natLiteral_shape
    (context : Context)
    (value : Nat)
    (expression : SExpr)
    (emission :
      natLiteral context value = .ok expression) :
    ∃ type,
      expression = .integer value .none type := by
  unfold natLiteral integerLiteral at emission
  cases typeResult :
      Surface.integerLiteralType context.target.integers value .none with
  | none =>
      simp [typeResult] at emission
  | some type =>
      simp [typeResult] at emission
      cases emission
      exact ⟨type, rfl⟩

/-- The boxed zero `lean_box(0)`. -/
def zeroObject (context : Context) : Except Error SExpr := do
  return boxCall (← natLiteral context 0)

/-- The Surface-C local of an LCNF variable: its C name and the translation of its impure type from the context;
fails with `missingLocal` if either is unknown. -/
def Context.local (context : Context) (fvarId : FVarId) : Except Error SExpr := do
  let some name := context.localName fvarId
    | throw (.missingLocal fvarId)
  let some leanType := context.localType fvarId
    | throw (.missingLocal fvarId)
  return .local name (← ofImpureType leanType)

/-- Decide the exact Surface-C representation required by ownership calls. -/
def isLeanObjectPointer : SType → Bool
  | .pointer .leanObject => true
  | _ => false

/-- The pointer-representation check has one exact successful shape. -/
theorem type_eq_leanObjectPointer_of_check
    {type : SType}
    (checked :
      isLeanObjectPointer type = true) :
    type = .leanObjectPointer := by
  cases type <;>
    simp [isLeanObjectPointer, Surface.CType.leanObjectPointer] at checked ⊢
  next element =>
    cases element <;>
      simp
        at checked ⊢

/--
Read a local used by an ownership operation and validate the implicit LCNF
invariant that its C representation is `lean_object *`.

The emitter relies on an earlier compiler pass for this invariant.
The checked reconstruction makes it explicit without changing the rendered C
for inputs that satisfy it.
-/
def Context.objectLocal
    (context : Context) (fvarId : FVarId) : Except Error SExpr := do
  let some leanType := context.localType fvarId
    | throw (.missingLocal fvarId)
  let value ← context.local fvarId
  if isLeanObjectPointer value.typeOf then
    return value
  else
    throw (.unsupportedType leanType)

/--
Successful ownership-local validation retains the ordinary local-emission
equation and fixes the emitted expression type to `lean_object *`.
-/
theorem Context.objectLocal_certificate
    {context : Context}
    {fvarId : FVarId}
    {value : SExpr}
    (emission :
      context.objectLocal fvarId = .ok value) :
    context.local fvarId = .ok value ∧
      value.typeOf = .leanObjectPointer := by
  lowering_cases emission [Context.objectLocal] with leanType localValue checked
  subst emission
  exact ⟨hlocalValue, type_eq_leanObjectPointer_of_check hchecked⟩

/--
Invert a successful local emission: the context names the variable and stores its impure type,
that type translates to `surfaceType`, and the emitted expression is `.local name surfaceType`.
-/
theorem Context.local_ok
    {context : Context}
    {fvarId : FVarId}
    {value : SExpr}
    (emission : context.local fvarId = .ok value) :
    ∃ name leanType surfaceType,
      context.localName fvarId = some name ∧
        context.localType fvarId = some leanType ∧
        ofImpureType leanType = .ok surfaceType ∧
        value = .local name surfaceType := by
  lowering_cases emission [Context.local] with resolvedName leanType emittedType
  exact ⟨resolvedName, leanType, emittedType, hresolvedName, hleanType, hemittedType,
    emission.symm⟩

/--
Successful local emission exposes the exact impure-type translation stored in
the emitted local expression.
-/
theorem Context.local_type
    {context : Context}
    {fvarId : FVarId}
    {name : String}
    {surfaceType : SType}
    {leanType : Lean.Expr}
    (emission :
      context.local fvarId = .ok (.local name surfaceType))
    (typeLookup :
      context.localType fvarId = some leanType) :
    ofImpureType leanType = .ok surfaceType := by
  obtain ⟨_, storedType, _, -, hstored, hsurface, hvalue⟩ := Context.local_ok emission
  cases hvalue
  rw [typeLookup] at hstored
  cases hstored
  exact hsurface

/--
Successful local emission recovers the exact source impure type stored in the
context, together with its Surface-C translation.
-/
theorem Context.local_source_type
    {context : Context}
    {fvarId : FVarId}
    {name : String}
    {surfaceType : SType}
    (emission :
      context.local fvarId = .ok (.local name surfaceType)) :
    ∃ leanType,
      context.localType fvarId = some leanType ∧
        ofImpureType leanType = .ok surfaceType := by
  obtain ⟨_, leanType, _, -, htype, hsurface, hvalue⟩ := Context.local_ok emission
  cases hvalue
  exact ⟨leanType, htype, hsurface⟩

/-- If `context.local` emits `.local name surfaceType` for a variable whose impure type in the context satisfies
`isObjectType`, then `surfaceType` is `lean_object *`. -/
theorem Context.local_type_of_isObjectType
    {context : Context}
    {fvarId : FVarId}
    {name : String}
    {surfaceType : SType}
    {type : Lean.Expr}
    (hlocal :
      context.local fvarId = .ok (.local name surfaceType))
    (htype :
      context.localType fvarId = some type)
    (hobject :
      isObjectType type = true) :
    surfaceType = .leanObjectPointer := by
  unfold Context.local at hlocal
  simp only [htype, ofImpureType_of_isObjectType type hobject,
    Bind.bind, Except.bind] at hlocal
  split at hlocal <;>
    simp_all [Pure.pure, Except.pure]

/-- The Surface-C expression of an impure argument: `lean_box(0)` for an erased argument, else the local of the
variable. -/
def emitArg (context : Context) : Arg .impure → Except Error SExpr
  | .erased => zeroObject context
  | .fvar fvarId => context.local fvarId

/-- The Surface-C expressions of an array of impure arguments, in order (`emitArg`). -/
def emitArgs (context : Context)
    (arguments : Array (Arg .impure)) : Except Error (List SExpr) :=
  arguments.toList.mapM (emitArg context)

/-- The byte size of the scalar area of a constructor with `usize` word fields and `scalarBytes` further bytes:
`scalarBytes` if `usize = 0`, else `sizeof(size_t)*usize`, plus `scalarBytes` when it is nonzero. -/
def scalarSizeExpression (context : Context)
    (usize scalarBytes : Nat) : Except Error SExpr := do
  if usize = 0 then
    natLiteral context scalarBytes
  else
    let words :=
      Surface.Expr.binaryCompact .multiply
        (.sizeOf .size .size)
        (← natLiteral context usize)
        .size
    if scalarBytes = 0 then
      return words
    else
      return .binary .add words
        (← natLiteral context scalarBytes) .size

/-- The byte offset of a scalar constructor field after `wordIndex` words: `offset` if `wordIndex = 0`, else
`sizeof(void*)*wordIndex`, plus `offset` when it is positive. -/
def offsetExpression (context : Context)
    (wordIndex offset : Nat) : Except Error SExpr := do
  if wordIndex > 0 then
    let words :=
      Surface.Expr.binaryCompact .multiply
        (.sizeOf .voidPointer .size)
        (← natLiteral context wordIndex)
        .size
    if offset > 0 then
      return .binary .add words
        (← natLiteral context offset) .size
    else
      return words
  else
    natLiteral context offset

/-- The call `lean_alloc_ctor(cidx, size, scalar size)` that allocates the constructor described by `info`. -/
def ctorAllocation (context : Context)
    (info : CtorInfo) : Except Error SExpr := do
  return runtimeCallWithPrototype
    "lean_alloc_ctor" .leanObjectPointer allocCtorParameterTypes
    [← natLiteral context info.cidx,
      ← natLiteral context info.size,
      ← scalarSizeExpression context info.usize info.ssize]

/-- The `lean_ctor_set(target, i, argument)` statements that store each argument at its index `i` in the constructor
object `target`. -/
def ctorSetStatements (context : Context) (target : SExpr)
    (arguments : List SExpr) : Except Error (List SStatement) :=
  arguments.zipIdx.mapM fun (argument, index) => do
    return .expression
      (runtimeCallWithPrototype "lean_ctor_set" .void objectSetParameterTypes
        [target, ← natLiteral context index, argument])

/-- The Surface-C result type of the declaration `info`. -/
def FunctionInfo.resultType (info : FunctionInfo) : Except Error SType :=
  ofImpureType info.signature.type

/-- A boxed function above the runtime's fixed arity limit takes a single
`lean_object **`. Its closure still records the full logical arity. Ordinary
functions take the non-void parameters individually. The callable check matches
this function expression against the actual definition or prototype. -/
def FunctionInfo.argumentTypes (info : FunctionInfo) :
    Except Error (List SType) := do
  if info.boxedName && info.signature.params.size > LeanHeader.constants.closureMaxArgs then
    return [.pointer .leanObjectPointer]
  info.signature.params.toList.filterMapM fun parameter => do
    if Utf8.Expr.bytesIsVoid parameter.type then
      return none
    else
      return some (← ofImpureType parameter.type)

/-- A closure stores a pointer of the checked entry type. Resolution of
that pointer requires the same prototype in the linked program. -/
def closureGlobal (info : FunctionInfo) : Except Error SExpr := do
  return .global info.cName
    (.function (← info.resultType) (← info.argumentTypes))

/-- An ordinary import whose arguments are all void has a declaration
`T f();` and no local definition. A local definition is lowered with the
default convention. An ordinary declaration with zero source parameters
is a variable and is handled separately by `leanFunctionReference`. -/
def FunctionInfo.unprototypedImport (info : FunctionInfo) (noArguments : Bool) : Bool :=
  info.declarationIsExternal && info.declarationMode == .ordinary &&
    !info.signature.params.isEmpty && noArguments

/-- Give a direct call the function type of its declaration or definition.
Lowering checks it against the function resolved in the final program. -/
def functionGlobal (info : FunctionInfo) : Except Error SExpr := do
  let result ← info.resultType
  let arguments ← info.argumentTypes
  return .global info.cName
    (if info.unprototypedImport arguments.isEmpty then .unprototypedFunction result
      else .function result arguments)

/--
The reference of a full application of the declaration `info`: the callee of
the call, or the value itself when there is no argument. An ordinary
declaration without parameters is a module constant, whose C global is a
variable of the result type (`emitDeclarationItems`), so its reference is that
variable, read by value; that of any other ordinary declaration is the
function (`functionGlobal`).
-/
def leanFunctionReference (info : FunctionInfo)
    (resultType : Lean.Expr) : Except Error SExpr := do
  let surfaceResult ← ofImpureType resultType
  match info.referenceMode with
  | .ordinary =>
      if info.signature.params.isEmpty then
        return .global info.cName surfaceResult
      else
        functionGlobal info
  | .simpleGround =>
      let value := Surface.Expr.global info.cName surfaceResult
      return .parenthesized
        (.cast .leanObjectPointer (.parenthesized value))
  | .closedTerm =>
      let some operation := closedTermReadName resultType
        | throw (.unsupportedType resultType)
      let value :=
        Surface.Expr.addressOf
          (.global info.cName surfaceResult)
          (.pointer surfaceResult)
      let tokenName := info.cName ++ "_once"
      let tokenType := Surface.CType.named "lean_once_cell_t"
      let token :=
        Surface.Expr.addressOf
          (.global tokenName tokenType)
          (.pointer tokenType)
      let initializer :=
        Surface.Expr.global info.initName (.function surfaceResult [])
      return runtimeCallWithPrototype operation surfaceResult
        (onceParameterTypes surfaceResult) [value, token, initializer]

section ByteComparisons

attribute [local instance high] Utf8.Name.bytesDecEq

/-- The `FunctionInfo` of the declaration `name` in the context; fails if it is missing or records a signature of
another name. The two names are compared by the UTF-8 bytes of their components (`Utf8.Name.bytesDecEq`). -/
def requireFunction (context : Context) (name : Name) :
    Except Error FunctionInfo := do
  let some info := context.functionInfo name
    | throw (.missingFunction name)
  if info.signature.name = name then
    return info
  else
    throw (.functionNameMismatch name info.signature.name)

end ByteComparisons

/-- The arguments whose corresponding parameter does not satisfy `drop`; fails with `jumpArity` if the parameter and
argument lists differ in length. -/
def filterArguments
    (drop : Param .impure → Bool)
    (parameters : List (Param .impure))
    (arguments : List SExpr) :
    Except Error (List SExpr) := do
  if parameters.length != arguments.length then
    throw (.jumpArity parameters.length arguments.length)
  return (parameters.zip arguments).filterMap fun (parameter, argument) =>
    if drop parameter then none else some argument

/-- The assignment of `value` to the local of the let binder of `decl`, typed by the translation of its impure type. -/
def assignment (decl : LetDecl .impure) (value : SExpr) :
    Except Error SStatement := do
  let resultType ← ofImpureType decl.type
  return .assign (.local (binderName decl.binderName) resultType) value

end CertiLean.EmitC.Direct

/- Realized here, once, for the modules that use them (each would otherwise realize its own copy): the equation
lemmas of the definitions below (`eq_<n>`, with the `else_eq` lemmas of their `_sparseCasesOn_<n>` definitions). -/
attribute [local simp] CertiLean.EmitC.Direct.assignment CertiLean.EmitC.Direct.emitArgs
