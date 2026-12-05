/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EmitC.Direct

/-!
# Primitive specifications for Lean's C emitter

Most pure helpers in `LCNF.EmitC` are module-private in Lean 4.35.0. This
module records their pinned finite tables as transparent data and proves that
the direct surface-C constructor uses those tables exactly. Agreement with the
private execution is established only at the public
`emitCForDecls` output boundary.
-/

namespace LeanCodegen.EmitC.Correspondence

open Lean
open Lean.Compiler.LCNF

/-- The Surface-C type of a supported type; object, tagged, erased and `void` types all map to `lean_object *`. -/
def SupportedType.surface : SupportedType → Surface.CType
  | .float => .float64
  | .float32 => .float32
  | .uint8 => .uint8
  | .uint16 => .uint16
  | .uint32 => .uint32
  | .uint64 => .uint64
  | .usize => .size
  | .object
  | .tagged
  | .tobject
  | .erased
  | .void => .leanObjectPointer

/-- The surface C type of a supported type is never `void`. -/
@[simp] theorem SupportedType.surface_ne_void
    (type : SupportedType) :
    type.surface ≠ .void := by
  cases type <;>
    simp [SupportedType.surface, Surface.CType.leanObjectPointer]

/-- Pinned Lean 4.35.0 `Expr.toCType` result. -/
def SupportedType.cType : SupportedType → String
  | .float => "double"
  | .float32 => "float"
  | .uint8 => "uint8_t"
  | .uint16 => "uint16_t"
  | .uint32 => "uint32_t"
  | .uint64 => "uint64_t"
  | .usize => "size_t"
  | .object
  | .tagged
  | .tobject
  | .erased
  | .void => "lean_object*"

/-- `Direct.ofImpureType?` maps the expression of a supported type to `some` of its surface type. -/
@[simp] theorem SupportedType.ofImpureType?_eq_some
    (type : SupportedType) :
    Direct.ofImpureType? type.expr = some type.surface := by
  cases type <;> rfl

/-- `Direct.ofImpureType` succeeds on the expression of a supported type with its surface type. -/
@[simp] theorem SupportedType.ofImpureType_eq_ok
    (type : SupportedType) :
    Direct.ofImpureType type.expr = .ok type.surface := by
  simp [Direct.ofImpureType]

/-- The rendered surface C type of a supported type is its pinned C type `cType`. -/
@[simp] theorem SupportedType.render_eq_cType
    (type : SupportedType) :
    type.surface.render = type.cType := by
  cases type <;>
    simp [SupportedType.surface, SupportedType.cType,
      Surface.CType.render, Surface.CType.leanObjectPointer]

/-- Pinned `lean.h` boxing helper name for a supported type; types without a dedicated helper use `lean_box`. -/
def SupportedType.boxOperation : SupportedType → String
  | .usize => "lean_box_usize"
  | .uint32 => "lean_box_uint32"
  | .uint64 => "lean_box_uint64"
  | .float => "lean_box_float"
  | .float32 => "lean_box_float32"
  | _ => "lean_box"

/-- Pinned `lean.h` unboxing helper name for a supported type; types without a dedicated helper use `lean_unbox`. -/
def SupportedType.unboxOperation : SupportedType → String
  | .usize => "lean_unbox_usize"
  | .uint32 => "lean_unbox_uint32"
  | .uint64 => "lean_unbox_uint64"
  | .float => "lean_unbox_float"
  | .float32 => "lean_unbox_float32"
  | _ => "lean_unbox"

/-- `Direct.boxOperationName` at the expression of a supported type is the type's `boxOperation`. -/
@[simp] theorem SupportedType.boxOperationName_eq
    (type : SupportedType) :
    Direct.boxOperationName type.expr =
      type.boxOperation := by
  cases type <;> rfl

/--
`Direct.unboxOperationName` at the expression of a supported type is the type's
`unboxOperation`.
-/
@[simp] theorem SupportedType.unboxOperationName_eq
    (type : SupportedType) :
    Direct.unboxOperationName type.expr =
      type.unboxOperation := by
  cases type <;> rfl

/--
The complete finite set accepted by explicit boxing and unboxing.
Unlike `SupportedType`, this witness excludes object and erased
representations that cannot occur at a ready `.box` or `.unbox` node.
-/
inductive ScalarBoxingType where
  | uint8
  | uint16
  | uint32
  | uint64
  | usize
  | float
  | float32
  deriving Repr, DecidableEq

/-- The `SupportedType` of the same name as a scalar boxing type. -/
def ScalarBoxingType.supported : ScalarBoxingType → SupportedType
  | .uint8 => .uint8
  | .uint16 => .uint16
  | .uint32 => .uint32
  | .uint64 => .uint64
  | .usize => .usize
  | .float => .float
  | .float32 => .float32

/-- The LCNF impure type expression of a scalar boxing type, taken from its `supported` type. -/
def ScalarBoxingType.expr
    (type : ScalarBoxingType) : Lean.Expr :=
  type.supported.expr

/-- The Surface-C type of a scalar boxing type, taken from its `supported` type. -/
def ScalarBoxingType.surface
    (type : ScalarBoxingType) : Surface.CType :=
  type.supported.surface

/-- The boxing helper name of a scalar boxing type, taken from its `supported` type. -/
def ScalarBoxingType.boxOperation
    (type : ScalarBoxingType) : String :=
  type.supported.boxOperation

/-- The unboxing helper name of a scalar boxing type, taken from its `supported` type. -/
def ScalarBoxingType.unboxOperation
    (type : ScalarBoxingType) : String :=
  type.supported.unboxOperation

/-- Surface-C formal parameter list of the selected boxing helper. -/
def ScalarBoxingType.boxParameters :
    ScalarBoxingType → List Surface.CType
  | .uint8 | .uint16 | .usize => [.size]
  | .uint32 => [.uint32]
  | .uint64 => [.uint64]
  | .float => [.float64]
  | .float32 => [.float32]

/-- Every selected boxing helper returns `lean_object *`. -/
def ScalarBoxingType.boxResult
    (_ : ScalarBoxingType) : Surface.CType :=
  .leanObjectPointer

/-- `Direct.boxOperationName` at the expression of a scalar boxing type is the type's `boxOperation`. -/
@[simp] theorem ScalarBoxingType.boxOperationName_eq
    (type : ScalarBoxingType) :
    Direct.boxOperationName type.expr =
      type.boxOperation := by
  cases type <;> rfl

/-- `Direct.boxOperationParameterTypes` at the expression of a scalar boxing type is the type's `boxParameters`. -/
@[simp] theorem ScalarBoxingType.boxParameterTypes_eq
    (type : ScalarBoxingType) :
    Direct.boxOperationParameterTypes type.expr =
      type.boxParameters := by
  cases type <;> rfl

/--
Readiness for explicit boxing determines one exact member of the
finite scalar boxing table.
-/
theorem ScalarBoxingType.of_boxingScalarType
    {type : Lean.Expr}
    (ready : LeanCodegen.BoxingScalarType type) :
    ∃ supported : ScalarBoxingType,
      supported.expr = type := by
  -- Over `boxingScalarType?`'s own match, not the `ImpureType` patterns, whose match equations stay out of the closure.
  unfold LeanCodegen.BoxingScalarType LeanCodegen.boxingScalarType? at ready
  generalize found : Correspondence.SupportedType.ofExpr? type = supported at ready
  rcases supported with _ | supported
  · cases ready
  · obtain rfl := Correspondence.SupportedType.ofExpr?_eq_some_iff.mp found
    cases supported <;> first
      | exact ⟨.uint8, rfl⟩ | exact ⟨.uint16, rfl⟩ | exact ⟨.uint32, rfl⟩ | exact ⟨.uint64, rfl⟩
      | exact ⟨.usize, rfl⟩ | exact ⟨.float, rfl⟩ | exact ⟨.float32, rfl⟩ | cases ready

/-- Scalar field types accepted by projection and update helpers. -/
inductive ScalarFieldType where
  | float
  | float32
  | uint8
  | uint16
  | uint32
  | uint64
  deriving Repr

/-- The `SupportedType` of the same name as a scalar field type. -/
def ScalarFieldType.supported : ScalarFieldType → SupportedType
  | .float => .float
  | .float32 => .float32
  | .uint8 => .uint8
  | .uint16 => .uint16
  | .uint32 => .uint32
  | .uint64 => .uint64

/-- Pinned `lean.h` constructor scalar-field getter (`lean_ctor_get_*`) for a scalar field type. -/
def ScalarFieldType.projection : ScalarFieldType → String
  | .float => "lean_ctor_get_float"
  | .float32 => "lean_ctor_get_float32"
  | .uint8 => "lean_ctor_get_uint8"
  | .uint16 => "lean_ctor_get_uint16"
  | .uint32 => "lean_ctor_get_uint32"
  | .uint64 => "lean_ctor_get_uint64"

/-- Pinned `lean.h` constructor scalar-field setter (`lean_ctor_set_*`) for a scalar field type. -/
def ScalarFieldType.update : ScalarFieldType → String
  | .float => "lean_ctor_set_float"
  | .float32 => "lean_ctor_set_float32"
  | .uint8 => "lean_ctor_set_uint8"
  | .uint16 => "lean_ctor_set_uint16"
  | .uint32 => "lean_ctor_set_uint32"
  | .uint64 => "lean_ctor_set_uint64"

/-- `Direct.scalarProjectionName?` at the expression of a scalar field type is `some` of the type's `projection`. -/
@[simp] theorem ScalarFieldType.projectionName_eq
    (type : ScalarFieldType) :
    Direct.scalarProjectionName? type.supported.expr =
      some type.projection := by
  cases type <;> rfl

/-- `Direct.scalarUpdateName?` at the expression of a scalar field type is `some` of the type's `update`. -/
@[simp] theorem ScalarFieldType.updateName_eq
    (type : ScalarFieldType) :
    Direct.scalarUpdateName? type.supported.expr =
      some type.update := by
  cases type <;> rfl

/--
Successful scalar-setter selection determines one of the six
finite scalar field types and its exact runtime symbol.
-/
theorem ScalarFieldType.of_updateName
    {type : Lean.Expr}
    {operation : String}
    (selected :
      Direct.scalarUpdateName? type = some operation) :
    ∃ supported : ScalarFieldType,
      supported.supported.expr = type ∧
        supported.update = operation := by
  simp only [Direct.scalarUpdateName?] at selected
  split at selected
  next found => exact ⟨.float, Correspondence.SupportedType.ofExpr?_eq_some_iff.mp found, Option.some.inj selected⟩
  next found => exact ⟨.float32, Correspondence.SupportedType.ofExpr?_eq_some_iff.mp found, Option.some.inj selected⟩
  next found => exact ⟨.uint8, Correspondence.SupportedType.ofExpr?_eq_some_iff.mp found, Option.some.inj selected⟩
  next found => exact ⟨.uint16, Correspondence.SupportedType.ofExpr?_eq_some_iff.mp found, Option.some.inj selected⟩
  next found => exact ⟨.uint32, Correspondence.SupportedType.ofExpr?_eq_some_iff.mp found, Option.some.inj selected⟩
  next found => exact ⟨.uint64, Correspondence.SupportedType.ofExpr?_eq_some_iff.mp found, Option.some.inj selected⟩
  next => cases selected

/-- Pinned Lean 4.35.0 `ctorScalarSizeExpression` result. -/
def scalarSizeExpression (usize scalarBytes : Nat) : String :=
  if usize = 0 then
    toString scalarBytes
  else if scalarBytes = 0 then
    "sizeof(size_t)*" ++ toString usize
  else
    "sizeof(size_t)*" ++ toString usize ++ " + " ++
      toString scalarBytes

/-- Pinned Lean 4.35.0 `offsetExpression` result. -/
def emittedOffsetExpression (wordIndex offset : Nat) : String :=
  if wordIndex > 0 then
    if offset > 0 then
      "sizeof(void*)*" ++ toString wordIndex ++ " + " ++ toString offset
    else
      "sizeof(void*)*" ++ toString wordIndex
  else
    toString offset

/-- If `Direct.integerLiteral` emits `expression` for `value` and `suffix`, then `expression` renders as the decimal
`value` followed by the rendered `suffix`. -/
theorem integerLiteral_render
    {context : Direct.Context}
    {value : Nat}
    {suffix : Surface.IntegerSuffix}
    {expression : Surface.Expr}
    (hemitted :
      Direct.integerLiteral context value suffix = .ok expression) :
    expression.render = toString value ++ suffix.render := by
  unfold Direct.integerLiteral at hemitted
  split at hemitted
  next type htype =>
    change
      Except.ok (Surface.Expr.integer value suffix type) =
        Except.ok expression at hemitted
    injection hemitted with hequal
    rw [← hequal]
    simp [Surface.Expr.render]
  next htype =>
    change
      Except.error
          (Direct.Error.integerLiteralOutOfRange value suffix) =
        Except.ok expression at hemitted
    cases hemitted

/-- If `Direct.scalarSizeExpression` emits `expression`, then `expression` renders as the pinned string
`scalarSizeExpression usize scalarBytes`. -/
theorem scalarSizeExpression_render
    {context : Direct.Context}
    {usize scalarBytes : Nat}
    {expression : Surface.Expr}
    (hemitted :
      Direct.scalarSizeExpression context usize scalarBytes =
        .ok expression) :
    expression.render =
      scalarSizeExpression usize scalarBytes := by
  by_cases husize : usize = 0
  · have hliteral :
        Direct.natLiteral context scalarBytes = .ok expression := by
      simpa [Direct.scalarSizeExpression, husize] using hemitted
    simpa [scalarSizeExpression, husize,
      Surface.IntegerSuffix.render] using
      integerLiteral_render hliteral
  · cases hliteral : Direct.natLiteral context usize with
    | error error =>
        simp only [Direct.scalarSizeExpression, husize] at hemitted
        rw [hliteral] at hemitted
        change Except.error error = Except.ok expression at hemitted
        cases hemitted
    | ok usizeExpression =>
        have husizeRender :=
          integerLiteral_render (context := context) hliteral
        by_cases hscalar : scalarBytes = 0
        · simp only [Direct.scalarSizeExpression, husize, hscalar]
            at hemitted
          rw [hliteral] at hemitted
          change
            Except.ok
                (Surface.Expr.binaryCompact
                  .multiply
                  (.sizeOf .size .size)
                  usizeExpression
                  .size) =
              Except.ok expression at hemitted
          injection hemitted with hequal
          rw [← hequal]
          simp [scalarSizeExpression, husize, hscalar,
            Surface.Expr.render, Surface.BinaryOperation.render,
            Surface.CType.render, Surface.IntegerSuffix.render,
            husizeRender]
        · cases hscalarLiteral :
            Direct.natLiteral context scalarBytes with
          | error error =>
              simp only
                [Direct.scalarSizeExpression, husize, hscalar]
                at hemitted
              rw [hliteral, hscalarLiteral] at hemitted
              change Except.error error = Except.ok expression at hemitted
              cases hemitted
          | ok scalarExpression =>
              have hscalarRender :=
                integerLiteral_render
                  (context := context) hscalarLiteral
              simp only
                [Direct.scalarSizeExpression, husize, hscalar]
                at hemitted
              rw [hliteral, hscalarLiteral] at hemitted
              change
                Except.ok
                    (Surface.Expr.binary
                      .add
                      (.binaryCompact
                        .multiply
                        (.sizeOf .size .size)
                        usizeExpression
                        .size)
                      scalarExpression
                      .size) =
                  Except.ok expression at hemitted
              injection hemitted with hequal
              rw [← hequal]
              simp [scalarSizeExpression, husize, hscalar,
                Surface.Expr.render, Surface.BinaryOperation.render,
                Surface.CType.render, Surface.IntegerSuffix.render,
                String.append_assoc, husizeRender, hscalarRender]

/-- If `Direct.offsetExpression` emits `expression`, then `expression` renders as the pinned string
`emittedOffsetExpression wordIndex offset`. -/
theorem offsetExpression_render
    {context : Direct.Context}
    {wordIndex offset : Nat}
    {expression : Surface.Expr}
    (hemitted :
      Direct.offsetExpression context wordIndex offset =
        .ok expression) :
    expression.render =
      emittedOffsetExpression wordIndex offset := by
  by_cases hword : wordIndex > 0
  · cases hwordLiteral :
      Direct.natLiteral context wordIndex with
    | error error =>
        simp only [Direct.offsetExpression, hword] at hemitted
        rw [hwordLiteral] at hemitted
        change Except.error error = Except.ok expression at hemitted
        cases hemitted
    | ok wordExpression =>
        have hwordRender :=
          integerLiteral_render
            (context := context) hwordLiteral
        by_cases hoffset : offset > 0
        · cases hoffsetLiteral :
            Direct.natLiteral context offset with
          | error error =>
              simp only [Direct.offsetExpression, hword, hoffset]
                at hemitted
              rw [hwordLiteral, hoffsetLiteral] at hemitted
              change Except.error error = Except.ok expression at hemitted
              cases hemitted
          | ok offsetExpression =>
              have hoffsetRender :=
                integerLiteral_render
                  (context := context) hoffsetLiteral
              simp only [Direct.offsetExpression, hword, hoffset]
                at hemitted
              rw [hwordLiteral, hoffsetLiteral] at hemitted
              change
                Except.ok
                    (Surface.Expr.binary
                      .add
                      (.binaryCompact
                        .multiply
                        (.sizeOf .voidPointer .size)
                        wordExpression
                        .size)
                      offsetExpression
                      .size) =
                  Except.ok expression at hemitted
              injection hemitted with hequal
              rw [← hequal]
              simp [emittedOffsetExpression, hword, hoffset,
                Surface.Expr.render, Surface.BinaryOperation.render,
                Surface.CType.render, Surface.CType.voidPointer,
                Surface.IntegerSuffix.render, String.append_assoc,
                hwordRender, hoffsetRender]
        · simp only [Direct.offsetExpression, hword, hoffset]
            at hemitted
          rw [hwordLiteral] at hemitted
          change
            Except.ok
                (Surface.Expr.binaryCompact
                  .multiply
                  (.sizeOf .voidPointer .size)
                  wordExpression
                  .size) =
              Except.ok expression at hemitted
          injection hemitted with hequal
          rw [← hequal]
          simp [emittedOffsetExpression, hword, hoffset,
            Surface.Expr.render, Surface.BinaryOperation.render,
            Surface.CType.render, Surface.CType.voidPointer,
            Surface.IntegerSuffix.render, hwordRender]
  · have hliteral :
        Direct.natLiteral context offset = .ok expression := by
      simpa [Direct.offsetExpression, hword] using hemitted
    simpa [emittedOffsetExpression, hword,
      Surface.IntegerSuffix.render] using
      integerLiteral_render hliteral

/-- Render a C call: `name` followed by the `arguments` separated by `, ` inside parentheses. -/
def call (name : String) (arguments : List String) : String :=
  name ++ "(" ++ String.intercalate ", " arguments ++ ")"

/-- `Direct.runtimeCall name result arguments` renders as `call name` of the rendered arguments, independently of
`result`. -/
@[simp] theorem runtimeCall_render
    (name : String)
    (result : Surface.CType)
    (arguments : List Surface.Expr) :
    (Direct.runtimeCall name result arguments).render =
      call name (arguments.map Surface.Expr.render) := by
  simp [Direct.runtimeCall, Direct.runtimeFunction, call,
    Surface.Expr.render]

/-- An expression statement of `Direct.runtimeCall name result arguments` renders as `call name` of the rendered
arguments followed by `;` and a newline. -/
@[simp] theorem runtimeCall_statement_render
    (name : String)
    (result : Surface.CType)
    (arguments : List Surface.Expr) :
    (Surface.Statement.expression
        (Direct.runtimeCall name result arguments)).render =
      call name (arguments.map Surface.Expr.render) ++ ";\n" := by
  simp [Surface.Statement.render, runtimeCall_render]

/-- `Direct.runtimeCallWithPrototype name result parameterTypes arguments` renders as `call name` of the rendered
arguments, independently of `result` and `parameterTypes`. -/
@[simp] theorem runtimeCallWithPrototype_render
    (name : String)
    (result : Surface.CType)
    (parameterTypes : List Surface.CType)
    (arguments : List Surface.Expr) :
    (Direct.runtimeCallWithPrototype
        name result parameterTypes arguments).render =
      call name (arguments.map Surface.Expr.render) := by
  simp [Direct.runtimeCallWithPrototype,
    Direct.runtimeFunctionWithPrototype, call,
    Surface.Expr.render]

/-- An expression statement of `Direct.runtimeCallWithPrototype name result parameterTypes arguments` renders as
`call name` of the rendered arguments followed by `;` and a newline. -/
@[simp] theorem runtimeCallWithPrototype_statement_render
    (name : String)
    (result : Surface.CType)
    (parameterTypes : List Surface.CType)
    (arguments : List Surface.Expr) :
    (Surface.Statement.expression
        (Direct.runtimeCallWithPrototype
          name result parameterTypes arguments)).render =
      call name (arguments.map Surface.Expr.render) ++ ";\n" := by
  simp [Surface.Statement.render, runtimeCallWithPrototype_render]

end LeanCodegen.EmitC.Correspondence
