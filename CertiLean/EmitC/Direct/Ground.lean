/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EmitC.Direct.Basic
public import CertiLean.EmitC.Header.Constants

/-!
# The transparent C emitter: simple ground declarations

The part of `Direct` (`CertiLean.EmitC.Direct`) that prints a simple ground declaration the
way Lean 4.37's `emitGroundDecl` does: the static object literals of its value, its auxiliary
name prefixes and the pointer to the value (`emitGroundItems`).
-/

@[expose] public section

namespace CertiLean.EmitC.Direct

open Lean
open Lean.Compiler.LCNF

/-! ### Simple ground declarations

Lean 4.37's `emitGroundDecl` prints a simple ground declaration as static object
literals: one `static const` value per auxiliary name prefix of a `nameMkStr`, the
`<cName>_value` object itself (none for a `reference`), and the pointer
`<cName>` to the value, `static` for a closed term and `LEAN_EXPORT` otherwise. The
functions below build those items; `emitDeclarationItems` returns them for a simple
ground declaration.
-/

/--
The number of `SimpleGroundExpr.reference` steps `groundValueName` follows. Lean's
`findValueDecl` follows the chain without a bound.
-/
def groundReferenceFuel : Nat := 1024

/--
`findValueDecl`: the name `<cName>_value` of the static value of the declaration that
the chain of `SimpleGroundExpr.reference`s from `name` ends at.
-/
def groundValueName (context : Context) : Nat → Name → Except Error String
  | 0, name => throw (.groundReferenceChain name)
  | fuel + 1, name => do
      let info ← requireFunction context name
      match info.groundValue with
      | some (.reference target) => groundValueName context fuel target
      | _ => return info.cName ++ "_value"

/-- `((lean_object*)&name)`: the object at the static value `name`. -/
def groundAddress (name : String) : SExpr :=
  .parenthesized
    (.cast .leanObjectPointer
      (.addressOf (.global name (.named "lean_object"))
        (.pointer (.named "lean_object"))))

/-- `groundArgToCLit`: the object argument of a static object literal. -/
def groundArgument (context : Context) : SimpleGroundArg → Except Error SExpr
  | .tagged value => do
      let shifted : SExpr :=
        .binary .shiftLeft
          (.cast .size (.parenthesized (← natLiteral context value)))
          (← natLiteral context 1) .size
      return .parenthesized
        (.cast .leanObjectPointer
          (.parenthesized
            (.binary .bitwiseOr (.parenthesized shifted)
              (← natLiteral context 1) .size)))
  | .reference name => do
      return groundAddress (← groundValueName context groundReferenceFuel name)
  | .rawReference name =>
      return groundAddress name

/--
`mkHeader`: `{.m_rc = 0, .m_cs_sz = size, .m_other = other, .m_tag = tag}`. The tags of the
ground strings, closures, arrays and scalar arrays below are the fields of
`LeanHeader.constants`, generated from `lean.h`.
-/
def groundHeader (context : Context) (size : SExpr) (other tag : Nat) :
    Except Error Surface.Initializer := do
  return .list [
    .designated "m_rc" (.expression (← natLiteral context 0)),
    .designated "m_cs_sz" (.expression size),
    .designated "m_other" (.expression (← natLiteral context other)),
    .designated "m_tag" (.expression (← natLiteral context tag))]

/-- `sizeof(type)`. -/
def groundSizeOf (type : SType) : SExpr :=
  .sizeOf type .size

/-- `base + sizeof(void*)*count`: the size of an object with `count` object fields. -/
def groundFieldsSize (context : Context) (base : SType) (count : Nat) :
    Except Error SExpr := do
  return .binary .add (groundSizeOf base)
    (.binaryCompact .multiply (groundSizeOf .voidPointer) (← natLiteral context count) .size)
    .size

/--
`mkCtorHeader`'s size `sizeof(lean_ctor_object) + sizeof(void*)*objects + scalars`, with
the scalar part of `ctorScalarSizeExpression`.
-/
def groundConstructorSize (context : Context) (objects usize ssize : Nat) :
    Except Error SExpr := do
  let base ← groundFieldsSize context (.named "lean_ctor_object") objects
  let words : SExpr :=
    .binaryCompact .multiply (groundSizeOf .size) (← natLiteral context usize) .size
  if usize == 0 then
    return .binary .add base (← natLiteral context ssize) .size
  else if ssize == 0 then
    return .binary .add base words .size
  else
    return .binary .add (.binary .add base words .size) (← natLiteral context ssize) .size

/--
The scalar words of a constructor literal: the bytes in groups of eight, a shorter rest
dropped, as `compileCtor` packs them.
-/
def groundScalarWords : List UInt8 → List (List UInt8)
  | b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: rest =>
      [b1, b2, b3, b4, b5, b6, b7, b8] :: groundScalarWords rest
  | _ => []

/-- `LEAN_SCALAR_PTR_LITERAL(b1, ..., b8)`. -/
def groundScalarWord (context : Context) (bytes : List UInt8) : Except Error SExpr := do
  return .call (.global "LEAN_SCALAR_PTR_LITERAL"
      (.unprototypedFunction .leanObjectPointer))
    (← bytes.mapM fun byte => natLiteral context byte.toNat) .leanObjectPointer

/-- `(lean_object*)(size_t)(valueULL)`: a `size_t` field of a constructor literal. -/
def groundWord (context : Context) (value : UInt64) : Except Error SExpr := do
  return .cast .leanObjectPointer
    (.cast .size (.parenthesized (← integerLiteral context value.toNat .unsignedLongLong)))

/--
`compileCtor`: `{.m_header = header, .m_objs = {objects,words,scalars}}` for the
constructor with index `index`.
-/
def groundConstructor (context : Context) (index : Nat) (objects : List SimpleGroundArg)
    (words : List UInt64) (scalars : List UInt8) : Except Error Surface.Initializer := do
  let header ← groundHeader context
    (← groundConstructorSize context objects.length words.length scalars.length)
    objects.length index
  let objects ← objects.mapM (groundArgument context)
  let words ← words.mapM (groundWord context)
  let scalars ← (groundScalarWords scalars).mapM (groundScalarWord context)
  return .list [
    .designated "m_header" header,
    .designated "m_objs"
      (.listWith .packed ((objects ++ words ++ scalars).map .expression))]

/-- `static const type name = value;`: a static value of a simple ground declaration. -/
def groundValueItem (name type : String) (value : Surface.Initializer) :
    Surface.ExternalItem :=
  .globalDefinition {
    linkage := .internal
    const := true
    type := .named type
    name := name
    initializer := some value
  }

/--
`groundNameMkStrToCLit` past the first component: each `(component, hash)` makes the
literal so far the static value `valueName_aux_index`, then extends it by `component`.
The result is the auxiliary values and the last literal.
-/
def groundNameLiteral (context : Context) (valueName : String) :
    Nat → Surface.Initializer → List (Name × UInt64) →
      Except Error (List Surface.ExternalItem × Surface.Initializer)
  | _, literal, [] => return ([], literal)
  | index, literal, (component, hash) :: rest => do
      let auxName := valueName ++ "_aux_" ++ toString index
      let next ← groundConstructor context 1 [.rawReference auxName, .reference component] []
        (uint64ToByteArrayLE hash).toList
      let (items, last) ← groundNameLiteral context valueName (index + 1) next rest
      return (groundValueItem auxName "lean_ctor_object" literal :: items, last)

/--
`compileGroundToValue`: the static values of the ground value of `name` and the name of
its object, `valueName` unless the value is a `reference`.
-/
def groundValueItems (context : Context) (name : Name) (valueName : String) :
    SimpleGroundExpr → Except Error (List Surface.ExternalItem × String)
  | .ctor index objects words scalars => do
      let literal ← groundConstructor context index objects.toList words.toList scalars.toList
      return ([groundValueItem valueName "lean_ctor_object" literal], valueName)
  | .string data => do
      let size := data.utf8ByteSize + 1
      let header ← groundHeader context (← natLiteral context 0) 0 LeanHeader.constants.stringTag
      return ([groundValueItem valueName "lean_string_object" (.list [
        .designated "m_header" header,
        .designated "m_size" (.expression (← natLiteral context size)),
        .designated "m_capacity" (.expression (← natLiteral context size)),
        .designated "m_length" (.expression (← natLiteral context data.length)),
        .designated "m_data"
          (.expression (.string data context.target.charSignedness))])], valueName)
  | .pap function arguments => do
      let info ← requireFunction context function
      let header ← groundHeader context
        (← groundFieldsSize context (.named "lean_closure_object") arguments.size) 0
        LeanHeader.constants.closureTag
      let arguments ← arguments.toList.mapM (groundArgument context)
      return ([groundValueItem valueName "lean_closure_object" (.listWith .padded [
        .designated "m_header" header,
        .designated "m_fun"
          (.expression (.cast .voidPointer (.global info.cName .voidPointer))),
        .designated "m_arity" (.expression (← natLiteral context info.signature.params.size)),
        .designated "m_num_fixed" (.expression (← natLiteral context arguments.length)),
        .designated "m_objs" (.listWith .packed (arguments.map .expression))])], valueName)
  | .nameMkStr components =>
      match components.toList with
      | [] => throw (.emptyGroundName name)
      | (component, hash) :: rest => do
          let first ← groundConstructor context 1 [.tagged 0, .reference component] []
            (uint64ToByteArrayLE hash).toList
          let (items, last) ← groundNameLiteral context valueName 0 first rest
          return (items ++ [groundValueItem valueName "lean_ctor_object" last], valueName)
  | .reference target => do
      return ([], ← groundValueName context groundReferenceFuel target)
  | .array elements => do
      let header ← groundHeader context
        (← groundFieldsSize context (.named "lean_array_object") elements.size) 0
        LeanHeader.constants.arrayTag
      let elements ← elements.toList.mapM (groundArgument context)
      return ([groundValueItem valueName "lean_array_object" (.list [
        .designated "m_header" header,
        .designated "m_size" (.expression (← natLiteral context elements.length)),
        .designated "m_capacity" (.expression (← natLiteral context elements.length)),
        .designated "m_data" (.listWith .packed (elements.map .expression))])], valueName)
  | .byteArray data => do
      let header ← groundHeader context
        (.binary .add (groundSizeOf (.named "lean_sarray_object"))
          (← natLiteral context data.size) .size) 1 LeanHeader.constants.scalarArrayTag
      let bytes ← data.toList.mapM fun byte => natLiteral context byte.toNat
      return ([groundValueItem valueName "lean_sarray_object" (.list [
        .designated "m_header" header,
        .designated "m_size" (.expression (← natLiteral context data.size)),
        .designated "m_capacity" (.expression (← natLiteral context data.size)),
        .designated "m_data" (.listWith .packed (bytes.map .expression))])], valueName)

/--
`emitGroundDecl`: the static values of the simple ground declaration `info` and the
pointer `const lean_object* <cName> = (const lean_object*)&<value>;`, `static` for a
closed term and `LEAN_EXPORT` otherwise.
-/
def emitGroundItems (context : Context) (name : Name) (info : FunctionInfo) :
    Except Error (List Surface.ExternalItem) := do
  let some ground := info.groundValue
    | throw (.missingGroundValue name)
  let (items, valueName) ← groundValueItems context name (info.cName ++ "_value") ground
  let pointer := Surface.CType.pointer (.named "const lean_object")
  return items ++ [.globalDefinition {
    linkage := if info.closedTermName then .internal else .exported
    const := false
    type := pointer
    name := info.cName
    initializer := some (.expression
      (.cast pointer
        (.addressOf (.global valueName (.named "lean_object"))
          (.pointer (.named "lean_object")))))
  }]

end CertiLean.EmitC.Direct
