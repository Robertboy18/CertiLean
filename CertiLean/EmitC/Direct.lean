/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EmitC.Direct.Body
import CertiLean.EmitC.Direct.Ground

/-!
# The transparent C emitter

`Direct` is the function-body part of Lean 4.35's `LCNF.EmitC`, written as exhaustive
pure functions over the real `Code .impure` syntax, so the proof can compute and invert
the Surface C the emitter writes. Environment-dependent choices come in through
`Direct.Context`. This file has the declaration items (`emitDeclarationItems`), function
definitions, declaration lists and the function section, with membership lemmas for the
emitted items; the parts it imports are `EmitC.Direct.Basic` (contexts, errors, binder names
and their separation from reserved names, impure types, box, unbox and scalar-field helper
names, runtime calls with their prototypes, literals, locals and constructor allocation),
`EmitC.Direct.Body` (full, partial and closure applications, `emitLet`, self tail calls with
their parameter-overwrite checks, reference-count, scalar-update and tag statements, the mutual
body emitters `declareVariables`, `emitCases`, `emitBasicBlock`, `emitJoinPoints`, `emitCode`,
and the parameters) and `EmitC.Direct.Ground` (simple ground declarations).

`FunctionContext.forDeclaration` is the function-local context update made before a body
is emitted, so static certificates use the same context. `ConstructorCorrespondence`
restates individual emitter pieces (reset release, tail-call assignments and copies,
boxed-argument entry, definition parameters and unpacking) in the form the
correspondence proofs match against.
-/

namespace CertiLean.EmitC.Direct

open Lean
open Lean.Compiler.LCNF

/--
Construct the declaration items emitted before function definitions: the static
values of a simple ground declaration (`emitGroundItems`), the `_once` cell and value of
a closed term, followed by the prototype of its initializer `_init_c` when the
declaration is external (a closed term whose initializer the section declares but does
not define), and the prototype or variable of any other declaration.
-/
def emitDeclarationItems (context : Context)
    (name : Name) :
    Except Error (List Surface.ExternalItem) := do
  let info ← requireFunction context name
  match info.declarationMode with
  | .simpleGround =>
      emitGroundItems context name info
  | .closedTerm =>
      let result ← info.resultType
      let onceType := Surface.CType.named "lean_once_cell_t"
      return [
        .globalDefinition {
          linkage := .internal
          const := false
          type := onceType
          name := info.declarationCName ++ "_once"
          initializer := some (.expression
            (.global "LEAN_ONCE_CELL_INITIALIZER" onceType))
        },
        .globalDefinition {
          linkage := .internal
          const := false
          type := result
          name := info.declarationCName
          initializer := none
        }
      ] ++
        if info.declarationIsExternal then
          [.functionDeclaration {
            linkage := .plain
            result := result
            name := info.initName
            parameters := []
            emptyParameterStyle := .void
          }]
        else []
  | .ordinary =>
      let result ← info.resultType
      if info.signature.params.isEmpty then
        return [.globalDefinition {
          linkage :=
            if info.declarationIsExternal then
              .external
            else
              .exported
          const := false
          type := result
          name := info.declarationCName
          initializer := none
        }]
      else
        return [.functionDeclaration {
          linkage :=
            if info.declarationIsExternal then
              .plain
            else
              .exported
          result := result
          name := info.declarationCName
          parameters := ← declarationParameters context info
          emptyParameterStyle := .unspecified
        }]

/-- The declarations `lean_object * x_i = _args[i];` that unpack the parameters of a boxed entry from the argument
array `_args`; fails with `boxedVoidParameter` if a parameter has void type, recognized by the UTF-8 bytes of its
name (`Utf8.Expr.bytesIsVoid`). -/
def boxedArgumentDeclarations (context : Context)
    (decl : Decl .impure) : Except Error (List SStatement) := do
  if decl.params.any (fun parameter => Utf8.Expr.bytesIsVoid parameter.type) then
    throw (.boxedVoidParameter decl.name)
  let arguments :=
    Surface.Expr.local "_args"
      (.pointer .leanObjectPointer)
  decl.params.toList.zipIdx.mapM fun (parameter, index) => do
    return .declare .automatic .leanObjectPointer
      (binderName parameter.binderName)
      (some (.expression
        (.subscript arguments (← natLiteral context index)
          .leanObjectPointer)))

/--
Construct the function definition emitted for an actual impure
declaration. A result of `none` is the deliberate behavior for
extern declarations, initialization declarations, and simple-ground values.
The void parameter types are recognized by the UTF-8 bytes of their names
(`Utf8.Expr.bytesIsVoid`).
-/
def emitFunctionDefinition (baseContext : Context)
    (decl : Decl .impure) :
    Except Error (Option Surface.FunctionDefinition) := do
  let info ← requireFunction baseContext decl.name
  if info.hasInitAttribute ||
      info.declarationMode = .simpleGround then
    return none
  let .code code := decl.value
    | return none
  let context := {
    baseContext with
    currentFunction := decl.name
    currentParameters := decl.params
  }
  let result ← ofImpureType decl.type
  let nonvoidParameters :=
    decl.params.toList.filter fun parameter =>
      !Utf8.Expr.bytesIsVoid parameter.type
  let boxedEntry :=
    decl.params.size > context.closureMaxArgs &&
      info.boxedName
  let parameters ←
    if decl.params.isEmpty then
      pure []
    else if boxedEntry then
      pure [{
        type := .pointer .leanObjectPointer
        name := some "_args"
      }]
    else
      nonvoidParameters.mapM parameterToSurface
  let unpack ←
    if boxedEntry then
      boxedArgumentDeclarations context decl
    else
      pure []
  let code ← emitCode context code
  return some {
    linkage :=
      if decl.params.isEmpty then .internal else .exported
    result := result
    name :=
      if decl.params.isEmpty then info.initName else info.cName
    parameters := parameters
    emptyParameterStyle :=
      if decl.params.isEmpty then .void else .unspecified
    body := unpack ++ [.label "_start" [code]]
  }

/-- The declaration items (`emitDeclarationItems`) of the listed declarations, concatenated in order. -/
def emitDeclarationList (context : Context) :
    List Name → Except Error (List Surface.ExternalItem)
  | [] =>
      pure []
  | name :: names => do
      return (← emitDeclarationItems context name) ++
        (← emitDeclarationList context names)

/-- The function definitions (`emitFunctionDefinition`) of the listed declarations, in order, skipping those that
emit none. -/
def emitDefinitionList (context : Context) :
    List (Decl .impure) → Except Error (List Surface.ExternalItem)
  | [] =>
      pure []
  | declaration :: declarations => do
      let item ←
        match ← emitFunctionDefinition context declaration with
        | some definition =>
            pure [Surface.ExternalItem.functionDefinition definition]
        | none =>
            pure []
      return item ++
        (← emitDefinitionList context declarations)

/--
An emitted function definition occurs in the definition list produced from
any declaration list containing its source declaration.
-/
theorem emitDefinitionList_functionDefinition_mem
    (context : Context)
    {declarations : List (Decl .impure)}
    {declaration : Decl .impure}
    {definition : Surface.FunctionDefinition}
    {items : List Surface.ExternalItem}
    (declarationMember : declaration ∈ declarations)
    (emitted :
      emitFunctionDefinition context declaration =
        .ok (some definition))
    (definitionsEmitted :
      emitDefinitionList context declarations = .ok items) :
    .functionDefinition definition ∈ items := by
  induction declarations generalizing items with
  | nil =>
      simp at declarationMember
  | cons head tail inductionHypothesis =>
      simp only [List.mem_cons] at declarationMember
      unfold emitDefinitionList at definitionsEmitted
      cases headEmission :
          emitFunctionDefinition context head with
      | error error =>
          simp only [headEmission, Bind.bind, Except.bind] at definitionsEmitted
          cases definitionsEmitted
      | ok emittedHead =>
          cases emittedHead with
          | none =>
              cases tailEmission :
                  emitDefinitionList context tail with
              | error error =>
                  simp only [headEmission, tailEmission, Bind.bind,
                    Except.bind, Pure.pure, Except.pure] at definitionsEmitted
                  cases definitionsEmitted
              | ok tailItems =>
                  simp only [headEmission, tailEmission, Bind.bind,
                    Except.bind, Pure.pure, Except.pure] at definitionsEmitted
                  injection definitionsEmitted with items_eq
                  subst items
                  cases declarationMember with
                  | inl head_eq =>
                      subst head
                      rw [emitted] at headEmission
                      cases headEmission
                  | inr tailMember =>
                      exact inductionHypothesis tailMember tailEmission
          | some headDefinition =>
              cases tailEmission :
                  emitDefinitionList context tail with
              | error error =>
                  simp only [headEmission, tailEmission, Bind.bind,
                    Except.bind, Pure.pure, Except.pure] at definitionsEmitted
                  cases definitionsEmitted
              | ok tailItems =>
                  simp only [headEmission, tailEmission, Bind.bind,
                    Except.bind, Pure.pure, Except.pure] at definitionsEmitted
                  injection definitionsEmitted with items_eq
                  subst items
                  cases declarationMember with
                  | inl head_eq =>
                      subst head
                      rw [emitted] at headEmission
                      injection headEmission with definition_eq
                      have actual_eq :
                          definition = headDefinition :=
                        Option.some.inj definition_eq
                      subst headDefinition
                      simp
                  | inr tailMember =>
                      exact List.mem_cons_of_mem _
                        (inductionHypothesis tailMember tailEmission)

/--
Construct the declaration-and-definition section emitted between Lean's file
header and its generated module initialization functions.

The caller supplies declarations already transformed by
`Decl.internalize (uniqueIdents := true)`, matching `emitFns`.
-/
def emitFunctionSection
    (context : Context)
    (otherModuleNames : List Name)
    (localDeclarations : List (Decl .impure)) :
    Except Error Surface.TranslationUnit := do
  let localNames := localDeclarations.map (·.name)
  let declarations ←
    emitDeclarationList context (otherModuleNames ++ localNames)
  let definitions ←
    emitDefinitionList context localDeclarations
  return { items := declarations ++ definitions }

/--
An emitted local function definition occurs in the complete generated
declaration-and-definition translation unit.
-/
theorem emitFunctionSection_functionDefinition_mem
    (context : Context)
    (otherModuleNames : List Name)
    {localDeclarations : List (Decl .impure)}
    {declaration : Decl .impure}
    {definition : Surface.FunctionDefinition}
    {unit : Surface.TranslationUnit}
    (declarationMember : declaration ∈ localDeclarations)
    (emitted :
      emitFunctionDefinition context declaration =
        .ok (some definition))
    (sectionEmitted :
      emitFunctionSection context otherModuleNames localDeclarations =
        .ok unit) :
    .functionDefinition definition ∈ unit.items := by
  unfold emitFunctionSection at sectionEmitted
  cases declarationsEmission :
      emitDeclarationList context
        (otherModuleNames ++ localDeclarations.map (·.name)) with
  | error error =>
      simp only [declarationsEmission, Bind.bind, Except.bind] at sectionEmitted
      cases sectionEmitted
  | ok declarations =>
      cases definitionsEmission :
          emitDefinitionList context localDeclarations with
      | error error =>
          simp only [declarationsEmission, definitionsEmission,
            Bind.bind, Except.bind] at sectionEmitted
          cases sectionEmitted
      | ok definitions =>
          simp only [declarationsEmission, definitionsEmission,
            Bind.bind, Except.bind, Pure.pure, Except.pure] at sectionEmitted
          injection sectionEmitted with unit_eq
          subst unit
          exact List.mem_append_right declarations
            (emitDefinitionList_functionDefinition_mem context
              declarationMember emitted definitionsEmission)

end CertiLean.EmitC.Direct

/-!
### Function-local direct-emitter contexts

Function emission installs the declaration name and parameters in
the shared direct-emitter context before lowering the function body.  Static
certificates for that body must use the identical context update.
-/

namespace CertiLean.EmitC.FunctionContext

open Lean.Compiler.LCNF

/-- The exact context used by `Direct.emitFunctionDefinition` for a body. -/
def forDeclaration
    (baseContext : Direct.Context)
    (declaration : Decl .impure) : Direct.Context := {
  baseContext with
  currentFunction := declaration.name
  currentParameters := declaration.params
}

end CertiLean.EmitC.FunctionContext

namespace CertiLean.EmitC.ConstructorCorrespondence

open Lean

open Lean.Compiler.LCNF

/-- The value of an emitter result, or `none` for an error. -/
def resultValue? {α : Type} :
    Except Direct.Error α → Option α
  | .error _ => none
  | .ok value => some value

/-- The statement `lean_ctor_release(object, index);`, with the `lean.h` prototype of `lean_ctor_release`. -/
def emitResetRelease
    (context : Direct.Context) (object : Surface.Expr)
    (index : Nat) : Except Direct.Error Surface.Statement := do
  return Surface.Statement.expression
    (Direct.runtimeCallWithPrototype
      "lean_ctor_release" .void Direct.ctorReleaseParameterTypes
      [object, ← Direct.natLiteral context index])

/-- A parameter of a self tail call with its LCNF argument and the emitted Surface-C argument. -/
abbrev TailCallTriple :=
  (Param .impure × Arg .impure) × Surface.Expr

/-- A `TailCallTriple` with its position in the argument list. -/
abbrev IndexedTailCallTriple :=
  TailCallTriple × Nat

/-- The assignment emitted by `Direct.emitTailCall` for one parameter of an unbuffered self tail call: none if the
argument is the parameter itself, else the assignment of the Surface-C argument to the parameter. -/
def emitTailAssignment :
    TailCallTriple → Except Direct.Error (Option Surface.Statement)
  | ((parameter, argument), surfaceArgument) => do
      if Direct.parameterEqualsArgument parameter argument then
        return none
      else
        return some
          (Surface.Statement.assign
            (← Direct.parameterExpression parameter)
            surfaceArgument)

/-- If the argument is the parameter itself (`parameterEqualsArgument`), `emitTailAssignment` emits no statement. -/
theorem emitTailAssignment_same
    {parameter : Param .impure}
    {argument : Arg .impure}
    {surfaceArgument : Surface.Expr}
    (hsame :
      Direct.parameterEqualsArgument parameter argument = true) :
    emitTailAssignment ((parameter, argument), surfaceArgument) =
      .ok none := by
  simp only [emitTailAssignment, hsame, ite_true, pure,
    Except.pure]

/-- If the argument is not the parameter itself and the parameter emits as `surfaceParameter`, `emitTailAssignment`
emits the assignment of the Surface-C argument to `surfaceParameter`. -/
theorem emitTailAssignment_changed
    {parameter : Param .impure}
    {argument : Arg .impure}
    {surfaceArgument surfaceParameter : Surface.Expr}
    (hsame :
      Direct.parameterEqualsArgument parameter argument = false)
    (hparameter :
      Direct.parameterExpression parameter = .ok surfaceParameter) :
    emitTailAssignment ((parameter, argument), surfaceArgument) =
      .ok
        (some
          (.assign surfaceParameter surfaceArgument)) := by
  simp only [emitTailAssignment, hsame, Bool.false_eq_true,
    ↓reduceIte, hparameter, Bind.bind, Pure.pure, Except.bind,
    Except.pure]

/--
An emitted statement of `emitTailAssignment` is the assignment of the Surface-C argument to the emitted parameter,
for a changed parameter.
-/
theorem emitTailAssignment_some {triple : TailCallTriple} {statement : Surface.Statement}
    (emitted : emitTailAssignment triple = .ok (some statement)) :
    Direct.parameterEqualsArgument triple.1.1 triple.1.2 = false ∧
      ∃ surfaceParameter, Direct.parameterExpression triple.1.1 = .ok surfaceParameter ∧
        statement = .assign surfaceParameter triple.2 := by
  obtain ⟨⟨parameter, argument⟩, surfaceArgument⟩ := triple
  cases hsame : Direct.parameterEqualsArgument parameter argument with
  | true =>
      rw [emitTailAssignment_same hsame] at emitted
      cases emitted
  | false =>
      cases hparameter : Direct.parameterExpression parameter with
      | error error =>
          simp only [emitTailAssignment, hsame, Bool.false_eq_true, ↓reduceIte, hparameter,
            Bind.bind, Except.bind] at emitted
          cases emitted
      | ok surfaceParameter =>
          rw [emitTailAssignment_changed hsame hparameter] at emitted
          injection emitted with same
          injection same with same
          exact ⟨rfl, surfaceParameter, rfl, same.symm⟩

/-- The declaration of the temporary `_tmp_<index>` initialized to the Surface-C argument, emitted by a buffered self
tail call for one parameter; none if the argument is the parameter itself. -/
def emitTailDeclaration :
    IndexedTailCallTriple →
      Except Direct.Error (Option Surface.Statement)
  | (((parameter, argument), surfaceArgument), index) => do
      if Direct.parameterEqualsArgument parameter argument then
        return none
      else
        let type ← Direct.ofImpureType parameter.type
        return some
          (Surface.Statement.declare .automatic type
            ("_tmp_" ++ toString index)
            (some (.expression surfaceArgument)))

/-- If the argument is the parameter itself (`parameterEqualsArgument`), `emitTailDeclaration` emits no statement. -/
theorem emitTailDeclaration_same
    {parameter : Param .impure}
    {argument : Arg .impure}
    {surfaceArgument : Surface.Expr}
    {index : Nat}
    (hsame :
      Direct.parameterEqualsArgument parameter argument = true) :
    emitTailDeclaration
        (((parameter, argument), surfaceArgument), index) =
      .ok none := by
  simp only [emitTailDeclaration, hsame, ite_true, pure,
    Except.pure]

/-- If the argument is not the parameter itself and the parameter type translates to `surfaceType`,
`emitTailDeclaration` emits the declaration of `_tmp_<index>` of type `surfaceType` initialized to the Surface-C
argument. -/
theorem emitTailDeclaration_changed
    {parameter : Param .impure}
    {argument : Arg .impure}
    {surfaceArgument : Surface.Expr}
    {index : Nat}
    {surfaceType : Surface.CType}
    (hsame :
      Direct.parameterEqualsArgument parameter argument = false)
    (htype :
      Direct.ofImpureType parameter.type = .ok surfaceType) :
    emitTailDeclaration
        (((parameter, argument), surfaceArgument), index) =
      .ok
        (some
          (.declare .automatic surfaceType
            ("_tmp_" ++ toString index)
            (some (.expression surfaceArgument)))) := by
  simp only [emitTailDeclaration, hsame, Bool.false_eq_true,
    ↓reduceIte, htype, Bind.bind, Pure.pure, Except.bind,
    Except.pure]

/--
An emitted declaration of a buffered self tail call is the declaration of `_tmp_<index>` at the
translated parameter type, initialized to the emitted argument, for a changed parameter.
-/
theorem emitTailDeclaration_some {entry : IndexedTailCallTriple} {statement : Surface.Statement}
    (emitted : emitTailDeclaration entry = .ok (some statement)) :
    Direct.parameterEqualsArgument entry.1.1.1 entry.1.1.2 = false ∧
      ∃ surfaceType, Direct.ofImpureType entry.1.1.1.type = .ok surfaceType ∧
        statement =
          .declare .automatic surfaceType ("_tmp_" ++ toString entry.2)
            (some (.expression entry.1.2)) := by
  obtain ⟨⟨⟨parameter, argument⟩, surfaceArgument⟩, index⟩ := entry
  cases hsame : Direct.parameterEqualsArgument parameter argument with
  | true =>
      rw [emitTailDeclaration_same hsame] at emitted
      cases emitted
  | false =>
      cases htype : Direct.ofImpureType parameter.type with
      | error error =>
          simp only [emitTailDeclaration, hsame, Bool.false_eq_true, ↓reduceIte, htype,
            Bind.bind, Except.bind] at emitted
          cases emitted
      | ok surfaceType =>
          rw [emitTailDeclaration_changed hsame htype] at emitted
          injection emitted with same
          injection same with same
          exact ⟨rfl, surfaceType, rfl, same.symm⟩

/-- The assignment of the temporary `_tmp_<index>` to the parameter, emitted by a buffered self tail call for one
parameter; none if the argument is the parameter itself. -/
def emitTailCopy :
    IndexedTailCallTriple →
      Except Direct.Error (Option Surface.Statement)
  | (((parameter, argument), _), index) => do
      if Direct.parameterEqualsArgument parameter argument then
        return none
      else
        let type ← Direct.ofImpureType parameter.type
        return some
          (Surface.Statement.assign
            (← Direct.parameterExpression parameter)
            (.local ("_tmp_" ++ toString index) type))

/-- If the argument is the parameter itself (`parameterEqualsArgument`), `emitTailCopy` emits no statement. -/
theorem emitTailCopy_same
    {parameter : Param .impure}
    {argument : Arg .impure}
    {surfaceArgument : Surface.Expr}
    {index : Nat}
    (hsame :
      Direct.parameterEqualsArgument parameter argument = true) :
    emitTailCopy
        (((parameter, argument), surfaceArgument), index) =
      .ok none := by
  simp only [emitTailCopy, hsame, ite_true, pure,
    Except.pure]

/-- If the argument is not the parameter itself, the parameter type translates to `surfaceType` and the parameter
emits as `surfaceParameter`, `emitTailCopy` emits the assignment of the local `_tmp_<index>` of type `surfaceType` to
`surfaceParameter`. -/
theorem emitTailCopy_changed
    {parameter : Param .impure}
    {argument : Arg .impure}
    {surfaceArgument surfaceParameter : Surface.Expr}
    {index : Nat}
    {surfaceType : Surface.CType}
    (hsame :
      Direct.parameterEqualsArgument parameter argument = false)
    (htype :
      Direct.ofImpureType parameter.type = .ok surfaceType)
    (hparameter :
      Direct.parameterExpression parameter = .ok surfaceParameter) :
    emitTailCopy
        (((parameter, argument), surfaceArgument), index) =
      .ok
        (some
          (.assign surfaceParameter
            (.local ("_tmp_" ++ toString index) surfaceType))) := by
  simp only [emitTailCopy, hsame, Bool.false_eq_true,
    ↓reduceIte, htype, hparameter, Bind.bind, Pure.pure,
    Except.bind, Except.pure]

/--
An emitted statement of `emitTailCopy` is the assignment of the local `_tmp_<index>` at the translated parameter
type to the emitted parameter, for a changed parameter.
-/
theorem emitTailCopy_some {entry : IndexedTailCallTriple} {statement : Surface.Statement}
    (emitted : emitTailCopy entry = .ok (some statement)) :
    Direct.parameterEqualsArgument entry.1.1.1 entry.1.1.2 = false ∧
      ∃ surfaceType surfaceParameter, Direct.ofImpureType entry.1.1.1.type = .ok surfaceType ∧
        Direct.parameterExpression entry.1.1.1 = .ok surfaceParameter ∧
        statement = .assign surfaceParameter (.local ("_tmp_" ++ toString entry.2) surfaceType) := by
  obtain ⟨⟨⟨parameter, argument⟩, surfaceArgument⟩, index⟩ := entry
  cases hsame : Direct.parameterEqualsArgument parameter argument with
  | true =>
      rw [emitTailCopy_same hsame] at emitted
      cases emitted
  | false =>
      cases htype : Direct.ofImpureType parameter.type with
      | error error =>
          simp only [emitTailCopy, hsame, Bool.false_eq_true, ↓reduceIte, htype,
            Bind.bind, Except.bind] at emitted
          cases emitted
      | ok surfaceType =>
          cases hparameter : Direct.parameterExpression parameter with
          | error error =>
              simp only [emitTailCopy, hsame, Bool.false_eq_true, ↓reduceIte, htype, hparameter,
                Bind.bind, Except.bind] at emitted
              cases emitted
          | ok surfaceParameter =>
              rw [emitTailCopy_changed hsame htype hparameter] at emitted
              injection emitted with same
              injection same with same
              exact ⟨rfl, surfaceType, surfaceParameter, rfl, rfl, same.symm⟩

/-- The declaration `lean_object * x = _args[index];` that unpacks one parameter of a boxed entry. -/
def emitBoxedArgumentEntry
    (context : Direct.Context)
    (entry : Param .impure × Nat) :
    Except Direct.Error Surface.Statement := do
  let (parameter, index) := entry
  return Surface.Statement.declare
    .automatic .leanObjectPointer
    (Direct.binderName parameter.binderName)
    (some (.expression
      (.subscript
        (.local "_args" (.pointer .leanObjectPointer))
        (← Direct.natLiteral context index)
        .leanObjectPointer)))

/-- The parameters of the definition of `declaration`: none for a declaration without parameters, the single
`lean_object ** _args` for a boxed entry (more than `closureMaxArgs` parameters and `boxedName`), else its non-void
parameters (`parameterToSurface`). -/
def emitDefinitionParameters
    (context : Direct.Context)
    (info : Direct.FunctionInfo)
    (declaration : Decl .impure) :
    Except Direct.Error (List Surface.Parameter) := do
  let nonvoidParameters :=
    declaration.params.toList.filter fun parameter =>
      !parameter.type.isVoid
  let boxedEntry :=
    declaration.params.size > context.closureMaxArgs &&
      info.boxedName
  if declaration.params.isEmpty then
    pure []
  else if boxedEntry then
    pure [({
      type := .pointer .leanObjectPointer
      name := some "_args"
    } : Surface.Parameter)]
  else
    nonvoidParameters.mapM Direct.parameterToSurface

/-- The statements that unpack the parameters of `declaration` at the start of its definition:
`Direct.boxedArgumentDeclarations` for a boxed entry, else none. -/
def emitDefinitionUnpack
    (context : Direct.Context)
    (boxedEntry : Bool)
    (declaration : Decl .impure) :
    Except Direct.Error (List Surface.Statement) :=
  if boxedEntry then
    Direct.boxedArgumentDeclarations context declaration
  else
    pure []

end CertiLean.EmitC.ConstructorCorrespondence
