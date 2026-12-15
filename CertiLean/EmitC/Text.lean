/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EmitC.FunctionDefinition
import CertiLean.EmitC.Text.Code

/-!
# Rendered text of the function section

The C text of function declarations, function definitions and the complete function
section, stated directly as strings, with proofs that the Surface C produced by `Direct`
renders to it. `declarationItemsFull?` gives the forward declaration of each
function: for a simple ground value the rendering of `Direct.emitGroundItems` (its text is
not restated here; `check_bridge` compares it with the real emitter's), a static value
with its `_once` cell for closed terms, and an exported or external prototype otherwise,
whose parameters collapse to one boxed argument array above the closure argument limit.
`boxedArgumentDeclarations?` gives the `_args` unpacking of a boxed entry, and
`functionDefinitionFull?` the full definition with its parameters, unpacking,
`_start:` label and body.

`declarationListFull?`, `definitionListFull?` and
`functionSectionFull?` concatenate these over the declarations of other
modules and the local declarations, and `emitFunctionSectionFull_text` shows that
the translation unit from `Direct.emitFunctionSection` renders exactly to that text.
-/

namespace CertiLean.EmitC.ConstructorCorrespondence

open Lean

open Lean.Compiler.LCNF

/-- The rendered C types of `parameters`, one string per parameter as in a prototype without parameter names; `none` if
some parameter type has no Surface-C type. -/
def unnamedParameterRenderings? :
    List (Param .impure) → Option (List String)
  | [] =>
      some []
  | parameter :: parameters => do
      let type ← resultValue?
        (Direct.ofImpureType parameter.type)
      let rest ←
        unnamedParameterRenderings? parameters
      return type.render :: rest

/-- The C declarations of `parameters`, one string per parameter giving its type and its `Direct.binderName`; `none` if
some parameter type has no Surface-C type. -/
def namedParameterRenderings? :
    List (Param .impure) → Option (List String)
  | [] =>
      some []
  | parameter :: parameters => do
      let type ← resultValue?
        (Direct.ofImpureType parameter.type)
      let rest ←
        namedParameterRenderings? parameters
      return (type.renderDeclaration
          (Direct.binderName parameter.binderName) :: rest)

/-- The parameter list text of a function's forward declaration: `lean_object**` when the kept parameters (non-`void`,
and non-erased if `info.declarationOmitsErased`) exceed `context.closureMaxArgs` and `info.boxedName` holds, else their
unnamed types joined by `, `. -/
def declarationParameterText?
    (context : Direct.Context)
    (info : Direct.FunctionInfo) : Option String := do
  let parameters :=
    info.signature.params.toList.filter fun parameter =>
      !parameter.type.isVoid &&
        (!info.declarationOmitsErased ||
          !parameter.type.isErased)
  if parameters.length > context.closureMaxArgs &&
      info.boxedName then
    return (Surface.CType.pointer
      Surface.CType.leanObjectPointer).render
  else
    let rendered ←
      unnamedParameterRenderings? parameters
    return String.intercalate ", " rendered

/-- The C text of the forward declaration of function `name`: the rendered `Direct.emitGroundItems` for a simple ground
value, a static `_once` cell and static variable for a closed term, followed by the prototype of its initializer when
the declaration is external, and otherwise an `extern` or `LEAN_EXPORT` variable
declaration when the function has no parameters, or a prototype with `declarationParameterText?` (marked `LEAN_EXPORT`
unless external); `none` if a step fails. -/
def declarationItemsFull?
    (context : Direct.Context) (name : Name) :
    Option String := do
  let info ← resultValue? (Direct.requireFunction context name)
  match info.declarationMode with
  | .simpleGround => do
      let items ← resultValue? (Direct.emitGroundItems context name info)
      return Surface.ExternalItem.renderAll items
  | .closedTerm => do
      let result ← resultValue? info.resultType
      return ("static " ++
        "lean_once_cell_t " ++
          info.declarationCName ++
          "_once = LEAN_ONCE_CELL_INITIALIZER;\n" ++
        "static " ++
          result.renderDeclaration info.declarationCName ++ ";\n" ++
        (if info.declarationIsExternal then
          result.render ++ " " ++ info.initName ++ "(void);\n"
        else ""))
  | .ordinary => do
      let result ← resultValue? info.resultType
      if info.signature.params.isEmpty then
        return ((if info.declarationIsExternal then
            "extern "
          else
            "LEAN_EXPORT ") ++
          result.renderDeclaration info.declarationCName ++ ";\n")
      else
        let parameters ←
          declarationParameterText? context info
        return ((if info.declarationIsExternal then
            ""
          else
            "LEAN_EXPORT ") ++
          result.render ++ " " ++ info.declarationCName ++
            "(" ++ parameters ++ ");\n")

/-- If mapping `parameters` to unnamed `Surface.Parameter`s succeeds with `surfaceParameters`, then
`unnamedParameterRenderings? parameters` is the list of renderings of `surfaceParameters`. -/
theorem unnamedParameterMap_text
    {parameters : List (Param .impure)}
    {surfaceParameters : List Surface.Parameter}
    (hemitted :
      parameters.mapM (fun parameter => do
        return ({
          type := ← Direct.ofImpureType parameter.type
          name := none
        } : Surface.Parameter)) =
        .ok surfaceParameters) :
    unnamedParameterRenderings? parameters =
      some (surfaceParameters.map Surface.Parameter.render) := by
  induction parameters generalizing surfaceParameters with
  | nil =>
      simp only [List.mapM_nil] at hemitted
      injection hemitted with hequal
      subst surfaceParameters
      simp [unnamedParameterRenderings?]
  | cons parameter parameters inductionHypothesis =>
      cases htype :
          Direct.ofImpureType parameter.type with
      | error error =>
          simp only [List.mapM_cons, htype] at hemitted
          cases hemitted
      | ok type =>
          cases hrest :
              parameters.mapM (fun parameter => do
                return ({
                  type := ← Direct.ofImpureType parameter.type
                  name := none
                } : Surface.Parameter)) with
          | error error =>
              simp only [List.mapM_cons, htype, hrest] at hemitted
              cases hemitted
          | ok rest =>
              simp only [List.mapM_cons, htype, hrest] at hemitted
              injection hemitted with hequal
              subst surfaceParameters
              have hrestEmitted :=
                inductionHypothesis hrest
              simp [unnamedParameterRenderings?,
                resultValue?, htype, hrestEmitted,
                Surface.Parameter.render]

/-- If `parameters.mapM Direct.parameterToSurface` succeeds with `surfaceParameters`, then
`namedParameterRenderings? parameters` is the list of renderings of `surfaceParameters`. -/
theorem namedParameterMap_text
    {parameters : List (Param .impure)}
    {surfaceParameters : List Surface.Parameter}
    (hemitted :
      parameters.mapM Direct.parameterToSurface =
        .ok surfaceParameters) :
    namedParameterRenderings? parameters =
      some (surfaceParameters.map Surface.Parameter.render) := by
  induction parameters generalizing surfaceParameters with
  | nil =>
      simp only [List.mapM_nil] at hemitted
      injection hemitted with hequal
      subst surfaceParameters
      simp [namedParameterRenderings?]
  | cons parameter parameters inductionHypothesis =>
      cases htype :
          Direct.ofImpureType parameter.type with
      | error error =>
          simp only [List.mapM_cons, Direct.parameterToSurface,
            htype] at hemitted
          cases hemitted
      | ok type =>
          cases hrest :
              parameters.mapM Direct.parameterToSurface with
          | error error =>
              simp only [List.mapM_cons, Direct.parameterToSurface,
                htype, hrest] at hemitted
              cases hemitted
          | ok rest =>
              simp only [List.mapM_cons, Direct.parameterToSurface,
                htype, hrest] at hemitted
              injection hemitted with hequal
              subst surfaceParameters
              have hrestEmitted :=
                inductionHypothesis hrest
              simp [namedParameterRenderings?,
                resultValue?, htype, hrestEmitted,
                Surface.Parameter.render]

/-- If `Direct.declarationParameters context info` succeeds with `parameters`, then `declarationParameterText?` is
`Surface.renderParameters parameters .unspecified` (empty text for no parameters). -/
theorem declarationParametersFull_text
    {context : Direct.Context}
    {info : Direct.FunctionInfo}
    {parameters : List Surface.Parameter}
    (hemitted :
      Direct.declarationParameters context info =
        .ok parameters) :
    declarationParameterText? context info =
      some
        (Surface.renderParameters parameters
          .unspecified) := by
  let filtered :=
    info.signature.params.toList.filter fun parameter =>
      !parameter.type.isVoid &&
        (!info.declarationOmitsErased ||
          !parameter.type.isErased)
  cases hboxed :
      (filtered.length > context.closureMaxArgs &&
        info.boxedName) with
  | true =>
      simp only [Direct.declarationParameters, EmitC.Utf8.Expr.bytesIsVoid_eq, EmitC.Utf8.Expr.bytesIsErased_eq,
        declarationParameterText?, filtered, hboxed,
        ite_true] at hemitted ⊢
      injection hemitted with hequal
      subst parameters
      simp [Surface.renderParameters, Surface.Parameter.render]
  | false =>
      cases hparameters :
          filtered.mapM (fun parameter => do
            return ({
              type := ← Direct.ofImpureType parameter.type
              name := none
            } : Surface.Parameter)) with
      | error error =>
          simp only [Direct.declarationParameters,
              EmitC.Utf8.Expr.bytesIsVoid_eq, EmitC.Utf8.Expr.bytesIsErased_eq, filtered, hboxed,
            Bool.false_eq_true, ↓reduceIte, hparameters]
            at hemitted
          cases hemitted
      | ok surfaceParameters =>
          simp only [Direct.declarationParameters,
              EmitC.Utf8.Expr.bytesIsVoid_eq, EmitC.Utf8.Expr.bytesIsErased_eq, filtered, hboxed,
            Bool.false_eq_true, ↓reduceIte, hparameters]
            at hemitted
          injection hemitted with hequal
          subst parameters
          have hparameter :=
            unnamedParameterMap_text hparameters
          cases surfaceParameters <;>
            simp [declarationParameterText?, filtered,
              hboxed, hparameter, Surface.renderParameters]

/-- If `Direct.emitDeclarationItems context name` succeeds with `items`, then `declarationItemsFull? context name` is
the rendering of `items`. -/
theorem emitDeclarationItemsFull_text
    {context : Direct.Context}
    {name : Name}
    {items : List Surface.ExternalItem}
    (hemitted :
      Direct.emitDeclarationItems context name = .ok items) :
    declarationItemsFull? context name =
      some (Surface.ExternalItem.renderAll items) := by
  cases hinfo : Direct.requireFunction context name with
  | error error =>
      simp only [Direct.emitDeclarationItems, hinfo, Bind.bind,
        Except.bind] at hemitted
      cases hemitted
  | ok info =>
      cases hmode : info.declarationMode with
      | simpleGround =>
          simp only [Direct.emitDeclarationItems, hinfo, hmode,
            Bind.bind, Except.bind] at hemitted
          simp [declarationItemsFull?, resultValue?, hinfo, hmode, hemitted]
      | closedTerm =>
          cases hresult : info.resultType with
          | error error =>
              simp only [Direct.emitDeclarationItems, hinfo, hmode,
                hresult, Bind.bind, Except.bind] at hemitted
              cases hemitted
          | ok result =>
              simp only [Direct.emitDeclarationItems, hinfo, hmode,
                hresult, Bind.bind, Pure.pure, Except.bind,
                Except.pure] at hemitted
              injection hemitted with hequal
              subst items
              cases hexternal : info.declarationIsExternal <;>
                simp [declarationItemsFull?, resultValue?,
                  hinfo, hmode, hresult, hexternal,
                  Surface.ExternalItem.renderAll,
                  Surface.ExternalItem.render,
                  Surface.GlobalDefinition.render,
                  Surface.FunctionDeclaration.render,
                  Surface.renderParameters,
                  Surface.Initializer.render,
                  Surface.Expr.render, Surface.Linkage.render,
                  Surface.CType.renderDeclaration,
                  Surface.CType.render, String.append_assoc] <;>
                rw [show "static lean_once_cell_t " =
                  "static " ++ "lean_once_cell_t " by rfl] <;>
                rw [show
                  "_once = LEAN_ONCE_CELL_INITIALIZER;\nstatic " =
                    "_once = LEAN_ONCE_CELL_INITIALIZER;\n" ++
                      "static " by rfl] <;>
                simp only [String.append_assoc]
      | ordinary =>
          cases hresult : info.resultType with
          | error error =>
              simp only [Direct.emitDeclarationItems, hinfo, hmode,
                hresult, Bind.bind, Except.bind] at hemitted
              cases hemitted
          | ok result =>
              cases hempty : info.signature.params.isEmpty with
              | true =>
                  simp only [Direct.emitDeclarationItems, hinfo,
                    hmode, hresult, hempty, ite_true, Bind.bind,
                    Pure.pure, Except.bind, Except.pure] at hemitted
                  injection hemitted with hequal
                  subst items
                  have hparamsEmpty :
                      info.signature.params = #[] :=
                    Array.isEmpty_iff.mp hempty
                  cases hexternal :
                      info.declarationIsExternal <;>
                    simp [declarationItemsFull?,
                      resultValue?, hinfo, hmode, hresult,
                      hparamsEmpty, hexternal,
                      Surface.ExternalItem.renderAll,
                      Surface.ExternalItem.render,
                      Surface.GlobalDefinition.render,
                      Surface.Linkage.render, String.append_assoc]
              | false =>
                  cases hparameters :
                      Direct.declarationParameters context info with
                  | error error =>
                      simp only [Direct.emitDeclarationItems, hinfo,
                        hmode, hresult, hempty,
                        Bool.false_eq_true, ↓reduceIte, hparameters,
                        Bind.bind, Except.bind] at hemitted
                      cases hemitted
                  | ok parameters =>
                      simp only [Direct.emitDeclarationItems, hinfo,
                        hmode, hresult, hempty,
                        Bool.false_eq_true, ↓reduceIte, hparameters,
                        Bind.bind, Pure.pure, Except.bind,
                        Except.pure] at hemitted
                      injection hemitted with hequal
                      subst items
                      have hparameter :=
                        declarationParametersFull_text
                          hparameters
                      have hparamsNonempty :
                          info.signature.params ≠ #[] := by
                        intro hparamsEmpty
                        have hparamsEmptyBoolean :
                            info.signature.params.isEmpty = true :=
                          Array.isEmpty_iff.mpr hparamsEmpty
                        rw [hparamsEmptyBoolean] at hempty
                        cases hempty
                      cases hexternal :
                          info.declarationIsExternal <;>
                        simp [declarationItemsFull?,
                          resultValue?, hinfo, hmode, hresult,
                          hparamsNonempty, hexternal,
                          hparameter,
                          Surface.ExternalItem.renderAll,
                          Surface.ExternalItem.render,
                          Surface.FunctionDeclaration.render,
                          Surface.Linkage.render, String.append_assoc]

/-- The C text unpacking the indexed parameters `entries` from the boxed argument array, one line
`lean_object* x = _args[i];` per entry; `none` if some index has no `Direct.natLiteral`. -/
def boxedArgumentEntries?
    (context : Direct.Context) :
    List (Param .impure × Nat) → Option String
  | [] =>
      some ""
  | (parameter, index) :: entries => do
      let _ ← resultValue? (Direct.natLiteral context index)
      let rest ←
        boxedArgumentEntries? context entries
      return "lean_object* " ++
        Direct.binderName parameter.binderName ++
        " = _args[" ++ toString index ++ "];\n" ++ rest

/-- The `_args` unpacking text of all parameters of `declaration`, indexed from 0, by `boxedArgumentEntries?`; `none` if
some parameter has a `void` type. -/
def boxedArgumentDeclarations?
    (context : Direct.Context) (declaration : Decl .impure) :
    Option String :=
  if declaration.params.any
      (fun parameter => parameter.type.isVoid) then
    none
  else
    boxedArgumentEntries? context
      declaration.params.toList.zipIdx

/-- If `emitBoxedArgumentEntry` succeeds on all of `entries` with `statements`, then
`boxedArgumentEntries? context entries` is the rendering of `statements`. -/
theorem boxedArgumentEntries_text
    {context : Direct.Context}
    {entries : List (Param .impure × Nat)}
    {statements : List Surface.Statement}
    (hemitted :
      entries.mapM (emitBoxedArgumentEntry context) =
        .ok statements) :
    boxedArgumentEntries? context entries =
      some (Surface.Statement.renderAll statements) := by
  induction entries generalizing statements with
  | nil =>
      simp only [List.mapM_nil] at hemitted
      injection hemitted with hequal
      subst statements
      simp [boxedArgumentEntries?,
        Surface.Statement.renderAll]
  | cons entry entries inductionHypothesis =>
      rcases entry with ⟨parameter, index⟩
      cases hliteral :
          Direct.natLiteral context index with
      | error error =>
          simp only [List.mapM_cons, emitBoxedArgumentEntry,
            hliteral, Bind.bind, Except.bind] at hemitted
          cases hemitted
      | ok literal =>
          cases hrest :
              entries.mapM (emitBoxedArgumentEntry context) with
          | error error =>
              simp only [List.mapM_cons, emitBoxedArgumentEntry,
                hliteral, hrest,
                Bind.bind, Pure.pure, Except.bind,
                Except.pure] at hemitted
              cases hemitted
          | ok rest =>
              simp only [List.mapM_cons, emitBoxedArgumentEntry,
                hliteral, hrest,
                Bind.bind, Pure.pure, Except.bind,
                Except.pure] at hemitted
              injection hemitted with hequal
              subst statements
              have hliteralRender :=
                Correspondence.integerLiteral_render hliteral
              have hrestEmitted :=
                inductionHypothesis hrest
              simp [boxedArgumentEntries?,
                resultValue?, hliteral, hrestEmitted,
                Surface.Statement.renderAll,
                Surface.StorageClass.render,
                Surface.CType.renderDeclaration,
                Surface.CType.leanObjectPointer,
                Surface.CType.render,
                Surface.Initializer.render,
                Surface.Expr.render,
                Surface.IntegerSuffix.render, hliteralRender,
                String.append_assoc]
              rw [show " = _args[" =
                " = " ++ "_args[" by rfl]
              simp only [String.append_assoc]

/-- If `Direct.boxedArgumentDeclarations context declaration` succeeds with `statements`, then
`boxedArgumentDeclarations? context declaration` is the rendering of `statements`. -/
theorem boxedArgumentDeclarations_text
    {context : Direct.Context}
    {declaration : Decl .impure}
    {statements : List Surface.Statement}
    (hemitted :
      Direct.boxedArgumentDeclarations context declaration =
        .ok statements) :
    boxedArgumentDeclarations? context declaration =
      some (Surface.Statement.renderAll statements) := by
  cases hvoid :
      declaration.params.any
        (fun parameter => parameter.type.isVoid) with
  | true =>
      simp only [Direct.boxedArgumentDeclarations, EmitC.Utf8.Expr.bytesIsVoid_eq, hvoid, ite_true,
        Bind.bind, Except.bind] at hemitted
      cases hemitted
  | false =>
      simp only [Direct.boxedArgumentDeclarations, EmitC.Utf8.Expr.bytesIsVoid_eq, hvoid,
        Bool.false_eq_true, ↓reduceIte] at hemitted
      change
        declaration.params.toList.zipIdx.mapM
            (emitBoxedArgumentEntry context) =
          .ok statements
        at hemitted
      have hentries :=
        boxedArgumentEntries_text hemitted
      simp [boxedArgumentDeclarations?, hvoid,
        hentries]

/-- The parameter list text of a function definition: `void` when `declaration` has no parameters, `lean_object** _args`
when it has more than `context.closureMaxArgs` parameters and `info.boxedName` holds, else its named non-`void`
parameters joined by `, `. -/
def functionParameterText?
    (context : Direct.Context)
    (info : Direct.FunctionInfo)
    (declaration : Decl .impure) : Option String := do
  let nonvoidParameters :=
    declaration.params.toList.filter fun parameter =>
      !parameter.type.isVoid
  let boxedEntry :=
    declaration.params.size > context.closureMaxArgs &&
      info.boxedName
  if declaration.params.isEmpty then
    return "void"
  else if boxedEntry then
    return "lean_object** _args"
  else
    let rendered ←
      namedParameterRenderings? nonvoidParameters
    return String.intercalate ", " rendered

/-- If `emitDefinitionParameters context info declaration` succeeds with `parameters`, then `functionParameterText?` is
their `Surface.renderParameters` text, in the `.void` style when `declaration` has no parameters and `.unspecified`
otherwise. -/
theorem definitionParameters_text
    {context : Direct.Context}
    {info : Direct.FunctionInfo}
    {declaration : Decl .impure}
    {parameters : List Surface.Parameter}
    (hemitted :
      emitDefinitionParameters context info declaration =
        .ok parameters) :
    functionParameterText?
        context info declaration =
      some
        (Surface.renderParameters parameters
          (if declaration.params.isEmpty then
            .void
          else
            .unspecified)) := by
  let nonvoidParameters :=
    declaration.params.toList.filter fun parameter =>
      !parameter.type.isVoid
  let boxedEntry :=
    declaration.params.size > context.closureMaxArgs &&
      info.boxedName
  cases hempty : declaration.params.isEmpty with
  | true =>
      simp only [emitDefinitionParameters,
        functionParameterText?, hempty, ite_true, Pure.pure,
        Except.pure] at hemitted ⊢
      injection hemitted with hequal
      subst parameters
      simp [Surface.renderParameters]
  | false =>
      cases hboxed : boxedEntry with
      | true =>
          simp only [emitDefinitionParameters,
            functionParameterText?,
            boxedEntry, hempty,
            Bool.false_eq_true, ↓reduceIte, hboxed,
            Pure.pure, Except.pure]
            at hemitted ⊢
          injection hemitted with hequal
          subst parameters
          simp [Surface.renderParameters,
            Surface.Parameter.render,
            Surface.CType.leanObjectPointer,
            Surface.CType.renderDeclaration,
            Surface.CType.render]
      | false =>
          simp only [emitDefinitionParameters,
            boxedEntry, hempty,
            Bool.false_eq_true, ↓reduceIte, hboxed]
            at hemitted
          have hparameter :=
            namedParameterMap_text hemitted
          cases parameters <;>
            simp [functionParameterText?,
              boxedEntry, hempty, hboxed,
              hparameter, Surface.renderParameters]

/-- The argument unpacking text at the start of a function body: `boxedArgumentDeclarations?` when `boxedEntry` holds,
else the empty string. -/
def functionUnpackText?
    (context : Direct.Context)
    (boxedEntry : Bool)
    (declaration : Decl .impure) : Option String :=
  if boxedEntry then
    boxedArgumentDeclarations? context declaration
  else
    some ""

/-- If `emitDefinitionUnpack context boxedEntry declaration` succeeds with `statements`, then `functionUnpackText?` is
the rendering of `statements`. -/
theorem definitionUnpack_text
    {context : Direct.Context}
    {boxedEntry : Bool}
    {declaration : Decl .impure}
    {statements : List Surface.Statement}
    (hemitted :
      emitDefinitionUnpack context boxedEntry declaration =
        .ok statements) :
    functionUnpackText?
        context boxedEntry declaration =
      some (Surface.Statement.renderAll statements) := by
  cases hboxed : boxedEntry with
  | true =>
      simp only [emitDefinitionUnpack, hboxed, ite_true]
        at hemitted
      have hproduction :=
        boxedArgumentDeclarations_text hemitted
      simp [functionUnpackText?, hproduction]
  | false =>
      simp only [emitDefinitionUnpack, hboxed,
        Bool.false_eq_true, ↓reduceIte, Pure.pure,
        Except.pure] at hemitted
      injection hemitted with hequal
      subst statements
      simp [functionUnpackText?,
        Surface.Statement.renderAll]

/-- The C text of the definition of `declaration`: `some none` for a function with an init attribute, a simple ground
value or an `extern` value, and otherwise `some` of its text: `static` and `initName` without parameters (else
`LEAN_EXPORT` and `cName`), the result type, `functionParameterText?`, `functionUnpackText?`, the `_start:` label and
the `codeFull?` body; `none` if a step fails. -/
def functionDefinitionFull?
    (baseContext : Direct.Context)
    (declaration : Decl .impure) :
    Option (Option String) := do
  let info ←
    resultValue?
      (Direct.requireFunction baseContext declaration.name)
  if info.hasInitAttribute ||
      info.declarationMode = .simpleGround then
    return none
  else
    match declaration.value with
    | .extern _ =>
        return none
    | .code code => do
        let context := {
          baseContext with
          currentFunction := declaration.name
          currentParameters := declaration.params
        }
        let result ←
          resultValue? (Direct.ofImpureType declaration.type)
        let boxedEntry :=
          declaration.params.size > context.closureMaxArgs &&
            info.boxedName
        let parameters ←
          functionParameterText?
            context info declaration
        let unpack ←
          functionUnpackText?
            context boxedEntry declaration
        let body ← codeFull? context code
        return some (
          (if declaration.params.isEmpty then
            "static "
          else
            "LEAN_EXPORT ") ++
          result.render ++ " " ++
          (if declaration.params.isEmpty then
            info.initName
          else
            info.cName) ++
          "(" ++ parameters ++ "){\n" ++
          unpack ++ "_start:\n" ++ body ++ "}\n")

/-- If `Direct.emitFunctionDefinition baseContext declaration` succeeds with `definition`, then
`functionDefinitionFull?` is `some (definition.map Surface.FunctionDefinition.render)`. -/
theorem emitFunctionDefinitionFull_text
    {baseContext : Direct.Context}
    {declaration : Decl .impure}
    {definition : Option Surface.FunctionDefinition}
    (hemitted :
      Direct.emitFunctionDefinition baseContext declaration =
        .ok definition) :
    functionDefinitionFull?
        baseContext declaration =
      some (definition.map Surface.FunctionDefinition.render) := by
  cases hinfo :
      Direct.requireFunction baseContext declaration.name with
  | error error =>
      simp only [Direct.emitFunctionDefinition, hinfo,
        Bind.bind, Except.bind] at hemitted
      cases hemitted
  | ok info =>
      by_cases hskip :
          info.hasInitAttribute ||
            info.declarationMode = .simpleGround
      · simp only [Direct.emitFunctionDefinition, EmitC.Utf8.Expr.bytesIsVoid_eq, hinfo, hskip,
          ite_true, Bind.bind, Pure.pure, Except.bind,
          Except.pure] at hemitted
        injection hemitted with hequal
        subst definition
        unfold functionDefinitionFull?
        rw [hinfo]
        simp only [resultValue?, Bind.bind, Option.bind,
          hskip, ite_true, Pure.pure, Option.map]
      · cases hvalue : declaration.value with
        | extern externAttrData =>
            simp only [Direct.emitFunctionDefinition, hinfo,
              hskip, Bool.false_eq_true, ↓reduceIte, hvalue,
              Bind.bind, Pure.pure, Except.bind,
              Except.pure] at hemitted
            injection hemitted with hequal
            subst definition
            simp [functionDefinitionFull?,
              resultValue?, hinfo, hvalue]
        | code code =>
            let context : Direct.Context := {
              baseContext with
              currentFunction := declaration.name
              currentParameters := declaration.params
            }
            let boxedEntry :=
              declaration.params.size >
                  context.closureMaxArgs &&
                info.boxedName
            obtain ⟨result, parameters, unpack, codeStatement, hresult,
              hparameters, hunpack, hcode, rfl⟩ :=
              SemanticBridge.emitFunctionDefinition_components
                hinfo hskip hvalue hemitted
            change
              emitDefinitionParameters context info declaration =
                .ok parameters at hparameters
            change
              emitDefinitionUnpack context boxedEntry declaration =
                .ok unpack at hunpack
            change Direct.emitCode context code = .ok codeStatement
              at hcode
            have hinitFalse :
                info.hasInitAttribute = false := by
              cases hinit : info.hasInitAttribute with
              | false =>
                  rfl
              | true =>
                  exact False.elim (hskip (by simp [hinit]))
            have hmodeNot :
                info.declarationMode ≠ .simpleGround := by
              intro hmode
              exact hskip (by simp [hmode])
            have hparametersEmitted :=
              definitionParameters_text hparameters
            have hunpackEmitted :=
              definitionUnpack_text hunpack
            have hcodeEmitted :=
              emitCodeFull_text hcode
            cases hempty : declaration.params.isEmpty <;>
              simp [functionDefinitionFull?,
                resultValue?, hinfo, hinitFalse, hmodeNot,
                hvalue, hresult, context, boxedEntry,
                hempty, hparametersEmitted,
                hunpackEmitted, hcodeEmitted,
                Surface.FunctionDefinition.render,
                Surface.Linkage.render,
                statement_renderAll_append,
                Surface.Statement.renderAll,
                Surface.Statement.render,
                String.append_assoc]

/-- `Surface.ExternalItem.renderAll` of `left ++ right` is the rendering of `left` followed by that of `right`. -/
theorem externalItem_renderAll_append
    (left right : List Surface.ExternalItem) :
    Surface.ExternalItem.renderAll (left ++ right) =
      Surface.ExternalItem.renderAll left ++
        Surface.ExternalItem.renderAll right := by
  induction left with
  | nil =>
      simp [Surface.ExternalItem.renderAll]
  | cons item items ih =>
      simp [Surface.ExternalItem.renderAll, ih,
        String.append_assoc]

/-- The concatenated `declarationItemsFull?` text of the given function names, in order; `none` if one of them fails. -/
def declarationListFull?
    (context : Direct.Context) :
    List Name → Option String
  | [] =>
      some ""
  | name :: names => do
      let item ←
        declarationItemsFull? context name
      let rest ←
        declarationListFull? context names
      return item ++ rest

/-- If `Direct.emitDeclarationList context names` succeeds with `items`, then `declarationListFull? context names` is
the rendering of `items`. -/
theorem emitDeclarationListFull_text
    {context : Direct.Context}
    {names : List Name}
    {items : List Surface.ExternalItem}
    (hemitted :
      Direct.emitDeclarationList context names = .ok items) :
    declarationListFull? context names =
      some (Surface.ExternalItem.renderAll items) := by
  induction names generalizing items with
  | nil =>
      simp only [Direct.emitDeclarationList, Pure.pure,
        Except.pure] at hemitted
      injection hemitted with hequal
      subst items
      simp [declarationListFull?,
        Surface.ExternalItem.renderAll]
  | cons name names ih =>
      cases hitem :
          Direct.emitDeclarationItems context name with
      | error error =>
          simp only [Direct.emitDeclarationList, hitem,
            Bind.bind, Except.bind] at hemitted
          cases hemitted
      | ok item =>
          cases hrest :
              Direct.emitDeclarationList context names with
          | error error =>
              simp only [Direct.emitDeclarationList, hitem,
                hrest, Bind.bind, Except.bind] at hemitted
              cases hemitted
          | ok rest =>
              simp only [Direct.emitDeclarationList, hitem,
                hrest, Bind.bind, Pure.pure, Except.bind,
                Except.pure] at hemitted
              injection hemitted with hequal
              subst items
              have hitemEmitted :=
                emitDeclarationItemsFull_text hitem
              have hrestEmitted := ih hrest
              simp [declarationListFull?,
                hitemEmitted, hrestEmitted,
                externalItem_renderAll_append]

/-- The concatenated `functionDefinitionFull?` text of the given declarations, in order, with nothing for a declaration
without a definition; `none` if one of them fails. -/
def definitionListFull?
    (context : Direct.Context) :
    List (Decl .impure) → Option String
  | [] =>
      some ""
  | declaration :: declarations => do
      let definition ←
        functionDefinitionFull? context declaration
      let rest ←
        definitionListFull? context declarations
      return (
        (match definition with
        | some text => text
        | none => "") ++ rest)

/-- If `Direct.emitDefinitionList context declarations` succeeds with `items`, then
`definitionListFull? context declarations` is the rendering of `items`. -/
theorem emitDefinitionListFull_text
    {context : Direct.Context}
    {declarations : List (Decl .impure)}
    {items : List Surface.ExternalItem}
    (hemitted :
      Direct.emitDefinitionList context declarations = .ok items) :
    definitionListFull? context declarations =
      some (Surface.ExternalItem.renderAll items) := by
  induction declarations generalizing items with
  | nil =>
      simp only [Direct.emitDefinitionList, Pure.pure,
        Except.pure] at hemitted
      injection hemitted with hequal
      subst items
      simp [definitionListFull?,
        Surface.ExternalItem.renderAll]
  | cons declaration declarations ih =>
      cases hdefinition :
          Direct.emitFunctionDefinition context declaration with
      | error error =>
          simp only [Direct.emitDefinitionList, hdefinition,
            Bind.bind, Except.bind] at hemitted
          cases hemitted
      | ok definition =>
          cases hrest :
              Direct.emitDefinitionList context declarations with
          | error error =>
              cases definition <;>
                simp only [Direct.emitDefinitionList, hdefinition,
                  hrest, Bind.bind, Pure.pure, Except.bind,
                  Except.pure] at hemitted <;>
                cases hemitted
          | ok rest =>
              have hdefinitionEmitted :=
                emitFunctionDefinitionFull_text hdefinition
              have hrestEmitted := ih hrest
              cases definition with
              | none =>
                  simp only [Direct.emitDefinitionList, hdefinition,
                    hrest, Bind.bind, Pure.pure, Except.bind,
                    Except.pure] at hemitted
                  injection hemitted with hequal
                  subst items
                  simp [definitionListFull?,
                    hdefinitionEmitted, hrestEmitted]
              | some definition =>
                  simp only [Direct.emitDefinitionList, hdefinition,
                    hrest, Bind.bind, Pure.pure, Except.bind,
                    Except.pure] at hemitted
                  injection hemitted with hequal
                  subst items
                  simp [definitionListFull?,
                    hdefinitionEmitted, hrestEmitted,
                    Surface.ExternalItem.renderAll,
                    Surface.ExternalItem.render]

/-- The C text of the function section: the `declarationListFull?` text of `otherModuleNames` followed by the names of
`localDeclarations`, then the `definitionListFull?` text of `localDeclarations`. -/
def functionSectionFull?
    (context : Direct.Context)
    (otherModuleNames : List Name)
    (localDeclarations : List (Decl .impure)) :
    Option String := do
  let localNames := localDeclarations.map (·.name)
  let declarations ←
    declarationListFull?
      context (otherModuleNames ++ localNames)
  let definitions ←
    definitionListFull? context localDeclarations
  return declarations ++ definitions

/-- If `Direct.emitFunctionSection context otherModuleNames localDeclarations` succeeds with `unit`, then
`functionSectionFull?` on the same arguments is `unit.render`. -/
theorem emitFunctionSectionFull_text
    {context : Direct.Context}
    {otherModuleNames : List Name}
    {localDeclarations : List (Decl .impure)}
    {unit : Surface.TranslationUnit}
    (hemitted :
      Direct.emitFunctionSection context otherModuleNames
          localDeclarations =
        .ok unit) :
    functionSectionFull?
        context otherModuleNames localDeclarations =
      some unit.render := by
  let localNames := localDeclarations.map (·.name)
  cases hdeclarations :
      Direct.emitDeclarationList context
        (otherModuleNames ++ localNames) with
  | error error =>
      simp only [Direct.emitFunctionSection, localNames,
        hdeclarations, Bind.bind, Except.bind] at hemitted
      cases hemitted
  | ok declarations =>
      cases hdefinitions :
          Direct.emitDefinitionList context localDeclarations with
      | error error =>
          simp only [Direct.emitFunctionSection, localNames,
            hdeclarations, hdefinitions, Bind.bind,
            Except.bind] at hemitted
          cases hemitted
      | ok definitions =>
          simp only [Direct.emitFunctionSection, localNames,
            hdeclarations, hdefinitions, Bind.bind, Pure.pure,
            Except.bind, Except.pure] at hemitted
          injection hemitted with hequal
          subst unit
          have hdeclarationsEmitted :=
            emitDeclarationListFull_text hdeclarations
          have hdefinitionsEmitted :=
            emitDefinitionListFull_text hdefinitions
          simp [functionSectionFull?, localNames,
            hdeclarationsEmitted, hdefinitionsEmitted,
            Surface.TranslationUnit.render,
            externalItem_renderAll_append]

end CertiLean.EmitC.ConstructorCorrespondence
