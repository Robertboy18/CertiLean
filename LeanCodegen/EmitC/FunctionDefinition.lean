/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EmitC.Direct
import LeanCodegen.Tactic.LoweringCases

/-!
# Inversion of the function-definition emitter

`emitFunctionDefinition_components` inverts a successful
`Direct.emitFunctionDefinition` of an active function with code: the result type,
the parameters, the boxed-argument unpacking and the code body are emitted, and the
definition is assembled from them with the linkage, name and empty-parameter style
fixed by the parameter count. The facts about an emitted definition (its result
type, parameters and body, the rendered text, the names it declares) are proved
from this one inversion.
-/

namespace LeanCodegen.EmitC.SemanticBridge

open Lean

open Lean.Compiler.LCNF

/--
A successful emission of an active function with code (no `[init]` attribute,
not a simple ground value) returns the definition built from the emitted result
type, parameters, boxed-argument unpacking and code body: internal with the
initializer name and a `void` parameter list for a function without parameters,
exported with the C name otherwise, and the body is the unpacking followed by the
label `_start` around the code.
-/
theorem emitFunctionDefinition_components
    {baseContext : Direct.Context}
    {declaration : Decl .impure}
    {definition : Option Surface.FunctionDefinition}
    {info : Direct.FunctionInfo}
    {code : Code .impure}
    (hinfo :
      Direct.requireFunction baseContext declaration.name =
        .ok info)
    (hactive :
      ¬(info.hasInitAttribute ||
        info.declarationMode = .simpleGround))
    (hvalue :
      declaration.value = .code code)
    (hemission :
      Direct.emitFunctionDefinition baseContext declaration =
        .ok definition) :
    let context : Direct.Context := {
      baseContext with
      currentFunction := declaration.name
      currentParameters := declaration.params
    }
    let boxedEntry :=
      declaration.params.size > context.closureMaxArgs &&
        info.boxedName
    ∃ result parameters unpack codeStatement,
      Direct.ofImpureType declaration.type = .ok result ∧
      ConstructorCorrespondence.emitDefinitionParameters
          context info declaration =
        .ok parameters ∧
      ConstructorCorrespondence.emitDefinitionUnpack
          context boxedEntry declaration =
        .ok unpack ∧
      Direct.emitCode context code = .ok codeStatement ∧
      definition = some {
        linkage :=
          if declaration.params.isEmpty then .internal else .exported
        result := result
        name :=
          if declaration.params.isEmpty then info.initName else info.cName
        parameters := parameters
        emptyParameterStyle :=
          if declaration.params.isEmpty then .void else .unspecified
        body := unpack ++ [.label "_start" [codeStatement]]
      } := by
  intro context boxedEntry
  have hinitFalse :
      info.hasInitAttribute = false := by
    cases hinit : info.hasInitAttribute with
    | false =>
        rfl
    | true =>
        exact False.elim (hactive (by simp [hinit]))
  have hmodeNot :
      info.declarationMode ≠ .simpleGround := by
    intro hmode
    exact hactive (by simp [hmode])
  cases hresult :
      Direct.ofImpureType declaration.type with
  | error error =>
      simp only [Direct.emitFunctionDefinition, hinfo,
        hinitFalse, hmodeNot, hvalue, hresult,
        Bind.bind, Except.bind] at hemission
      cases hemission
  | ok result =>
      have hnormalized :
          (do
            let parameters ←
              ConstructorCorrespondence.emitDefinitionParameters
                context info declaration
            let unpack ←
              ConstructorCorrespondence.emitDefinitionUnpack
                context boxedEntry declaration
            let codeStatement ←
              Direct.emitCode context code
            return some ({
              linkage :=
                if declaration.params.isEmpty then
                  .internal
                else
                  .exported
              result := result
              name :=
                if declaration.params.isEmpty then
                  info.initName
                else
                  info.cName
              parameters := parameters
              emptyParameterStyle :=
                if declaration.params.isEmpty then
                  .void
                else
                  .unspecified
              body :=
                unpack ++
                  [Surface.Statement.label
                    "_start" [codeStatement]]
            } : Surface.FunctionDefinition)) =
              .ok definition := by
        cases hempty : declaration.params.isEmpty <;>
          cases hboxed : boxedEntry <;>
          simpa [Direct.emitFunctionDefinition, EmitC.Utf8.Expr.bytesIsVoid_eq,
            ConstructorCorrespondence.emitDefinitionParameters,
            ConstructorCorrespondence.emitDefinitionUnpack,
            hinfo, hinitFalse, hmodeNot, hvalue, hresult,
            context, boxedEntry, hempty, hboxed, Bind.bind,
            Pure.pure, Except.bind, Except.pure] using hemission
      lowering_cases hnormalized with parameters unpack codeStatement
      subst hnormalized
      exact ⟨result, parameters, unpack, codeStatement, rfl, hparameters,
        hunpack, hcodeStatement, rfl⟩

end LeanCodegen.EmitC.SemanticBridge
