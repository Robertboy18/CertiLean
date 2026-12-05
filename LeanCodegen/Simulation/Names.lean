/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EmitC.Names
import LeanCodegen.ToClight.Call.Closure

/-!
# Runtime names are never shadowed

For each runtime helper a generated call uses, whole-function separation: no
generated local of the calling function has the helper's identifier, so the call
resolves to the global. One section per helper family.
-/

/-!
## Whole-function name separation for ownership calls

This module lifts the recursive emitter name theorem to an exact
emitted function. It covers ordinary parameters, the boxed `_args` entry,
boxed argument-unpack declarations, the generated code body, and the checked
Clight parameter and automatic-variable lists.
-/

namespace LeanCodegen.EmitC.OwnershipIncrementFunctionNames

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC.SemanticBridge
open OwnershipIncrement
open OwnershipIncrementNames
open OwnershipIncrementGeneratedNames

/-- Every emitted parameter name differs from one selected source name. -/
def ParameterNamesAvoid
    (selectedName : String)
    (parameters : List Surface.Parameter) : Prop :=
  ∀ parameter ∈ parameters,
    parameter.name ≠ some selectedName

/--
The whole-function emitter adds one reserved boxed-entry name beyond the three
name families used by recursive code emission.
-/
structure GeneratedFunctionNameSeparation
    (selectedName : String) : Prop extends
    GeneratedNameSeparation selectedName where
  boxedArguments_ne :
    "_args" ≠ selectedName

/-- A successful statement map preserves declaration-name separation. -/
theorem mapM_declaredNamesAvoid
    {emit : α → Direct.EmitResult Surface.Statement}
    {selectedName : String}
    (inputs : List α)
    (safe :
      ∀ input statement,
        emit input = .ok statement →
          DeclaredNamesAvoidStatement selectedName statement)
    {statements : List Surface.Statement}
    (emitted : inputs.mapM emit = .ok statements) :
    DeclaredNamesAvoidStatements selectedName statements := by
  induction inputs generalizing statements with
  | nil =>
      simp only [List.mapM_nil] at emitted
      injection emitted with statements_eq
      subst statements
      exact .nil
  | cons input inputs inductionHypothesis =>
      cases headEmission : emit input with
      | error error =>
          simp only [List.mapM_cons, headEmission] at emitted
          cases emitted
      | ok statement =>
          cases tailEmission : inputs.mapM emit with
          | error error =>
              simp only [List.mapM_cons, headEmission, tailEmission]
                at emitted
              cases emitted
          | ok tail =>
              have headSafe := safe input statement headEmission
              have tailSafe := inductionHypothesis tailEmission
              simp only [List.mapM_cons, headEmission, tailEmission]
                at emitted
              injection emitted with statements_eq
              subst statements
              exact .cons headSafe tailSafe

/-- Every successful named-parameter map uses generated binder names. -/
theorem namedParameterMap_parameterNamesAvoid
    {parameters : List (Param .impure)}
    {surfaceParameters : List Surface.Parameter}
    {selectedName : String}
    (binder_ne :
      ∀ name, Direct.binderName name ≠ selectedName)
    (emitted :
      parameters.mapM Direct.parameterToSurface =
        .ok surfaceParameters) :
    ParameterNamesAvoid selectedName surfaceParameters := by
  induction parameters generalizing surfaceParameters with
  | nil =>
      simp only [List.mapM_nil] at emitted
      injection emitted with parameters_eq
      subst surfaceParameters
      intro parameter member
      simp at member
  | cons parameter parameters inductionHypothesis =>
      cases typeEmission :
          Direct.ofImpureType parameter.type with
      | error error =>
          simp only [List.mapM_cons, Direct.parameterToSurface,
            typeEmission] at emitted
          cases emitted
      | ok type =>
          cases restEmission :
              parameters.mapM Direct.parameterToSurface with
          | error error =>
              simp only [List.mapM_cons, Direct.parameterToSurface,
                typeEmission, restEmission] at emitted
              cases emitted
          | ok rest =>
              have restSafe := inductionHypothesis restEmission
              simp only [List.mapM_cons, Direct.parameterToSurface,
                typeEmission, restEmission] at emitted
              injection emitted with parameters_eq
              subst surfaceParameters
              intro emittedParameter member
              simp only [List.mem_cons] at member
              rcases member with member | member
              · cases member
                intro equality
                exact
                  binder_ne parameter.binderName
                    (Option.some.inj equality)
              · exact restSafe emittedParameter member

/-- Function-parameter emission avoids the selected source name. -/
theorem emitDefinitionParameters_parameterNamesAvoid
    {context : Direct.Context}
    {info : Direct.FunctionInfo}
    {declaration : Decl .impure}
    {parameters : List Surface.Parameter}
    {selectedName : String}
    (separation : GeneratedFunctionNameSeparation selectedName)
    (emitted :
      ConstructorCorrespondence.emitDefinitionParameters
          context info declaration =
        .ok parameters) :
    ParameterNamesAvoid selectedName parameters := by
  let nonvoidParameters :=
    declaration.params.toList.filter fun parameter =>
      !parameter.type.isVoid
  let boxedEntry :=
    declaration.params.size > context.closureMaxArgs &&
      info.boxedName
  cases empty : declaration.params.isEmpty with
  | true =>
      simp only [ConstructorCorrespondence.emitDefinitionParameters,
        empty, ite_true, Pure.pure, Except.pure] at emitted
      injection emitted with parameters_eq
      subst parameters
      intro parameter member
      simp at member
  | false =>
      cases boxed : boxedEntry with
      | true =>
          simp only [ConstructorCorrespondence.emitDefinitionParameters,
            boxedEntry, empty,
            Bool.false_eq_true, ↓reduceIte, boxed,
            Pure.pure, Except.pure] at emitted
          injection emitted with parameters_eq
          subst parameters
          intro parameter member
          simp only [List.mem_cons, List.not_mem_nil, or_false] at member
          cases member
          intro equality
          exact separation.boxedArguments_ne (Option.some.inj equality)
      | false =>
          simp only [ConstructorCorrespondence.emitDefinitionParameters,
            boxedEntry, empty,
            Bool.false_eq_true, ↓reduceIte, boxed] at emitted
          exact
            namedParameterMap_parameterNamesAvoid
              separation.binder_ne emitted

/-- Boxed argument-unpack declarations use only generated binder names. -/
theorem boxedArgumentDeclarations_declaredNamesAvoid
    {context : Direct.Context}
    {declaration : Decl .impure}
    {statements : List Surface.Statement}
    {selectedName : String}
    (binder_ne :
      ∀ name, Direct.binderName name ≠ selectedName)
    (emitted :
      Direct.boxedArgumentDeclarations context declaration =
        .ok statements) :
    DeclaredNamesAvoidStatements selectedName statements := by
  cases void :
      declaration.params.any
        (fun parameter => parameter.type.isVoid) with
  | true =>
      simp only [Direct.boxedArgumentDeclarations, EmitC.Utf8.Expr.bytesIsVoid_eq, void, ite_true,
        Bind.bind, Except.bind] at emitted
      cases emitted
  | false =>
      simp only [Direct.boxedArgumentDeclarations, EmitC.Utf8.Expr.bytesIsVoid_eq, void,
        Bool.false_eq_true, ↓reduceIte] at emitted
      change
        declaration.params.toList.zipIdx.mapM
            (ConstructorCorrespondence.emitBoxedArgumentEntry context) =
          .ok statements
        at emitted
      refine mapM_declaredNamesAvoid
        declaration.params.toList.zipIdx ?_ emitted
      intro entry statement statementEmission
      rcases entry with ⟨parameter, index⟩
      cases literalEmission : Direct.natLiteral context index with
      | error error =>
          simp only [ConstructorCorrespondence.emitBoxedArgumentEntry,
            literalEmission] at statementEmission
          cases statementEmission
      | ok literal =>
          simp only [ConstructorCorrespondence.emitBoxedArgumentEntry,
            literalEmission] at statementEmission
          injection statementEmission with statement_eq
          subst statement
          exact
            .declareAutomatic _ _ _
              (binder_ne parameter.binderName)

/-- The exact boxed-or-empty function prefix avoids the selected source name. -/
theorem emitDefinitionUnpack_declaredNamesAvoid
    {context : Direct.Context}
    {boxedEntry : Bool}
    {declaration : Decl .impure}
    {statements : List Surface.Statement}
    {selectedName : String}
    (separation : GeneratedFunctionNameSeparation selectedName)
    (emitted :
      ConstructorCorrespondence.emitDefinitionUnpack
          context boxedEntry declaration =
        .ok statements) :
    DeclaredNamesAvoidStatements selectedName statements := by
  cases boxedEntry with
  | false =>
      simp only [ConstructorCorrespondence.emitDefinitionUnpack,
        Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure]
        at emitted
      injection emitted with statements_eq
      subst statements
      exact .nil
  | true =>
      exact
        boxedArgumentDeclarations_declaredNamesAvoid
          separation.binder_ne
          (by
            simpa only [ConstructorCorrespondence.emitDefinitionUnpack,
              ite_true] using emitted)

/--
The function body contains only generated automatic-variable
names that are separated from the selected source name.
-/
theorem emittedFunctionDefinition_bodyDeclaredNamesAvoid
    {baseContext : Direct.Context}
    {declaration : Decl .impure}
    {definition : Surface.FunctionDefinition}
    {info : Direct.FunctionInfo}
    {code : Code .impure}
    {selectedName : String}
    (separation : GeneratedFunctionNameSeparation selectedName)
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
        .ok (some definition)) :
    DeclaredNamesAvoidStatements selectedName definition.body := by
  obtain ⟨unpack, codeStatement, unpackEmission, codeEmission, body_eq⟩ :=
    emitFunctionDefinition_body hinfo hactive hvalue hemission
  let context : Direct.Context := {
    baseContext with
    currentFunction := declaration.name
    currentParameters := declaration.params
  }
  let boxedEntry :=
    declaration.params.size > context.closureMaxArgs &&
      info.boxedName
  have unpackSafe :
      DeclaredNamesAvoidStatements selectedName unpack :=
    emitDefinitionUnpack_declaredNamesAvoid
      separation unpackEmission
  have codeSafe :
      DeclaredNamesAvoidStatement selectedName codeStatement :=
    emitCode_declaredNamesAvoid separation.toGeneratedNameSeparation
      codeEmission
  rw [body_eq]
  exact
    unpackSafe.append
      (.cons (.label "_start" (.cons codeSafe .nil)) .nil)

/-- Parameter lowering preserves the automatic-variable list exactly. -/
theorem lowerParameters_preservesVariables
    (context : ToClight.Context)
    (parameters : List Surface.Parameter) :
    ToClight.PreservesVariables
      (parameters.mapM (ToClight.addParameter context)) := by
  induction parameters with
  | nil =>
      rw [List.mapM_nil]
      exact ToClight.PreservesVariables.pure []
  | cons parameter parameters inductionHypothesis =>
      rw [List.mapM_cons]
      exact
        (ToClight.addParameter_preservesVariables context parameter).bind
          fun _ => inductionHypothesis.bind
            fun _ => ToClight.PreservesVariables.pure _

/--
Lowering parameters whose source names avoid the selected name cannot return
the selected identifier in the Clight parameter list.
-/
theorem lowerParameters_identifierAbsent
    {context : ToClight.Context}
    {parameters : List Surface.Parameter}
    {selectedName : String}
    {selectedIdentifier : Clight.Ident}
    (injective : context.SourceIdentifiersInjective)
    (selectedResolved :
      context.identifier selectedName = some selectedIdentifier)
    (safe : ParameterNamesAvoid selectedName parameters)
    {initialState finalState : ToClight.State}
    {results : List (Clight.Ident × Clight.CType)}
    (lowered :
      (parameters.mapM (ToClight.addParameter context)).run initialState =
        .ok (results, finalState)) :
    selectedIdentifier ∉ results.map Prod.fst := by
  induction parameters generalizing
      initialState finalState results with
  | nil =>
      simp only [List.mapM_nil] at lowered
      injection lowered with output_eq
      cases output_eq
      simp
  | cons parameter parameters inductionHypothesis =>
      cases headLowering :
          (ToClight.addParameter context parameter).run initialState with
      | error error =>
          rw [List.mapM_cons, StateT.run_bind, headLowering] at lowered
          cases lowered
      | ok pair =>
          obtain ⟨head, middleState⟩ := pair
          rw [List.mapM_cons, StateT.run_bind, headLowering] at lowered
          simp only [Bind.bind, Except.bind] at lowered
          unfold StateT.bind StateT.run at lowered
          dsimp at lowered
          cases tailLowering :
              (parameters.mapM
                (ToClight.addParameter context)).run middleState with
          | error error =>
              change
                parameters.mapM
                    (ToClight.addParameter context) middleState =
                  .error error at tailLowering
              rw [tailLowering] at lowered
              cases lowered
          | ok pair =>
              obtain ⟨tail, tailState⟩ := pair
              change
                parameters.mapM
                    (ToClight.addParameter context) middleState =
                  .ok (tail, tailState) at tailLowering
              rw [tailLowering] at lowered
              cases lowered
              have headSafe :
                  parameter.name ≠ some selectedName :=
                safe parameter (by simp)
              have tailSafe :
                  ParameterNamesAvoid selectedName parameters := by
                intro tailParameter member
                exact safe tailParameter (by simp [member])
              have tailAbsent :=
                inductionHypothesis tailSafe tailLowering
              cases name_eq : parameter.name with
              | none =>
                  simp only [ToClight.addParameter, name_eq]
                    at headLowering
                  cases headLowering
              | some name =>
                  have name_ne :
                      name ≠ selectedName := by
                    intro equality
                    apply headSafe
                    simpa [equality] using name_eq
                  have originalHeadLowering := headLowering
                  simp only [ToClight.addParameter, name_eq]
                    at headLowering
                  cases identifierLowering :
                      (ToClight.resolveIdentifier context name).run
                        initialState with
                  | error error =>
                      rw [StateT.run_bind, identifierLowering]
                        at headLowering
                      cases headLowering
                  | ok pair =>
                      obtain ⟨identifier, identifierState⟩ := pair
                      rw [StateT.run_bind, identifierLowering]
                        at headLowering
                      change
                        ((do
                            let type ←
                              ToClight.ofType context parameter.type
                            ToClight.addLocal {
                              sourceName := name
                              identifier := identifier
                              type := type
                              kind := .variable
                            }
                            pure (identifier, type)) :
                          ToClight.LowerM
                            (Clight.Ident × Clight.CType)).run
                              identifierState =
                            .ok (head, middleState)
                        at headLowering
                      rw [StateT.run_bind] at headLowering
                      cases type_eq :
                          ToClight.ofType context parameter.type with
                      | error error =>
                          simp [liftM, MonadLiftT.monadLift,
                            MonadLift.monadLift, type_eq,
                            Bind.bind, Except.bind] at headLowering
                      | ok clightType =>
                          have identifier_eq :=
                            (ToClight.resolveIdentifier_success
                              identifierLowering).1
                          have head_eq :=
                            ToClight.addParameter_result
                              name_eq identifier_eq type_eq
                                originalHeadLowering
                          have identifier_ne :
                              identifier ≠ selectedIdentifier :=
                            ToClight.Context.SourceIdentifiersInjective.identifiers_ne
                              injective name_ne identifier_eq
                                selectedResolved
                          rw [head_eq]
                          simp only [List.map_cons, List.mem_cons, not_or]
                          exact ⟨identifier_ne.symm, tailAbsent⟩

/-- Ownership-operation names are separated from every generated name family. -/
theorem ownershipNameSeparation
    (count : Nat)
    (check : Bool) :
    GeneratedFunctionNameSeparation (operation count check) where
  binder_ne := fun name =>
    binderName_ne_operation name count check
  argumentArray_ne := by
    simpa using underscoredName_ne_operation "aargs" count check
  temporary_ne := by
    intro index
    change
      ("_" ++ ("tmp_" ++ toString index)) ≠
        operation count check
    exact
      underscoredName_ne_operation
        ("tmp_" ++ toString index) count check
  boxedArguments_ne := by
    simpa using underscoredName_ne_operation "args" count check

/--
An exact emitted and lowered function cannot bind a runtime
identifier whose source name is separated from every generated local-name
family.
-/
theorem EmittedFunctionStartPlacement.runtimeIdentifierAbsent
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {code : Code .impure}
    {clightContext : ToClight.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    (placement :
      EmittedFunctionStartPlacement directContext code clightContext
        lowered continuation)
    {baseContext : Direct.Context}
    {declaration : Decl .impure}
    {info : Direct.FunctionInfo}
    (selectedName : String)
    (selectedIdentifier : Clight.Ident)
    (separation : GeneratedFunctionNameSeparation selectedName)
    (selectedResolved :
      clightContext.identifier selectedName = some selectedIdentifier)
    (injective :
      clightContext.SourceIdentifiersInjective)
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
        .ok (some placement.definition)) :
    selectedIdentifier ∉
      (lowered.function.parameters ++
        lowered.function.variables).map Prod.fst := by
  have parametersSafe :
      ParameterNamesAvoid selectedName
        placement.definition.parameters :=
    emitDefinitionParameters_parameterNamesAvoid separation
      (emitFunctionDefinition_parameters hinfo hactive hvalue hemission)
  have parameterIdentifiersAbsent :
      selectedIdentifier ∉ placement.parameters.map Prod.fst :=
    lowerParameters_identifierAbsent injective selectedResolved
      parametersSafe placement.parametersLowering
  have parameterVariables :
      placement.parameterState.variables = [] := by
    have preserved :=
      lowerParameters_preservesVariables
        clightContext placement.definition.parameters
        { stringTable := placement.stringTable }
        placement.parameters placement.parameterState
        placement.parametersLowering
    simpa using preserved
  have bodySafe :
      DeclaredNamesAvoidStatements selectedName
        placement.definition.body :=
    emittedFunctionDefinition_bodyDeclaredNamesAvoid
      separation hinfo hactive hvalue hemission
  have fullBodyLowering :
      (ToClight.lowerStatements clightContext
        placement.definition.body).run placement.parameterState =
          .ok
            (placement.clightOuterBefore ++
              [.label placement.entryLabel
                (Clight.Statement.sourceSeq placement.bodyStatements)],
              placement.bodyFinalLoweringState) := by
    rw [placement.definitionBody]
    exact
      lowerStatements_generatedStart placement.entryIdentifier
        placement.outerBeforeLowering placement.bodyLowering
  have finalVariablesAbsent :
      selectedIdentifier ∉
        placement.bodyFinalLoweringState.variables.map Prod.fst := by
    exact
      DeclaredNamesAvoidStatements.loweringPreservesIdentifierAbsence
        injective selectedResolved placement.definition.body bodySafe
        placement.parameterState
        (placement.clightOuterBefore ++
          [.label placement.entryLabel
            (Clight.Statement.sourceSeq placement.bodyStatements)])
        placement.bodyFinalLoweringState fullBodyLowering
        (by
          simp [VariableIdentifierAbsent, parameterVariables])
  have functionParameters :
      lowered.function.parameters = placement.parameters :=
    lowerFunction_parameters placement.parametersLowering
      fullBodyLowering placement.functionLowering
  have functionVariables :
      lowered.function.variables =
        placement.bodyFinalLoweringState.variables.reverse :=
    lowerFunction_variables placement.parametersLowering
      fullBodyLowering placement.functionLowering
  rw [functionParameters, functionVariables, List.map_append]
  simp only [List.mem_append, not_or]
  exact
    ⟨parameterIdentifiersAbsent,
      by
        simpa using finalVariablesAbsent⟩

/--
An exact emitted and lowered function cannot bind the selected
ownership-runtime identifier as either a parameter or an automatic variable.
-/
theorem EmittedFunctionStartPlacement.ownershipIdentifierAbsent
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {code : Code .impure}
    {clightContext : ToClight.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    (placement :
      EmittedFunctionStartPlacement directContext code clightContext
        lowered continuation)
    {baseContext : Direct.Context}
    {declaration : Decl .impure}
    {info : Direct.FunctionInfo}
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      OwnershipHeaderClight.HeaderBoundaryCertificate
        clightContext runtimeHeader)
    (injective :
      clightContext.SourceIdentifiersInjective)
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
        .ok (some placement.definition))
    (count : Nat)
    (check : Bool) :
    selectedIdentifier header count check ∉
      (lowered.function.parameters ++
        lowered.function.variables).map Prod.fst := by
  apply
    EmittedFunctionStartPlacement.runtimeIdentifierAbsent placement
      (operation count check) (selectedIdentifier header count check)
      (ownershipNameSeparation count check)
      (selectedIdentifier_eq header count check) injective
      hinfo hactive hvalue hemission

/--
Evidence from which whole-function ownership-name separation
is derived. Unlike a bare absence premise, this certificate records the
emitted Surface-C definition, its lowering placement, and the declaration
emission equation that produced it.
-/
structure EmittedFunctionNameCertificate
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (directContext : Direct.Context)
    (function : Clight.Function) : Type where
  code : Code .impure
  lowered : ToClight.LoweredFunction
  continuation : ClightSemantics.Continuation model
  placement :
    EmittedFunctionStartPlacement directContext code clightContext
      lowered continuation
  function_eq :
    lowered.function = function
  baseContext : Direct.Context
  declaration : Decl .impure
  info : Direct.FunctionInfo
  sourceIdentifiersInjective :
    clightContext.SourceIdentifiersInjective
  requireFunction :
    Direct.requireFunction baseContext declaration.name =
      .ok info
  active :
    ¬(info.hasInitAttribute ||
      info.declarationMode = .simpleGround)
  value_eq :
    declaration.value = .code code
  emission :
    Direct.emitFunctionDefinition baseContext declaration =
      .ok (some placement.definition)

namespace EmittedFunctionNameCertificate

/--
Recover ownership-runtime identifier separation solely from
emission and lowering evidence.
-/
theorem ownershipIdentifierAbsent
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {runtimeHeader : Program.HeaderBoundary}
    {directContext : Direct.Context}
    {function : Clight.Function}
    (certificate :
      EmittedFunctionNameCertificate
        (model := model) (clightContext := clightContext)
        directContext function)
    (header :
      OwnershipHeaderClight.HeaderBoundaryCertificate
        clightContext runtimeHeader)
    (count : Nat)
    (check : Bool) :
    selectedIdentifier header count check ∉
      (function.parameters ++ function.variables).map Prod.fst := by
  rw [← certificate.function_eq]
  exact
    EmittedFunctionStartPlacement.ownershipIdentifierAbsent
      certificate.placement header certificate.sourceIdentifiersInjective
      certificate.requireFunction certificate.active certificate.value_eq
      certificate.emission count check

end EmittedFunctionNameCertificate

end LeanCodegen.EmitC.OwnershipIncrementFunctionNames

/-!
## Whole-function separation for runtime helper names

LCNF functions generate locals from a small fixed family of names.
Runtime helpers beginning with `l` are disjoint from every member of that
family. This section proves that separation once for all runtime operations.
-/

namespace LeanCodegen.EmitC.RuntimeFunctionNames

open Lean
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.OwnershipIncrementFunctionNames

/--
Every runtime name beginning with `l` is separated from the generated local
name families used by the function emitter.
-/
theorem generatedNameSeparation
    (runtimeName : String)
    (runtimeNamePrefix :
      runtimeName.toList.head? = some 'l') :
    GeneratedFunctionNameSeparation runtimeName where
  binder_ne := by
    intro sourceName equality
    have firstCharacter :=
      congrArg (fun value : String => value.toList.head?) equality
    simp [Direct.binderName, Mangle.name,
      runtimeNamePrefix] at firstCharacter
  argumentArray_ne := by
    intro equality
    have firstCharacter :=
      congrArg (fun value : String => value.toList.head?) equality
    simp [runtimeNamePrefix] at firstCharacter
  temporary_ne := by
    intro index equality
    have firstCharacter :=
      congrArg (fun value : String => value.toList.head?) equality
    simp [runtimeNamePrefix] at firstCharacter
  boxedArguments_ne := by
    intro equality
    have firstCharacter :=
      congrArg (fun value : String => value.toList.head?) equality
    simp [runtimeNamePrefix] at firstCharacter

end LeanCodegen.EmitC.RuntimeFunctionNames

/-!
## Whole-function name separation for object-field updates

This module proves that the exact `lean_box` and `lean_ctor_set` runtime
identifiers cannot be shadowed by a parameter or automatic variable emitted
for an LCNF function.
-/

namespace LeanCodegen.EmitC.ObjectSetFunctionNames

open Lean
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.OwnershipIncrementFunctionNames

/-- `lean_box` is separated from every generated local-name family. -/
theorem boxGeneratedNameSeparation :
    GeneratedFunctionNameSeparation ObjectSetHeaderClight.boxName :=
  RuntimeFunctionNames.generatedNameSeparation ObjectSetHeaderClight.boxName (by decide)

/-- `lean_ctor_set` is separated from every generated local-name family. -/
theorem setterGeneratedNameSeparation :
    GeneratedFunctionNameSeparation ObjectSetHeaderClight.setterName :=
  RuntimeFunctionNames.generatedNameSeparation ObjectSetHeaderClight.setterName (by decide)

end LeanCodegen.EmitC.ObjectSetFunctionNames

/-!
## Whole-function name separation for object-tag calls

This module proves that the exact `lean_obj_tag` global identifier cannot be
shadowed by a parameter or automatic variable emitted for an LCNF
function. Combining that declaration theorem with the retained
`function_entry1` allocation yields the local-environment absence required by
global function resolution.
-/

namespace LeanCodegen.EmitC.ObjectTagFunctionNames

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC.OwnershipIncrementFunctionNames

/-- `lean_obj_tag` is separated from every generated local-name family. -/
theorem generatedNameSeparation :
    GeneratedFunctionNameSeparation "lean_obj_tag" :=
  RuntimeFunctionNames.generatedNameSeparation "lean_obj_tag" (by decide)

/--
Emission and lowering imply that the object-tag runtime
identifier is absent from the generated function's parameters and automatic
variables.
-/
theorem
    _root_.LeanCodegen.EmitC.OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate.objectTagIdentifierAbsent
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {directContext : Direct.Context}
    {function : Clight.Function}
    (certificate :
      EmittedFunctionNameCertificate
        (model := model) (clightContext := clightContext)
        directContext function)
    (ids : LeanObjectTagClight.Identifiers)
    (identifier_eq :
      clightContext.identifier "lean_obj_tag" = some ids.objectTag) :
    ids.objectTag ∉
      (function.parameters ++ function.variables).map Prod.fst := by
  rw [← certificate.function_eq]
  apply
    EmittedFunctionStartPlacement.runtimeIdentifierAbsent
      certificate.placement "lean_obj_tag" ids.objectTag
      generatedNameSeparation identifier_eq
      certificate.sourceIdentifiersInjective
      certificate.requireFunction certificate.active certificate.value_eq
      certificate.emission

/--
The actual local environment allocated for the emitted function cannot
shadow the transparent object-tag definition.
-/
theorem
    _root_.LeanCodegen.EmitC.OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate.objectTagLocalAbsent
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {locals : ClightSemantics.LocalEnvironment model}
    (certificate :
      EmittedFunctionNameCertificate
        (model := model) (clightContext := clightContext)
        directContext function)
    (allocation :
      ClightSemantics.FunctionEntry1LocalAllocation model function locals)
    (ids : LeanObjectTagClight.Identifiers)
    (identifier_eq :
      clightContext.identifier "lean_obj_tag" = some ids.objectTag) :
    locals ids.objectTag = none :=
  allocation.localAbsent
    (certificate.objectTagIdentifierAbsent ids identifier_eq)

end LeanCodegen.EmitC.ObjectTagFunctionNames

/-!
## Whole-function name separation for ownership decrements

Every selected decrement runtime name begins with `lean_`, while
LCNF binders and reserved helper names use disjoint generated prefixes. This
module lifts that separation through exact function emission and lowering.
-/

namespace LeanCodegen.EmitC.OwnershipDecrementFunctionNames

open Lean
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.OwnershipDecrement
open LeanCodegen.EmitC.OwnershipIncrementFunctionNames

/--
For every `check` and `objects`, the decrement runtime name `operation check objects` (`lean_dec`,
`lean_dec_ref` or `lean_dec_ref_known`) is separated from the generated local-name families used by
the function emitter.
-/
theorem generatedNameSeparation
    (check : Bool)
    (objects : Option Nat) :
    GeneratedFunctionNameSeparation (operation check objects) where
  binder_ne := by
    intro sourceName equality
    have firstCharacter :=
      congrArg (fun value : String => value.toList.head?) equality
    cases objects <;>
      cases check <;>
        simp [Direct.binderName, Mangle.name, operation,
          singleOperation, knownLayoutOperation] at firstCharacter
  argumentArray_ne := by
    intro equality
    have firstCharacter :=
      congrArg (fun value : String => value.toList.head?) equality
    cases objects <;>
      cases check <;>
        simp [operation, singleOperation, knownLayoutOperation]
          at firstCharacter
  temporary_ne := by
    intro index equality
    have firstCharacter :=
      congrArg (fun value : String => value.toList.head?) equality
    cases objects <;>
      cases check <;>
        simp [operation, singleOperation, knownLayoutOperation]
          at firstCharacter
  boxedArguments_ne := by
    intro equality
    have firstCharacter :=
      congrArg (fun value : String => value.toList.head?) equality
    cases objects <;>
      cases check <;>
        simp [operation, singleOperation, knownLayoutOperation]
          at firstCharacter

end LeanCodegen.EmitC.OwnershipDecrementFunctionNames

/-!
## Absence of runtime helper names from emitted functions

Lifts the separation of one resolved runtime name through function emission
and lowering.
-/

namespace LeanCodegen.EmitC.RuntimeFunctionNames

open Lean
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.OwnershipIncrementFunctionNames

/--
Lift separation of one resolved runtime name through function
emission and lowering.
-/
theorem
    _root_.LeanCodegen.EmitC.OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate.runtimeIdentifierAbsent
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {directContext : Direct.Context}
    {function : Clight.Function}
    (certificate :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := model) (clightContext := clightContext)
        directContext function)
    (runtimeName : String)
    (runtimeIdentifier : Clight.Ident)
    (separation :
      GeneratedFunctionNameSeparation runtimeName)
    (resolved :
      clightContext.identifier runtimeName = some runtimeIdentifier) :
    runtimeIdentifier ∉
      (function.parameters ++ function.variables).map Prod.fst := by
  rw [← certificate.function_eq]
  exact
    EmittedFunctionStartPlacement.runtimeIdentifierAbsent
      certificate.placement runtimeName runtimeIdentifier separation
      resolved certificate.sourceIdentifiersInjective
      certificate.requireFunction certificate.active certificate.value_eq
      certificate.emission

end LeanCodegen.EmitC.RuntimeFunctionNames

/-!
## Whole-function name separation for internal boxing

This module proves that the exact internal `lean_box` identifier cannot be
shadowed by a parameter or automatic variable emitted for an LCNF
function.
-/

namespace LeanCodegen.EmitC.BoxFunctionNames

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC.OwnershipIncrementFunctionNames
open LeanCodegen.EmitC.RuntimeFunctionNames

/-- `lean_box` is separated from every generated local-name family. -/
theorem boxGeneratedNameSeparation :
    GeneratedFunctionNameSeparation BoxHeaderClight.boxName :=
  generatedNameSeparation BoxHeaderClight.boxName (by decide)

end LeanCodegen.EmitC.BoxFunctionNames

/-!
## Whole-function name separation for closure application

This module proves that every fixed `lean_apply_N` identifier and the
array-taking `lean_apply_m` identifier selected by the reconstructed runtime
header cannot be shadowed by a parameter or automatic variable of an emitted
LCNF function.
-/

namespace LeanCodegen.EmitC.ClosureApplicationFunctionNames

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC.OwnershipIncrementFunctionNames
open LeanCodegen.EmitC.RuntimeFunctionNames

end LeanCodegen.EmitC.ClosureApplicationFunctionNames

/-!
## Whole-function separation for constructor allocation

The constructor allocator is a global runtime function. This
module proves that its exact identifier cannot be shadowed by a parameter or
automatic variable emitted for an LCNF function.
-/

namespace LeanCodegen.EmitC.ConstructorAllocationFunctionNames

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC.OwnershipIncrementFunctionNames
open LeanCodegen.EmitC.RuntimeFunctionNames

/-- `lean_alloc_ctor` is separated from every generated local-name family. -/
theorem allocCtorGeneratedNameSeparation :
    GeneratedFunctionNameSeparation "lean_alloc_ctor" :=
  generatedNameSeparation "lean_alloc_ctor" (by decide)

/--
Emission and lowering imply that the constructor allocator
atom is absent from the generated function's parameters and automatic
variables.
-/
theorem
    _root_.LeanCodegen.EmitC.OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate.allocCtorIdentifierAbsent
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {runtimeHeader : Program.HeaderBoundary}
    {directContext : Direct.Context}
    {function : Clight.Function}
    (certificate :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := model) (clightContext := clightContext)
        directContext function)
    {ids : InitializationHeaderClight.Identifiers}
    (header :
      ConstructorAllocation.HeaderBoundaryCertificate
        clightContext runtimeHeader ids) :
    ids.allocCtor ∉
      (function.parameters ++ function.variables).map Prod.fst :=
  certificate.runtimeIdentifierAbsent
    "lean_alloc_ctor" ids.allocCtor allocCtorGeneratedNameSeparation
    header.allocCtorIdentifier_eq

end LeanCodegen.EmitC.ConstructorAllocationFunctionNames

/-!
## Whole-function name separation for `isShared`

This module proves that the exact `lean_is_exclusive` identifier selected by
the reconstructed runtime header cannot be shadowed by a parameter or
automatic variable of an emitted LCNF function.
-/

namespace LeanCodegen.EmitC.IsSharedFunctionNames

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC.OwnershipIncrementFunctionNames
open LeanCodegen.EmitC.RuntimeFunctionNames

end LeanCodegen.EmitC.IsSharedFunctionNames

/-!
## Whole-function separation for literal helper names

This module proves that every runtime atom used by natural and string literal
lowering is disjoint from the generated parameter and local-name families of
an LCNF function.
-/

namespace LeanCodegen.EmitC.LiteralFunctionNames

open LeanCodegen.EmitC.OwnershipIncrementFunctionNames
open LeanCodegen.EmitC.RuntimeFunctionNames

/-- `lean_unsigned_to_nat` is separated from generated local-name families. -/
theorem unsignedToNatGeneratedNameSeparation :
    GeneratedFunctionNameSeparation LiteralInlineClight.unsignedToNatName :=
  generatedNameSeparation LiteralInlineClight.unsignedToNatName (by decide)

end LeanCodegen.EmitC.LiteralFunctionNames

/-!
## Whole-function name separation for partial applications

The generated closure allocator and setter are global runtime functions. This
module proves that their exact identifiers cannot be shadowed by a parameter
or automatic variable emitted for an LCNF function.
-/

namespace LeanCodegen.EmitC.PartialApplicationFunctionNames

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC.OwnershipIncrementFunctionNames
open LeanCodegen.EmitC.RuntimeFunctionNames

end LeanCodegen.EmitC.PartialApplicationFunctionNames

/-!
## Whole-function name separation for scalar boxing and unboxing

This module proves that every exact box or unbox identifier selected by the
finite table is absent from the parameters and automatic variables
of an emitted LCNF function.
-/

namespace LeanCodegen.EmitC.ScalarBoxingFunctionNames

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC.OwnershipIncrementFunctionNames
open LeanCodegen.EmitC.RuntimeFunctionNames
open LeanCodegen.EmitC.ScalarBoxing

/-- Every selected boxing helper is separated from generated local names. -/
theorem boxGeneratedNameSeparation
    (type : ScalarBoxingType) :
    GeneratedFunctionNameSeparation type.boxOperation :=
  generatedNameSeparation type.boxOperation
    (by cases type <;> decide)

end LeanCodegen.EmitC.ScalarBoxingFunctionNames

/-!
## Whole-function name separation for scalar field updates

This module proves that each of the six exact scalar-setter global identifiers
cannot be shadowed by a parameter or automatic variable emitted for a
LCNF function.
-/

namespace LeanCodegen.EmitC.ScalarSetFunctionNames

open Lean
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.OwnershipIncrementFunctionNames

/--
Every selected scalar-setter name is separated from the generated local-name
families used by the function emitter.
-/
theorem generatedNameSeparation
    (type : Correspondence.ScalarFieldType) :
    GeneratedFunctionNameSeparation type.update :=
  RuntimeFunctionNames.generatedNameSeparation type.update
    (by cases type <;> decide)

/--
Emission and lowering imply that the selected scalar-setter
identifier is absent from the generated function's parameters and automatic
variables.
-/
theorem
    _root_.LeanCodegen.EmitC.OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate.scalarSetIdentifierAbsent
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {runtimeHeader : Program.HeaderBoundary}
    {directContext : Direct.Context}
    {function : Clight.Function}
    (certificate :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := model) (clightContext := clightContext)
        directContext function)
    {type : Correspondence.ScalarFieldType}
    (header :
      ScalarSetHeaderClight.HeaderBoundaryCertificate
        clightContext runtimeHeader type) :
    header.identifier ∉
      (function.parameters ++ function.variables).map Prod.fst := by
  rw [← certificate.function_eq]
  apply
    EmittedFunctionStartPlacement.runtimeIdentifierAbsent
      certificate.placement type.update header.identifier
      (generatedNameSeparation type)
  · simpa [ScalarSetHeaderClight.spec] using header.identifier_eq
  · exact certificate.sourceIdentifiersInjective
  · exact certificate.requireFunction
  · exact certificate.active
  · exact certificate.value_eq
  · exact certificate.emission

end LeanCodegen.EmitC.ScalarSetFunctionNames

/-!
## Whole-function name separation for constructor-tag calls

This module proves that the exact `lean_ctor_set_tag` global identifier cannot
be shadowed by any parameter or automatic variable emitted for an
LCNF function.
-/

namespace LeanCodegen.EmitC.SetTagFunctionNames

open Lean
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.OwnershipIncrementFunctionNames

end LeanCodegen.EmitC.SetTagFunctionNames

/-!
## Whole-function name separation for machine-word field updates

This module proves that the exact `lean_ctor_set_usize` global identifier
cannot be shadowed by any parameter or automatic variable emitted for a
LCNF function.
-/

namespace LeanCodegen.EmitC.USizeSetFunctionNames

open Lean
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.OwnershipIncrementFunctionNames

/--
The machine-word update runtime name is separated from every generated
local-name family used by the function emitter.
-/
theorem generatedNameSeparation :
    GeneratedFunctionNameSeparation USizeSetHeaderClight.name where
  binder_ne := by
    intro sourceName equality
    have firstCharacter :=
      congrArg (fun value : String => value.toList.head?) equality
    simp [Direct.binderName, Mangle.name,
      USizeSetHeaderClight.name] at firstCharacter
  argumentArray_ne := by
    intro equality
    have firstCharacter :=
      congrArg (fun value : String => value.toList.head?) equality
    simp [USizeSetHeaderClight.name] at firstCharacter
  temporary_ne := by
    intro index equality
    have firstCharacter :=
      congrArg (fun value : String => value.toList.head?) equality
    simp [USizeSetHeaderClight.name] at firstCharacter
  boxedArguments_ne := by
    intro equality
    have firstCharacter :=
      congrArg (fun value : String => value.toList.head?) equality
    simp [USizeSetHeaderClight.name] at firstCharacter

/--
Emission and lowering imply that the machine-word update
runtime identifier is absent from the generated function's parameters and
automatic variables.
-/
theorem
    _root_.LeanCodegen.EmitC.OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate.usizeSetIdentifierAbsent
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {runtimeHeader : Program.HeaderBoundary}
    {directContext : Direct.Context}
    {function : Clight.Function}
    (certificate :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := model) (clightContext := clightContext)
        directContext function)
    (header :
      USizeSetHeaderClight.HeaderBoundaryCertificate
        clightContext runtimeHeader) :
    header.identifier ∉
      (function.parameters ++ function.variables).map Prod.fst := by
  rw [← certificate.function_eq]
  apply
    OwnershipIncrementFunctionNames.EmittedFunctionStartPlacement.runtimeIdentifierAbsent
      certificate.placement USizeSetHeaderClight.name header.identifier
      generatedNameSeparation
  · simpa [USizeSetHeaderClight.spec] using header.identifier_eq
  · exact certificate.sourceIdentifiersInjective
  · exact certificate.requireFunction
  · exact certificate.active
  · exact certificate.value_eq
  · exact certificate.emission

end LeanCodegen.EmitC.USizeSetFunctionNames

/-!
## Whole-function name separation for the unreachable runtime call

This module proves that the exact `lean_internal_panic_unreachable` global
identifier cannot be shadowed by any parameter or automatic variable emitted
for an LCNF function.
-/

namespace LeanCodegen.EmitC.UnreachableFunctionNames

open Lean
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.OwnershipIncrementFunctionNames

/--
The unreachable runtime name is separated from every generated local-name
family used by the function emitter.
-/
theorem generatedNameSeparation :
    GeneratedFunctionNameSeparation UnreachableHeaderClight.name where
  binder_ne := by
    intro sourceName equality
    have firstCharacter :=
      congrArg (fun value : String => value.toList.head?) equality
    simp [Direct.binderName, Mangle.name,
      UnreachableHeaderClight.name] at firstCharacter
  argumentArray_ne := by
    intro equality
    have firstCharacter :=
      congrArg (fun value : String => value.toList.head?) equality
    simp [UnreachableHeaderClight.name] at firstCharacter
  temporary_ne := by
    intro index equality
    have firstCharacter :=
      congrArg (fun value : String => value.toList.head?) equality
    simp [UnreachableHeaderClight.name] at firstCharacter
  boxedArguments_ne := by
    intro equality
    have firstCharacter :=
      congrArg (fun value : String => value.toList.head?) equality
    simp [UnreachableHeaderClight.name] at firstCharacter

/--
Emission and lowering imply that the unreachable runtime
identifier is absent from the generated function's parameters and automatic
variables.
-/
theorem
    _root_.LeanCodegen.EmitC.OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate.unreachableIdentifierAbsent
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {runtimeHeader : Program.HeaderBoundary}
    {directContext : Direct.Context}
    {function : Clight.Function}
    (certificate :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := model) (clightContext := clightContext)
        directContext function)
    (header :
      UnreachableHeaderClight.HeaderBoundaryCertificate
        clightContext runtimeHeader) :
    header.identifier ∉
      (function.parameters ++ function.variables).map Prod.fst := by
  rw [← certificate.function_eq]
  apply
    OwnershipIncrementFunctionNames.EmittedFunctionStartPlacement.runtimeIdentifierAbsent
      certificate.placement
      UnreachableHeaderClight.name header.identifier
      generatedNameSeparation
  · simpa [UnreachableHeaderClight.spec] using header.identifier_eq
  · exact certificate.sourceIdentifiersInjective
  · exact certificate.requireFunction
  · exact certificate.active
  · exact certificate.value_eq
  · exact certificate.emission

end LeanCodegen.EmitC.UnreachableFunctionNames
