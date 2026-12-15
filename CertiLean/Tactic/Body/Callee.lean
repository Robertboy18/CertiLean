/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Closing.Object

/-!
# The generated callee of a recorded declaration

The call theorems of the body certificates (`ShapedBodyReady.clightCallRun`,
`ShapedBodyReady.clightCallRun_of_arguments`) are about a `GeneratedCallee`: a generated function
with the facts its internal call needs. This module derives one from the checks the kernel
evaluates on a recorded run of the pipeline (`Closing.Input`).

`Closing.Input.ObjectReady.nonvoid`: the parameter of an input whose `objectCheck fragment`
holds is not of the void type, since the emitter declares no C parameter for a void one.

`Closing.Input.ObjectReady.generatedCallee`: for an input whose `objectCheck fragment` holds
(`Closing.Input.ObjectReady`, a declaration with one object parameter whose body is an object
`cases`) and whose emitter context types the parameter at its LCNF type, there is a
`GeneratedCallee` of every checked program and runtime interface with the input's base context,
declaration, body, emitter context and lowered function. Its placement is the one
`Closing.Input.objectRefines` builds, with the continuation `.stop`; its readiness facts are
those of the function-section certificate of the recording and of `ObjectTagReady`.
-/

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement

namespace Closing.Input.ObjectReady

variable {input : Closing.Input} {fragment : ObjectFragment}

/-- The declaration of an input whose `objectCheck` holds has the one parameter
`input.parameter`. -/
theorem parameters_eq (ready : input.ObjectReady fragment) :
    input.parameters = [input.parameter] := by
  obtain ⟨_, _, _, _, parameters_eq, _⟩ := ready.entry
  exact parameters_eq

/--
**The parameter of a recorded object-tag declaration is not void.**

The parameter `input.parameter` of an input whose `objectCheck fragment` holds (`ObjectReady`) is
not of the void type `lcVoid`. A boxed entry unpacks its parameters with
`Direct.boxedArgumentDeclarations`, which fails at a void one; any other entry declares the C
parameters of the parameters that are not void (`emitDefinitionParameters`), none for a void
`input.parameter`, while `ObjectReady.entry` finds it among the locals the C parameters lower to.
-/
theorem nonvoid (ready : input.ObjectReady fragment) : input.parameter.type.isVoid = false := by
  cases hvoid : input.parameter.type.isVoid
  · rfl
  exfalso
  obtain ⟨info, functionInfo, active, _⟩ := ready.function
  obtain ⟨parameters, parameterState, parametersLowering, target, parameters_eq, _,
    ⟨_, name, binding, _, _, _, bindingLookup, _⟩, _⟩ := ready.entry
  obtain ⟨_, emitted, _, _, _, hparameters, hunpack, _, hdefinition⟩ :=
    emitFunctionDefinition_components functionInfo active ready.value input.definition_eq
  have declarationParameters : input.declaration.params.toList = [input.parameter] :=
    parameters_eq
  have anyVoid :
      input.declaration.params.any (fun parameter => parameter.type.isVoid) = true := by
    rw [← Array.any_toList, declarationParameters]
    simp [hvoid]
  have nonempty : input.declaration.params.isEmpty = false := by
    rw [← Array.isEmpty_toList, declarationParameters]
    rfl
  simp only [ConstructorCorrespondence.emitDefinitionUnpack] at hunpack
  split at hunpack
  · simp only [Direct.boxedArgumentDeclarations, EmitC.Utf8.Expr.bytesIsVoid_eq, anyVoid,
      ite_true, Bind.bind, Except.bind] at hunpack
    cases hunpack
  · next boxed =>
    simp only [ConstructorCorrespondence.emitDefinitionParameters, nonempty, boxed,
      declarationParameters, hvoid, Bool.false_eq_true, ↓reduceIte, List.filter_cons,
      Bool.not_true, List.filter_nil, List.mapM_nil] at hparameters
    have emitted_nil : emitted = [] := (Except.ok.inj hparameters).symm
    have definitionParameters : input.definition.parameters = [] := by
      have := congrArg Surface.FunctionDefinition.parameters (Option.some.inj hdefinition)
      simpa [emitted_nil] using this
    rw [definitionParameters] at parametersLowering
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj parametersLowering)
    simp [ToClight.findLocal?] at bindingLookup

/--
**The generated callee of a recorded object-tag declaration.**

For an input whose `objectCheck fragment` holds (`ObjectReady`) and whose emitter context
`input.directContext` types the parameter `input.parameter` at its LCNF type
(`parameterType`), there is, for every checked program `program` and runtime interface
`runtime`, a `GeneratedCallee program runtime` whose base context is the context of the
recording's function section, whose declaration, body, emitter context and lowered function are
`input.declaration`, `input.code`, `input.directContext` and `input.lowered`.
-/
theorem generatedCallee (ready : input.ObjectReady fragment)
    (parameterType :
      input.directContext.localType input.parameter.fvarId = some input.parameter.type)
    (program : CheckedProgram) (runtime : Concrete.Runtime.Interface) :
    ∃ callee : GeneratedCallee program runtime,
      callee.baseContext = input.resolved.context input.runtime ∧
        callee.declaration = input.declaration ∧ callee.code = input.code ∧
        callee.directContext = input.directContext ∧ callee.lowered = input.lowered := by
  obtain ⟨info, functionInfo, active, unpacked⟩ := ready.function
  obtain ⟨parameters, parameterState, parametersLowering, ⟨targetIdentifier, targetType⟩,
    parameters_eq, targets_eq, ⟨type, name, ⟨sourceName, bindingIdentifier, bindingType,
      bindingKind⟩, _, _, emitted, bindingLookup, identifier_eq, bindingType_eq, kind_eq,
      targetType_eq⟩, identifiersAgree, body, bodyEmission, statements, finalState,
    bodyLowering⟩ := ready.entry
  simp only at identifier_eq bindingType_eq kind_eq targetType_eq
  subst identifier_eq bindingType_eq kind_eq targetType_eq
  have tagReady := ObjectTagReady.of_check ready.accepts
  obtain ⟨unpack, codeStatement, unpack_eq, codeEmission, definitionBody⟩ :=
    emitFunctionDefinition_body functionInfo active ready.value input.definition_eq
  have unpack_nil : unpack = [] := Except.ok.inj (unpacked.symm.trans unpack_eq) |>.symm
  have codeStatement_eq : codeStatement = body :=
    Except.ok.inj (codeEmission.symm.trans bodyEmission)
  have declarationParameters : input.declaration.params.toList = [input.parameter] :=
    parameters_eq
  have keep : (input.declaration.params.toList.filter fun parameter => !parameter.type.isVoid) =
      input.declaration.params.toList := by
    rw [declarationParameters]
    simp [ready.nonvoid]
  let placement :
      EmittedFunctionStartPlacement input.directContext input.code LP64ClightContext.context
        input.lowered (.stop : ClightSemantics.Continuation (clightModel program runtime)) := {
    definition := input.definition
    stringTable := input.stringTable
    parameters := parameters
    parameterState := parameterState
    bodyInitialLoweringState := parameterState
    bodyFinalLoweringState := finalState
    surfaceOuterBefore := []
    body := body
    entryName := "_start"
    entryLabel := LP64ClightContext.sourceIdentifier "_start"
    clightOuterBefore := []
    bodyStatements := statements
    bodyEmission := bodyEmission
    definitionBody := by rw [definitionBody, unpack_nil, codeStatement_eq]
    parametersLowering := parametersLowering
    entryIdentifier := rfl
    outerBeforeLowering := by
      rw [ToClight.lowerStatements]
      rfl
    bodyLowering := bodyLowering
    functionLowering := input.lowered_eq
    outerLabelsAbsent := by
      intro statement member
      simp at member }
  let origin :
      LocalBindingOrigin input.directContext LP64ClightContext.context parameterState
        input.parameter.fvarId := {
    sourceName := name
    sourceSurfaceType := Surface.CType.leanObjectPointer
    binding := ⟨sourceName, bindingIdentifier, objectType, .variable⟩
    localEmission := emitted
    bindingLookup := bindingLookup
    typeTranslation := ofType_leanObjectPointer
    variableKind := rfl }
  have originsExist :
      ∃ origins :
        ParameterVariableData
          (LocalBindingOrigin input.directContext LP64ClightContext.context
            parameterState)
          (input.declaration.params.toList.filter fun parameter => !parameter.type.isVoid),
        origins.clightParameters = [(bindingIdentifier, objectType)] := by
    rw [keep, declarationParameters]
    exact ⟨.cons origin .nil, rfl⟩
  obtain ⟨origins, origins_eq⟩ := originsExist
  have functionSection := input.valid.translationUnit.envelope.functionSection
  have member := input.declaration_mem
  exact ⟨{
    baseContext := input.resolved.context input.runtime
    directContext := input.directContext
    declaration := input.declaration
    code := input.code
    info := info
    lowered := input.lowered
    placement := placement
    outerEmpty := rfl
    joinPoints := by
      obtain ⟨_, _, _, _, code_eq, _⟩ := tagReady.armsReady
      rw [code_eq]
      simp [Direct.emitJoinPoints, Pure.pure, Except.pure]
    context_eq := rfl
    functionInfo := functionInfo
    active := active
    value := ready.value
    functionEmission := input.definition_eq
    parametersReady := functionSection.functionParametersCNamesReady member
    boxedParametersReady := functionSection.boxedEntryParametersReady member
    labelsUnique := functionSection.codeGeneratedLabelsUnique member ready.value
    cNamesReady := functionSection.codeCNamesReady member ready.value
    joinResolutionReady := functionSection.codeJoinResolutionReady member ready.value
    jumpTypesReady := functionSection.codeJumpTypesReady member ready.value
    selfCallsReady := tagReady.selfCallsReady
    partialApplicationsReady := tagReady.partialApplicationsReady
    objectRepresentationsReady :=
      functionSection.codeObjectRepresentationsReady member ready.value
    scalarBoxingReady := functionSection.codeScalarBoxingReady member ready.value
    returnTypesReady := functionSection.codeReturnTypesReady member ready.value
    partialApplicationLocalsReady :=
      PartialApplicationLocalReadiness.Environment.empty
        tagReady.localPartialApplicationsReady
    globals := bodyGlobals input.code
    globalsCovered := Readiness.ContextCoversGlobals.ofConstructorTags _ _
    ready := by
      rw [keep]
      exact tagReady.codeReady ready.lexical
    origins := origins
    parameters_eq := by
      rw [origins_eq]
      exact targets_eq
    namesNodup := ready.namesNodup
    parametersByValue := by
      show ∀ parameter ∈ input.function.parameters, ClightSemantics.ByValueType parameter.2
      rw [targets_eq]
      intro parameter member
      simp only [List.mem_singleton] at member
      subst member
      exact .pointer _ _
    loweringIdentifiers := identifiersAgree
    localNamesInjective := localNamesInjective_forDeclaration ready.localNamesNodup
    parameterTypes := by
      intro parameter member
      rw [declarationParameters, List.mem_singleton] at member
      subst member
      exact parameterType
    parametersNodup := by simp [declarationParameters] }, rfl, rfl, rfl, rfl, rfl⟩

end Closing.Input.ObjectReady

end CertiLean.EndToEnd
