/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Declaration
import LeanCodegen.Simulation.Locals.Params

/-!
# Placement of current function parameters

Lean's C emitter represents ordinary function parameters directly
in the generated function parameter list. On the boxed-entry path it instead
emits a singleton `_args` parameter and initializes one automatic local per
source parameter.

This module derives both representations from the actual emitter and checked
Clight lowering. No generated-local placement is supplied by a simulation
caller.
-/

namespace LeanCodegen.EmitC.Simulation

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC.SemanticBridge

private theorem parameterToSurface_result_mem
    {parameters : List (Param .impure)}
    {surfaceParameters : List Surface.Parameter}
    {parameter : Param .impure}
    {surfaceParameter : Surface.Parameter}
    (emission :
      parameters.mapM Direct.parameterToSurface =
        .ok surfaceParameters)
    (member :
      parameter ∈ parameters)
    (selected :
      Direct.parameterToSurface parameter =
        .ok surfaceParameter) :
    surfaceParameter ∈ surfaceParameters := by
  induction parameters generalizing surfaceParameters with
  | nil =>
      simp at member
  | cons head parameters inductionHypothesis =>
      cases headEmission :
          Direct.parameterToSurface head with
      | error error =>
          rw [List.mapM_cons, headEmission] at emission
          cases emission
      | ok headSurface =>
          cases tailEmission :
              parameters.mapM Direct.parameterToSurface with
          | error error =>
              rw [List.mapM_cons, headEmission, tailEmission]
                at emission
              cases emission
          | ok tailSurface =>
              simp only [List.mapM_cons, headEmission, tailEmission,
                Bind.bind, Except.bind, Pure.pure, Except.pure]
                at emission
              injection emission with surfaceParameters_eq
              subst surfaceParameters
              rcases List.mem_cons.mp member with head_eq | tailMember
              · subst parameter
                have selected_eq :
                    surfaceParameter = headSurface :=
                  Except.ok.inj (selected.symm.trans headEmission)
                subst surfaceParameter
                exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ <|
                  inductionHypothesis tailEmission tailMember

private theorem addParameter_generatedLocal
    {clightContext : ToClight.Context}
    {parameter : Surface.Parameter}
    {name : String}
    {result : Clight.Ident × Clight.CType}
    {initialState finalState : ToClight.State}
    (hname :
      parameter.name = some name)
    (lowering :
      (ToClight.addParameter clightContext parameter).run
          initialState =
        .ok (result, finalState)) :
    ∃ generatedLocal :
        GeneratedLocalBindingCertificate clightContext finalState
          parameter.type name,
      result =
        (generatedLocal.binding.identifier,
          generatedLocal.binding.type) := by
  cases hidentifier :
      clightContext.identifier name with
  | none =>
      have identifierLowering :
          (ToClight.resolveIdentifier clightContext name).run
              initialState =
            .error (.missingIdentifier name) := by
        simp [ToClight.resolveIdentifier, hidentifier]
        rfl
      rw [ToClight.addParameter, hname, StateT.run_bind,
        identifierLowering] at lowering
      cases lowering
  | some identifier =>
      cases htype :
          ToClight.ofType clightContext parameter.type with
      | error error =>
          have identifierLowering :
              (ToClight.resolveIdentifier clightContext name).run
                  initialState =
                .ok (identifier, initialState) := by
            simp [ToClight.resolveIdentifier, hidentifier]
            rfl
          rw [ToClight.addParameter, hname, StateT.run_bind,
            identifierLowering] at lowering
          simp only [Bind.bind, Except.bind, htype] at lowering
          cases lowering
      | ok clightType =>
          let binding : ToClight.LocalBinding := {
            sourceName := name
            identifier := identifier
            type := clightType
            kind := .variable
          }
          have resolves :
              ToClight.findLocal? name finalState.locals =
                some binding := by
            simpa [binding] using
              ToClight.addParameter_resolves_eq hname hidentifier
                htype lowering
          let generatedLocal :=
            GeneratedLocalBindingCertificate.ofResolution
              binding htype rfl resolves
          refine ⟨generatedLocal, ?_⟩
          change result = (identifier, clightType)
          exact
            ToClight.addParameter_result hname hidentifier
              htype lowering

private theorem lowerParameters_member_generatedLocal
    {clightContext : ToClight.Context}
    {parameters : List Surface.Parameter}
    {parameter : Surface.Parameter}
    {name : String}
    {results : List (Clight.Ident × Clight.CType)}
    {initialState finalState : ToClight.State}
    (lowering :
      (parameters.mapM
        (ToClight.addParameter clightContext)).run initialState =
        .ok (results, finalState))
    (member :
      parameter ∈ parameters)
    (hname :
      parameter.name = some name) :
    ∃ generatedLocal :
        GeneratedLocalBindingCertificate clightContext finalState
          parameter.type name,
      (generatedLocal.binding.identifier,
        generatedLocal.binding.type) ∈ results := by
  induction parameters generalizing
      parameter name results initialState finalState with
  | nil =>
      simp at member
  | cons head parameters inductionHypothesis =>
      cases headLowering :
          (ToClight.addParameter clightContext head).run
            initialState with
      | error error =>
          rw [List.mapM_cons, StateT.run_bind, headLowering]
            at lowering
          cases lowering
      | ok headResult =>
          obtain ⟨headPair, middleState⟩ := headResult
          rw [List.mapM_cons, StateT.run_bind, headLowering]
            at lowering
          simp only [Bind.bind, Except.bind] at lowering
          unfold StateT.bind StateT.run at lowering
          dsimp at lowering
          cases tailLowering :
              (parameters.mapM
                (ToClight.addParameter clightContext)).run
                  middleState with
          | error error =>
              change
                parameters.mapM
                    (ToClight.addParameter clightContext)
                    middleState =
                  .error error
                at tailLowering
              rw [tailLowering] at lowering
              cases lowering
          | ok tailResult =>
              obtain ⟨tailPairs, tailState⟩ := tailResult
              change
                parameters.mapM
                    (ToClight.addParameter clightContext)
                    middleState =
                  .ok (tailPairs, tailState)
                at tailLowering
              rw [tailLowering] at lowering
              cases lowering
              rcases List.mem_cons.mp member with head_eq | tailMember
              · subst parameter
                obtain ⟨headLocal, headPair_eq⟩ :=
                  addParameter_generatedLocal hname headLowering
                let finalLocal :=
                  GeneratedLocalBindingCertificate.ofResolution
                    headLocal.binding headLocal.typeTranslation
                    headLocal.kind
                    (ToClight.lowerParameters_preserves_local
                      tailLowering headLocal.resolves)
                refine ⟨finalLocal, ?_⟩
                exact
                  List.mem_cons.mpr <|
                    .inl <| by
                      change
                        (headLocal.binding.identifier,
                          headLocal.binding.type) =
                            headPair
                      exact headPair_eq.symm
              · obtain ⟨tailLocal, tailMemberResult⟩ :=
                  inductionHypothesis tailLowering tailMember hname
                exact
                  ⟨tailLocal,
                    List.mem_cons_of_mem _ tailMemberResult⟩

private theorem boxedArgumentListStoreLowering_preservesLocal
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {argumentBinding : ToClight.LocalBinding}
    {entries : List (Param .impure × Nat)}
    {surfaceStatements : List Surface.Statement}
    {initialState finalState : ToClight.State}
    {clightStatements : List Clight.Statement}
    (lowering :
      BoxedArgumentListStoreLowering directContext clightContext
        argumentBinding entries surfaceStatements initialState
        clightStatements finalState)
    {name : String}
    {binding : ToClight.LocalBinding}
    (resolved :
      ToClight.findLocal? name initialState.locals =
        some binding) :
    ToClight.findLocal? name finalState.locals =
      some binding := by
  induction lowering with
  | nil state argument =>
      exact resolved
  | @cons entry entries surfaceStatement surfaceStatements
      initialState middleState finalState clightStatement
      clightStatements head tail inductionHypothesis =>
      obtain
        ⟨_destinationIdentifier, _indexExpression, _elementType,
          headEq, _elementTranslation, _argumentBefore,
          _argumentAfter, _statementShape⟩ :=
        head
      obtain
        ⟨_parameter, _index, _literalType, _clightLeft, _clightRight,
          _entry_eq, _surface_eq, _emission, statementLowering,
          _clight_eq⟩ :=
        headEq
      exact inductionHypothesis <|
        (ToClight.lowerStatement_preservesLocal
          clightContext surfaceStatement)
          initialState clightStatement middleState name binding
          statementLowering resolved

private theorem boxedArgumentListStoreLowering_parameterGeneratedLocal
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {argumentBinding : ToClight.LocalBinding}
    {entries : List (Param .impure × Nat)}
    {surfaceStatements : List Surface.Statement}
    {initialState finalState : ToClight.State}
    {clightStatements : List Clight.Statement}
    (lowering :
      BoxedArgumentListStoreLowering directContext clightContext
        argumentBinding entries surfaceStatements initialState
        clightStatements finalState)
    {parameter : Param .impure}
    {index : Nat}
    (member :
      (parameter, index) ∈ entries) :
    ∃ generatedLocal :
        GeneratedLocalBindingCertificate clightContext finalState
          .leanObjectPointer
          (Direct.binderName parameter.binderName),
      (generatedLocal.binding.identifier,
        generatedLocal.binding.type) ∈ finalState.variables := by
  induction lowering with
  | nil state argument =>
      simp at member
  | @cons entry entries surfaceStatement surfaceStatements
      initialState middleState finalState clightStatement
      clightStatements head tail inductionHypothesis =>
      rcases List.mem_cons.mp member with head_eq | tailMember
      · subst entry
        obtain
          ⟨_destinationIdentifier, _indexExpression, _elementType,
            headEq, _elementTranslation, _argumentBefore,
            _argumentAfter, statementShape⟩ :=
          head
        obtain
          ⟨_emittedParameter, _emittedIndex, _literalType,
            _clightLeft, _clightRight, _entry_eq, _surface_eq,
            emission, statementLowering, _clight_eq⟩ :=
          headEq
        obtain
          ⟨shapeParameter, shapeIndex, _literalType,
            loweredDestinationIdentifier, identifierState,
            addedState, _loweredArgumentBinding,
            _loweredIndexExpression, loweredElementType,
            entry_eq, _surface_eq, identifierResolution,
            destinationInsertion, _argumentResolution,
            _indexLowering, loweredElementTranslation,
            finalState_eq, _loweredStatementShape⟩ :=
          lower_emitBoxedArgumentEntry_storeShape
            emission statementLowering
        cases entry_eq
        have identifierState_eq :
            identifierState = initialState :=
          (ToClight.resolveIdentifier_success
            identifierResolution).2
        let binding : ToClight.LocalBinding := {
          sourceName :=
            Direct.binderName parameter.binderName
          identifier := loweredDestinationIdentifier
          type := loweredElementType
          kind := .variable
        }
        have resolvesMiddle :
            ToClight.findLocal?
                (Direct.binderName parameter.binderName)
                middleState.locals =
              some binding := by
          rw [finalState_eq]
          simpa [binding] using
            ToClight.addDeclaredLocal_resolves
              destinationInsertion
        have resolvesFinal :
            ToClight.findLocal?
                (Direct.binderName parameter.binderName)
                finalState.locals =
              some binding :=
          boxedArgumentListStoreLowering_preservesLocal tail
            resolvesMiddle
        let generatedLocal :=
          GeneratedLocalBindingCertificate.ofResolution
            binding loweredElementTranslation rfl resolvesFinal
        have variablesMiddle :
            (binding.identifier, binding.type) ∈
              middleState.variables := by
          have variables_eq :=
            ToClight.addDeclaredLocal_variable_success
              (binding := binding) rfl
              (by
                simpa [binding] using destinationInsertion)
          rw [finalState_eq, variables_eq, identifierState_eq]
          exact ToClight.mem_addVariable.mpr (Or.inl rfl)
        have variablesFinal :
            (binding.identifier, binding.type) ∈
              finalState.variables :=
          tail.preservesVariable variablesMiddle
        exact
          ⟨generatedLocal, by
            change
              (binding.identifier, binding.type) ∈
                finalState.variables
            exact variablesFinal⟩
      · exact inductionHypothesis tailMember

private theorem exists_mem_zipIdx_of_mem
    {value : α} :
    ∀ {values : List α},
      value ∈ values →
        ∃ index, (value, index) ∈ values.zipIdx
  | [], member =>
      nomatch member
  | head :: values, member => by
      rcases List.mem_cons.mp member with head_eq | tailMember
      · subst value
        exact ⟨0, by simp⟩
      · obtain ⟨index, indexedMember⟩ :=
          exists_mem_zipIdx_of_mem tailMember
        refine ⟨index + 1, ?_⟩
        simp only [List.zipIdx_cons, List.mem_cons]
        right
        rw [List.zipIdx_succ]
        exact List.mem_map.mpr
          ⟨(value, index), indexedMember, by simp⟩

/--
Every variable of the lowering state at the start of the body of an emitted function start placement
(`emitted.bodyInitialLoweringState.variables`) is a variable of the lowered function
`lowered.function`.
-/
theorem
    EmittedFunctionStartPlacement.bodyInitialVariableMemberInFunction
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {code : Code .impure}
    {clightContext : ToClight.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    (emitted :
      EmittedFunctionStartPlacement directContext code clightContext
        lowered continuation)
    {item : Clight.Ident × Clight.CType}
    (member :
      item ∈ emitted.bodyInitialLoweringState.variables) :
    item ∈ lowered.function.variables := by
  have finalMember :=
    ToClight.lowerStatements_preservesVariable clightContext
      [emitted.body] emitted.bodyInitialLoweringState
      emitted.bodyStatements emitted.bodyFinalLoweringState
      item emitted.bodyLowering member
  rw [
    LeanCodegen.EmitC.SemanticBridge.EmittedFunctionStartPlacement.functionVariables
      emitted]
  simpa using finalMember

/--
Every nonvoid current Lean function parameter has its exact generated local at
the emitted body entry. Ordinary parameters are recovered from the emitted
function parameter list; boxed parameters are recovered from the generated
`_args[index]` declarations.
-/
theorem
    EmittedFunctionStartPlacement.currentFunctionParameterLocals
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {code : Code .impure}
    {clightContext : ToClight.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    (emitted :
      EmittedFunctionStartPlacement directContext code clightContext
        lowered continuation)
    {baseContext : Direct.Context}
    {declaration : Decl .impure}
    {info : Direct.FunctionInfo}
    (emission :
      RuntimeRefinement.FunctionEmission directContext baseContext declaration
        emitted.definition info code)
    (parametersReady :
      NameReadiness.JoinParametersResolverReady directContext
        declaration.params.toList)
    (boxedParametersReady :
      NameReadiness.BoxedEntryParametersReady
        baseContext declaration) :
    FunctionParameterLocalBoundary directContext
      clightContext lowered.function emitted.bodyInitialLoweringState
      (directContext.currentParameters.toList.filter
        fun parameter => !parameter.type.isVoid) := by
  obtain ⟨hcontext, hinfo, hactive, hvalue, hemission⟩ := emission
  intro parameter currentMember
  have filteredMember :
      parameter ∈
        declaration.params.toList.filter
          (fun parameter => !parameter.type.isVoid) := by
    simpa [hcontext] using currentMember
  have parameterMember :
      parameter ∈ declaration.params.toList :=
    (List.mem_filter.mp filteredMember).1
  have resolverReady :=
    parametersReady.parameter parameterMember
  by_cases hboxed :
      baseContext.closureMaxArgs < declaration.params.size ∧
        info.boxedName = true
  · let argsParameter : Surface.Parameter := {
      type := .pointer .leanObjectPointer
      name := some "_args"
    }
    have definitionParameters :
        emitted.definition.parameters = [argsParameter] := by
      simpa [argsParameter] using
        emitFunctionDefinition_boxed_parameters
          hinfo hactive hvalue hboxed hemission
    have argsMember :
        argsParameter ∈ emitted.definition.parameters := by
      rw [definitionParameters]
      exact List.mem_cons_self
    obtain ⟨argsLocal, _argsResultMember⟩ :=
      lowerParameters_member_generatedLocal
        emitted.parametersLowering argsMember rfl
    have outerEmission :
        Direct.boxedArgumentDeclarations directContext declaration =
          .ok emitted.surfaceOuterBefore :=
      (LeanCodegen.EmitC.DeclarationSimulation.EmittedFunctionStartPlacement.boxedOuterEmission
        emitted hcontext hinfo hactive hvalue hboxed hemission).1
    have outerLowering :
        BoxedArgumentListLowering directContext clightContext
          declaration.params.toList.zipIdx
          emitted.surfaceOuterBefore emitted.parameterState
          emitted.clightOuterBefore
          emitted.bodyInitialLoweringState :=
      boxedArgumentDeclarations_lowering
        outerEmission emitted.outerBeforeLowering
    have storeLowering :
        BoxedArgumentListStoreLowering directContext clightContext
          argsLocal.binding declaration.params.toList.zipIdx
          emitted.surfaceOuterBefore emitted.parameterState
          emitted.clightOuterBefore
          emitted.bodyInitialLoweringState :=
      BoxedArgumentListStoreLowering.ofLowering
        outerLowering argsLocal.resolves
    obtain ⟨index, indexedMember⟩ :=
      exists_mem_zipIdx_of_mem parameterMember
    obtain ⟨boxedLocal, boxedVariableMember⟩ :=
      boxedArgumentListStoreLowering_parameterGeneratedLocal
        storeLowering indexedMember
    have parameterEmission :
        Direct.parameterExpression parameter =
          .ok (.local
            (Direct.binderName parameter.binderName)
            .leanObjectPointer) := by
      unfold Direct.parameterExpression
      rw [boxedParametersReady.parameter hinfo hboxed
        parameterMember]
      rfl
    let generatedAtBody :
        GeneratedJoinParameterLocal clightContext
          emitted.bodyInitialLoweringState parameter := {
      destinationName :=
        Direct.binderName parameter.binderName
      destinationSurfaceType := .leanObjectPointer
      generatedLocal := boxedLocal
      parameterEmission := parameterEmission
    }
    let parameterLocal :=
      JoinParameterLocal.ofGenerated
        generatedAtBody resolverReady
    have functionVariableMember :
        (boxedLocal.binding.identifier,
          boxedLocal.binding.type) ∈
          lowered.function.variables :=
      EmittedFunctionStartPlacement.bodyInitialVariableMemberInFunction
        emitted
        boxedVariableMember
    exact
      ⟨FunctionParameterLocal.ofParameterLocal
        parameterLocal
        (List.mem_append.mpr <|
          .inr <| by
            change
              (boxedLocal.binding.identifier,
                boxedLocal.binding.type) ∈
                lowered.function.variables
            exact functionVariableMember)⟩
  · have paramsNotEmpty :
        declaration.params.isEmpty = false := by
      cases hempty : declaration.params.isEmpty with
      | false =>
          rfl
      | true =>
          have params_eq :
              declaration.params = #[] :=
            Array.isEmpty_iff.mp hempty
          simp [params_eq] at parameterMember
    have definitionParameters :=
      emitFunctionDefinition_parameters
        hinfo hactive hvalue hemission
    dsimp only at definitionParameters
    rw [← hcontext] at definitionParameters
    have ordinaryParameters :
        (declaration.params.toList.filter
          fun parameter => !parameter.type.isVoid).mapM
            Direct.parameterToSurface =
          .ok emitted.definition.parameters := by
      simpa [ConstructorCorrespondence.emitDefinitionParameters,
        paramsNotEmpty, hcontext, hboxed] using
        definitionParameters
    rcases resolverReady with
      ⟨surfaceType, parameterEmission, localEmission⟩
    let surfaceParameter : Surface.Parameter := {
      type := surfaceType
      name := some (Direct.binderName parameter.binderName)
    }
    have surfaceParameterEmission :
        Direct.parameterToSurface parameter =
          .ok surfaceParameter := by
      have typeEmission :=
        Direct.parameterExpression_type parameterEmission
      simp [Direct.parameterToSurface, surfaceParameter,
        typeEmission]
      rfl
    have surfaceParameterMember :
        surfaceParameter ∈ emitted.definition.parameters :=
      parameterToSurface_result_mem ordinaryParameters
        filteredMember surfaceParameterEmission
    obtain ⟨ordinaryLocal, ordinaryResultMember⟩ :=
      lowerParameters_member_generatedLocal
        emitted.parametersLowering surfaceParameterMember rfl
    let generatedAtParameters :
        GeneratedJoinParameterLocal clightContext
          emitted.parameterState parameter := {
      destinationName :=
        Direct.binderName parameter.binderName
      destinationSurfaceType := surfaceType
      generatedLocal := ordinaryLocal
      parameterEmission := parameterEmission
    }
    let generatedAtBody :=
      generatedAtParameters.rebaseLoweringState
        (fun {_name _binding} resolved =>
          ToClight.lowerStatements_preservesLocal clightContext
            emitted.surfaceOuterBefore emitted.parameterState
            emitted.clightOuterBefore
            emitted.bodyInitialLoweringState
            _name _binding emitted.outerBeforeLowering resolved)
    let parameterLocal :=
      JoinParameterLocal.ofGenerated
        generatedAtBody
        ⟨surfaceType, parameterEmission, localEmission⟩
    have functionParameterMember :
        (ordinaryLocal.binding.identifier,
          ordinaryLocal.binding.type) ∈
          lowered.function.parameters := by
      rw [
        LeanCodegen.EmitC.DeclarationSimulation.EmittedFunctionStartPlacement.functionParameters
          emitted]
      exact ordinaryResultMember
    exact
      ⟨FunctionParameterLocal.ofParameterLocal
        parameterLocal
        (List.mem_append.mpr <|
          .inl <| by
            change
              (ordinaryLocal.binding.identifier,
                ordinaryLocal.binding.type) ∈
                lowered.function.parameters
            exact functionParameterMember)⟩

/--
Transport the exact generated current-parameter locals from the emitted body
entry to a selected declared-join entry.
-/
theorem
    EmittedFunctionDeclaredJoinCorePlacement.currentFunctionParameterLocals
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {code : Code .impure}
    {clightContext : ToClight.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    {emitted :
      EmittedFunctionStartPlacement directContext code clightContext
        lowered continuation}
    {target : FunDecl .impure}
    (core :
      EmittedFunctionDeclaredJoinCorePlacement emitted target)
    {baseContext : Direct.Context}
    {declaration : Decl .impure}
    {info : Direct.FunctionInfo}
    (emission :
      RuntimeRefinement.FunctionEmission directContext baseContext declaration
        emitted.definition info code)
    (parametersReady :
      NameReadiness.JoinParametersResolverReady directContext
        declaration.params.toList)
    (boxedParametersReady :
      NameReadiness.BoxedEntryParametersReady
        baseContext declaration) :
    FunctionParameterLocalBoundary directContext
      clightContext lowered.function core.bodyInitialLoweringState
      (directContext.currentParameters.toList.filter
        fun parameter => !parameter.type.isVoid) :=
  FunctionParameterLocalBoundary.rebaseLoweringState
    (fun {_name _binding} resolved =>
      ToClight.lowerStatements_preservesLocal clightContext
        core.surfaceCodeBefore emitted.bodyInitialLoweringState
        core.clightCodeBefore core.bodyInitialLoweringState
        _name _binding core.codeBeforeLowering resolved)
    (EmittedFunctionStartPlacement.currentFunctionParameterLocals
      emitted emission parametersReady boxedParametersReady)

end LeanCodegen.EmitC.Simulation
