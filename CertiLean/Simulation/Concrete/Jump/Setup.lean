/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Entry.Params
import CertiLean.Simulation.Jump.Resolved
import CertiLean.Simulation.Lexical.Entry
import CertiLean.ToClight.LP64

/-!
# Concrete jump setup

The compiler-only half of a concrete jump: the generated destination of every join
parameter and the structural setup certificate.
-/

/-!
## Concrete destinations for world-indexed jumps

Join-parameter discovery is a compiler fact: declaration lowering selects one
exact generated local, and the checked join placement proves that local belongs
to the enclosing Clight function. Concrete execution additionally needs the
stack block allocated to that local.

This module packages those facts without choosing a runtime value, cast, store,
or allocation world. The world-indexed argument executor can therefore reuse
the same destination through both captured and erased argument steps.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/--
One exact generated local of a jump destination in its enclosing function: a
join parameter among the automatic variables, or a parameter of the function
itself, which a self tail call reassigns.
-/
structure AllocationJumpDestination
    (directContext : Direct.Context)
    (function : Clight.Function)
    (loweringState : ToClight.State)
    (parameter : Param .impure)
    extends
      JoinParameterLocal directContext LP64ClightContext.context
        loweringState parameter where
  functionMember :
    (generatedLocal.binding.identifier, generatedLocal.binding.type) ∈
      function.parameters ++ function.variables

/-- Generated destinations for every parameter in a jump suffix. -/
def AllocationJumpDestinationBoundary
    (directContext : Direct.Context)
    (function : Clight.Function)
    (loweringState : ToClight.State)
    (parameters : List (Param .impure)) : Prop :=
  ∀ parameter ∈ parameters,
    Nonempty
      (AllocationJumpDestination directContext function loweringState
        parameter)

namespace AllocationJumpDestination

/--
Forget runtime allocation membership and retain the exact generated local
origin of this join parameter.
-/
def toLocalBindingOrigin
    {directContext : Direct.Context}
    {function : Clight.Function}
    {loweringState : ToClight.State}
    {parameter : Param .impure}
    (destination :
      AllocationJumpDestination directContext function loweringState
        parameter) :
    LocalBindingOrigin directContext LP64ClightContext.context
      loweringState parameter.fvarId where
  sourceName := destination.destinationName
  sourceSurfaceType := destination.destinationSurfaceType
  binding := destination.generatedLocal.binding
  localEmission := destination.parameterLocalEmission
  bindingLookup := destination.generatedLocal.resolves
  typeTranslation := destination.generatedLocal.typeTranslation
  variableKind := destination.generatedLocal.kind

/-- Attach enclosing-function membership to a compiler destination. -/
def ofCompiler
    {directContext : Direct.Context}
    {function : Clight.Function}
    {loweringState : ToClight.State}
    {parameter : Param .impure}
    (compiler :
      JoinParameterLocal directContext LP64ClightContext.context
        loweringState parameter)
    (functionMember :
      (compiler.generatedLocal.binding.identifier,
          compiler.generatedLocal.binding.type) ∈
        function.variables) :
    AllocationJumpDestination directContext function loweringState
      parameter where
  toJoinParameterLocal := compiler
  functionMember := List.mem_append_right _ functionMember

/--
The exact generated local of a current function parameter is a jump
destination of its function.
-/
def ofFunctionParameter
    {directContext : Direct.Context}
    {function : Clight.Function}
    {loweringState : ToClight.State}
    {parameter : Param .impure}
    (parameterLocal :
      FunctionParameterLocal directContext LP64ClightContext.context
        function loweringState parameter) :
    AllocationJumpDestination directContext function loweringState
      parameter where
  toJoinParameterLocal :=
    parameterLocal.toJoinParameterLocal
  functionMember := parameterLocal.functionMember

/-- Recover the concrete stack block allocated to this destination. -/
theorem allocatedBlock
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {parameter : Param .impure}
    (destination :
      AllocationJumpDestination directContext function loweringState
        parameter)
    (allocation :
      ClightSemantics.FunctionEntry1LocalAllocation model function
        targetLocals) :
    ∃ block,
      targetLocals destination.generatedLocal.binding.identifier =
        some (block, destination.generatedLocal.binding.type) :=
  allocation.elim (·.localLookup destination.functionMember)

/-- Generated impure join parameters always use by-value local access. -/
theorem byValue
    {directContext : Direct.Context}
    {function : Clight.Function}
    {loweringState : ToClight.State}
    {parameter : Param .impure}
    (destination :
      AllocationJumpDestination directContext function loweringState
        parameter) :
    ClightSemantics.ByValueType destination.generatedLocal.binding.type :=
  generatedLocal_byValue_of_impureType destination.generatedLocal
    (parameterExpression_type destination.parameterEmission)

/-- Re-index a destination after lowering preserves its local list. -/
def rebaseLoweringState
    {directContext : Direct.Context}
    {function : Clight.Function}
    {initialLoweringState finalLoweringState : ToClight.State}
    {parameter : Param .impure}
    (localsEqual :
      finalLoweringState.locals = initialLoweringState.locals)
    (destination :
      AllocationJumpDestination directContext function
        initialLoweringState parameter) :
    AllocationJumpDestination directContext function finalLoweringState
      parameter where
  toJoinParameterLocal :=
    destination.toJoinParameterLocal.rebaseLoweringState
      (fun {name binding} lookup => by
        simpa only [localsEqual] using lookup)
  functionMember := destination.functionMember

/-- Rebasing preserves the exact generated local binding. -/
@[simp]
theorem rebaseLoweringState_binding
    {directContext : Direct.Context}
    {function : Clight.Function}
    {initialLoweringState finalLoweringState : ToClight.State}
    {parameter : Param .impure}
    (localsEqual :
      finalLoweringState.locals = initialLoweringState.locals)
    (destination :
      AllocationJumpDestination directContext function
        initialLoweringState parameter) :
    (destination.rebaseLoweringState
        localsEqual).generatedLocal.binding =
      destination.generatedLocal.binding :=
  rfl

end AllocationJumpDestination

namespace AllocationJumpDestinationBoundary

/--
Collect exact local origins aligned with the complete selected parameter list.
-/
noncomputable def toParameterOrigins
    {directContext : Direct.Context}
    {function : Clight.Function}
    {loweringState : ToClight.State}
    {parameters : List (Param .impure)}
    (destinations :
      AllocationJumpDestinationBoundary directContext function
        loweringState parameters) :
    ParameterVariableData
      (LocalBindingOrigin directContext LP64ClightContext.context
        loweringState)
      parameters := by
  induction parameters with
  | nil =>
      exact .nil
  | cons parameter parameters inductionHypothesis =>
      let destination :=
        Classical.choice (destinations parameter (by simp))
      exact
        .cons destination.toLocalBindingOrigin
          (inductionHypothesis
            (fun candidate member =>
              destinations candidate (by simp [member])))

/-- Select the destination for the head parameter. -/
theorem head
    {directContext : Direct.Context}
    {function : Clight.Function}
    {loweringState : ToClight.State}
    {parameter : Param .impure}
    {parameters : List (Param .impure)}
    (destinations :
      AllocationJumpDestinationBoundary directContext function
        loweringState (parameter :: parameters)) :
    Nonempty
      (AllocationJumpDestination directContext function loweringState
        parameter) :=
  destinations parameter (by simp)

/-- Restrict a destination boundary to the remaining parameter suffix. -/
theorem tail
    {directContext : Direct.Context}
    {function : Clight.Function}
    {loweringState : ToClight.State}
    {parameter : Param .impure}
    {parameters : List (Param .impure)}
    (destinations :
      AllocationJumpDestinationBoundary directContext function
        loweringState (parameter :: parameters)) :
    AllocationJumpDestinationBoundary directContext function
      loweringState parameters := by
  intro candidate member
  exact destinations candidate (by simp [member])

/-- Re-index every destination across a local-list-preserving step. -/
theorem rebaseLoweringState
    {directContext : Direct.Context}
    {function : Clight.Function}
    {initialLoweringState finalLoweringState : ToClight.State}
    {parameters : List (Param .impure)}
    (localsEqual :
      finalLoweringState.locals = initialLoweringState.locals)
    (destinations :
      AllocationJumpDestinationBoundary directContext function
        initialLoweringState parameters) :
    AllocationJumpDestinationBoundary directContext function
      finalLoweringState parameters := by
  intro parameter member
  rcases destinations parameter member with ⟨destination⟩
  exact ⟨destination.rebaseLoweringState localsEqual⟩

end AllocationJumpDestinationBoundary

end CertiLean.CompCert.V318.Concrete.Runtime

/-!
## Structural setup for world-indexed jumps

This module isolates the compiler-only half of a concrete jump.
The certificate selects the exact generated label and body lowering, and it
relocates every lexical local to the selected label state. It intentionally
contains no source heap, allocation world, target memory, or argument
execution; those are supplied by the world-indexed jump executor.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/--
Compiler structure shared by execution and recursive-entry assembly for one
selected world-indexed jump to the join `declaration`, whose lexical history
at its declaration is `captureHistory`. The relocation fields concern only
that history extended by the join's parameters, and the join parameters of the
joins it captures. The join's label may sit anywhere in the generated function
(`ResolvedJoinPlacement`), and every generated local of a join parameter is a
variable of the function.
-/
structure AllocationJumpStructuralSetup
    {model : ClightSemantics.Model}
    (directContext : Direct.Context)
    (lowered : ToClight.LoweredFunction)
    {fvarId : FVarId}
    {declaration : FunDecl .impure}
    (initialLoweringState : ToClight.State)
    (continuation : ClightSemantics.Continuation model)
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    {captureScope : Scope}
    {captureJoins : JoinEnv}
    (captureHistory :
      JoinHistory globals limits captureScope captureJoins) :
    Type where
  label : Clight.Ident
  bodyContinuation : ClightSemantics.Continuation model
  joinPlacement :
    ResolvedJoinPlacement directContext LP64ClightContext.context declaration
      lowered label continuation bodyContinuation
  parameterLocalMember :
    ∀ {basicInitialLoweringState : ToClight.State} {parameter : Param .impure},
      parameter ∈ declaration.params.toList →
      ∀ {destinationName : String} {destinationSurfaceType : Surface.CType},
        Direct.parameterExpression parameter =
            .ok (.local destinationName destinationSurfaceType) →
        ∀ generatedLocal :
            GeneratedLocalBindingCertificate LP64ClightContext.context
              basicInitialLoweringState destinationSurfaceType destinationName,
          basicInitialLoweringState.SourceIdentifiersAgree
              LP64ClightContext.context →
            (generatedLocal.binding.identifier, generatedLocal.binding.type) ∈
              lowered.function.variables
  bodyLowering :
    SingletonEmittedCodeLowering directContext LP64ClightContext.context
      declaration.value joinPlacement.body
      joinPlacement.bodyInitialLoweringState
      joinPlacement.bodyFinalLoweringState
      joinPlacement.labelBodyStatements
  relocateLocalOrigins :
    initialLoweringState.SourceIdentifiersAgree LP64ClightContext.context →
      LocalBindingHistory directContext LP64ClightContext.context
          initialLoweringState
          (captureHistory.addParams declaration.params.toList) →
        LocalBindingRelocationHistory directContext
          LP64ClightContext.context initialLoweringState
          joinPlacement.bodyInitialLoweringState
          (captureHistory.addParams declaration.params.toList)
  relocateJoinLocals :
    initialLoweringState.SourceIdentifiersAgree LP64ClightContext.context →
      LexicalJoinReadiness model LP64ClightContext.context
          directContext captureScope captureJoins →
        LexicalJoinParameterLocals LP64ClightContext.context
            initialLoweringState captureScope captureJoins →
          LexicalJoinParameterLocals LP64ClightContext.context
            joinPlacement.bodyInitialLoweringState captureScope captureJoins
  currentParameterLocals :
    FunctionParameterLocalBoundary directContext
      LP64ClightContext.context lowered.function
      joinPlacement.bodyInitialLoweringState
      (directContext.currentParameters.toList.filter
        fun parameter => !parameter.type.isVoid)

/--
`emitted` is the emitted function of the declaration `declaration` of the
function section `resolved`: the declaration is a member of the section,
`directContext` is the emitter context of the declaration, the emitter
resolves the declaration to a function `info` that is neither an initializer
nor a simple ground value, the declaration's value is the code of `emitted`,
and the emitter produces the C definition of `emitted` for the declaration.
-/
structure EmittedFunctionSectionMember
    {model : ClightSemantics.Model}
    (resolved : Resolve.FunctionSection)
    (runtime : Resolve.RuntimeBoundary)
    (declaration : Decl .impure)
    {directContext : Direct.Context}
    {code : Code .impure}
    {clightContext : ToClight.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    (emitted :
      EmittedFunctionStartPlacement directContext code clightContext
        lowered continuation) : Type where
  declarationMember :
    declaration ∈ resolved.internalized.declarations.toList
  info : Direct.FunctionInfo
  context_eq :
    directContext = {
      resolved.context runtime with
      currentFunction := declaration.name
      currentParameters := declaration.params
    }
  requireFunction_eq :
    Direct.requireFunction (resolved.context runtime) declaration.name =
      .ok info
  active :
    ¬(info.hasInitAttribute || info.declarationMode = .simpleGround)
  value_eq : declaration.value = .code code
  emission :
    Direct.emitFunctionDefinition (resolved.context runtime) declaration =
      .ok (some emitted.definition)

namespace AllocationJumpStructuralSetup

/--
The structural setup of a jump, at every lowering state, to the join `target`
declared in the body of `emitted`, the emitted function of a declaration of a
certified function section, with lexical history `captureHistory` at the join
declaration. `origins` gives the emitted origins of the locals of
`captureHistory` and of `target`'s parameters, and `joinOrigins` those of the
parameters of the captured joins.
-/
noncomputable def ofSectionMember
    {model : ClightSemantics.Model}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {output : String}
    (certificate :
      Pipeline.FunctionSectionCertificate resolved runtime
        LP64ClightContext.context output)
    {directContext : Direct.Context}
    {code : Code .impure}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation : ClightSemantics.Continuation model}
    {emitted :
      EmittedFunctionStartPlacement directContext code
        LP64ClightContext.context lowered functionContinuation}
    {declaration : Decl .impure}
    (member :
      EmittedFunctionSectionMember resolved runtime declaration emitted)
    {target : FunDecl .impure}
    (core : EmittedFunctionDeclaredJoinCorePlacement emitted target)
    {fvarId : FVarId}
    {initialLoweringState : ToClight.State}
    {continuation : ClightSemantics.Continuation model}
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    {captureScope : Scope}
    {captureJoins : JoinEnv}
    {captureHistory :
      JoinHistory globals limits captureScope captureJoins}
    (origins :
      VariableHistory
        (EmittedFunctionLocalOrigin directContext emitted)
        (captureHistory.addParams target.params.toList))
    (joinOrigins :
      EmittedFunctionJoinParameterOrigins directContext emitted captureScope
        captureJoins) :
    AllocationJumpStructuralSetup directContext lowered
      (fvarId := fvarId) (declaration := target)
      initialLoweringState continuation captureHistory := by
  let joinPlacement :=
    CertifiedJoinPlacement.ofFunctionSectionCertificate certificate
      member.declarationMember core member.context_eq
      member.requireFunction_eq member.active member.value_eq
      member.emission LP64ClightContext.sourceIdentifiersInjective
  let labelPlacement :=
    joinPlacement.toJumpLabelPlacement
      (jumpContinuation := continuation)
  let declared : LoweredFunctionDeclaredJoinPlacement joinPlacement := {
    parameterDeclaration := core.surfacePlacement.parameterDeclaration
  }
  exact {
    label := core.label
    bodyContinuation :=
      ClightSemantics.Continuation.afterSourceSeq
        labelPlacement.codeAfter
        (ClightSemantics.Continuation.afterSourceSeq
          labelPlacement.outerAfter continuation.callContinuation)
    joinPlacement := joinPlacement.toResolvedJoin continuation
    parameterLocalMember := fun {_ _} parameterMember {_ _} parameterEmission generatedLocal
        loweringIdentifiers =>
      declared.parameterLocalMemberInFunction parameterMember parameterEmission
        generatedLocal loweringIdentifiers
    bodyLowering :=
      Classical.choice <|
        SingletonEmittedCodeLowering.ofLowering
          joinPlacement.surfacePlacement.bodyEmission
          joinPlacement.bodyLowering
    relocateLocalOrigins := fun identifiersAgree bindings =>
      ({ identifiersAgree := identifiersAgree
         origins := origins } :
          LocalOriginHistoryBoundary directContext emitted _
            initialLoweringState).relocateBindingsAtDeclaredJoin core bindings
    relocateJoinLocals := fun identifiersAgree readiness locals =>
      locals.relocateAtDeclaredJoin core identifiersAgree joinOrigins
        readiness
    currentParameterLocals :=
      EmittedFunctionDeclaredJoinCorePlacement.currentFunctionParameterLocals
        core
        ⟨member.context_eq, member.requireFunction_eq, member.active,
          member.value_eq, member.emission⟩
        (by
          rw [member.context_eq]
          simpa [FunctionContext.forDeclaration] using
            certificate.functionParametersCNamesReady
              member.declarationMember)
        (certificate.boxedEntryParametersReady member.declarationMember)
  }

end AllocationJumpStructuralSetup

end CertiLean.CompCert.V318.Concrete.Runtime
