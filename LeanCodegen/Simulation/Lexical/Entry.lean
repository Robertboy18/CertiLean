/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Lexical.Origin
import LeanCodegen.Simulation.Lexical.Ready

/-!
# The lexical certificate at an entry

The source-side facts that vary together at a recursive entry: readiness of
the current LCNF code, the lexical scope and its join-history prefix, agreement of that
prefix with the runtime join environment, and exact generated-Clight reads for the
locals the scope admits. These facts are kept apart from state and memory refinement, so
that bindings the runtime retains from earlier scopes are never mistaken for generated C
locals visible in the selected block.

`LexicalJoinReadiness` records static generated-C readiness for every visible
join, with lemmas for the empty prefix, added variables and parameters, restriction and
insertion. `LexicalEntry` is the complete certificate. Its `Resources` build
it at a root, and it is transported across same-scope steps, readiness changes,
lowering and jump selection (`SelectedJoin`, `selectJoin`). The module also relocates visible join-parameter locals to a selected
generated label body (`relocateAtDeclaredJoin`) and enters the continuation of a
non-tail let (`letNext`).
-/

/-!
## Lexical certificate at an execution entry

This module packages the source facts that vary together at a recursive
entry:

* readiness of the exact current LCNF code;
* the lexical scope and its join-history prefix;
* agreement of that prefix with the concrete runtime join environment;
* exact generated-Clight reads for the locals admitted by the scope.

Keeping this certificate separate from state and memory refinement prevents
the runtime's retained historical bindings from being mistaken for generated C
locals visible in the selected block.
-/

namespace LeanCodegen.EmitC.Simulation

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC.RuntimeRefinement

/--
Static generated-C readiness for every join visible in one lexical prefix.

The runtime join environment can retain declarations outside the current
scope, so the certificate is indexed by both lexical membership and the exact
lexical join lookup.
-/
structure LexicalJoinReadiness
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context)
    (directContext : Direct.Context)
    (scope : Scope)
    (joins : JoinEnv) : Prop where
  parameters :
    ∀ {fvarId arity declaration},
      scope.joins fvarId arity →
        joins fvarId = some declaration →
          NameReadiness.JoinParametersResolverReady
            directContext declaration.params.toList
  cNames :
    ∀ {fvarId arity declaration},
      scope.joins fvarId arity →
        joins fvarId = some declaration →
          NameReadiness.CodeCNamesReady
            directContext declaration.value
  jumpTypes :
    ∀ {fvarId arity declaration},
      scope.joins fvarId arity →
        joins fvarId = some declaration →
          LeanCodegen.EmitC.Readiness.CodeJumpTypesReady
            directContext declaration.value
  selfCalls :
    ∀ {fvarId arity declaration},
      scope.joins fvarId arity →
        joins fvarId = some declaration →
          LeanCodegen.EmitC.Readiness.CodeSelfCallsReady
            directContext.currentFunction
            directContext.currentParameters.toList declaration.value
  partialApplications :
    ∀ {fvarId arity declaration},
      scope.joins fvarId arity →
        joins fvarId = some declaration →
          Nonempty
            (PartialApplicationReadiness.CodeReady
              model directContext clightContext declaration.value)
  objectRepresentations :
    ∀ {fvarId arity declaration},
      scope.joins fvarId arity →
        joins fvarId = some declaration →
          ObjectRepresentationReadiness.CodeReady
            directContext declaration.value
  resolution :
    ∀ {fvarId arity declaration},
      scope.joins fvarId arity →
        joins fvarId = some declaration →
          Nonempty
            (JoinResolutionReadiness.JoinAgreement
              directContext declaration)
  joinResolution :
    ∀ {fvarId arity declaration},
      scope.joins fvarId arity →
        joins fvarId = some declaration →
          Nonempty
            (JoinResolutionReadiness.CodeReady
              directContext declaration.value)

namespace LexicalJoinReadiness

/-- No join is visible in the empty lexical prefix. -/
theorem empty
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context)
    (directContext : Direct.Context) :
    LexicalJoinReadiness
      model clightContext directContext Scope.empty JoinEnv.empty := by
  constructor <;> intro fvarId arity declaration inScope found
  · exact False.elim inScope
  · exact False.elim inScope
  · exact False.elim inScope
  · exact False.elim inScope
  · exact False.elim inScope
  · exact False.elim inScope
  · exact False.elim inScope
  · exact False.elim inScope

/-- Adding a local variable leaves visible join readiness unchanged. -/
theorem addVariable
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {directContext : Direct.Context}
    {scope : Scope}
    {joins : JoinEnv}
    (ready :
      LexicalJoinReadiness
        model clightContext directContext scope joins)
    (fvarId : FVarId) :
    LexicalJoinReadiness
      model clightContext directContext
        (scope.addVariable fvarId) joins where
  parameters inScope found :=
    ready.parameters inScope found
  cNames inScope found :=
    ready.cNames inScope found
  jumpTypes inScope found :=
    ready.jumpTypes inScope found
  selfCalls inScope found :=
    ready.selfCalls inScope found
  partialApplications inScope found :=
    ready.partialApplications inScope found
  objectRepresentations inScope found :=
    ready.objectRepresentations inScope found
  resolution inScope found :=
    ready.resolution inScope found
  joinResolution inScope found :=
    ready.joinResolution inScope found

/-- Adding function parameters leaves visible join readiness unchanged. -/
theorem addParams
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {directContext : Direct.Context}
    {scope : Scope}
    {joins : JoinEnv}
    (ready :
      LexicalJoinReadiness
        model clightContext directContext scope joins) :
    (parameters : List (Param .impure)) →
      LexicalJoinReadiness
        model clightContext directContext
          (scope.addParams parameters) joins
  | [] => ready
  | parameter :: parameters =>
      (ready.addVariable parameter.fvarId).addParams parameters

/--
Restrict visible join readiness to an earlier lexical prefix and its agreeing
join environment.
-/
theorem restrict
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {directContext : Direct.Context}
    {smallerScope largerScope : Scope}
    {smallerJoins largerJoins : JoinEnv}
    (ready :
      LexicalJoinReadiness
        model clightContext directContext largerScope largerJoins)
    (extension :
      ScopeExtension smallerScope largerScope)
    (agreement :
      JoinEnv.AgreesOnLexicalJoins
        smallerScope smallerJoins largerJoins) :
    LexicalJoinReadiness
      model clightContext directContext smallerScope smallerJoins where
  parameters inScope found :=
    ready.parameters
      (extension.joins _ _ inScope)
      ((agreement _ _ inScope).symm.trans found)
  cNames inScope found :=
    ready.cNames
      (extension.joins _ _ inScope)
      ((agreement _ _ inScope).symm.trans found)
  jumpTypes inScope found :=
    ready.jumpTypes
      (extension.joins _ _ inScope)
      ((agreement _ _ inScope).symm.trans found)
  selfCalls inScope found :=
    ready.selfCalls
      (extension.joins _ _ inScope)
      ((agreement _ _ inScope).symm.trans found)
  partialApplications inScope found :=
    ready.partialApplications
      (extension.joins _ _ inScope)
      ((agreement _ _ inScope).symm.trans found)
  objectRepresentations inScope found :=
    ready.objectRepresentations
      (extension.joins _ _ inScope)
      ((agreement _ _ inScope).symm.trans found)
  resolution inScope found :=
    ready.resolution
      (extension.joins _ _ inScope)
      ((agreement _ _ inScope).symm.trans found)
  joinResolution inScope found :=
    ready.joinResolution
      (extension.joins _ _ inScope)
      ((agreement _ _ inScope).symm.trans found)

/-- Add one newly declared join and retain readiness for every older join. -/
theorem insert
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {directContext : Direct.Context}
    {scope : Scope}
    {joins : JoinEnv}
    (ready :
      LexicalJoinReadiness
        model clightContext directContext scope joins)
    (declaration : FunDecl .impure)
    (parametersCNames :
      NameReadiness.JoinParametersResolverReady
        directContext declaration.params.toList)
    (bodyCNames :
      NameReadiness.CodeCNamesReady
        directContext declaration.value)
    (bodyJumpTypes :
      LeanCodegen.EmitC.Readiness.CodeJumpTypesReady
        directContext declaration.value)
    (bodySelfCalls :
      LeanCodegen.EmitC.Readiness.CodeSelfCallsReady
        directContext.currentFunction directContext.currentParameters.toList
        declaration.value)
    (bodyPartialApplications :
      Nonempty
        (PartialApplicationReadiness.CodeReady
          model directContext clightContext declaration.value))
    (bodyObjectRepresentations :
      ObjectRepresentationReadiness.CodeReady
        directContext declaration.value)
    (resolution :
      JoinResolutionReadiness.JoinAgreement
        directContext declaration)
    (bodyJoinResolution :
      JoinResolutionReadiness.CodeReady
        directContext declaration.value) :
    LexicalJoinReadiness model clightContext directContext
      (scope.addJoin declaration.fvarId declaration.params.size)
      (joins.insert declaration) := by
  constructor <;>
    intro fvarId arity selectedDeclaration inScope found <;>
    by_cases identifier_eq : fvarId = declaration.fvarId
  · subst fvarId
    simp only [JoinEnv.insert, beq_self_eq_true, ite_true] at found
    have declaration_eq : declaration = selectedDeclaration :=
      Option.some.inj found
    subst selectedDeclaration
    exact parametersCNames
  · have oldJoin : scope.joins fvarId arity := by
      change
        (fvarId = declaration.fvarId ∧
            arity = declaration.params.size) ∨
          scope.joins fvarId arity
        at inScope
      exact inScope.elim
        (fun newJoin => False.elim (identifier_eq newJoin.1))
        id
    have oldFound :
        joins fvarId = some selectedDeclaration := by
      simpa only [JoinEnv.insert,
        beq_false_of_ne identifier_eq,
        Bool.false_eq_true, ite_false] using found
    exact ready.parameters oldJoin oldFound
  · subst fvarId
    simp only [JoinEnv.insert, beq_self_eq_true, ite_true] at found
    have declaration_eq : declaration = selectedDeclaration :=
      Option.some.inj found
    subst selectedDeclaration
    exact bodyCNames
  · have oldJoin : scope.joins fvarId arity := by
      change
        (fvarId = declaration.fvarId ∧
            arity = declaration.params.size) ∨
          scope.joins fvarId arity
        at inScope
      exact inScope.elim
        (fun newJoin => False.elim (identifier_eq newJoin.1))
        id
    have oldFound :
        joins fvarId = some selectedDeclaration := by
      simpa only [JoinEnv.insert,
        beq_false_of_ne identifier_eq,
        Bool.false_eq_true, ite_false] using found
    exact ready.cNames oldJoin oldFound
  · subst fvarId
    simp only [JoinEnv.insert, beq_self_eq_true, ite_true] at found
    have declaration_eq : declaration = selectedDeclaration :=
      Option.some.inj found
    subst selectedDeclaration
    exact bodyJumpTypes
  · have oldJoin : scope.joins fvarId arity := by
      change
        (fvarId = declaration.fvarId ∧
            arity = declaration.params.size) ∨
          scope.joins fvarId arity
        at inScope
      exact inScope.elim
        (fun newJoin => False.elim (identifier_eq newJoin.1))
        id
    have oldFound :
        joins fvarId = some selectedDeclaration := by
      simpa only [JoinEnv.insert,
        beq_false_of_ne identifier_eq,
        Bool.false_eq_true, ite_false] using found
    exact ready.jumpTypes oldJoin oldFound
  · subst fvarId
    simp only [JoinEnv.insert, beq_self_eq_true, ite_true] at found
    have declaration_eq : declaration = selectedDeclaration :=
      Option.some.inj found
    subst selectedDeclaration
    exact bodySelfCalls
  · have oldJoin : scope.joins fvarId arity := by
      change
        (fvarId = declaration.fvarId ∧
            arity = declaration.params.size) ∨
          scope.joins fvarId arity
        at inScope
      exact inScope.elim
        (fun newJoin => False.elim (identifier_eq newJoin.1))
        id
    have oldFound :
        joins fvarId = some selectedDeclaration := by
      simpa only [JoinEnv.insert,
        beq_false_of_ne identifier_eq,
        Bool.false_eq_true, ite_false] using found
    exact ready.selfCalls oldJoin oldFound
  · subst fvarId
    simp only [JoinEnv.insert, beq_self_eq_true, ite_true] at found
    have declaration_eq : declaration = selectedDeclaration :=
      Option.some.inj found
    subst selectedDeclaration
    exact bodyPartialApplications
  · have oldJoin : scope.joins fvarId arity := by
      change
        (fvarId = declaration.fvarId ∧
            arity = declaration.params.size) ∨
          scope.joins fvarId arity
        at inScope
      exact inScope.elim
        (fun newJoin => False.elim (identifier_eq newJoin.1))
        id
    have oldFound :
        joins fvarId = some selectedDeclaration := by
      simpa only [JoinEnv.insert,
        beq_false_of_ne identifier_eq,
        Bool.false_eq_true, ite_false] using found
    exact ready.partialApplications oldJoin oldFound
  · subst fvarId
    simp only [JoinEnv.insert, beq_self_eq_true, ite_true] at found
    have declaration_eq : declaration = selectedDeclaration :=
      Option.some.inj found
    subst selectedDeclaration
    exact bodyObjectRepresentations
  · have oldJoin : scope.joins fvarId arity := by
      change
        (fvarId = declaration.fvarId ∧
            arity = declaration.params.size) ∨
          scope.joins fvarId arity
        at inScope
      exact inScope.elim
        (fun newJoin => False.elim (identifier_eq newJoin.1))
        id
    have oldFound :
        joins fvarId = some selectedDeclaration := by
      simpa only [JoinEnv.insert,
        beq_false_of_ne identifier_eq,
        Bool.false_eq_true, ite_false] using found
    exact ready.objectRepresentations oldJoin oldFound
  · subst fvarId
    simp only [JoinEnv.insert, beq_self_eq_true, ite_true] at found
    have declaration_eq : declaration = selectedDeclaration :=
      Option.some.inj found
    subst selectedDeclaration
    exact ⟨resolution⟩
  · have oldJoin : scope.joins fvarId arity := by
      change
        (fvarId = declaration.fvarId ∧
            arity = declaration.params.size) ∨
          scope.joins fvarId arity
        at inScope
      exact inScope.elim
        (fun newJoin => False.elim (identifier_eq newJoin.1))
        id
    have oldFound :
        joins fvarId = some selectedDeclaration := by
      simpa only [JoinEnv.insert,
        beq_false_of_ne identifier_eq,
        Bool.false_eq_true, ite_false] using found
    exact ready.resolution oldJoin oldFound
  · subst fvarId
    simp only [JoinEnv.insert, beq_self_eq_true, ite_true] at found
    have declaration_eq : declaration = selectedDeclaration :=
      Option.some.inj found
    subst selectedDeclaration
    exact ⟨bodyJoinResolution⟩
  · have oldJoin : scope.joins fvarId arity := by
      change
        (fvarId = declaration.fvarId ∧
            arity = declaration.params.size) ∨
          scope.joins fvarId arity
        at inScope
      exact inScope.elim
        (fun newJoin => False.elim (identifier_eq newJoin.1))
        id
    have oldFound :
        joins fvarId = some selectedDeclaration := by
      simpa only [JoinEnv.insert,
        beq_false_of_ne identifier_eq,
        Bool.false_eq_true, ite_false] using found
    exact ready.joinResolution oldJoin oldFound

end LexicalJoinReadiness

/-- The complete lexical certificate for one recursive entry. -/
structure LexicalEntry
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (refinement :
      JumpRuntimeRefinement
        (Runtime.model primitives) model clightContext)
    (directContext : Direct.Context)
    (loweringState : ToClight.State)
    (targetLocals : ClightSemantics.LocalEnvironment model)
    (targetTemps : ClightSemantics.TempEnvironment model)
    (targetMemory : model.Memory)
    (sourceJoins : JoinEnv)
    (sourceState : Runtime.State)
    (code : Code .impure) : Type where
  globals : GlobalInfo
  globalsCovered :
    LeanCodegen.EmitC.Readiness.ContextCoversGlobals
      directContext globals
  limits : RuntimeLimits
  limits_eq_lean64 :
    limits = RuntimeLimits.lean64
  scope : Scope
  lexicalJoins : JoinEnv
  ready :
    CodeReady globals limits scope code
  cNamesReady :
    NameReadiness.CodeCNamesReady directContext code
  joinResolutionReady :
    Nonempty
      (JoinResolutionReadiness.CodeReady directContext code)
  jumpTypesReady :
    LeanCodegen.EmitC.Readiness.CodeJumpTypesReady directContext code
  selfCallsReady :
    LeanCodegen.EmitC.Readiness.CodeSelfCallsReady
      directContext.currentFunction directContext.currentParameters.toList
      code
  partialApplicationsReady :
    Nonempty
      (PartialApplicationReadiness.CodeReady
        model directContext clightContext code)
  objectRepresentationsReady :
    ObjectRepresentationReadiness.CodeReady directContext code
  history :
    JoinHistory globals limits scope lexicalJoins
  localOrigins :
    LocalBindingHistory directContext clightContext
      loweringState history
  joinsAgree :
    JoinEnv.AgreesOnLexicalJoins scope lexicalJoins sourceJoins
  joinReadiness :
    LexicalJoinReadiness
      model clightContext directContext scope lexicalJoins
  joinLocals :
    LexicalJoinParameterLocals clightContext loweringState
      scope lexicalJoins
  capturedReads :
    ScopedJumpCapturedReadBoundary refinement directContext scope
      loweringState targetLocals targetTemps targetMemory sourceState

namespace LexicalEntry

/--
The runtime, lexical, and lowering resources needed to construct one
entry, excluding whole-code generated-C readiness.

At a complete-program root, emitted-local names and jump representations come
from the checked function-section certificate. Keeping those two facts out of
this record prevents root callers from restating certificate conclusions.
-/
structure Resources
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (refinement :
      JumpRuntimeRefinement
        (Runtime.model primitives) model clightContext)
    (directContext : Direct.Context)
    (loweringState : ToClight.State)
    (targetLocals : ClightSemantics.LocalEnvironment model)
    (targetTemps : ClightSemantics.TempEnvironment model)
    (targetMemory : model.Memory)
    (sourceJoins : JoinEnv)
    (sourceState : Runtime.State)
    (code : Code .impure) : Type where
  globals : GlobalInfo
  globalsCovered :
    LeanCodegen.EmitC.Readiness.ContextCoversGlobals
      directContext globals
  limits : RuntimeLimits
  limits_eq_lean64 :
    limits = RuntimeLimits.lean64
  scope : Scope
  lexicalJoins : JoinEnv
  ready :
    CodeReady globals limits scope code
  history :
    JoinHistory globals limits scope lexicalJoins
  localOrigins :
    LocalBindingHistory directContext clightContext
      loweringState history
  joinsAgree :
    JoinEnv.AgreesOnLexicalJoins scope lexicalJoins sourceJoins
  joinReadiness :
    LexicalJoinReadiness
      model clightContext directContext scope lexicalJoins
  joinLocals :
    LexicalJoinParameterLocals clightContext loweringState
      scope lexicalJoins
  capturedReads :
    ScopedJumpCapturedReadBoundary refinement directContext scope
      loweringState targetLocals targetTemps targetMemory sourceState

/--
Change only the exact current source code at a lexical entry. The replacement
must carry every static readiness certificate under the same lexical scope.
-/
def withReadiness
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement
        (Runtime.model primitives) model clightContext}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {targetMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {initialCode finalCode : Code .impure}
    (entry :
      LexicalEntry refinement directContext loweringState
        targetLocals targetTemps targetMemory sourceJoins sourceState
        initialCode)
    (ready :
      CodeReady entry.globals entry.limits entry.scope finalCode)
    (cNamesReady :
      NameReadiness.CodeCNamesReady directContext finalCode)
    (joinResolutionReady :
      Nonempty
        (JoinResolutionReadiness.CodeReady directContext finalCode))
    (jumpTypesReady :
      LeanCodegen.EmitC.Readiness.CodeJumpTypesReady
        directContext finalCode)
    (selfCallsReady :
      LeanCodegen.EmitC.Readiness.CodeSelfCallsReady
        directContext.currentFunction directContext.currentParameters.toList
        finalCode)
    (partialApplicationsReady :
      Nonempty
        (PartialApplicationReadiness.CodeReady
          model directContext clightContext finalCode))
    (objectRepresentationsReady :
      ObjectRepresentationReadiness.CodeReady directContext finalCode) :
    LexicalEntry refinement directContext loweringState
      targetLocals targetTemps targetMemory sourceJoins sourceState
      finalCode where
  globals := entry.globals
  globalsCovered := entry.globalsCovered
  limits := entry.limits
  limits_eq_lean64 := entry.limits_eq_lean64
  scope := entry.scope
  lexicalJoins := entry.lexicalJoins
  ready := ready
  cNamesReady := cNamesReady
  joinResolutionReady := joinResolutionReady
  jumpTypesReady := jumpTypesReady
  selfCallsReady := selfCallsReady
  partialApplicationsReady := partialApplicationsReady
  objectRepresentationsReady := objectRepresentationsReady
  history := entry.history
  localOrigins := entry.localOrigins
  joinsAgree := entry.joinsAgree
  joinReadiness := entry.joinReadiness
  joinLocals := entry.joinLocals
  capturedReads := entry.capturedReads

/--
Transport the lexical certificate through lowering that preserves every
existing generated-local lookup.
-/
noncomputable def afterLowering
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement
        (Runtime.model primitives) model clightContext}
    {directContext : Direct.Context}
    {initialLoweringState finalLoweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {targetMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {code : Code .impure}
    (entry :
      LexicalEntry refinement directContext initialLoweringState
        targetLocals targetTemps targetMemory sourceJoins sourceState code)
    (preserves :
      ∀ {name binding},
        ToClight.findLocal? name initialLoweringState.locals =
            some binding →
          ToClight.findLocal? name finalLoweringState.locals =
            some binding) :
    LexicalEntry refinement directContext finalLoweringState
      targetLocals targetTemps targetMemory sourceJoins sourceState code where
  globals := entry.globals
  globalsCovered := entry.globalsCovered
  limits := entry.limits
  limits_eq_lean64 := entry.limits_eq_lean64
  scope := entry.scope
  lexicalJoins := entry.lexicalJoins
  ready := entry.ready
  cNamesReady := entry.cNamesReady
  joinResolutionReady := entry.joinResolutionReady
  jumpTypesReady := entry.jumpTypesReady
  selfCallsReady := entry.selfCallsReady
  partialApplicationsReady := entry.partialApplicationsReady
  objectRepresentationsReady := entry.objectRepresentationsReady
  history := entry.history
  localOrigins := entry.localOrigins.rebase preserves
  joinsAgree := entry.joinsAgree
  joinReadiness := entry.joinReadiness
  joinLocals :=
    entry.joinLocals.rebaseLoweringState preserves
  capturedReads :=
    entry.capturedReads.rebaseLoweringStatePreserving preserves

/-- The selected lexical prefix and ready body of one jump. -/
structure SelectedJoin
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement
        (Runtime.model primitives) model clightContext}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {targetMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {fvarId : FVarId}
    {arguments : Array (Arg .impure)}
    {declaration : FunDecl .impure}
    (entry :
      LexicalEntry refinement directContext loweringState
        targetLocals targetTemps targetMemory sourceJoins sourceState
        (.jmp fvarId arguments)) : Type where
  argumentsReady :
    ArgsReady entry.scope arguments
  selection :
    JoinHistory.Selection
      (globals := entry.globals) (limits := entry.limits)
      entry.scope entry.lexicalJoins fvarId arguments.size declaration
  captureLocalOrigins :
    LocalBindingHistory directContext clightContext
      loweringState selection.captureHistory
  captureJoinReadiness :
    LexicalJoinReadiness model clightContext directContext
      selection.captureScope selection.captureJoins
  captureJoinLocals :
    LexicalJoinParameterLocals clightContext loweringState
      selection.captureScope selection.captureJoins
  bodyCNamesReady :
    NameReadiness.CodeCNamesReady
      directContext declaration.value
  parametersCNamesReady :
    NameReadiness.JoinParametersResolverReady
      directContext declaration.params.toList
  parameterGeneratedLocals :
    GeneratedJoinParameterLocalBoundary clightContext
      loweringState declaration.params.toList
  bodyJumpTypesReady :
    LeanCodegen.EmitC.Readiness.CodeJumpTypesReady
      directContext declaration.value
  bodySelfCallsReady :
    LeanCodegen.EmitC.Readiness.CodeSelfCallsReady
      directContext.currentFunction directContext.currentParameters.toList
      declaration.value
  bodyPartialApplicationsReady :
    Nonempty
      (PartialApplicationReadiness.CodeReady
        model directContext clightContext declaration.value)
  bodyObjectRepresentationsReady :
    ObjectRepresentationReadiness.CodeReady
      directContext declaration.value
  resolution :
    JoinResolutionReadiness.JoinAgreement
      directContext declaration
  bodyJoinResolutionReady :
    Nonempty
      (JoinResolutionReadiness.CodeReady
        directContext declaration.value)
  cNamesStable :
    NameReadiness.JumpCNamesStable directContext
      declaration.params.toList arguments.toList
  jumpTypesReady :
    LeanCodegen.EmitC.Readiness.JumpArgumentTypesReady directContext
      declaration.params.toList arguments.toList

namespace SelectedJoin

end SelectedJoin

/--
Resolve one runtime-selected jump through the lexical history carried by the
entry certificate.
-/
theorem selectJoin
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement
        (Runtime.model primitives) model clightContext}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {targetMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {fvarId : FVarId}
    {arguments : Array (Arg .impure)}
    {declaration : FunDecl .impure}
    (entry :
      LexicalEntry refinement directContext loweringState
        targetLocals targetTemps targetMemory sourceJoins sourceState
        (.jmp fvarId arguments))
    (found :
      sourceJoins fvarId = some declaration) :
    Nonempty (SelectedJoin (declaration := declaration) entry) := by
  cases entry.ready with
  | jump joinReady argumentsReady =>
      have lexicalFound :
          entry.lexicalJoins fvarId = some declaration := by
        exact (entry.joinsAgree fvarId arguments.size joinReady).trans found
      rcases
          VariableHistory.lookup entry.history
            entry.localOrigins joinReady lexicalFound with
        ⟨originSelection⟩
      rcases entry.joinReadiness.resolution joinReady lexicalFound with
        ⟨resolution⟩
      have resolvedLookup :
          directContext.joinInfo fvarId =
            some resolution.resolved := by
        simpa only [originSelection.join.declarationId] using
          resolution.lookup
      have resolvedCNamesStable :
          NameReadiness.JumpCNamesStable directContext
            resolution.resolved.params.toList arguments.toList := by
        cases entry.cNamesReady with
        | jump joinLookup arity names =>
            rw [resolvedLookup] at joinLookup
            cases joinLookup
            exact names
      have cNamesStable :
          NameReadiness.JumpCNamesStable directContext
            declaration.params.toList arguments.toList :=
        resolution.parameters.cNamesStable_right resolvedCNamesStable
      have resolvedJumpTypesReady :
          LeanCodegen.EmitC.Readiness.JumpArgumentTypesReady
            directContext resolution.resolved.params.toList
            arguments.toList := by
        cases entry.jumpTypesReady with
        | jump joinLookup argumentsReady =>
            rw [resolvedLookup] at joinLookup
            cases joinLookup
            exact argumentsReady
      have jumpTypesReady :
          LeanCodegen.EmitC.Readiness.JumpArgumentTypesReady
            directContext declaration.params.toList arguments.toList :=
        resolution.parameters.jumpArgumentTypesReady_right
          resolvedJumpTypesReady
      exact ⟨{
        argumentsReady := argumentsReady
        selection := originSelection.join
        captureLocalOrigins := originSelection.captureVariables
        captureJoinReadiness :=
          entry.joinReadiness.restrict
            originSelection.join.captureExtends
            originSelection.join.captureAgreement
        captureJoinLocals :=
          entry.joinLocals.restrict
            originSelection.join.captureExtends
            originSelection.join.captureAgreement
        parametersCNamesReady :=
          entry.joinReadiness.parameters joinReady lexicalFound
        parameterGeneratedLocals :=
          entry.joinLocals.parameters joinReady lexicalFound
        bodyCNamesReady :=
          entry.joinReadiness.cNames joinReady lexicalFound
        bodyJumpTypesReady :=
          entry.joinReadiness.jumpTypes joinReady lexicalFound
        bodySelfCallsReady :=
          entry.joinReadiness.selfCalls joinReady lexicalFound
        bodyPartialApplicationsReady :=
          entry.joinReadiness.partialApplications joinReady lexicalFound
        bodyObjectRepresentationsReady :=
          entry.joinReadiness.objectRepresentations joinReady lexicalFound
        resolution := resolution
        bodyJoinResolutionReady :=
          entry.joinReadiness.joinResolution joinReady lexicalFound
        cNamesStable := cNamesStable
        jumpTypesReady := jumpTypesReady
      }⟩

end LexicalEntry

end LeanCodegen.EmitC.Simulation

/-!
## Relocating join-parameter locals

Join parameters are declared once in the enclosing
`declareVariables` prefix. Their checked local lookups are indexed by a
particular lowering state, while their membership in that generated
declaration prefix is stable.

This module combines those two facts. Given stable whole-function origins for
the exact lexical history, it reconstructs every visible join parameter at a
selected generated label body. No equality between unrelated lowering states
is assumed.
-/

namespace LeanCodegen.EmitC.Simulation

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC.SemanticBridge

namespace GeneratedJoinParameterLocal

/--
Expose one generated join parameter as the ordinary local origin used by the
whole-function declaration-provenance theorem.
-/
def toLocalBindingOrigin
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {parameter : Param .impure}
    (certificate :
      GeneratedJoinParameterLocal clightContext loweringState
        parameter)
    (ready :
      NameReadiness.ParameterResolverReady directContext parameter) :
    LocalBindingOrigin directContext clightContext loweringState
      parameter.fvarId where
  sourceName := certificate.destinationName
  sourceSurfaceType := certificate.destinationSurfaceType
  binding := certificate.generatedLocal.binding
  localEmission :=
    ready.local_eq_parameterExpression.trans certificate.parameterEmission
  bindingLookup := certificate.generatedLocal.resolves
  typeTranslation := certificate.generatedLocal.typeTranslation
  variableKind := certificate.generatedLocal.kind

end GeneratedJoinParameterLocal

namespace LexicalJoinParameterLocals

/--
Reconstruct every visible join parameter at one selected generated label.

The current lexical certificate supplies the exact name, type, and binding.
`origins` gives the emitted origin of each join parameter, so the same source
local belongs to the actual enclosing generated function. The declared-label
placement theorem then resolves that binding at the label body's lowering
state, using identifier agreement at `initialState`.
-/
theorem relocateAtDeclaredJoin
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {directContext : Direct.Context}
    {outerCode : Code .impure}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    {emitted :
      EmittedFunctionStartPlacement directContext outerCode clightContext
        lowered continuation}
    {target : FunDecl .impure}
    (core :
      EmittedFunctionDeclaredJoinCorePlacement emitted target)
    {initialState : ToClight.State}
    {scope : Scope}
    {joins : JoinEnv}
    (identifiersAgree :
      initialState.SourceIdentifiersAgree clightContext)
    (origins :
      EmittedFunctionJoinParameterOrigins directContext emitted scope joins)
    (readiness :
      LexicalJoinReadiness model clightContext directContext
        scope joins)
    (locals :
      LexicalJoinParameterLocals clightContext initialState
        scope joins) :
    LexicalJoinParameterLocals clightContext
      core.bodyInitialLoweringState scope joins where
  parameters := by
    intro fvarId arity declaration inScope found
    intro parameter parameterMember
    let current :=
      Classical.choice <|
        locals.parameters inScope found parameter parameterMember
    let currentOrigin :=
      current.toLocalBindingOrigin <|
        (readiness.parameters inScope found).parameter parameterMember
    let emittedOrigin :=
      origins inScope found parameter parameterMember
    let finalOrigin :=
      emittedOrigin.toBindingOriginAtDeclaredJoin core currentOrigin
        identifiersAgree
    have finalSourceName :
        finalOrigin.sourceName = current.destinationName := by
      dsimp only [finalOrigin, currentOrigin]
      cases emittedOrigin <;> rfl
    have finalBinding :
        finalOrigin.binding = current.generatedLocal.binding := by
      dsimp only [finalOrigin, currentOrigin]
      cases emittedOrigin <;> rfl
    exact ⟨{
      destinationName := current.destinationName
      destinationSurfaceType := current.destinationSurfaceType
      generatedLocal :=
        GeneratedLocalBindingCertificate.ofResolution
          current.generatedLocal.binding
          current.generatedLocal.typeTranslation
          current.generatedLocal.kind
          (by
            simpa only [finalSourceName, finalBinding] using
              finalOrigin.bindingLookup)
      parameterEmission := current.parameterEmission
    }⟩

end LexicalJoinParameterLocals

end LeanCodegen.EmitC.Simulation

/-!
## Lexical continuation entry after a let

A non-tail let extends the lexical scope with one generated C
local before recursively entering its continuation. This module derives that
compiler-side transition from the exact declaration-lowering certificate.

Runtime evaluation and the generated assignment supply the final captured-read
boundary separately. Keeping that boundary explicit prevents this lexical
step from assuming the behavior of calls, allocation, or stores.
-/

namespace LeanCodegen.EmitC.Simulation

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC.RuntimeRefinement

namespace LetLocal

/-- Record one compiler-generated let local as a lexical binding origin. -/
def toBindingOrigin
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (certificate :
      LetLocal directContext clightContext loweringState
        declaration) :
    LocalBindingOrigin directContext clightContext loweringState
      declaration.fvarId where
  sourceName := Direct.binderName declaration.binderName
  sourceSurfaceType := certificate.destinationSurfaceType
  binding := certificate.generatedLocal.binding
  localEmission := certificate.localEmission
  bindingLookup := certificate.generatedLocal.resolves
  typeTranslation := certificate.generatedLocal.typeTranslation
  variableKind := certificate.generatedLocal.kind

end LetLocal

namespace LexicalEntry

end LexicalEntry

end LeanCodegen.EmitC.Simulation
