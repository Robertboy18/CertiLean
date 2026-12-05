/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Reads
import LeanCodegen.Simulation.Relation
import LeanCodegen.Simulation.Lexical.Spine

/-!
# Concrete lexical layer

Lexical entries of the concrete proof, the joins selected at runtime, return and
scalar-boxing readiness of lexical joins, the function-result relation, and the
source typing of world-indexed states.
-/

/-!
## Generated function-result relation

The recursive world-indexed proof retains one enclosing Lean result type. This
module relates that type through the exact surface-C representation selected by
the direct emitter to the enclosing Clight function result type.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC

/-- Two-stage representation of one generated function result. -/
def FunctionResult
    (sourceType : Expr)
    (targetType : Clight.CType) : Prop :=
  ∃ surfaceType : Surface.CType,
    Direct.ofImpureType sourceType = .ok surfaceType ∧
      ToClight.ofType LP64ClightContext.context surfaceType =
        .ok targetType

/--
The enclosing function result and every return in one current code tree agree
through the exact generated representation.
-/
def ReturnReadiness
    (context : Direct.Context)
    (targetType : Clight.CType)
    (code : Code .impure) : Prop :=
  ∃ sourceType : Expr,
    FunctionResult sourceType targetType ∧
      ReturnTypeReadiness.CodeReady context sourceType code

namespace ReturnReadiness

/-- Select readiness after a leading let declaration. -/
theorem letDecl_next
    (ready :
      ReturnReadiness context targetType
        (.let declaration next)) :
    ReturnReadiness context targetType next := by
  rcases ready with ⟨sourceType, resultReady, codeReady⟩
  exact
    ⟨sourceType, resultReady,
      codeReady.letDecl_next⟩

/-- Select readiness of a leading join body. -/
theorem joinPoint_body
    (ready :
      ReturnReadiness context targetType
        (.jp declaration next)) :
    ReturnReadiness context targetType
      declaration.value := by
  rcases ready with ⟨sourceType, resultReady, codeReady⟩
  exact
    ⟨sourceType, resultReady,
      codeReady.joinPoint_body⟩

/-- Select readiness after a leading join declaration. -/
theorem joinPoint_next
    (ready :
      ReturnReadiness context targetType
        (.jp declaration next)) :
    ReturnReadiness context targetType next := by
  rcases ready with ⟨sourceType, resultReady, codeReady⟩
  exact
    ⟨sourceType, resultReady,
      codeReady.joinPoint_next⟩

/-- Select readiness for the exact chosen case body. -/
theorem cases_selected
    (ready :
      ReturnReadiness context targetType
        (.cases caseInfo))
    (selection :
      LeanCodegen.selectAlt? tag caseInfo.alts.toList = some body) :
    ReturnReadiness context targetType body := by
  rcases ready with ⟨sourceType, resultReady, codeReady⟩
  exact
    ⟨sourceType, resultReady,
      codeReady.cases_selected selection⟩

/-- Select readiness after a machine-word field update. -/
theorem usizeSet_next
    (ready :
      ReturnReadiness context targetType
        (.uset objectId index valueId next)) :
    ReturnReadiness context targetType next := by
  rcases ready with ⟨sourceType, resultReady, codeReady⟩
  exact
    ⟨sourceType, resultReady,
      codeReady.usizeSet_next⟩

/-- Select readiness after a scalar field update. -/
theorem scalarSet_next
    (ready :
      ReturnReadiness context targetType
        (.sset objectId wordIndex offset valueId type next)) :
    ReturnReadiness context targetType next := by
  rcases ready with ⟨sourceType, resultReady, codeReady⟩
  exact
    ⟨sourceType, resultReady,
      codeReady.scalarSet_next⟩

/-- Select readiness after an increment operation. -/
theorem increment_next
    (ready :
      ReturnReadiness context targetType
        (.inc localId count check persistent next)) :
    ReturnReadiness context targetType next := by
  rcases ready with ⟨sourceType, resultReady, codeReady⟩
  exact
    ⟨sourceType, resultReady,
      codeReady.increment_next⟩

/-- Select readiness after a decrement operation. -/
theorem decrement_next
    (ready :
      ReturnReadiness context targetType
        (.dec localId count check persistent objects next)) :
    ReturnReadiness context targetType next := by
  rcases ready with ⟨sourceType, resultReady, codeReady⟩
  exact
    ⟨sourceType, resultReady,
      codeReady.decrement_next⟩

end ReturnReadiness

end LeanCodegen.CompCert.V318.Concrete.Runtime

/-!
## Return readiness for world-indexed lexical joins

Return readiness at a jump node is intentionally trivial because source
execution continues at an earlier lexical join body. This table retains the
enclosing-function result contract for every visible join so selection can
recover the exact body certificate.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation

/--
Return-representation readiness for every join visible in one lexical prefix.
-/
structure ReturnJoinReadiness
    (context : Direct.Context)
    (targetType : Clight.CType)
    (scope : Scope)
    (joins : JoinEnv) : Prop where
  body :
    ∀ {fvarId arity declaration},
      scope.joins fvarId arity →
        joins fvarId = some declaration →
          ReturnReadiness
            context targetType declaration.value

namespace ReturnJoinReadiness

/-- No join is visible in the empty lexical prefix. -/
theorem empty
    (context : Direct.Context)
    (targetType : Clight.CType) :
    ReturnJoinReadiness
      context targetType Scope.empty JoinEnv.empty := by
  constructor
  intro fvarId arity declaration inScope found
  exact False.elim inScope

/-- Adding a local variable leaves visible join readiness unchanged. -/
theorem addVariable
    {context : Direct.Context}
    {targetType : Clight.CType}
    {scope : Scope}
    {joins : JoinEnv}
    (ready :
      ReturnJoinReadiness
        context targetType scope joins)
    (fvarId : FVarId) :
    ReturnJoinReadiness
      context targetType (scope.addVariable fvarId) joins where
  body inScope found :=
    ready.body inScope found

/-- Adding join parameters leaves visible join readiness unchanged. -/
theorem addParams
    {context : Direct.Context}
    {targetType : Clight.CType}
    {scope : Scope}
    {joins : JoinEnv}
    (ready :
      ReturnJoinReadiness
        context targetType scope joins) :
    (parameters : List (Param .impure)) →
      ReturnJoinReadiness
        context targetType (scope.addParams parameters) joins
  | [] => ready
  | parameter :: parameters =>
      (ready.addVariable parameter.fvarId).addParams parameters

/-- Restrict readiness to an earlier agreeing lexical prefix. -/
theorem restrict
    {context : Direct.Context}
    {targetType : Clight.CType}
    {smallerScope largerScope : Scope}
    {smallerJoins largerJoins : JoinEnv}
    (ready :
      ReturnJoinReadiness
        context targetType largerScope largerJoins)
    (extension :
      ScopeExtension smallerScope largerScope)
    (agreement :
      JoinEnv.AgreesOnLexicalJoins
        smallerScope smallerJoins largerJoins) :
    ReturnJoinReadiness
      context targetType smallerScope smallerJoins where
  body inScope found :=
    ready.body
      (extension.joins _ _ inScope)
      ((agreement _ _ inScope).symm.trans found)

/-- Add one newly declared join and retain readiness for every older join. -/
theorem insert
    {context : Direct.Context}
    {targetType : Clight.CType}
    {scope : Scope}
    {joins : JoinEnv}
    (ready :
      ReturnJoinReadiness
        context targetType scope joins)
    (declaration : FunDecl .impure)
    (bodyReady :
      ReturnReadiness
        context targetType declaration.value) :
    ReturnJoinReadiness context targetType
      (scope.addJoin declaration.fvarId declaration.params.size)
      (joins.insert declaration) := by
  constructor
  intro fvarId arity selectedDeclaration inScope found
  by_cases identifier_eq : fvarId = declaration.fvarId
  · subst fvarId
    simp only [JoinEnv.insert,
      beq_self_eq_true, ite_true] at found
    have declaration_eq : declaration = selectedDeclaration :=
      Option.some.inj found
    subst selectedDeclaration
    exact bodyReady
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
    exact ready.body oldJoin oldFound

end ReturnJoinReadiness

end LeanCodegen.CompCert.V318.Concrete.Runtime

/-!
## Scalar-boxing readiness for world-indexed lexical joins

The generic lexical table predates scalar-boxing readiness. The
world-indexed proof keeps the newer fact in a separate, narrow table so a jump
can recover readiness of the selected lexical join body.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation

/-- Scalar-boxing readiness for every join visible in one lexical prefix. -/
structure ScalarJoinReadiness
    (scope : Scope)
    (joins : JoinEnv) : Prop where
  body :
    ∀ {fvarId arity declaration},
      scope.joins fvarId arity →
        joins fvarId = some declaration →
          ScalarBoxingReadiness.CodeReady declaration.value

namespace ScalarJoinReadiness

/-- No join is visible in the empty lexical prefix. -/
theorem empty :
    ScalarJoinReadiness Scope.empty JoinEnv.empty := by
  constructor
  intro fvarId arity declaration inScope found
  exact False.elim inScope

/-- Adding a local variable leaves visible join readiness unchanged. -/
theorem addVariable
    {scope : Scope}
    {joins : JoinEnv}
    (ready : ScalarJoinReadiness scope joins)
    (fvarId : FVarId) :
    ScalarJoinReadiness (scope.addVariable fvarId) joins where
  body inScope found :=
    ready.body inScope found

/-- Adding function parameters leaves visible join readiness unchanged. -/
theorem addParams
    {scope : Scope}
    {joins : JoinEnv}
    (ready : ScalarJoinReadiness scope joins) :
    (parameters : List (Param .impure)) →
      ScalarJoinReadiness (scope.addParams parameters) joins
  | [] => ready
  | parameter :: parameters =>
      (ready.addVariable parameter.fvarId).addParams parameters

/-- Restrict readiness to an earlier agreeing lexical prefix. -/
theorem restrict
    {smallerScope largerScope : Scope}
    {smallerJoins largerJoins : JoinEnv}
    (ready :
      ScalarJoinReadiness largerScope largerJoins)
    (extension :
      ScopeExtension smallerScope largerScope)
    (agreement :
      JoinEnv.AgreesOnLexicalJoins
        smallerScope smallerJoins largerJoins) :
    ScalarJoinReadiness smallerScope smallerJoins where
  body inScope found :=
    ready.body
      (extension.joins _ _ inScope)
      ((agreement _ _ inScope).symm.trans found)

/-- Add one newly declared join and retain readiness for every older join. -/
theorem insert
    {scope : Scope}
    {joins : JoinEnv}
    (ready : ScalarJoinReadiness scope joins)
    (declaration : FunDecl .impure)
    (bodyReady :
      ScalarBoxingReadiness.CodeReady declaration.value) :
    ScalarJoinReadiness
      (scope.addJoin declaration.fvarId declaration.params.size)
      (joins.insert declaration) := by
  constructor
  intro fvarId arity selectedDeclaration inScope found
  by_cases identifier_eq : fvarId = declaration.fvarId
  · subst fvarId
    simp only [JoinEnv.insert,
      beq_self_eq_true, ite_true] at found
    have declaration_eq : declaration = selectedDeclaration :=
      Option.some.inj found
    subst selectedDeclaration
    exact bodyReady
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
    exact ready.body oldJoin oldFound

end ScalarJoinReadiness

end LeanCodegen.CompCert.V318.Concrete.Runtime

/-!
## World-indexed lexical entries

The existing recursive proof packages lexical readiness together
with a captured-read boundary whose value relation is fixed for the whole
execution. Concrete pre-`SimplLocals` Clight execution needs the same lexical
facts, but its allocation world can grow after target-only helper calls.

This module keeps all compiler-side readiness and history certificates intact
while replacing only the captured-read field with the evolving `BlockAllocation`
boundary.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation

/-- Lexical certificate for one concrete world-indexed entry. -/
structure AllocationLexicalEntry
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (directContext : Direct.Context)
    (functionReturnType : Clight.CType)
    (loweringState : ToClight.State)
    (targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (allocation : BlockAllocation)
    (targetMemory : Memory.State)
    (sourceJoins : JoinEnv)
    (sourceState : Runtime.State)
    (code : Code .impure)
    (root : Option LexicalRoot := none) : Type where
  globals : GlobalInfo
  globalsCovered :
    Readiness.ContextCoversGlobals directContext globals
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
    Readiness.CodeJumpTypesReady directContext code
  selfCallsReady :
    Readiness.CodeSelfCallsReady
      directContext.currentFunction directContext.currentParameters.toList
      code
  partialApplicationsReady :
    Nonempty
      (PartialApplicationReadiness.CodeReady
        (clightModel program runtime) directContext LP64ClightContext.context
        code)
  objectRepresentationsReady :
    ObjectRepresentationReadiness.CodeReady directContext code
  scalarBoxingReady :
    ScalarBoxingReadiness.CodeReady code
  history :
    JoinHistory globals limits scope lexicalJoins
  /-- `history` is built along a path from the body of `root` to `code`. -/
  spine :
    LexicalSpine root history code
  localOrigins :
    LocalBindingHistory directContext LP64ClightContext.context
      loweringState history
  joinsAgree :
    JoinEnv.AgreesOnLexicalJoins scope lexicalJoins sourceJoins
  joinReadiness :
    LexicalJoinReadiness
      (clightModel program runtime) LP64ClightContext.context directContext
      scope lexicalJoins
  scalarJoinReadiness :
    ScalarJoinReadiness scope lexicalJoins
  returnJoinReadiness :
    ReturnJoinReadiness directContext functionReturnType
      scope lexicalJoins
  joinLocals :
    LexicalJoinParameterLocals LP64ClightContext.context
      loweringState scope lexicalJoins
  capturedReads :
    ScopedCapturedReadBoundary program runtime directContext scope
      loweringState targetLocals targetTemps allocation targetMemory sourceState

namespace AllocationLexicalEntry

/--
Runtime, lexical, and lowering resources available at a complete-program root,
before whole-code readiness is selected from the emitted declaration.
-/
structure Resources
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (directContext : Direct.Context)
    (functionReturnType : Clight.CType)
    (loweringState : ToClight.State)
    (targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (allocation : BlockAllocation)
    (targetMemory : Memory.State)
    (sourceJoins : JoinEnv)
    (sourceState : Runtime.State)
    (code : Code .impure)
    (root : Option LexicalRoot := none) : Type where
  globals : GlobalInfo
  globalsCovered :
    Readiness.ContextCoversGlobals directContext globals
  limits : RuntimeLimits
  limits_eq_lean64 :
    limits = RuntimeLimits.lean64
  scope : Scope
  lexicalJoins : JoinEnv
  ready :
    CodeReady globals limits scope code
  history :
    JoinHistory globals limits scope lexicalJoins
  /-- `history` is built along a path from the body of `root` to `code`. -/
  spine :
    LexicalSpine root history code
  localOrigins :
    LocalBindingHistory directContext LP64ClightContext.context
      loweringState history
  joinsAgree :
    JoinEnv.AgreesOnLexicalJoins scope lexicalJoins sourceJoins
  joinReadiness :
    LexicalJoinReadiness
      (clightModel program runtime) LP64ClightContext.context directContext
      scope lexicalJoins
  scalarJoinReadiness :
    ScalarJoinReadiness scope lexicalJoins
  returnJoinReadiness :
    ReturnJoinReadiness directContext functionReturnType
      scope lexicalJoins
  joinLocals :
    LexicalJoinParameterLocals LP64ClightContext.context
      loweringState scope lexicalJoins
  capturedReads :
    ScopedCapturedReadBoundary program runtime directContext scope
      loweringState targetLocals targetTemps allocation targetMemory sourceState

/--
Attach the whole-code readiness facts selected from the exact emitted
declaration to the root lexical resources.
-/
def Resources.withStaticReadiness
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {functionReturnType : Clight.CType}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {code : Code .impure}
    {root : Option LexicalRoot}
    (resources :
      Resources program runtime directContext functionReturnType loweringState
        targetLocals targetTemps allocation targetMemory sourceJoins sourceState
        code root)
    (cNamesReady :
      NameReadiness.CodeCNamesReady directContext code)
    (joinResolutionReady :
      Nonempty
        (JoinResolutionReadiness.CodeReady directContext code))
    (jumpTypesReady :
      Readiness.CodeJumpTypesReady directContext code)
    (selfCallsReady :
      Readiness.CodeSelfCallsReady
        directContext.currentFunction directContext.currentParameters.toList
        code)
    (partialApplicationsReady :
      Nonempty
        (PartialApplicationReadiness.CodeReady
          (clightModel program runtime) directContext
          LP64ClightContext.context code))
    (objectRepresentationsReady :
      ObjectRepresentationReadiness.CodeReady directContext code)
    (scalarBoxingReady :
      ScalarBoxingReadiness.CodeReady code) :
    AllocationLexicalEntry program runtime directContext
      functionReturnType loweringState targetLocals targetTemps allocation
      targetMemory sourceJoins sourceState code root where
  globals := resources.globals
  globalsCovered := resources.globalsCovered
  limits := resources.limits
  limits_eq_lean64 := resources.limits_eq_lean64
  scope := resources.scope
  lexicalJoins := resources.lexicalJoins
  ready := resources.ready
  cNamesReady := cNamesReady
  joinResolutionReady := joinResolutionReady
  jumpTypesReady := jumpTypesReady
  selfCallsReady := selfCallsReady
  partialApplicationsReady := partialApplicationsReady
  objectRepresentationsReady := objectRepresentationsReady
  scalarBoxingReady := scalarBoxingReady
  history := resources.history
  spine := resources.spine
  localOrigins := resources.localOrigins
  joinsAgree := resources.joinsAgree
  joinReadiness := resources.joinReadiness
  scalarJoinReadiness := resources.scalarJoinReadiness
  returnJoinReadiness := resources.returnJoinReadiness
  joinLocals := resources.joinLocals
  capturedReads := resources.capturedReads

/--
Transport root lexical resources through lowering that preserves every
existing generated-local lookup.
-/
noncomputable def Resources.afterLowering
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {functionReturnType : Clight.CType}
    {initialLoweringState finalLoweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {code : Code .impure}
    {root : Option LexicalRoot}
    (resources :
      Resources program runtime directContext functionReturnType
        initialLoweringState targetLocals targetTemps allocation targetMemory
        sourceJoins sourceState code root)
    (preserves :
      ∀ {name binding},
        ToClight.findLocal? name initialLoweringState.locals =
            some binding →
          ToClight.findLocal? name finalLoweringState.locals =
            some binding) :
    Resources program runtime directContext functionReturnType
      finalLoweringState targetLocals targetTemps allocation targetMemory
      sourceJoins sourceState code root where
  globals := resources.globals
  globalsCovered := resources.globalsCovered
  limits := resources.limits
  limits_eq_lean64 := resources.limits_eq_lean64
  scope := resources.scope
  lexicalJoins := resources.lexicalJoins
  ready := resources.ready
  history := resources.history
  spine := resources.spine
  localOrigins := resources.localOrigins.rebase preserves
  joinsAgree := resources.joinsAgree
  joinReadiness := resources.joinReadiness
  scalarJoinReadiness := resources.scalarJoinReadiness
  returnJoinReadiness := resources.returnJoinReadiness
  joinLocals :=
    resources.joinLocals.rebaseLoweringState preserves
  capturedReads :=
    resources.capturedReads.rebaseLoweringStatePreserving preserves

/-- Lexical variable-name accounting follows from the construction history. -/
theorem variableNamesAccounted
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {functionReturnType : Clight.CType}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {code : Code .impure}
    {root : Option LexicalRoot}
    (entry :
      AllocationLexicalEntry program runtime directContext
        functionReturnType loweringState targetLocals targetTemps allocation
        targetMemory sourceJoins sourceState code root) :
    VariableNamesAccounted entry.scope :=
  entry.history.variableNamesAccounted

/--
Transport a lexical entry through lowering that preserves every existing
generated-local binding. The allocation world and runtime states are unchanged.
-/
noncomputable def afterLowering
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {functionReturnType : Clight.CType}
    {initialLoweringState finalLoweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {code : Code .impure}
    {root : Option LexicalRoot}
    (entry :
      AllocationLexicalEntry program runtime directContext
        functionReturnType initialLoweringState targetLocals targetTemps allocation
        targetMemory sourceJoins sourceState code root)
    (preserves :
      ∀ {name binding},
        ToClight.findLocal? name initialLoweringState.locals =
            some binding →
          ToClight.findLocal? name finalLoweringState.locals =
            some binding) :
    AllocationLexicalEntry program runtime directContext
      functionReturnType finalLoweringState targetLocals targetTemps allocation
      targetMemory sourceJoins sourceState code root where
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
  scalarBoxingReady := entry.scalarBoxingReady
  history := entry.history
  spine := entry.spine
  localOrigins := entry.localOrigins.rebase preserves
  joinsAgree := entry.joinsAgree
  joinReadiness := entry.joinReadiness
  scalarJoinReadiness := entry.scalarJoinReadiness
  returnJoinReadiness := entry.returnJoinReadiness
  joinLocals :=
    entry.joinLocals.rebaseLoweringState preserves
  capturedReads :=
    entry.capturedReads.rebaseLoweringStatePreserving preserves

/--
Advance from a join declaration to its continuation, retaining the exact
world-indexed read boundary and registering all body readiness certificates
needed by a later nonlocal jump.
-/
theorem joinPoint
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {functionReturnType : Clight.CType}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {declaration : FunDecl .impure}
    {next : Code .impure}
    {root : Option LexicalRoot}
    (entry :
      AllocationLexicalEntry program runtime directContext
        functionReturnType loweringState targetLocals targetTemps allocation
        targetMemory sourceJoins sourceState (.jp declaration next) root)
    (declarationLocals :
      GeneratedJoinParameterLocalBoundary
        LP64ClightContext.context loweringState declaration.params.toList)
    (bodyReturnReady :
      ReturnReadiness directContext functionReturnType
        declaration.value) :
    Nonempty
      (AllocationLexicalEntry program runtime directContext
        functionReturnType loweringState targetLocals targetTemps allocation
        targetMemory (sourceJoins.insert declaration) sourceState next root) := by
  rcases entry.partialApplicationsReady with
    ⟨partialApplicationsReady⟩
  rcases entry.joinResolutionReady with
    ⟨joinResolutionReady⟩
  let bodyPartialApplicationsReady :=
    partialApplicationsReady.joinPoint_body
  let nextPartialApplicationsReady :=
    partialApplicationsReady.joinPoint_next
  let bodyObjectRepresentationsReady :=
    entry.objectRepresentationsReady.joinPoint_body
  let nextObjectRepresentationsReady :=
    entry.objectRepresentationsReady.joinPoint_next
  let bodyScalarBoxingReady :=
    entry.scalarBoxingReady.joinPoint_body
  let nextScalarBoxingReady :=
    entry.scalarBoxingReady.joinPoint_next
  cases entry.ready with
  | joinPoint joinFresh paramsFresh paramsDistinct bodyReady nextReady =>
      cases entry.cNamesReady with
      | joinPoint parametersCNamesReady bodyCNamesReady nextCNamesReady =>
        cases entry.jumpTypesReady with
        | joinPoint bodyJumpTypesReady nextJumpTypesReady =>
          cases entry.selfCallsReady with
          | joinPoint bodySelfCallsReady nextSelfCallsReady =>
            cases joinResolutionReady with
            | joinPoint resolution bodyJoinResolution nextJoinResolution =>
              exact ⟨{
                globals := entry.globals
                globalsCovered := entry.globalsCovered
                limits := entry.limits
                limits_eq_lean64 := entry.limits_eq_lean64
                scope :=
                  entry.scope.addJoin
                    declaration.fvarId declaration.params.size
                lexicalJoins := entry.lexicalJoins.insert declaration
                ready := nextReady
                cNamesReady := nextCNamesReady
                joinResolutionReady := ⟨nextJoinResolution⟩
                jumpTypesReady := nextJumpTypesReady
                selfCallsReady := nextSelfCallsReady
                partialApplicationsReady :=
                  ⟨nextPartialApplicationsReady⟩
                objectRepresentationsReady :=
                  nextObjectRepresentationsReady
                scalarBoxingReady := nextScalarBoxingReady
                history :=
                  entry.history.addJoin declaration bodyReady joinFresh
                spine := entry.spine.joinPointNext bodyReady joinFresh
                localOrigins :=
                  entry.localOrigins.addJoin declaration bodyReady joinFresh
                joinsAgree :=
                  JoinEnv.AgreesOnLexicalJoins.insertBoth
                    entry.joinsAgree declaration
                joinReadiness :=
                  entry.joinReadiness.insert declaration
                    parametersCNamesReady bodyCNamesReady
                    bodyJumpTypesReady bodySelfCallsReady
                    ⟨bodyPartialApplicationsReady⟩
                    bodyObjectRepresentationsReady resolution
                    bodyJoinResolution
                scalarJoinReadiness :=
                  entry.scalarJoinReadiness.insert declaration
                    bodyScalarBoxingReady
                returnJoinReadiness :=
                  entry.returnJoinReadiness.insert declaration
                    bodyReturnReady
                joinLocals :=
                  entry.joinLocals.insert declaration declarationLocals
                capturedReads :=
                  ScopedCapturedReadBoundary.reindexVariables
                    (sourceScope := entry.scope)
                    (targetScope :=
                      entry.scope.addJoin
                        declaration.fvarId declaration.params.size)
                    (fun _ inScope => inScope)
                    entry.capturedReads
              }⟩

/--
Enter the continuation of a non-tail let after the exact world-indexed
assignment has installed the new local and its captured read.
-/
theorem letNext
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {functionReturnType : Clight.CType}
    {initialLoweringState finalLoweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {initialTemps finalTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {initialAllocation finalAllocation : BlockAllocation}
    {initialMemory finalMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {initialSourceState finalSourceState : Runtime.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {root : Option LexicalRoot}
    (entry :
      AllocationLexicalEntry program runtime directContext
        functionReturnType initialLoweringState targetLocals initialTemps
        initialAllocation initialMemory sourceJoins initialSourceState
        (.let declaration next) root)
    (localsEqual :
      finalLoweringState.locals = initialLoweringState.locals)
    (letLocal :
      LetLocal directContext LP64ClightContext.context
        finalLoweringState declaration)
    (capturedReads :
      ScopedCapturedReadBoundary program runtime directContext
        (entry.scope.addVariable declaration.fvarId)
        finalLoweringState targetLocals finalTemps finalAllocation finalMemory
        finalSourceState) :
    Nonempty
      (AllocationLexicalEntry program runtime directContext
        functionReturnType finalLoweringState targetLocals finalTemps
        finalAllocation finalMemory sourceJoins finalSourceState next root) := by
  rcases entry.partialApplicationsReady with
    ⟨partialApplicationsReady⟩
  let nextPartialApplicationsReady :=
    partialApplicationsReady.letDecl_next
  have nextJoinResolutionReady :
      Nonempty
        (JoinResolutionReadiness.CodeReady directContext next) := by
    rcases entry.joinResolutionReady with
      ⟨joinResolutionReady⟩
    cases joinResolutionReady with
    | letDecl ready =>
        exact ⟨ready⟩
  cases entry.ready with
  | letDecl valueReady fresh nextReady =>
      cases entry.cNamesReady with
      | letDecl resolverReady nextCNamesReady =>
          cases entry.jumpTypesReady with
          | letDecl nextJumpTypesReady =>
              cases entry.selfCallsReady with
              | letDecl valueSelfCallsReady nextSelfCallsReady =>
                  exact ⟨{
                    globals := entry.globals
                    globalsCovered := entry.globalsCovered
                    limits := entry.limits
                    limits_eq_lean64 := entry.limits_eq_lean64
                    scope :=
                      entry.scope.addVariable declaration.fvarId
                    lexicalJoins := entry.lexicalJoins
                    ready := nextReady
                    cNamesReady := nextCNamesReady
                    joinResolutionReady := nextJoinResolutionReady
                    jumpTypesReady := nextJumpTypesReady
                    selfCallsReady := nextSelfCallsReady
                    partialApplicationsReady :=
                      ⟨nextPartialApplicationsReady⟩
                    objectRepresentationsReady :=
                      entry.objectRepresentationsReady.letDecl_next
                    scalarBoxingReady :=
                      entry.scalarBoxingReady.letDecl_next
                    history :=
                      entry.history.addVariable declaration.fvarId
                    spine := entry.spine.letNext
                    localOrigins :=
                      (entry.localOrigins.rebase
                        (by
                          intro name binding initialLookup
                          simpa only [localsEqual] using initialLookup)
                        ).addVariable declaration.fvarId
                          letLocal.toBindingOrigin
                    joinsAgree :=
                      entry.joinsAgree.addVariable declaration.fvarId
                    joinReadiness :=
                      entry.joinReadiness.addVariable declaration.fvarId
                    scalarJoinReadiness :=
                      entry.scalarJoinReadiness.addVariable declaration.fvarId
                    returnJoinReadiness :=
                      entry.returnJoinReadiness.addVariable
                        declaration.fvarId
                    joinLocals :=
                      (entry.joinLocals.rebaseLoweringState
                        (by
                          intro name binding initialLookup
                          simpa only [localsEqual] using initialLookup)
                        ).addVariable declaration.fvarId
                    capturedReads := capturedReads
                  }⟩

end AllocationLexicalEntry

end LeanCodegen.CompCert.V318.Concrete.Runtime

/-!
## Selected joins for world-indexed entries

This module resolves one runtime-selected LCNF jump through the lexical
history carried by a world-indexed entry. The result contains every static
certificate needed to execute the generated assignments and enter the exact
selected join body.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation

namespace AllocationLexicalEntry

/-- The selected lexical prefix and ready body of one world-indexed jump. -/
structure SelectedJoin
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {functionReturnType : Clight.CType}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {fvarId : FVarId}
    {arguments : Array (Arg .impure)}
    {declaration : FunDecl .impure}
    {root : Option LexicalRoot}
    (entry :
      AllocationLexicalEntry program runtime directContext
        functionReturnType loweringState targetLocals targetTemps allocation
        targetMemory sourceJoins sourceState (.jmp fvarId arguments) root) :
    Type where
  argumentsReady :
    ArgsReady entry.scope arguments
  selection :
    JoinHistory.Selection
      (globals := entry.globals) (limits := entry.limits)
      entry.scope entry.lexicalJoins fvarId arguments.size declaration
  captureLocalOrigins :
    LocalBindingHistory directContext LP64ClightContext.context
      loweringState selection.captureHistory
  captureJoinReadiness :
    LexicalJoinReadiness
      (clightModel program runtime) LP64ClightContext.context directContext
      selection.captureScope selection.captureJoins
  captureScalarJoinReadiness :
    _root_.LeanCodegen.CompCert.V318.Concrete.Runtime.ScalarJoinReadiness
      selection.captureScope selection.captureJoins
  captureReturnJoinReadiness :
    ReturnJoinReadiness directContext functionReturnType
      selection.captureScope selection.captureJoins
  captureJoinLocals :
    LexicalJoinParameterLocals LP64ClightContext.context
      loweringState selection.captureScope selection.captureJoins
  bodyCNamesReady :
    NameReadiness.CodeCNamesReady directContext declaration.value
  parametersCNamesReady :
    NameReadiness.JoinParametersResolverReady directContext
      declaration.params.toList
  parameterGeneratedLocals :
    GeneratedJoinParameterLocalBoundary LP64ClightContext.context
      loweringState declaration.params.toList
  bodyJumpTypesReady :
    Readiness.CodeJumpTypesReady directContext declaration.value
  bodySelfCallsReady :
    Readiness.CodeSelfCallsReady directContext.currentFunction
      directContext.currentParameters.toList declaration.value
  bodyPartialApplicationsReady :
    Nonempty
      (PartialApplicationReadiness.CodeReady
        (clightModel program runtime) directContext LP64ClightContext.context
        declaration.value)
  bodyObjectRepresentationsReady :
    ObjectRepresentationReadiness.CodeReady directContext declaration.value
  bodyScalarBoxingReady :
    ScalarBoxingReadiness.CodeReady declaration.value
  bodyReturnReady :
    ReturnReadiness directContext functionReturnType
      declaration.value
  resolution :
    JoinResolutionReadiness.JoinAgreement directContext declaration
  bodyJoinResolutionReady :
    Nonempty
      (JoinResolutionReadiness.CodeReady directContext declaration.value)
  cNamesStable :
    NameReadiness.JumpCNamesStable directContext
      declaration.params.toList arguments.toList
  jumpTypesReady :
    Readiness.JumpArgumentTypesReady directContext
      declaration.params.toList arguments.toList
  /--
  The selected join is declared by one join step of the entry history, which
  adds it to the captured prefix.
  -/
  declared :
    entry.history.Declares
      ⟨selection.captureScope, selection.captureJoins,
        selection.captureHistory⟩
      declaration

namespace SelectedJoin

/-- The selected parameters resolve to the exact generated Clight locals. -/
theorem parameterLocals
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {functionReturnType : Clight.CType}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {fvarId : FVarId}
    {arguments : Array (Arg .impure)}
    {declaration : FunDecl .impure}
    {root : Option LexicalRoot}
    {entry :
      AllocationLexicalEntry program runtime directContext
        functionReturnType loweringState targetLocals targetTemps allocation
        targetMemory sourceJoins sourceState (.jmp fvarId arguments) root}
    (selected : SelectedJoin (declaration := declaration) entry) :
    JoinParameterLocalBoundary directContext
      LP64ClightContext.context loweringState declaration.params.toList :=
  JoinParameterLocalBoundary.ofGenerated
    selected.parameterGeneratedLocals selected.parametersCNamesReady

end SelectedJoin

/-- Resolve one runtime-selected jump through the current lexical history. -/
theorem selectJoin
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {functionReturnType : Clight.CType}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {fvarId : FVarId}
    {arguments : Array (Arg .impure)}
    {declaration : FunDecl .impure}
    {root : Option LexicalRoot}
    (entry :
      AllocationLexicalEntry program runtime directContext
        functionReturnType loweringState targetLocals targetTemps allocation
        targetMemory sourceJoins sourceState (.jmp fvarId arguments) root)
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
          Readiness.JumpArgumentTypesReady directContext
            resolution.resolved.params.toList arguments.toList := by
        cases entry.jumpTypesReady with
        | jump joinLookup argumentsReady =>
            rw [resolvedLookup] at joinLookup
            cases joinLookup
            exact argumentsReady
      have jumpTypesReady :
          Readiness.JumpArgumentTypesReady directContext
            declaration.params.toList arguments.toList :=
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
        captureScalarJoinReadiness :=
          entry.scalarJoinReadiness.restrict
            originSelection.join.captureExtends
            originSelection.join.captureAgreement
        captureReturnJoinReadiness :=
          entry.returnJoinReadiness.restrict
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
        bodyScalarBoxingReady :=
          entry.scalarJoinReadiness.body joinReady lexicalFound
        bodyReturnReady :=
          entry.returnJoinReadiness.body joinReady lexicalFound
        resolution := resolution
        bodyJoinResolutionReady :=
          entry.joinReadiness.joinResolution joinReady lexicalFound
        cNamesStable := cNamesStable
        jumpTypesReady := jumpTypesReady
        declared := originSelection.declared
      }⟩

/--
A lexical entry anchored at a root is an unanchored lexical entry at the same
point, with the same history.
-/
def unanchored
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {functionReturnType : Clight.CType}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {code : Code .impure}
    {root : Option LexicalRoot}
    (entry :
      AllocationLexicalEntry program runtime directContext
        functionReturnType loweringState targetLocals targetTemps allocation
        targetMemory sourceJoins sourceState code root) :
    AllocationLexicalEntry program runtime directContext
      functionReturnType loweringState targetLocals targetTemps allocation
      targetMemory sourceJoins sourceState code :=
  { entry with spine := .unanchored }

end AllocationLexicalEntry

end LeanCodegen.CompCert.V318.Concrete.Runtime

/-!
## Source typing of world-indexed states

Returns, jumps, reference constructors, scalar boxing, and case dispatch read
source values out of generated C locals whose type the compiler context
records. `SourceStateTyped directContext sourceState` says that
every live local of one source state holds a value of that generated type.

The judgment is about one state. The generated-frame relation constrains only
the source heap and the allocation frontiers
(`GeneratedFunctionStateRelation.writeSource`), so typing cannot be read
off it: it holds at a function entry by construction and is carried along the
source execution. `SourceStateTyped.afterLet` proves that the
source step of an erased or literal `let` preserves it, given the emitter's
resolution of the destination local and the representation of its type.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen
open LeanCodegen.EmitC

/--
Every live local of one source state holds a value of the generated type that
the compiler context records for it.
-/
def SourceStateTyped
    (directContext : Direct.Context)
    (sourceState : Runtime.State) : Prop :=
  ∀ {localId : FVarId} {sourceValue : Runtime.Value},
    sourceState.read localId = some sourceValue →
      ∃ sourceType,
        directContext.localType localId = some sourceType ∧
          GeneratedValueType sourceValue sourceType

/--
A local whose source value is the scalar `scalar` has the LCNF type
`scalar.impureType` in a typed source state.
-/
theorem SourceStateTyped.localType_of_scalar
    {directContext : Direct.Context}
    {sourceState : Runtime.State}
    {localId : FVarId}
    {scalar : LeanCodegen.Runtime.Scalar}
    (sourceTyped : SourceStateTyped directContext sourceState)
    (read : sourceState.read localId = some (.scalar scalar)) :
    directContext.localType localId = some scalar.impureType := by
  obtain ⟨sourceType, lookup, typed⟩ := sourceTyped read
  cases typed
  exact lookup

/--
A local type that emits to the same Surface-C type as the canonical impure
type of a scalar is that canonical type: the emitter maps exactly one impure
type to each unboxed scalar C type.
-/
theorem scalarImpureType_of_ofImpureType
    {type : Expr}
    {scalar : Runtime.Scalar}
    (sameEmission :
      Direct.ofImpureType type = Direct.ofImpureType scalar.impureType) :
    type = scalar.impureType := by
  -- Over `ofImpureType?`'s own match, not the `ImpureType` patterns, whose match equations stay out of the closure.
  unfold Direct.ofImpureType Direct.ofImpureType? at sameEmission
  supported_cases at sameEmission <;> cases scalar <;> supported_cases at sameEmission <;>
    first | rfl | cases sameEmission

namespace GeneratedValueType

/--
Generated typing depends only on the Surface-C type that a local type emits
to.
-/
theorem ofSameEmission
    {value : Runtime.Value}
    {type otherType : Expr}
    (typed : GeneratedValueType value type)
    (sameEmission :
      Direct.ofImpureType otherType = Direct.ofImpureType type) :
    GeneratedValueType value otherType := by
  cases typed with
  | tagged payload _ emission =>
      exact .tagged payload otherType (sameEmission.trans emission)
  | heap address _ emission =>
      exact .heap address otherType (sameEmission.trans emission)
  | scalar scalar =>
      rw [scalarImpureType_of_ofImpureType sameEmission]
      exact .scalar scalar

end GeneratedValueType

/--
The representation of a `let` destination type under which the runtime result
of the let value has that generated type: erased values, naturals, strings,
and constructor allocations need an object-represented type, scalar literals
their exact unboxed type, `USize` projections `USize`, and `isShared` `UInt8`;
a scalar projection decodes a scalar of the destination type itself. Every
other let value is excluded.
-/
def LetResultTypeReady (type : Expr) : LetValue .impure → Prop
  | .erased => Direct.isObjectType type = true
  | .lit (.nat _) => Direct.isObjectType type = true
  | .lit (.str _) => Direct.isObjectType type = true
  | .lit (.uint8 _) => type = ImpureType.uint8
  | .lit (.uint16 _) => type = ImpureType.uint16
  | .lit (.uint32 _) => type = ImpureType.uint32
  | .lit (.uint64 _) => type = ImpureType.uint64
  | .lit (.usize _) => type = ImpureType.usize
  | .ctor _ _ => Direct.isObjectType type = true
  | .uproj _ _ => type = ImpureType.usize
  | .sproj _ _ _ => True
  | .isShared _ => type = ImpureType.uint8
  | _ => False

/-- An erased `let` leaves the state unchanged and yields the erased value. -/
theorem evalLet_erased_result
    {rt : RuntimeModel}
    {state state' : rt.State}
    {type : Expr}
    {result : rt.Value}
    (step : EvalLet rt state type .erased state' result) :
    state' = state ∧ result = rt.erased := by
  cases step
  exact ⟨rfl, rfl⟩

/--
An erased, literal, constructor, `USize`-projection, scalar-projection, or
`isShared` `let` evaluated by the source runtime of a primitive set each of
whose literal steps is a step of the concrete literal relation
(`LiteralRefinement`) yields a value of the generated type of a destination
with the representation `LetResultTypeReady`, and leaves every local read
unchanged.
-/
theorem GeneratedValueType.ofEvalLet
    {primitives : Runtime.Primitives}
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {sourceState evaluatedState : Runtime.State}
    {type : Expr}
    {value : LetValue .impure}
    {result : Runtime.Value}
    (ready : LetResultTypeReady type value)
    (step :
      EvalLet (Runtime.model primitives) sourceState type value
        evaluatedState result) :
    GeneratedValueType result type ∧
      ∀ fvarId, evaluatedState.read fvarId = sourceState.read fvarId := by
  have objectEmission :
      Direct.isObjectType type = true →
        Direct.ofImpureType type = .ok .leanObjectPointer :=
    Direct.ofImpureType_of_isObjectType type
  cases value with
  | erased =>
      obtain ⟨rfl, rfl⟩ := evalLet_erased_result step
      exact ⟨.tagged 0 type (objectEmission ready), fun _ => rfl⟩
  | lit literal =>
      have concrete :=
        literalRefinement _ _ _ _ (EvalLet.literal_inv step)
      cases concrete with
      | natImmediate =>
          exact ⟨.tagged _ type (objectEmission ready), fun _ => rfl⟩
      | natMPZ =>
          exact ⟨.heap _ type (objectEmission ready), fun _ => rfl⟩
      | string =>
          exact ⟨.heap _ type (objectEmission ready), fun _ => rfl⟩
      | uint8 =>
          cases (ready : type = ImpureType.uint8)
          exact ⟨.scalar (.uint8 _), fun _ => rfl⟩
      | uint16 =>
          cases (ready : type = ImpureType.uint16)
          exact ⟨.scalar (.uint16 _), fun _ => rfl⟩
      | uint32 =>
          cases (ready : type = ImpureType.uint32)
          exact ⟨.scalar (.uint32 _), fun _ => rfl⟩
      | uint64 =>
          cases (ready : type = ImpureType.uint64)
          exact ⟨.scalar (.uint64 _), fun _ => rfl⟩
      | usize =>
          cases (ready : type = ImpureType.usize)
          exact ⟨.scalar (.usize _), fun _ => rfl⟩
  | ctor info arguments =>
      obtain ⟨_, _, allocation⟩ :=
        (EvalLet.constructor_iff _ _ _ _ _ _ _).mp step
      simp only [Runtime.model, Runtime.ConstructorAllocation,
        Runtime.State.allocateConstructor, Runtime.State.allocate,
        Prod.mk.injEq] at allocation
      split at allocation
      · obtain ⟨rfl, rfl⟩ := allocation
        exact ⟨.tagged _ type (objectEmission ready), fun _ => rfl⟩
      · obtain ⟨rfl, rfl⟩ := allocation
        exact ⟨.heap _ type (objectEmission ready), fun _ => rfl⟩
  | uproj index fvarId =>
      obtain ⟨_, _, projection⟩ :=
        (EvalLet.usizeProjection_iff _ _ _ _ _ _ _).mp step
      cases projection
      cases (ready : type = ImpureType.usize)
      exact ⟨.scalar (.usize _), fun _ => rfl⟩
  | sproj wordIndex offset fvarId =>
      obtain ⟨_, _, projection⟩ :=
        (EvalLet.scalarProjection_iff _ _ _ _ _ _ _ _).mp step
      cases projection with
      | constructor _ _ _ matchesType _ _ _ =>
          cases (matchesType : Runtime.Scalar.impureType _ = type)
          exact ⟨.scalar _, fun _ => rfl⟩
  | isShared fvarId =>
      obtain ⟨_, _, shared⟩ :=
        (EvalLet.isShared_iff _ _ _ _ _ _).mp step
      cases shared
      cases (ready : type = ImpureType.uint8)
      exact ⟨.scalar (.uint8 _), fun _ => rfl⟩
  | _ => exact ready.elim

namespace SourceStateTyped

/-- Select the exact generated-value type at a known compiler local type. -/
theorem generatedAt
    {directContext : Direct.Context}
    {sourceState : Runtime.State}
    (typed : SourceStateTyped directContext sourceState)
    {localId : FVarId}
    {sourceValue : Runtime.Value}
    {sourceType : Expr}
    (read :
      sourceState.read localId = some sourceValue)
    (directType :
      directContext.localType localId = some sourceType) :
    GeneratedValueType sourceValue sourceType := by
  rcases typed read with ⟨actualType, actualLookup, generated⟩
  have type_eq : actualType = sourceType :=
    Option.some.inj (actualLookup.symm.trans directType)
  subst sourceType
  exact generated

/-- Generated-local typing implies the case-dispatch compatibility judgment. -/
theorem compatible
    {directContext : Direct.Context}
    {sourceState : Runtime.State}
    (typed : SourceStateTyped directContext sourceState)
    {localId : FVarId}
    {sourceValue : Runtime.Value}
    {sourceType : Expr}
    (read :
      sourceState.read localId = some sourceValue)
    (directType :
      directContext.localType localId = some sourceType) :
    sourceValue.CaseTypeCompatible sourceType :=
  (typed.generatedAt read directType).caseTypeCompatible

/-- A direct scalar local has the scalar's canonical impure LCNF type. -/
theorem scalarCanonical
    {directContext : Direct.Context}
    {sourceState : Runtime.State}
    (typed : SourceStateTyped directContext sourceState)
    {localId : FVarId}
    {scalar : Runtime.Scalar}
    (read :
      sourceState.read localId = some (.scalar scalar)) :
    directContext.localType localId = some scalar.impureType := by
  rcases typed read with ⟨sourceType, typeLookup, generated⟩
  have sourceType_eq := generated.scalarType
  subst sourceType
  exact typeLookup

/--
A concrete scalar-boxing evaluation fixes the exact compiler type recorded
for its source local.
-/
theorem scalarBoxingType
    {directContext : Direct.Context}
    {sourceState evaluatedState : Runtime.State}
    (typed : SourceStateTyped directContext sourceState)
    {localId : FVarId}
    {sourceValue sourceResult : Runtime.Value}
    {sourceType : Expr}
    (read :
      sourceState.read localId = some sourceValue)
    (box :
      Runtime.BoxEvaluation .little sourceType sourceValue sourceState
        evaluatedState sourceResult) :
    directContext.localType localId = some sourceType := by
  cases box <;> exact typed.scalarCanonical read

/-- An object-classified live local contains an object runtime value. -/
theorem objectValue
    {directContext : Direct.Context}
    {sourceState : Runtime.State}
    (typed : SourceStateTyped directContext sourceState)
    {localId : FVarId}
    {sourceValue : Runtime.Value}
    {sourceType : Expr}
    (read :
      sourceState.read localId = some sourceValue)
    (directType :
      directContext.localType localId = some sourceType)
    (objectType :
      Direct.isObjectType sourceType = true) :
    sourceValue.IsObject :=
  (typed.compatible read directType).isObject_of_nonScalar
    (ExplicitBoxingObjectReadiness.notScalar_of_objectType objectType)

/--
Evaluating a checked object-argument list produces only object runtime values.
-/
theorem allObjectValues_of_evalArgs
    {primitives : Runtime.Primitives}
    {directContext : Direct.Context}
    {sourceState : Runtime.State}
    (typed : SourceStateTyped directContext sourceState)
    {arguments : List (Arg .impure)}
    {sourceArguments : List Runtime.Value}
    (ready :
      ObjectRepresentationReadiness.ObjectArgumentsReady directContext
        arguments)
    (evaluation :
      EvalArgs (Runtime.model primitives) sourceState arguments
        sourceArguments) :
    Runtime.allObjectValues sourceArguments :=
  match ready, evaluation with
  | .nil, .nil => by
      intro value membership
      nomatch membership
  | .erased readyTail, .cons .erased evaluationTail => by
      intro value membership
      rcases List.mem_cons.mp membership with rfl | membership
      · change Runtime.Value.IsObject Runtime.Value.erased
        trivial
      · exact
          typed.allObjectValues_of_evalArgs readyTail evaluationTail value
            membership
  | .fvar typeLookup objectType readyTail,
      .cons (.fvar read) evaluationTail => by
      intro value membership
      rcases List.mem_cons.mp membership with rfl | membership
      · exact typed.objectValue read typeLookup objectType
      · exact
          typed.allObjectValues_of_evalArgs readyTail evaluationTail value
            membership

/-- A state with the same local reads is typed by the same context. -/
theorem ofReads
    {directContext : Direct.Context}
    {sourceState laterState : Runtime.State}
    (typed : SourceStateTyped directContext sourceState)
    (reads : ∀ fvarId, laterState.read fvarId = sourceState.read fvarId) :
    SourceStateTyped directContext laterState := by
  intro localId sourceValue read
  rw [reads] at read
  exact typed read

/--
Writing a local with a value of the generated type that the compiler context
records for it preserves typing.
-/
theorem write
    {directContext : Direct.Context}
    {sourceState : Runtime.State}
    (typed : SourceStateTyped directContext sourceState)
    {fvarId : FVarId}
    {value : Runtime.Value}
    {type : Expr}
    (typeLookup : directContext.localType fvarId = some type)
    (valueTyped : GeneratedValueType value type) :
    SourceStateTyped directContext
      (sourceState.write fvarId value) := by
  intro localId sourceValue read
  by_cases sameName : localId.name = fvarId.name
  · have localId_eq : localId = fvarId := by
      cases localId
      cases fvarId
      cases sameName
      rfl
    subst localId_eq
    have value_eq : value = sourceValue := by
      simpa [Runtime.State.write, Runtime.State.read] using read
    subst value_eq
    exact ⟨type, typeLookup, valueTyped⟩
  · rw [Runtime.State.read_write_of_name_ne sourceState fvarId localId value
      sameName] at read
    exact typed read

/--
Writing a local whose emitted local expression has Surface-C type
`surfaceType` with a value typed at a source type emitting to `surfaceType`
preserves typing.
-/
theorem writeEmitted
    {directContext : Direct.Context}
    {sourceState : Runtime.State}
    (typed : SourceStateTyped directContext sourceState)
    {fvarId : FVarId}
    {name : String}
    {surfaceType : Surface.CType}
    {value : Runtime.Value}
    {type : Expr}
    (localEmission :
      directContext.local fvarId = .ok (.local name surfaceType))
    (typeEmission : Direct.ofImpureType type = .ok surfaceType)
    (valueTyped : GeneratedValueType value type) :
    SourceStateTyped directContext
      (sourceState.write fvarId value) := by
  obtain ⟨localType, typeLookup, localTypeEmission⟩ :=
    Direct.Context.local_source_type localEmission
  intro localId sourceValue read
  exact
    (typed.write typeLookup
      (valueTyped.ofSameEmission
        (localTypeEmission.trans typeEmission.symm))) read

/--
Typing is preserved by a source `let` step whose result has the generated type
of the destination type and which leaves every local read unchanged, when the
emitter resolves the destination local (`LetResolverReady`); `afterLet` is its
instance for the let values of `LetResultTypeReady`.
-/
theorem afterTypedLet
    {directContext : Direct.Context}
    {sourceState evaluatedState : Runtime.State}
    {declaration : LetDecl .impure}
    {result : Runtime.Value}
    (typed : SourceStateTyped directContext sourceState)
    (resolverReady : NameReadiness.LetResolverReady directContext declaration)
    (valueTyped : GeneratedValueType result declaration.type)
    (reads : ∀ fvarId, evaluatedState.read fvarId = sourceState.read fvarId) :
    SourceStateTyped directContext
      (evaluatedState.write declaration.fvarId result) := by
  obtain ⟨surfaceType, typeEmission, localEmission⟩ := resolverReady
  have readsTyped : SourceStateTyped directContext evaluatedState := typed.ofReads reads
  intro localId sourceValue read
  exact (readsTyped.writeEmitted localEmission typeEmission valueTyped) read

/--
Typing is preserved by the source step of an erased, literal, constructor,
`USize`-projection, scalar-projection, or `isShared` `let`: the emitter
resolves the destination local (`LetResolverReady`), its type has the
representation `LetResultTypeReady`, and every literal step of the primitive
set is a step of the concrete literal relation (`LiteralRefinement`).
-/
theorem afterLet
    {directContext : Direct.Context}
    {primitives : Runtime.Primitives}
    {sourceState evaluatedState : Runtime.State}
    {declaration : LetDecl .impure}
    {result : Runtime.Value}
    (typed : SourceStateTyped directContext sourceState)
    (resolverReady : NameReadiness.LetResolverReady directContext declaration)
    (ready : LetResultTypeReady declaration.type declaration.value)
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (step :
      EvalLet (Runtime.model primitives) sourceState declaration.type
        declaration.value evaluatedState result) :
    SourceStateTyped directContext
      (evaluatedState.write declaration.fvarId result) := by
  obtain ⟨valueTyped, reads⟩ := GeneratedValueType.ofEvalLet literalRefinement ready step
  exact typed.afterTypedLet resolverReady valueTyped reads

end SourceStateTyped

end LeanCodegen.CompCert.V318.Concrete.Runtime
