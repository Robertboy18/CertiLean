/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Entry
import LeanCodegen.Simulation.Cases.Region

/-!
# Selected arms of concrete `cases` blocks

Entering the source-selected arm of a `cases` block when case
dispatch leaves the target state unchanged, as it does for scalar
discriminants. From the world-indexed entry relation of the parent block, and
its generated-code region, we obtain the same relation and a region for the
selected arm, at the arm's basic block after the declaration prefix of its
emitted code block. This holds for every compiler case route: the general
switch and both optimized two-arm `if` forms.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation

namespace AllocationLexicalEntry

/--
Restrict the lexical certificate of a `cases` block to the arm selected by a
constructor tag. The lowering state, runtime states, and lexical tables are
unchanged.
-/
def casesSelected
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
    {caseInfo : Cases .impure}
    {tag : Nat}
    {body : Code .impure}
    {root : Option LexicalRoot}
    (entry :
      AllocationLexicalEntry program runtime directContext
        functionReturnType loweringState targetLocals targetTemps allocation
        targetMemory sourceJoins sourceState (.cases caseInfo) root)
    (selection :
      selectAlt? tag caseInfo.alts.toList = some body) :
    AllocationLexicalEntry program runtime directContext
      functionReturnType loweringState targetLocals targetTemps allocation
      targetMemory sourceJoins sourceState body root where
  globals := entry.globals
  globalsCovered := entry.globalsCovered
  limits := entry.limits
  limits_eq_lean64 := entry.limits_eq_lean64
  scope := entry.scope
  lexicalJoins := entry.lexicalJoins
  ready :=
    (CodeReadinessTransition.casesSelected
      (directContext := directContext) selection).source entry.ready
  cNamesReady :=
    (CodeReadinessTransition.casesSelected
      (directContext := directContext) selection).cNames entry.cNamesReady
  joinResolutionReady :=
    (CodeReadinessTransition.casesSelected
      (directContext := directContext) selection).joinResolution
      entry.joinResolutionReady
  jumpTypesReady :=
    (CodeReadinessTransition.casesSelected
      (directContext := directContext) selection).jumpTypes
      entry.jumpTypesReady
  selfCallsReady :=
    (CodeReadinessTransition.casesSelected
      (directContext := directContext) selection).selfCalls
      entry.selfCallsReady
  partialApplicationsReady :=
    (CodeReadinessTransition.casesSelected
      (directContext := directContext) selection).partialApplications
      entry.partialApplicationsReady
  objectRepresentationsReady :=
    (CodeReadinessTransition.casesSelected
      (directContext := directContext) selection).objectRepresentations
      entry.objectRepresentationsReady
  scalarBoxingReady :=
    ScalarBoxingReadiness.CodeReady.cases_selected
      entry.scalarBoxingReady selection
  history := entry.history
  spine := entry.spine.casesSelected selection
  localOrigins := entry.localOrigins
  joinsAgree := entry.joinsAgree
  joinReadiness := entry.joinReadiness
  scalarJoinReadiness := entry.scalarJoinReadiness
  returnJoinReadiness := entry.returnJoinReadiness
  joinLocals := entry.joinLocals
  capturedReads := entry.capturedReads

end AllocationLexicalEntry

namespace AllocationEntryRelation

/--
Enter the arm of a `cases` block selected by `runtimeTag`, along
any compiler case route, when dispatch leaves the target state unchanged.

The relation holds at the arm's basic block: the lowering state is the one
after the declaration prefix of the arm's emitted code block, and the target
locals, temporaries, world, and memory are those of the parent block.
-/
theorem selectedCase
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {typeName : Lean.Name}
    {resultType : Lean.Expr}
    {discriminant : Lean.FVarId}
    {alternatives : List (Alt .impure)}
    {runtimeTag : Nat}
    {selectedCode : Code .impure}
    {parent :
      CasesLowering directContext LP64ClightContext.context
        loweringState (.mk typeName resultType discriminant ⟨alternatives⟩)}
    {root : Option LexicalRoot}
    (entry :
      AllocationEntryRelation program runtime projectionIds
        directContext function loweringState targetLocals targetTemps allocation
        targetMemory sourceJoins sourceState
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)) root)
    (route :
      SelectedCaseLowering directContext LP64ClightContext.context
        loweringState typeName resultType discriminant alternatives
        runtimeTag selectedCode parent)
    (selection :
      selectAlt? runtimeTag alternatives = some selectedCode) :
    ∃ lowering :
        EmittedCodeLowering directContext LP64ClightContext.context
          selectedCode route.bodyData.selected.surfaceBody
          route.bodyData.selected.bodyInitialState
          route.bodyData.selected.bodyFinalState
          route.bodyData.selected.clightBody,
      AllocationEntryRelation program runtime projectionIds
        directContext function lowering.basicInitialState targetLocals
        targetTemps allocation targetMemory sourceJoins sourceState
        selectedCode root := by
  rcases route.bodyData.selected.decompose with ⟨lowering⟩
  rcases entry.invariant.lexicalEntry with ⟨parentLexicalEntry⟩
  have bodyInvariant :
      AllocationEntryInvariant program runtime projectionIds
        directContext function route.bodyData.selected.bodyInitialState
        targetLocals targetTemps allocation targetMemory sourceJoins sourceState
        selectedCode root :=
    entry.invariant.afterLowering
      route.bodyData.selected.stateExtension.preservesLocal
      (route.bodyData.selected.stateExtension.preservesSourceIdentifiers
        entry.invariant.localEntry.loweringIdentifiers)
      ⟨(parentLexicalEntry.casesSelected selection).afterLowering
        route.bodyData.selected.stateExtension.preservesLocal⟩
      (entry.invariant.returnsReady.cases_selected selection)
      (entry.invariant.partialApplicationLocalsReady.mapCurrent
        (CodeReadinessTransition.casesSelected
          (directContext := directContext)
          selection).partialApplicationLocals)
  rcases bodyInvariant.lexicalEntry with ⟨bodyLexicalEntry⟩
  have preservesLocal :
      ∀ {name binding},
        ToClight.findLocal? name
              route.bodyData.selected.bodyInitialState.locals =
            some binding →
          ToClight.findLocal? name lowering.basicInitialState.locals =
            some binding :=
    fun {name binding} initialLookup =>
      ToClight.lowerStatements_preservesLocal LP64ClightContext.context
        lowering.surfaceDeclarations
        route.bodyData.selected.bodyInitialState
        lowering.clightDeclarations lowering.basicInitialState name binding
        lowering.declarationsLowering initialLookup
  exact
    ⟨lowering, {
      invariant :=
        bodyInvariant.afterLowering preservesLocal
          (ToClight.lowerStatements_preservesSourceIdentifiers
            LP64ClightContext.context lowering.surfaceDeclarations
            route.bodyData.selected.bodyInitialState
            lowering.clightDeclarations lowering.basicInitialState
            bodyInvariant.localEntry.loweringIdentifiers
            lowering.declarationsLowering)
          ⟨bodyLexicalEntry.afterLowering preservesLocal⟩
          bodyInvariant.returnsReady
          bodyInvariant.partialApplicationLocalsReady
      checkedLowering := lowering.checkedBasic
      declaredLocals := DeclaredLocals.ofLowering lowering
    }⟩

end AllocationEntryRelation

namespace LocatedEntryRelation

/--
Enter the arm of a located `cases` block selected by
`runtimeTag`, along any compiler case route, when dispatch leaves the target
state unchanged.

The selected arm is located inside the parent case statement: in the `then`
or `else` branch of an optimized `if`, or in the selected labelled suffix of a
`switch`. The result is a located relation at the arm's basic block, in the
same generated function and function continuation, with the arm's lowered
join points as its Clight tail.
-/
theorem selectedCase
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {functionStringTable : ToClight.StringTable}
    {functionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {typeName : Lean.Name}
    {resultType : Lean.Expr}
    {discriminant : Lean.FVarId}
    {alternatives : List (Alt .impure)}
    {runtimeTag : Nat}
    {selectedCode : Code .impure}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (located :
      LocatedEntryRelation program runtime projectionIds
        directContext function functionStringTable functionContinuation
        loweringState targetLocals targetTemps allocation targetMemory sourceJoins
        sourceState
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
        clightTail root)
    (parent :
      CasesLowering directContext LP64ClightContext.context
        loweringState (.mk typeName resultType discriminant ⟨alternatives⟩))
    (route :
      SelectedCaseLowering directContext LP64ClightContext.context
        loweringState typeName resultType discriminant alternatives
        runtimeTag selectedCode parent)
    (selection :
      selectAlt? runtimeTag alternatives = some selectedCode) :
    ∃ lowering :
        EmittedCodeLowering directContext LP64ClightContext.context
          selectedCode route.bodyData.selected.surfaceBody
          route.bodyData.selected.bodyInitialState
          route.bodyData.selected.bodyFinalState
          route.bodyData.selected.clightBody,
      LocatedEntryRelation program runtime projectionIds
        directContext function functionStringTable functionContinuation
        lowering.basicInitialState targetLocals targetTemps allocation
        targetMemory sourceJoins sourceState selectedCode
        lowering.clightJoins root := by
  rcases located.codeRegion with ⟨⟨regionContinuation, region⟩⟩
  have parentLabelsNodup :
      parent.clightStatement.declaredLabels.Nodup :=
    region.casesStatementLabelsNodup parent
  rcases
      route.locate
        (ClightSemantics.Continuation.afterSourceSeq
          clightTail regionContinuation)
        parentLabelsNodup with
    ⟨locatedRoute⟩
  let locatedBody := locatedRoute.toLocated
  rcases located.entry.selectedCase route selection with ⟨lowering, entry⟩
  rcases
      region.selectedCaseBodyWithLowering parent locatedBody lowering with
    ⟨decomposition⟩
  exact
    ⟨lowering, entry,
      ⟨⟨locatedBody.bodyContinuation, decomposition.region⟩⟩⟩

end LocatedEntryRelation

end LeanCodegen.CompCert.V318.Concrete.Runtime
