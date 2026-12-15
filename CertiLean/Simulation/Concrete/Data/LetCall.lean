/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Call.Frame
import CertiLean.Simulation.Concrete.Entry

/-!
# Located entries after a helper-call let

The emitted statement of a non-tail `let x := v; next` whose value is computed
by a helper call is `{ ; t = f(arguments); } x = t;`. `LetCallOutcome`
records the target-side result of running it from the block-world relation:
the later world, the memories after the call and after the assignment, the
assigned value related to the source result, and the block-world relation at
the source state with `x` written.

From such an outcome and the singleton emission and lowering of the `let`,
`LocatedEntryRelation.afterLetCall` advances a located entry of
the `let` to a located entry of `next`, with the temporary `t` set to a given
value, by default the assigned value (a call whose result is converted before the
store, as in `x = !t`, leaves another value in `t`). The statement execution itself
is not part of the outcome.

When the arguments of the call need a setup (`{ setup; t = f(arguments); } x = t;`),
`LocatedEntryRelation.afterSetupLetCall` does the same for an outcome from the
temporaries, world and memory after the setup, which extends the world and preserves the blocks of
the memory of the entry and keeps the variables of its lowering state;
`LetCallOutcome.afterSetupLexicalEntry`, `AllocationEntryInvariant.afterSetupLetCall` and
`AllocationEntryRelation.afterSetupLetCall` are its steps, and `LocatedEntryRelation.afterLetCall`
is its instance without setup.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.Simulation

/--
Target outcome of the emitted statement `{ ; t = f(arguments); } x = t;` of
`let x := v`, run from the block-world relation at `allocation`, `sourceState` and
`initialMemory`: the call returns `resultValue` in `callMemory`, which
preserves every block of the local frame `targetLocals` (a callee may write
the heap); `laterAllocation` extends `allocation` and relates the source result to
`resultValue`; assigning `resultValue` to the destination
block of `x` gives `finalMemory`; the source evaluation from `sourceState` to
`evaluatedState` changes no local read; and the block-world relation holds at
`evaluatedState` with `x` written, in `laterAllocation` and `finalMemory`.
-/
structure LetCallOutcome
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (allocation : BlockAllocation)
    (sourceState evaluatedState : Runtime.State)
    (initialMemory : Memory.State)
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration)
    (sourceResult : Runtime.Value) : Type where
  resultValue : Value
  laterAllocation : BlockAllocation
  callMemory : Memory.State
  finalMemory : Memory.State
  block : Block
  initialRelation :
    GeneratedFunctionStateRelation projectionIds program.composites
      targetLocals allocation sourceState initialMemory
  allocationExtension : allocation.Extends laterAllocation
  frame : initialMemory.PreservesReservedBlocks (LocalBlock targetLocals) callMemory
  destinationLookup :
    targetLocals destination.generatedLocal.binding.identifier =
      some (block, destination.generatedLocal.binding.type)
  assignment :
    Memory.assign program.composites
      destination.generatedLocal.binding.type callMemory block
      (clightModel program runtime).zeroOffset
      (clightModel program runtime).fullBitfield
      resultValue finalMemory
  valueRelated : laterAllocation.ValueRelation sourceResult resultValue
  byValue :
    ClightSemantics.ByValueType destination.generatedLocal.binding.type
  casted :
    ClightSemantics.CastedValue (clightModel program runtime)
      destination.generatedLocal.binding.type resultValue
  evaluatedRead_eq :
    ∀ fvarId, evaluatedState.read fvarId = sourceState.read fvarId
  finalRelation :
    GeneratedFunctionStateRelation projectionIds program.composites
      targetLocals laterAllocation
      (evaluatedState.write declaration.fvarId sourceResult) finalMemory

namespace LetCallOutcome

variable
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {sourceState evaluatedState : Runtime.State}
    {initialMemory : Memory.State}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration}
    {sourceResult : Runtime.Value}

/-- A by-value local designator is not decayed. -/
theorem decayArray_localExpr
    (outcome :
      LetCallOutcome program runtime projectionIds targetLocals allocation
        sourceState evaluatedState initialMemory destination sourceResult) :
    ToClight.decayArray
        (ToClight.localExpr destination.generatedLocal.binding) =
      .variable destination.generatedLocal.binding.identifier
        destination.generatedLocal.binding.type := by
  have byValue := outcome.byValue
  simp only [ToClight.localExpr, destination.generatedLocal.kind,
    ToClight.decayArray, Clight.Expr.typeOf]
  revert byValue
  generalize destination.generatedLocal.binding.type = type
  intro byValue
  cases byValue <;> rfl

/--
After the call and the assignment, the bound variable `x` is read through its
generated Clight local, at any temporaries.
-/
noncomputable def capturedRead
    {resultType : Clight.CType}
    (fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState resultType)
    (targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (outcome :
      LetCallOutcome program runtime projectionIds targetLocals allocation
        sourceState evaluatedState initialMemory destination sourceResult) :
    AllocationCapturedLocalRead program runtime directContext fresh.finalState
      targetLocals targetTemps outcome.laterAllocation outcome.finalMemory
      declaration.fvarId sourceResult := by
  let rebased :=
    LetLocal.rebaseAfterFreshTemporary fresh destination
  have assignedDereference :=
    (Laws.byValueAssignment program runtime).byValueReadback outcome.byValue
      outcome.casted outcome.assignment
  have variableRead :
      ClightSemantics.EvalExpr (clightModel program runtime) targetLocals
        targetTemps outcome.finalMemory
        (.variable destination.generatedLocal.binding.identifier
          destination.generatedLocal.binding.type)
        outcome.resultValue :=
    .lvalue (.local outcome.destinationLookup)
      (by simpa only [Clight.Expr.typeOf] using assignedDereference)
  exact {
    sourceName := Direct.binderName declaration.binderName
    sourceSurfaceType := rebased.destinationSurfaceType
    sourceBinding := rebased.generatedLocal.binding
    readBlock := outcome.block
    targetValue := outcome.resultValue
    argumentEmission := rebased.localEmission
    sourceBindingLookup := rebased.generatedLocal.resolves
    sourceTypeTranslation := rebased.generatedLocal.typeTranslation
    sourceKind := rebased.generatedLocal.kind
    sourceLocalLookup := by
      change
        targetLocals destination.generatedLocal.binding.identifier =
          some (outcome.block, destination.generatedLocal.binding.type)
      exact outcome.destinationLookup
    valueRelated := outcome.valueRelated
    targetObjectCasted := fun _ => outcome.casted
    evaluation := by
      rw [
        LetLocal.rebaseAfterFreshTemporary_binding
          fresh destination,
        outcome.decayArray_localExpr]
      exact variableRead
  }

/--
The call and the assignment keep every older lexical read and add the read of
`x` to the child scope.
-/
noncomputable def afterCapturedReads
    {resultType : Clight.CType}
    (fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState resultType)
    {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    (finalTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (outcome :
      LetCallOutcome program runtime projectionIds targetLocals allocation
        sourceState evaluatedState initialMemory destination sourceResult)
    (scope : Scope)
    (binderFresh : scope.Fresh declaration.fvarId)
    (variableNamesAccounted :
      VariableNamesAccounted scope)
    (loweringIdentifiers :
      loweringState.SourceIdentifiersAgree LP64ClightContext.context)
    (localNamesInjective :
      LocalNamesInjective directContext)
    (localBlocksInjective : targetLocals.BlocksInjective)
    (reads :
      ScopedCapturedReadBoundary program runtime directContext scope
        loweringState targetLocals targetTemps allocation initialMemory
        sourceState) :
    ScopedCapturedReadBoundary program runtime directContext
      (scope.addVariable declaration.fvarId) fresh.finalState targetLocals
      finalTemps outcome.laterAllocation outcome.finalMemory
      (evaluatedState.write declaration.fvarId sourceResult) := by
  let readsAfterCall :
      ScopedCapturedReadBoundary program runtime directContext scope
        loweringState targetLocals finalTemps outcome.laterAllocation
        outcome.callMemory sourceState :=
    reads.transportReserved outcome.allocationExtension outcome.frame
      (fun lookup => ⟨_, _, lookup⟩)
  let readsAfterAssignment :
      ScopedCapturedReadBoundary program runtime directContext scope
        loweringState targetLocals finalTemps outcome.laterAllocation
        outcome.finalMemory sourceState :=
    readsAfterCall.ofDistinctBlockAssignment
      (assignment := outcome.assignment)
      (by
        intro argumentId argumentValue inScope sourceRead
        let oldRead := readsAfterCall.capture inScope sourceRead
        have argumentUsed :
            scope.used argumentId :=
          variableNamesAccounted argumentId inScope
        have argument_ne :
            argumentId ≠ declaration.fvarId := by
          intro identifier_eq
          subst argumentId
          exact (binderFresh.name_ne argumentUsed) rfl
        have emittedNamesDistinct :
            Direct.binderName declaration.binderName ≠ oldRead.sourceName :=
          localNamesInjective destination.localEmission
            oldRead.argumentEmission (Ne.symm argument_ne)
        have targetIdentifiersDistinct :
            destination.generatedLocal.binding.identifier ≠
              oldRead.sourceBinding.identifier :=
          ToClight.Context.SourceIdentifiersInjective.identifiers_ne
            LP64ClightContext.sourceIdentifiersInjective
            emittedNamesDistinct
            (loweringIdentifiers destination.generatedLocal.resolves)
            (loweringIdentifiers oldRead.sourceBindingLookup)
        intro blocks_eq
        exact targetIdentifiersDistinct
          (localBlocksInjective outcome.destinationLookup
            oldRead.sourceLocalLookup blocks_eq))
  let rebasedReads :
      ScopedCapturedReadBoundary program runtime directContext scope
        fresh.finalState targetLocals finalTemps outcome.laterAllocation
        outcome.finalMemory sourceState :=
    readsAfterAssignment.rebaseLoweringStatePreserving
      (by
        intro name binding resolution
        simpa [ToClight.FreshTemporaryCertificate.finalState] using
          resolution)
  exact {
    capture := by
      intro argumentId argumentValue inScope sourceRead
      change
        argumentId = declaration.fvarId ∨
          scope.variables argumentId
        at inScope
      by_cases identifier_eq : argumentId = declaration.fvarId
      · subst argumentId
        have argumentValue_eq :
            argumentValue = sourceResult := by
          exact Option.some.inj (by
            simpa [Runtime.State.write, Runtime.State.read] using
              sourceRead.symm)
        subst argumentValue
        exact outcome.capturedRead fresh finalTemps
      · have previouslyInScope :
            scope.variables argumentId :=
          inScope.resolve_left identifier_eq
        have argumentUsed :
            scope.used argumentId :=
          variableNamesAccounted argumentId previouslyInScope
        have name_ne :
            argumentId.name ≠ declaration.fvarId.name :=
          binderFresh.name_ne argumentUsed
        have evaluatedRead :
            evaluatedState.read argumentId = some argumentValue := by
          rw [Runtime.State.read_write_of_name_ne
            evaluatedState declaration.fvarId argumentId sourceResult
            name_ne] at sourceRead
          exact sourceRead
        have priorRead :
            sourceState.read argumentId = some argumentValue := by
          rw [← outcome.evaluatedRead_eq argumentId]
          exact evaluatedRead
        exact rebasedReads.capture previouslyInScope priorRead
  }

/--
A helper-call let whose emission is the singleton `surfaceStatement`, lowered from the lowering
state `entryState` of its lexical entry to `clightStatement`, produces the lexical entry of its
continuation when its call runs after a setup: the setup goes from the temporaries, world and
memory of the entry to `targetTemps`, `allocation` and `initialMemory`, at which the captured reads of
the entry's scope hold (`setupReads`), and from `entryState` to the lowering state
`loweringState` of the fresh temporary `t` of the call.
-/
theorem afterSetupLexicalEntry
    {entryState : ToClight.State}
    {entryTemps targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {entryAllocation : BlockAllocation}
    {entryMemory : Memory.State}
    {resultType : Clight.CType}
    {fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState resultType}
    {functionReturnType : Clight.CType}
    {sourceJoins : JoinEnv}
    {next : Code .impure}
    {surfaceStatement : Surface.Statement}
    {clightStatement : Clight.Statement}
    (prefixEmission :
      Direct.emitLet directContext declaration = .ok [surfaceStatement])
    (statementLowering :
      (ToClight.lowerStatement LP64ClightContext.context
          surfaceStatement).run entryState =
        .ok (clightStatement, fresh.finalState))
    (outcome :
      LetCallOutcome program runtime projectionIds targetLocals allocation
        sourceState evaluatedState initialMemory destination sourceResult)
    {root : Option LexicalRoot}
    (entry :
      AllocationLexicalEntry program runtime directContext
        functionReturnType entryState targetLocals entryTemps entryAllocation
        entryMemory sourceJoins sourceState (.let declaration next) root)
    (setupReads :
      ScopedCapturedReadBoundary program runtime directContext entry.scope
        entryState targetLocals targetTemps allocation initialMemory sourceState)
    (loweringIdentifiers :
      entryState.SourceIdentifiersAgree LP64ClightContext.context)
    (localNamesInjective :
      LocalNamesInjective directContext)
    (localBlocksInjective :
      targetLocals.BlocksInjective)
    (temporaryValue : Value := outcome.resultValue) :
    Nonempty
      (AllocationLexicalEntry program runtime directContext
        functionReturnType fresh.finalState targetLocals
        (targetTemps.set fresh.identifier temporaryValue)
        outcome.laterAllocation outcome.finalMemory sourceJoins
        (evaluatedState.write declaration.fvarId sourceResult) next root) := by
  have binderFresh :
      entry.scope.Fresh declaration.fvarId := by
    cases entry.ready with
    | letDecl valueReady fresh nextReady =>
        exact fresh
  have loweringLocalsEqual :
      fresh.finalState.locals = entryState.locals :=
    LetPrefix.emitLet_lowering_locals_eq
      LP64ClightContext.context prefixEmission
        (SemanticBridge.lowerStatements_singleton statementLowering)
  have freshLocalsEqual :
      fresh.finalState.locals = loweringState.locals := by
    simp [ToClight.FreshTemporaryCertificate.finalState]
  have freshVariablesEqual :
      fresh.finalState.variables = loweringState.variables := by
    simp [ToClight.FreshTemporaryCertificate.finalState]
  have setupLocalsEqual :
      loweringState.locals = entryState.locals :=
    freshLocalsEqual.symm.trans loweringLocalsEqual
  let rebasedDestination :=
    LetLocal.rebaseLoweringState
      (finalState := fresh.finalState)
      (by
        intro name binding resolution
        simpa only [freshLocalsEqual] using resolution)
      (by
        intro item membership
        simpa only [freshVariablesEqual] using membership)
      destination
  let rebasedReads :
      ScopedCapturedReadBoundary program runtime directContext entry.scope
        loweringState targetLocals targetTemps allocation initialMemory
        sourceState :=
    setupReads.rebaseLoweringStatePreserving
      (by
        intro name binding resolution
        simpa only [setupLocalsEqual] using resolution)
  let childReads :=
    outcome.afterCapturedReads fresh
      (targetTemps.set fresh.identifier temporaryValue) entry.scope
      binderFresh entry.variableNamesAccounted
      (by
        intro name binding resolution
        exact loweringIdentifiers (by simpa only [setupLocalsEqual] using resolution))
      localNamesInjective localBlocksInjective rebasedReads
  exact
    entry.letNext loweringLocalsEqual rebasedDestination childReads

end LetCallOutcome

namespace AllocationEntryInvariant

/--
Advance the recursive invariant through one helper-call let whose call runs after a setup from
the temporaries, world and memory of the entry to `targetTemps`, `allocation` and `initialMemory`, and
from its lowering state `entryState` to the lowering state `loweringState` of the fresh temporary.
-/
theorem afterSetupLetCall
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {entryTemps targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {entryAllocation allocation : BlockAllocation}
    {sourceState evaluatedState : Runtime.State}
    {entryMemory initialMemory : Memory.State}
    {directContext : Direct.Context}
    {entryState loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {sourceJoins : JoinEnv}
    {destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration}
    {resultType : Clight.CType}
    {fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState resultType}
    {sourceResult : Runtime.Value}
    {surfaceStatement : Surface.Statement}
    {clightStatement : Clight.Statement}
    {root : Option LexicalRoot}
    {caller : Clight.Function}
    (entry :
      AllocationEntryInvariant program runtime projectionIds
        directContext caller entryState targetLocals entryTemps entryAllocation
        entryMemory sourceJoins sourceState (.let declaration next) root)
    (prefixEmission :
      Direct.emitLet directContext declaration = .ok [surfaceStatement])
    (statementLowering :
      (ToClight.lowerStatement LP64ClightContext.context
          surfaceStatement).run entryState =
        .ok (clightStatement, fresh.finalState))
    (setupExtension : entryAllocation.Extends allocation)
    (setupPreservation : entryMemory.PreservesExistingBlocks initialMemory)
    (outcome :
      LetCallOutcome program runtime projectionIds targetLocals allocation
        sourceState evaluatedState initialMemory destination sourceResult)
    (temporaryValue : Value := outcome.resultValue) :
    AllocationEntryInvariant program runtime projectionIds directContext
      caller fresh.finalState targetLocals
      (targetTemps.set fresh.identifier temporaryValue)
      outcome.laterAllocation outcome.finalMemory sourceJoins
      (evaluatedState.write declaration.fvarId sourceResult) next root := by
  rcases entry.lexicalEntry with ⟨lexicalEntry⟩
  have childLexicalEntry :=
    outcome.afterSetupLexicalEntry (targetTemps := targetTemps) prefixEmission statementLowering
      lexicalEntry
      (lexicalEntry.capturedReads.transport entry.state.callerLocals setupExtension
        setupPreservation)
      entry.localEntry.loweringIdentifiers
      entry.localEntry.localNamesInjective
      entry.localEntry.localBlocksInjective temporaryValue
  have loweringLocalsEqual :
      fresh.finalState.locals = entryState.locals :=
    LetPrefix.emitLet_lowering_locals_eq
      LP64ClightContext.context prefixEmission
        (SemanticBridge.lowerStatements_singleton statementLowering)
  exact
    entry.afterTargetStep loweringLocalsEqual outcome.finalRelation
      childLexicalEntry entry.returnsReady.letDecl_next
      (entry.partialApplicationLocalsReady.mapCurrent
        (fun ⟨ready⟩ => ⟨ready.letDecl_next⟩))

end AllocationEntryInvariant

namespace AllocationEntryRelation

/--
Advance the checked current-block relation through one helper-call let whose call runs after a
setup from the temporaries, world and memory of the entry to `targetTemps`, `allocation` and
`initialMemory`, and from its lowering state `entryState` to the lowering state `loweringState`
of the fresh temporary, with the same variables.
-/
theorem afterSetupLetCall
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {entryTemps targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {entryAllocation allocation : BlockAllocation}
    {sourceState evaluatedState : Runtime.State}
    {entryMemory initialMemory : Memory.State}
    {directContext : Direct.Context}
    {entryState loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {sourceJoins : JoinEnv}
    {destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration}
    {resultType : Clight.CType}
    {fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState resultType}
    {sourceResult : Runtime.Value}
    {surfaceStatement : Surface.Statement}
    {clightStatement : Clight.Statement}
    {root : Option LexicalRoot}
    {caller : Clight.Function}
    (entry :
      AllocationEntryRelation program runtime projectionIds
        directContext caller entryState targetLocals entryTemps entryAllocation
        entryMemory sourceJoins sourceState (.let declaration next) root)
    (notTail :
      Direct.isTailCall directContext (.let declaration next) = false)
    (prefixEmission :
      Direct.emitLet directContext declaration = .ok [surfaceStatement])
    (statementLowering :
      (ToClight.lowerStatement LP64ClightContext.context
          surfaceStatement).run entryState =
        .ok (clightStatement, fresh.finalState))
    (setupVariables : loweringState.variables = entryState.variables)
    (setupExtension : entryAllocation.Extends allocation)
    (setupPreservation : entryMemory.PreservesExistingBlocks initialMemory)
    (outcome :
      LetCallOutcome program runtime projectionIds targetLocals allocation
        sourceState evaluatedState initialMemory destination sourceResult)
    (temporaryValue : Value := outcome.resultValue) :
    AllocationEntryRelation program runtime projectionIds directContext
      caller fresh.finalState targetLocals
      (targetTemps.set fresh.identifier temporaryValue)
      outcome.laterAllocation outcome.finalMemory sourceJoins
      (evaluatedState.write declaration.fvarId sourceResult) next root := by
  obtain
      ⟨surfacePrefix, childSurface, readyEmission, childEmission,
        parentEmission⟩ :=
    entry.emissionReady.ordinaryLet notTail
  have prefixShape :
      surfacePrefix = [surfaceStatement] :=
    Except.ok.inj (readyEmission.symm.trans prefixEmission)
  subst surfacePrefix
  have notTailProp :
      ¬Direct.isTailCall directContext (.let declaration next) := by
    simp only [notTail, Bool.false_eq_true, not_false_eq_true]
  have prefixLowering :=
    SemanticBridge.lowerStatements_singleton statementLowering
  have loweringLocalsEqual :
      fresh.finalState.locals = entryState.locals :=
    LetPrefix.emitLet_lowering_locals_eq
      LP64ClightContext.context prefixEmission prefixLowering
  have loweringVariablesEqual :
      fresh.finalState.variables = entryState.variables := by
    rw [← setupVariables]
    simp [ToClight.FreshTemporaryCertificate.finalState]
  let preservesLocal :
      ∀ {name binding},
        ToClight.findLocal? name entryState.locals = some binding →
          ToClight.findLocal? name fresh.finalState.locals = some binding :=
    fun {name binding} lookup => by
      simpa only [loweringLocalsEqual] using lookup
  let preservesVariable :
      ∀ {item},
        item ∈ entryState.variables →
          item ∈ fresh.finalState.variables :=
    fun {item} member => by
      simpa only [loweringVariablesEqual] using member
  exact {
    invariant :=
      entry.invariant.afterSetupLetCall prefixEmission statementLowering
        setupExtension setupPreservation outcome temporaryValue
    checkedLowering :=
      entry.checkedLowering.afterPrefix parentEmission childEmission
        prefixLowering
    declaredLocals :=
      DeclaredLocals.rebaseLoweringState preservesLocal
        preservesVariable
        (DeclaredLocals.letNext entry.declaredLocals notTailProp)
  }

end AllocationEntryRelation

namespace LocatedEntryRelation

/--
Advance a located entry of `let x := v; next` to a located entry of `next`
through a helper-call outcome of its emitted statement, which declares no
labels, whose call runs after a setup from the temporaries, world and memory of the entry to
`targetTemps`, `allocation` and `initialMemory`, and from its lowering state `entryState` to the
lowering state `loweringState` of the fresh temporary, with the same variables.
-/
theorem afterSetupLetCall
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {entryTemps targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {entryAllocation allocation : BlockAllocation}
    {sourceState evaluatedState : Runtime.State}
    {entryMemory initialMemory : Memory.State}
    {directContext : Direct.Context}
    {entryState loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {sourceJoins : JoinEnv}
    {destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration}
    {resultType : Clight.CType}
    {fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState resultType}
    {sourceResult : Runtime.Value}
    {surfaceStatement : Surface.Statement}
    {clightStatement : Clight.Statement}
    {root : Option LexicalRoot}
    {function : Clight.Function}
    {functionStringTable : ToClight.StringTable}
    {functionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {clightTail : List Clight.Statement}
    (located :
      LocatedEntryRelation program runtime projectionIds
        directContext function functionStringTable functionContinuation
        entryState targetLocals entryTemps entryAllocation entryMemory sourceJoins
        sourceState (.let declaration next) clightTail root)
    (notTail :
      Direct.isTailCall directContext (.let declaration next) = false)
    (prefixEmission :
      Direct.emitLet directContext declaration = .ok [surfaceStatement])
    (statementLowering :
      (ToClight.lowerStatement LP64ClightContext.context
          surfaceStatement).run entryState =
        .ok (clightStatement, fresh.finalState))
    (labelsEmpty :
      Clight.StatementList.declaredLabels [clightStatement] = [])
    (setupVariables : loweringState.variables = entryState.variables)
    (setupExtension : entryAllocation.Extends allocation)
    (setupPreservation : entryMemory.PreservesExistingBlocks initialMemory)
    (outcome :
      LetCallOutcome program runtime projectionIds targetLocals allocation
        sourceState evaluatedState initialMemory destination sourceResult)
    (temporaryValue : Value := outcome.resultValue) :
    LocatedEntryRelation program runtime projectionIds
      directContext function functionStringTable functionContinuation
      fresh.finalState targetLocals
      (targetTemps.set fresh.identifier temporaryValue)
      outcome.laterAllocation outcome.finalMemory sourceJoins
      (evaluatedState.write declaration.fvarId sourceResult) next
      clightTail root := by
  obtain
      ⟨surfacePrefix, childSurface, readyEmission, childEmission,
        parentEmission⟩ :=
    located.entry.emissionReady.ordinaryLet notTail
  have prefixShape :
      surfacePrefix = [surfaceStatement] :=
    Except.ok.inj (readyEmission.symm.trans prefixEmission)
  subst surfacePrefix
  rcases located.codeRegion with ⟨⟨regionContinuation, region⟩⟩
  have childJoinEmission :
      Direct.emitJoinPoints directContext next =
        .ok region.joinLowering.surfaceStatements := by
    simpa only [Direct.emitJoinPoints] using region.joinLowering.emission
  rcases
      region.afterPrefix parentEmission childEmission childJoinEmission
        (SemanticBridge.lowerStatements_singleton statementLowering)
        labelsEmpty with
    ⟨childRegion⟩
  exact {
    entry :=
      located.entry.afterSetupLetCall notTail prefixEmission statementLowering
        setupVariables setupExtension setupPreservation outcome temporaryValue
    codeRegion := ⟨⟨regionContinuation, childRegion⟩⟩
  }

/--
Advance a located entry of `let x := v; next` to a located entry of `next`
through a helper-call outcome of its emitted statement, which declares no
labels: `afterSetupLetCall` with no setup.
-/
theorem afterLetCall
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
    {initialMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState evaluatedState : Runtime.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {clightTail : List Clight.Statement}
    {destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration}
    {resultType : Clight.CType}
    {fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState resultType}
    {sourceResult : Runtime.Value}
    {surfaceStatement : Surface.Statement}
    {clightStatement : Clight.Statement}
    {root : Option LexicalRoot}
    (located :
      LocatedEntryRelation program runtime projectionIds
        directContext function functionStringTable functionContinuation
        loweringState targetLocals targetTemps allocation initialMemory sourceJoins
        sourceState (.let declaration next) clightTail root)
    (notTail :
      Direct.isTailCall directContext (.let declaration next) = false)
    (prefixEmission :
      Direct.emitLet directContext declaration = .ok [surfaceStatement])
    (statementLowering :
      (ToClight.lowerStatement LP64ClightContext.context
          surfaceStatement).run loweringState =
        .ok (clightStatement, fresh.finalState))
    (labelsEmpty :
      Clight.StatementList.declaredLabels [clightStatement] = [])
    (outcome :
      LetCallOutcome program runtime projectionIds targetLocals allocation
        sourceState evaluatedState initialMemory destination sourceResult)
    (temporaryValue : Value := outcome.resultValue) :
    LocatedEntryRelation program runtime projectionIds
      directContext function functionStringTable functionContinuation
      fresh.finalState targetLocals
      (targetTemps.set fresh.identifier temporaryValue)
      outcome.laterAllocation outcome.finalMemory sourceJoins
      (evaluatedState.write declaration.fvarId sourceResult) next
      clightTail root :=
  located.afterSetupLetCall notTail prefixEmission statementLowering labelsEmpty rfl
    (BlockAllocation.Extends.refl allocation) (Memory.State.PreservesExistingBlocks.refl initialMemory)
    outcome temporaryValue

end LocatedEntryRelation

end CertiLean.CompCert.V318.Concrete.Runtime
