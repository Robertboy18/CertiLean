/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Entry

/-!
# Concrete object-literal lets

A natural literal at least `2^32` (emitted as a call to `lean_cstr_to_nat`) and a
string literal (emitted as a call to `lean_mk_string_unchecked`) are both lets
whose generated C is one runtime call into a fresh temporary followed by the
assignment of that object pointer to the let's generated local. This module
states, once for every runtime interface, what such a let provides
(`ObjectLiteralLetExecution`) and advances the recursive simulation through it:
the captured reads and the lexical entry of the continuation, and the four
entry relations (`AllocationEntryInvariant`, `AllocationEntryRelation`,
`LocatedEntryRelation`, `FramedLocatedEntryRelation`).

Let/BigNat.lean and Let/String.lean build an `ObjectLiteralLetExecution` from
their exact call executions (`CstrNaturalLetExecution.toObjectLiteral`,
`StringLetExecution.toObjectLiteral`) and use the theorems here.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation

/--
What one object-literal let provides to the recursive simulation, for any
runtime interface `runtime`: the let emits the single Surface-C assignment of
`surfaceValue` to its local, which lowers (from `loweringState`, through the
string registration ending in `temporaryState` and the fresh temporary `fresh`)
to the call of `callFunction` on `callArguments` into `fresh.identifier`
followed by the assignment of that temporary to the let's generated local; the
source literal evaluation returns an object and leaves every local of
`sourceState` unchanged; and the concrete Clight call and assignment, from
`initialMemory`, preserve the existing blocks (`callPreservation`), store
`resultValue` into the destination block (`assignment`), and re-establish the
world-indexed relation and the complete-program frame at the successor
allocation (`finalRelation`, `finalFrame`).

`CstrNaturalLetExecution.toObjectLiteral` (Let/BigNat.lean) and
`StringLetExecution.toObjectLiteral` (Let/String.lean) are its instances over
the concrete `lean_cstr_to_nat` and `lean_mk_string_unchecked` layers.
-/
structure ObjectLiteralLetExecution
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (temps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (allocation : BlockAllocation)
    (sourceState evaluatedState : Runtime.State)
    (sourceValue : Runtime.Value)
    (initialMemory : Memory.State)
    {directContext : Direct.Context}
    {loweringState temporaryState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration)
    (fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        temporaryState
        (RuntimeHeaderClight.objectPointerType
          LP64ClightContext.context)) : Type where
  surfaceValue : Surface.Expr
  callFunction : Clight.Expr
  callArguments : List Clight.Expr
  prefixEmission :
    Direct.emitLet directContext declaration =
      .ok [scalarLiteralSurfaceStatement destination surfaceValue]
  prefixLowering :
    (ToClight.lowerStatements LP64ClightContext.context
      [scalarLiteralSurfaceStatement destination surfaceValue]).run
        loweringState =
      .ok
        ([literalCallClightStatement destination callFunction callArguments
            fresh],
          fresh.finalState)
  temporaryVariables :
    temporaryState.variables = loweringState.variables
  sourceValueIsObject : sourceValue.IsObject
  evaluatedRead_eq :
    ∀ identifier : Lean.FVarId,
      evaluatedState.read identifier = sourceState.read identifier
  objectType :
    Direct.isObjectType declaration.type = true
  initialRelation :
    GeneratedFunctionStateRelation projectionIds program.composites
      locals allocation sourceState initialMemory
  block : Block
  callMemory : Memory.State
  finalMemory : Memory.State
  laterAllocation : BlockAllocation
  resultValue : Value
  callPreservation :
    initialMemory.PreservesExistingBlocks callMemory
  destinationLookup :
    locals destination.generatedLocal.binding.identifier =
      some (block, destination.generatedLocal.binding.type)
  assignment :
    Memory.assign program.composites
      destination.generatedLocal.binding.type callMemory block
      (clightModel program runtime).zeroOffset
      (clightModel program runtime).fullBitfield
      resultValue finalMemory
  allocationExtension :
    allocation.Extends laterAllocation
  finalRelation :
    GeneratedFunctionStateRelation projectionIds program.composites
      locals laterAllocation
      (evaluatedState.write declaration.fvarId sourceValue) finalMemory
  valueRelated :
    laterAllocation.ValueRelation sourceValue resultValue
  finalFrame :
    Global.ProgramLocalFrameBaseline program runtime locals finalMemory

section

variable
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {sourceState evaluatedState : Runtime.State}
    {sourceValue : Runtime.Value}
    {initialMemory : Memory.State}
    {directContext : Direct.Context}
    {loweringState temporaryState : ToClight.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {sourceJoins : JoinEnv}
    {destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration}
    {fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        temporaryState
        (RuntimeHeaderClight.objectPointerType
          LP64ClightContext.context)}

namespace ObjectLiteralLetExecution

/-- The prefix lowering leaves the lowering locals unchanged. -/
theorem finalState_locals
    (execution :
      ObjectLiteralLetExecution program runtime projectionIds locals temps
        allocation sourceState evaluatedState sourceValue initialMemory
        destination fresh) :
    fresh.finalState.locals = loweringState.locals :=
  LetPrefix.emitLet_lowering_locals_eq
    LP64ClightContext.context execution.prefixEmission
      execution.prefixLowering

/-- The prefix lowering leaves the automatic-variable list unchanged. -/
theorem finalState_variables
    (execution :
      ObjectLiteralLetExecution program runtime projectionIds locals temps
        allocation sourceState evaluatedState sourceValue initialMemory
        destination fresh) :
    fresh.finalState.variables = loweringState.variables := by
  simp [ToClight.FreshTemporaryCertificate.finalState,
    execution.temporaryVariables]

/--
After the call and the assignment, the newly bound object is readable through
the let's generated Clight local.
-/
noncomputable def capturedRead
    (execution :
      ObjectLiteralLetExecution program runtime projectionIds locals temps
        allocation sourceState evaluatedState sourceValue initialMemory
        destination fresh) :
    AllocationCapturedLocalRead program runtime
      directContext fresh.finalState locals
      (temps.set fresh.identifier execution.resultValue)
      execution.laterAllocation
      execution.finalMemory declaration.fvarId sourceValue := by
  have loweringLocalsEqual := execution.finalState_locals
  have loweringVariablesEqual := execution.finalState_variables
  let rebased :=
    LetLocal.rebaseLoweringState
      (finalState := fresh.finalState)
      (by
        intro name binding resolution
        simpa only [loweringLocalsEqual] using resolution)
      (by
        intro item membership
        simpa only [loweringVariablesEqual] using membership)
      destination
  have rebasedBinding :
      rebased.generatedLocal.binding =
        destination.generatedLocal.binding :=
    rfl
  have destinationType :=
    letObjectDestinationType destination execution.objectType
  have byValue :
      ClightSemantics.ByValueType
        destination.generatedLocal.binding.type := by
    rw [destinationType]
    exact
      .pointer LP64ClightContext.context.leanObjectType Clight.noAttr
  have canonical :
      Scalar.CanonicalFor destination.generatedLocal.binding.type
        execution.resultValue := by
    rw [destinationType]
    exact
      execution.valueRelated.canonicalFor_objectPointer
        execution.sourceValueIsObject _ _
  have casted :
      ClightSemantics.CastedValue
        (clightModel program runtime)
        destination.generatedLocal.binding.type
        execution.resultValue := by
    intro memory
    simpa [clightModel] using
      (Scalar.cast_canonical
        (Memory.scalarContext program.composites) canonical)
  have assignedDereference :=
    (byValueAssignment program runtime)
      |>.byValueReadback byValue casted
        execution.assignment
  exact {
    sourceName := Direct.binderName declaration.binderName
    sourceSurfaceType := rebased.destinationSurfaceType
    sourceBinding := rebased.generatedLocal.binding
    readBlock := execution.block
    targetValue := execution.resultValue
    argumentEmission := rebased.localEmission
    sourceBindingLookup := rebased.generatedLocal.resolves
    sourceTypeTranslation := rebased.generatedLocal.typeTranslation
    sourceKind := rebased.generatedLocal.kind
    sourceLocalLookup := by
      change
        locals destination.generatedLocal.binding.identifier =
          some
            (execution.block,
              destination.generatedLocal.binding.type)
      exact execution.destinationLookup
    valueRelated := execution.valueRelated
    targetObjectCasted := by
      intro _
      rw [rebasedBinding]
      exact casted
    evaluation := by
      have variableRead :
          ClightSemantics.EvalExpr
            (clightModel program runtime)
            locals
            (temps.set fresh.identifier
              execution.resultValue)
            execution.finalMemory
            (.variable destination.generatedLocal.binding.identifier
              destination.generatedLocal.binding.type)
            execution.resultValue :=
        .lvalue
          (.local execution.destinationLookup)
          (by
            simpa only [Clight.Expr.typeOf] using assignedDereference)
      change
        ClightSemantics.EvalExpr
          (clightModel program runtime)
          locals
          (temps.set fresh.identifier execution.resultValue)
          execution.finalMemory
          (ToClight.decayArray
            (ToClight.localExpr rebased.generatedLocal.binding))
          execution.resultValue
      rw [rebasedBinding]
      simpa [ToClight.localExpr, destination.generatedLocal.kind,
        ToClight.decayArray, Clight.Expr.typeOf, destinationType,
        RuntimeHeaderClight.objectPointerType,
        InitializationHeaderClight.objectPointerType,
        GeneratedMain.objectPointerType, ToClight.pointerType] using
          variableRead
  }


/--
The runtime call and the assignment preserve every older lexical read and add
the newly bound local to the child scope. The source-state reindexing is
exact: the literal evaluation may allocate, but it changes no existing local
binding (`evaluatedRead_eq`).
-/
noncomputable def afterCapturedReads
    (execution :
      ObjectLiteralLetExecution program runtime projectionIds locals temps
        allocation sourceState evaluatedState sourceValue initialMemory
        destination fresh)
    (scope : Scope)
    (binderFresh : scope.Fresh declaration.fvarId)
    (variableNamesAccounted :
      VariableNamesAccounted scope)
    (loweringIdentifiers :
      loweringState.SourceIdentifiersAgree LP64ClightContext.context)
    (localNamesInjective :
      LocalNamesInjective directContext)
    (localBlocksInjective : locals.BlocksInjective)
    (reads :
      ScopedCapturedReadBoundary program runtime directContext scope
        loweringState locals temps allocation initialMemory sourceState) :
    ScopedCapturedReadBoundary program runtime directContext
      (scope.addVariable declaration.fvarId) fresh.finalState locals
      (temps.set fresh.identifier execution.resultValue)
      execution.laterAllocation
      execution.finalMemory
      (evaluatedState.write declaration.fvarId sourceValue) := by
  let readsAfterCall :
      ScopedCapturedReadBoundary program
        runtime directContext scope
        loweringState locals
        (temps.set fresh.identifier execution.resultValue)
        execution.laterAllocation
        execution.callMemory sourceState :=
    reads.transport execution.initialRelation.callerLocals
      execution.allocationExtension execution.callPreservation
  let readsAfterAssignment :
      ScopedCapturedReadBoundary program
        runtime directContext scope
        loweringState locals
        (temps.set fresh.identifier execution.resultValue)
        execution.laterAllocation
        execution.finalMemory sourceState :=
    readsAfterCall.ofDistinctBlockAssignment
      (assignment := execution.assignment)
      (by
        intro argumentId argumentValue inScope sourceRead
        let read := readsAfterCall.capture inScope sourceRead
        have argumentUsed :
            scope.used argumentId :=
          variableNamesAccounted argumentId inScope
        have argument_ne :
            argumentId ≠ declaration.fvarId := by
          intro identifier_eq
          subst argumentId
          exact (binderFresh.name_ne argumentUsed) rfl
        have emittedNamesDistinct :
            Direct.binderName declaration.binderName ≠ read.sourceName :=
          localNamesInjective destination.localEmission
            read.argumentEmission (Ne.symm argument_ne)
        have targetIdentifiersDistinct :
            destination.generatedLocal.binding.identifier ≠
              read.sourceBinding.identifier :=
          ToClight.Context.SourceIdentifiersInjective.identifiers_ne
            LP64ClightContext.sourceIdentifiersInjective
            emittedNamesDistinct
            (loweringIdentifiers destination.generatedLocal.resolves)
            (loweringIdentifiers read.sourceBindingLookup)
        intro blocks_eq
        exact targetIdentifiersDistinct
          (localBlocksInjective
            execution.destinationLookup
            read.sourceLocalLookup blocks_eq))
  have loweringLocalsEqual := execution.finalState_locals
  let rebasedReads :
      ScopedCapturedReadBoundary program
        runtime directContext scope
        fresh.finalState locals
        (temps.set fresh.identifier execution.resultValue)
        execution.laterAllocation
        execution.finalMemory sourceState :=
    readsAfterAssignment.rebaseLoweringStatePreserving
      (by
        intro name binding resolution
        simpa only [loweringLocalsEqual] using resolution)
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
            argumentValue = sourceValue := by
          exact Option.some.inj (by
            simpa [Runtime.State.write, Runtime.State.read] using
              sourceRead.symm)
        subst argumentValue
        exact execution.capturedRead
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
            evaluatedState declaration.fvarId argumentId sourceValue
            name_ne] at sourceRead
          exact sourceRead
        have priorRead :
            sourceState.read argumentId = some argumentValue := by
          rw [← execution.evaluatedRead_eq argumentId]
          exact evaluatedRead
        exact rebasedReads.capture previouslyInScope priorRead
  }


/--
An object-literal let produces the complete world-indexed lexical entry of its
continuation, including the source state after the literal evaluation.
-/
theorem afterLexicalEntry
    {returnType : Clight.CType}
    (execution :
      ObjectLiteralLetExecution program runtime projectionIds locals temps
        allocation sourceState evaluatedState sourceValue initialMemory
        destination fresh)
    (entry :
      AllocationLexicalEntry program runtime directContext returnType
        loweringState locals temps allocation initialMemory sourceJoins
        sourceState (.let declaration next))
    (loweringIdentifiers :
      loweringState.SourceIdentifiersAgree LP64ClightContext.context)
    (localNamesInjective :
      LocalNamesInjective directContext)
    (localBlocksInjective :
      locals.BlocksInjective) :
    Nonempty
      (AllocationLexicalEntry program runtime directContext returnType
        fresh.finalState locals
        (temps.set fresh.identifier execution.resultValue)
        execution.laterAllocation execution.finalMemory sourceJoins
        (evaluatedState.write declaration.fvarId sourceValue) next) := by
  have binderFresh :
      entry.scope.Fresh declaration.fvarId := by
    cases entry.ready with
    | letDecl valueReady fresh nextReady =>
        exact fresh
  have loweringLocalsEqual := execution.finalState_locals
  have loweringVariablesEqual := execution.finalState_variables
  let rebasedDestination :=
    LetLocal.rebaseLoweringState
      (finalState := fresh.finalState)
      (by
        intro name binding resolution
        simpa only [loweringLocalsEqual] using resolution)
      (by
        intro item membership
        simpa only [loweringVariablesEqual] using membership)
      destination
  let childReads :=
    execution.afterCapturedReads entry.scope binderFresh
      entry.variableNamesAccounted loweringIdentifiers localNamesInjective
      localBlocksInjective entry.capturedReads
  exact
    entry.letNext loweringLocalsEqual rebasedDestination childReads

end ObjectLiteralLetExecution


namespace AllocationEntryInvariant

/-- Advance the complete recursive invariant through one object-literal let. -/
theorem afterObjectLiteralLet
    {caller : Clight.Function}
    (entry :
      AllocationEntryInvariant program runtime projectionIds directContext
        caller loweringState locals temps allocation initialMemory sourceJoins
        sourceState (.let declaration next))
    (execution :
      ObjectLiteralLetExecution program runtime projectionIds locals temps
        allocation sourceState evaluatedState sourceValue initialMemory
        destination fresh) :
    AllocationEntryInvariant program runtime projectionIds directContext
      caller fresh.finalState locals
      (temps.set fresh.identifier execution.resultValue)
      execution.laterAllocation execution.finalMemory sourceJoins
      (evaluatedState.write declaration.fvarId sourceValue) next := by
  rcases entry.lexicalEntry with ⟨lexicalEntry⟩
  have childLexicalEntry :=
    execution.afterLexicalEntry lexicalEntry
      entry.localEntry.loweringIdentifiers
      entry.localEntry.localNamesInjective
      entry.localEntry.localBlocksInjective
  exact
    entry.afterTargetStep execution.finalState_locals
      execution.finalRelation childLexicalEntry
      entry.returnsReady.letDecl_next
      (entry.partialApplicationLocalsReady.mapCurrent
        (fun ⟨ready⟩ => ⟨ready.letDecl_next⟩))

end AllocationEntryInvariant

namespace AllocationEntryRelation

/-- Advance the checked current-block relation through an object-literal let. -/
theorem afterObjectLiteralLet
    {caller : Clight.Function}
    (entry :
      AllocationEntryRelation program runtime projectionIds directContext
        caller loweringState locals temps allocation initialMemory sourceJoins
        sourceState (.let declaration next))
    (notTail :
      Direct.isTailCall directContext (.let declaration next) = false)
    (execution :
      ObjectLiteralLetExecution program runtime projectionIds locals temps
        allocation sourceState evaluatedState sourceValue initialMemory
        destination fresh) :
    AllocationEntryRelation program runtime projectionIds directContext
      caller fresh.finalState locals
      (temps.set fresh.identifier execution.resultValue)
      execution.laterAllocation execution.finalMemory sourceJoins
      (evaluatedState.write declaration.fvarId sourceValue) next := by
  obtain
      ⟨surfacePrefix, childSurface, prefixEmission, childEmission,
        parentEmission⟩ :=
    entry.emissionReady.ordinaryLet notTail
  have prefixShape :
      surfacePrefix =
        [scalarLiteralSurfaceStatement destination execution.surfaceValue] :=
    Except.ok.inj (prefixEmission.symm.trans execution.prefixEmission)
  subst surfacePrefix
  have notTailProp :
      ¬Direct.isTailCall directContext (.let declaration next) := by
    simp only [notTail, Bool.false_eq_true, not_false_eq_true]
  have loweringLocalsEqual := execution.finalState_locals
  have loweringVariablesEqual := execution.finalState_variables
  let preservesLocal :
      ∀ {name binding},
        ToClight.findLocal? name loweringState.locals = some binding →
          ToClight.findLocal? name fresh.finalState.locals = some binding :=
    fun {name binding} lookup => by
      simpa only [loweringLocalsEqual] using lookup
  let preservesVariable :
      ∀ {item},
        item ∈ loweringState.variables →
          item ∈ fresh.finalState.variables :=
    fun {item} member => by
      simpa only [loweringVariablesEqual] using member
  exact {
    invariant := entry.invariant.afterObjectLiteralLet execution
    checkedLowering :=
      entry.checkedLowering.afterPrefix parentEmission childEmission
        execution.prefixLowering
    declaredLocals :=
      DeclaredLocals.rebaseLoweringState preservesLocal
        preservesVariable
        (DeclaredLocals.letNext entry.declaredLocals notTailProp)
  }

end AllocationEntryRelation

namespace LocatedEntryRelation

/-- Advance a located entry through one object-literal let. -/
theorem afterObjectLiteralLet
    {function : Clight.Function}
    {functionStringTable : ToClight.StringTable}
    {functionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {clightTail : List Clight.Statement}
    (located :
      LocatedEntryRelation program runtime projectionIds directContext
        function functionStringTable functionContinuation loweringState
        locals temps allocation initialMemory sourceJoins sourceState
        (.let declaration next) clightTail)
    (notTail :
      Direct.isTailCall directContext (.let declaration next) = false)
    (execution :
      ObjectLiteralLetExecution program runtime projectionIds locals temps
        allocation sourceState evaluatedState sourceValue initialMemory
        destination fresh) :
    LocatedEntryRelation program runtime projectionIds directContext function
      functionStringTable functionContinuation fresh.finalState locals
      (temps.set fresh.identifier execution.resultValue)
      execution.laterAllocation execution.finalMemory sourceJoins
      (evaluatedState.write declaration.fvarId sourceValue) next
      clightTail := by
  obtain
      ⟨surfacePrefix, childSurface, prefixEmission, childEmission,
        parentEmission⟩ :=
    located.entry.emissionReady.ordinaryLet notTail
  have prefixShape :
      surfacePrefix =
        [scalarLiteralSurfaceStatement destination execution.surfaceValue] :=
    Except.ok.inj (prefixEmission.symm.trans execution.prefixEmission)
  subst surfacePrefix
  rcases located.codeRegion with ⟨⟨regionContinuation, region⟩⟩
  have childJoinEmission :
      Direct.emitJoinPoints directContext next =
        .ok region.joinLowering.surfaceStatements := by
    simpa only [Direct.emitJoinPoints] using region.joinLowering.emission
  have prefixLabelsEmpty :
      Clight.StatementList.declaredLabels
        [literalCallClightStatement destination execution.callFunction
          execution.callArguments fresh] = [] := by
    simp [Clight.StatementList.declaredLabels,
      Clight.Statement.declaredLabels,
      literalCallClightStatement]
  rcases
      region.afterPrefix parentEmission childEmission childJoinEmission
        execution.prefixLowering prefixLabelsEmpty with
    ⟨childRegion⟩
  exact {
    entry := located.entry.afterObjectLiteralLet notTail execution
    codeRegion := ⟨⟨regionContinuation, childRegion⟩⟩
  }

end LocatedEntryRelation

namespace FramedLocatedEntryRelation

/--
Advance a framed located entry through one object-literal let. The target
execution supplies the preserved complete-program frame at the child.
-/
def afterObjectLiteralLet
    {function : Clight.Function}
    {functionStringTable : ToClight.StringTable}
    {functionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {clightTail : List Clight.Statement}
    (entry :
      FramedLocatedEntryRelation program runtime projectionIds directContext
        function functionStringTable functionContinuation loweringState
        locals temps allocation initialMemory sourceJoins sourceState
        (.let declaration next) clightTail)
    (notTail :
      Direct.isTailCall directContext (.let declaration next) = false)
    (execution :
      ObjectLiteralLetExecution program runtime projectionIds locals temps
        allocation sourceState evaluatedState sourceValue initialMemory
        destination fresh) :
    FramedLocatedEntryRelation program runtime projectionIds directContext
      function functionStringTable functionContinuation fresh.finalState
      locals (temps.set fresh.identifier execution.resultValue)
      execution.laterAllocation execution.finalMemory sourceJoins
      (evaluatedState.write declaration.fvarId sourceValue) next
      clightTail where
  located := entry.located.afterObjectLiteralLet notTail execution
  frame := execution.finalFrame

end FramedLocatedEntryRelation

end

end LeanCodegen.CompCert.V318.Concrete.Runtime
