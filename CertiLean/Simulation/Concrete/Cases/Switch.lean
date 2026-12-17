/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Cases.If

/-!
# Scalar switch dispatch

A `cases` whose alternatives take the general switch route
(`caseAlternativesUseSwitch`) and whose discriminant is a `uint8` local is
emitted as `switch (x) { case i: ...; default: ... }` and lowered to a Clight
`Sswitch` on the `unsigned char` local. Dispatch reads the local without a
setup statement, so the target state at the selected arm is the state at the
`switch`.

`LocatedEntryRelation.scalarSwitchSimulation` builds the
recursive generated-body simulation of such a `cases` from a recursive
simulation of the alternative selected by the source execution. The
alternative runs at the continuation CompCert installs for a switch arm,
`.sequence (sequenceOfLabeledStatements tail) (.switch k)`, while its located
entry keeps the function continuation of the `cases`.

The selected alternative is entered with
`LocatedEntryRelation.selectedCase` (`Cases.Arm`).
`CasesLineReady.scalarSwitch` (`Cases.Body`) admits arms that are themselves
straight-line bodies, ifs and switches, and
`LocatedRoot.body_of_casesLine` (`Cases.Body`) attaches
the simulation of such a body to the emitted function body.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-- A generated local whose source type emits as `uint8_t` holds an 8-bit scalar. -/
private theorem generatedValueType_uint8
    {sourceValue : CertiLean.Runtime.Value}
    {sourceType : Expr}
    (typed : GeneratedValueType sourceValue sourceType)
    (uint8 : Direct.ofImpureType? sourceType = some .uint8) :
    ∃ value : UInt8,
      sourceValue = .scalar (.uint8 value) ∧ sourceType = ImpureType.uint8 := by
  cases typed with
  | tagged payload _ emission =>
      simp [Direct.ofImpureType, uint8, Surface.CType.leanObjectPointer] at emission
  | heap address _ emission =>
      simp [Direct.ofImpureType, uint8, Surface.CType.leanObjectPointer] at emission
  | scalar value =>
      -- Over `ofImpureType?`'s own match, not the `ImpureType` patterns, whose match equations stay out of the closure.
      unfold Direct.ofImpureType? at uint8
      cases value <;> supported_cases at uint8 <;> first | exact ⟨_, rfl, rfl⟩ | cases uint8

namespace LocatedEntryRelation

/--
**Scalar switch dispatch, with the selected arm.**

Let a located world-indexed entry be at a `cases` on the local
`discriminant` whose alternatives take the general switch route and whose
source type emits as `uint8_t`, with a typed source state. Suppose that for
every byte `byte` that the discriminant reads and every alternative `armCode`
that `selectAlt?` selects at `byte.toNat`, every located entry of
`armCode` at the same target and source state and lexical root whose tail is the checked
lowering of the alternative's emitted join points has a recursive
simulation of each source execution of `armCode`, at every execution
continuation with the call continuation of `executionContinuation`. Then
every source execution of the `cases` with result
`sourceResult` has a recursive generated-body simulation at
`executionContinuation` for the same result relation.

The Clight switch argument is the `unsigned char` local itself
(`CaseOperators.laws`, `switch_uint8`), and the selected alternative runs at
`.sequence (sequenceOfLabeledStatements tail) (.switch executionContinuation)`,
where `tail` is the arm suffix after the label CompCert selects.
`scalarSwitchSimulation` is this theorem with an arm hypothesis that does not
read the discriminant.
-/
theorem scalarSwitchSimulationSelected
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {directContext : Direct.Context}
    {functionEntry :
      ClightSemantics.FunctionEntry (clightModel program runtime)}
    {function : Clight.Function}
    {functionStringTable : ToClight.StringTable}
    {functionContinuation executionContinuation :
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
    {typeName : Name}
    {resultType : Expr}
    {discriminant : FVarId}
    {alternatives : List (Alt .impure)}
    {discriminantType : Expr}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {root : Option LexicalRoot}
    (located :
      LocatedEntryRelation program runtime projectionIds
        directContext function functionStringTable functionContinuation
        loweringState targetLocals targetTemps allocation targetMemory sourceJoins
        sourceState
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)) [] root)
    (route : caseAlternativesUseSwitch alternatives = true)
    (discriminantLookup :
      directContext.localType discriminant = some discriminantType)
    (uint8 : Direct.ofImpureType? discriminantType = some .uint8)
    (sourceTyped :
      SourceStateTyped directContext sourceState)
    (sourceExecution :
      Exec (Runtime.model primitives) sourceJoins sourceState
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
        sourceResult)
    (arm :
      ∀ {armLoweringState : ToClight.State}
        {armContinuation :
          ClightSemantics.Continuation (clightModel program runtime)}
        {armTail : List Clight.Statement}
        {byte : UInt8}
        {armCode : Code .impure},
        (Runtime.model primitives).read sourceState discriminant =
            some (.scalar (.uint8 byte)) →
        selectAlt? byte.toNat alternatives = some armCode →
        (∃ (surfaceJoins : List Surface.Statement)
          (joinsInitialState joinsFinalState : ToClight.State),
          Direct.emitJoinPoints directContext armCode = .ok surfaceJoins ∧
            (ToClight.lowerStatements LP64ClightContext.context
                surfaceJoins).run joinsInitialState =
              .ok (armTail, joinsFinalState)) →
        LocatedEntryRelation program runtime projectionIds
            directContext function functionStringTable functionContinuation
            armLoweringState targetLocals targetTemps allocation targetMemory
            sourceJoins sourceState armCode armTail root →
        Exec (Runtime.model primitives) sourceJoins sourceState armCode
            sourceResult →
        armContinuation.callContinuation =
            executionContinuation.callContinuation →
        Nonempty
          (RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation
            directContext LP64ClightContext.context armLoweringState
            functionEntry function armContinuation targetLocals targetTemps
            targetMemory sourceJoins sourceState armCode sourceResult
            armTail)) :
    Nonempty
      (RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation
        directContext LP64ClightContext.context loweringState functionEntry
        function executionContinuation targetLocals targetTemps targetMemory
        sourceJoins sourceState
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
        sourceResult []) := by
  obtain
      ⟨sourceDiscriminant, sourceTag, selectedBody, discriminantRead, tagRead,
        caseSelection, bodyExecution⟩ :=
    (Exec.cases_iff _ _ _ _ _).mp sourceExecution
  have selection :
      selectAlt? sourceTag alternatives = some selectedBody :=
    caseSelection
  have sourceRead :
      sourceState.read discriminant = some sourceDiscriminant :=
    discriminantRead
  obtain ⟨value, rfl, rfl⟩ :=
    generatedValueType_uint8
      (sourceTyped.generatedAt sourceRead discriminantLookup) uint8
  have tag_eq : value.toNat = sourceTag :=
    Option.some.inj (show some value.toNat = some sourceTag from tagRead)
  subst tag_eq
  rcases located.entry.invariant.lexicalEntry with ⟨lexicalEntry⟩
  have inScope : lexicalEntry.scope.variables discriminant := by
    cases lexicalEntry.ready
    assumption
  let read := lexicalEntry.capturedReads.capture inScope sourceRead
  have typeEmission :
      Direct.ofImpureType ImpureType.uint8 = .ok .uint8 := by
    simp [Direct.ofImpureType, uint8]
  have readTypeEmission :
      Direct.ofImpureType ImpureType.uint8 = .ok read.sourceSurfaceType :=
    Direct.Context.local_type read.argumentEmission discriminantLookup
  have surfaceType_eq : read.sourceSurfaceType = .uint8 :=
    Except.ok.inj (readTypeEmission.symm.trans typeEmission)
  have bindingType_eq :
      read.sourceBinding.type = .int .i8 .unsigned Clight.noAttr := by
    have translation := read.sourceTypeTranslation
    rw [surfaceType_eq] at translation
    exact
      Except.ok.inj
        (translation.symm.trans
          (by
            simp [ToClight.ofType, LP64ClightContext.context,
              Surface.TargetModel.lp64, Pure.pure, Except.pure]))
  have noDecay :
      ToClight.decayArray (ToClight.localExpr read.sourceBinding) =
        ToClight.localExpr read.sourceBinding :=
    RuntimeRefinement.generatedLocal_decay_of_impureType
      read.toTargetRead.generatedLocalBindingCertificate readTypeEmission
  have expressionType_eq :
      (ToClight.decayArray
          (ToClight.localExpr read.sourceBinding)).typeOf =
        .int .i8 .unsigned Clight.noAttr := by
    rw [noDecay]
    simp [ToClight.localExpr, read.sourceKind, Clight.Expr.typeOf,
      bindingType_eq]
  have targetValue_eq : read.targetValue = .int value.toUInt32 :=
    ValueRelation.eq_int_of_uint8 read.valueRelated.representation
  rcases
      CasesLowering.ofChecked located.entry.checkedLowering with
    ⟨parent⟩
  rcases SelectedCaseLowering.ofSwitch parent route selection with
    ⟨switchRoute⟩
  rcases switchRoute with
    ⟨surfaceArms, armsEmission, surfaceShape, switchLowering, selected⟩
  let caseRoute :
      SelectedCaseLowering directContext LP64ClightContext.context
        loweringState typeName resultType discriminant alternatives
        value.toNat selectedBody parent :=
    .switch route surfaceArms armsEmission surfaceShape switchLowering
      selected
  have notObject : Direct.isObjectType ImpureType.uint8 = false := by
    unfold Direct.isObjectType
    supported_cases
  have tagEmission :
      Direct.emitTag directContext discriminant =
        .ok (.local read.sourceName read.sourceSurfaceType) :=
    emitTag_scalar directContext discriminant
      (.local read.sourceName read.sourceSurfaceType) ImpureType.uint8
      read.argumentEmission discriminantLookup notObject
  have tagExpression_eq :
      parent.tagExpression =
        .local read.sourceName read.sourceSurfaceType :=
    Except.ok.inj (parent.tagEmission.symm.trans tagEmission)
  have tagLowering :
      (ToClight.lowerExpr LP64ClightContext.context
          (.local read.sourceName read.sourceSurfaceType)).run
          loweringState =
        .ok (switchLowering.tagResult, switchLowering.tagState) := by
    rw [← tagExpression_eq]
    exact switchLowering.tagLowering
  have tagResult_eq :
      switchLowering.tagResult =
        { setup := []
          value :=
            ToClight.decayArray
              (ToClight.localExpr read.sourceBinding) } :=
    (congrArg Prod.fst
      (Except.ok.inj
        ((lower_local_expression LP64ClightContext.context loweringState
            read.sourceBinding read.sourceName read.sourceSurfaceType
            read.sourceBindingLookup).symm.trans
          tagLowering))).symm
  have setupSteps :
      ClightSemantics.Steps (clightModel program runtime) functionEntry
        (.executing function
          (Clight.Statement.makeSeq switchLowering.tagResult.setup)
          (.sequence
            (.switch switchLowering.tagResult.value
              switchLowering.clightArms)
            executionContinuation)
          targetLocals targetTemps targetMemory)
        []
        (.executing function .skip
          (.sequence
            (.switch switchLowering.tagResult.value
              switchLowering.clightArms)
            executionContinuation)
          targetLocals targetTemps targetMemory) := by
    rw [tagResult_eq]
    exact .refl _
  have evaluation :
      ClightSemantics.EvalExpr (clightModel program runtime)
        targetLocals targetTemps targetMemory
        switchLowering.tagResult.value (.int value.toUInt32) := by
    have readEvaluation := read.evaluation
    rw [targetValue_eq] at readEvaluation
    rw [tagResult_eq]
    exact readEvaluation
  have argument :
      (clightModel program runtime).switchArgument (.int value.toUInt32)
          switchLowering.tagResult.value.typeOf =
        some (Int.ofNat value.toNat) := by
    rw [tagResult_eq]
    show
      (clightModel program runtime).switchArgument (.int value.toUInt32)
          (ToClight.decayArray
            (ToClight.localExpr read.sourceBinding)).typeOf =
        some (Int.ofNat value.toNat)
    rw [expressionType_eq]
    exact
      (CertiLean.CompCert.V318.Concrete.Laws.CaseOperators.laws
        program runtime).switch_uint8 value
  obtain ⟨bodyLowering, bodyLocated⟩ :=
    located.selectedCase parent caseRoute selection
  obtain ⟨body⟩ :=
    arm
      (armContinuation :=
        .sequence
          (ClightSemantics.sequenceOfLabeledStatements selected.clightTail)
          (.switch executionContinuation))
      sourceRead selection
      ⟨bodyLowering.surfaceJoins, bodyLowering.basicFinalState,
        bodyLowering.joinsFinalState, bodyLowering.joinsEmission,
        bodyLowering.joinsLowering⟩
      bodyLocated bodyExecution rfl
  let generated := bodyLowering.generated (simulation := body.simulation)
  let simulation :=
    BasicBlockSimulation.emittedSwitchCases
      (typeName := typeName) (resultType := resultType)
      generated parent.tagEmission route armsEmission
      switchLowering.tagLowering switchLowering.armsLowering
      caseRoute.bodyData.selected.emission
      caseRoute.bodyData.selected.lowering
      selected.targetSelection discriminantRead tagRead selection
      setupSteps evaluation argument
  exact
    ⟨{
      simulation := simulation
      derivation := .cases body.derivation simulation
    }⟩

/--
**Scalar switch dispatch.** `scalarSwitchSimulationSelected` with an arm
hypothesis that does not read the discriminant.

Let a located world-indexed entry be at a `cases` on the local
`discriminant` whose alternatives take the general switch route and whose
source type emits as `uint8_t`, with a typed source state. Suppose that for
every alternative `armCode` selected by `selectAlt?`, every located entry of
`armCode` at the same target and source state and lexical root whose tail is the checked
lowering of the alternative's emitted join points has a recursive
simulation of each source execution of `armCode`, at every execution
continuation with the call continuation of `executionContinuation`. Then
every source execution of the `cases` with result
`sourceResult` has a recursive generated-body simulation at
`executionContinuation` for the same result relation.

The Clight switch argument is the `unsigned char` local itself
(`CaseOperators.laws`, `switch_uint8`), and the selected alternative runs at
`.sequence (sequenceOfLabeledStatements tail) (.switch executionContinuation)`,
where `tail` is the arm suffix after the label CompCert selects.
-/
theorem scalarSwitchSimulation
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {directContext : Direct.Context}
    {functionEntry :
      ClightSemantics.FunctionEntry (clightModel program runtime)}
    {function : Clight.Function}
    {functionStringTable : ToClight.StringTable}
    {functionContinuation executionContinuation :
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
    {typeName : Name}
    {resultType : Expr}
    {discriminant : FVarId}
    {alternatives : List (Alt .impure)}
    {discriminantType : Expr}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {root : Option LexicalRoot}
    (located :
      LocatedEntryRelation program runtime projectionIds
        directContext function functionStringTable functionContinuation
        loweringState targetLocals targetTemps allocation targetMemory sourceJoins
        sourceState
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)) [] root)
    (route : caseAlternativesUseSwitch alternatives = true)
    (discriminantLookup :
      directContext.localType discriminant = some discriminantType)
    (uint8 : Direct.ofImpureType? discriminantType = some .uint8)
    (sourceTyped :
      SourceStateTyped directContext sourceState)
    (sourceExecution :
      Exec (Runtime.model primitives) sourceJoins sourceState
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
        sourceResult)
    (arm :
      ∀ {armLoweringState : ToClight.State}
        {armContinuation :
          ClightSemantics.Continuation (clightModel program runtime)}
        {armTail : List Clight.Statement}
        {tag : Nat}
        {armCode : Code .impure},
        selectAlt? tag alternatives = some armCode →
        (∃ (surfaceJoins : List Surface.Statement)
          (joinsInitialState joinsFinalState : ToClight.State),
          Direct.emitJoinPoints directContext armCode = .ok surfaceJoins ∧
            (ToClight.lowerStatements LP64ClightContext.context
                surfaceJoins).run joinsInitialState =
              .ok (armTail, joinsFinalState)) →
        LocatedEntryRelation program runtime projectionIds
            directContext function functionStringTable functionContinuation
            armLoweringState targetLocals targetTemps allocation targetMemory
            sourceJoins sourceState armCode armTail root →
        Exec (Runtime.model primitives) sourceJoins sourceState armCode
            sourceResult →
        armContinuation.callContinuation =
            executionContinuation.callContinuation →
        Nonempty
          (RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation
            directContext LP64ClightContext.context armLoweringState
            functionEntry function armContinuation targetLocals targetTemps
            targetMemory sourceJoins sourceState armCode sourceResult
            armTail)) :
    Nonempty
      (RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation
        directContext LP64ClightContext.context loweringState functionEntry
        function executionContinuation targetLocals targetTemps targetMemory
        sourceJoins sourceState
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
        sourceResult []) :=
  scalarSwitchSimulationSelected located route discriminantLookup uint8 sourceTyped
    sourceExecution fun _ => arm

end LocatedEntryRelation

end CertiLean.CompCert.V318.Concrete.Runtime
