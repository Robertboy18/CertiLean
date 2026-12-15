/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Heap.ModuleCall

/-!
# The counted call let

`LocatedRecursiveWith.callLet_of_lowering` (`Call/Let.lean`) composes a call
`let x := g arguments` from the callee's `ClightCallRun`, which carries no count facts. This module
states the step for the counted simulations `CountedLocatedRecursiveWith` (`Heap/Run.lean`), from
the callee's `CountedClightCallRun`:

* `CountedClightCallRunAt good`: `CountedClightCallRun` from and to the worlds, source states and
  memories of `good`; at the predicate that always holds it is `CountedClightCallRun`
  (`CountedClightCallRunAt.true_iff`);
* `CountedClightCallRunAboveTo above good after`: `CountedClightCallRun` from the caller worlds of
  `above` and the worlds, source states and memories of `good`, to those of `after`;
  `CountedClightCallRunAbove above good` is its case `after = good`, which is
  `CountedClightCallRunAt good` from the caller worlds of `above` only
  (`CountedClightCallRunAt.above`);
* `LocatedEntryRelation.countedPresentCallLetRecursiveWith_of_lowering`: the step below at a
  `PresentLetTarget`, whose internal callee runs from the arguments of its present parameters;
* `LocatedEntryRelation.countedCallLetRecursiveWith_of_lowering`: the step below at a third entry
  premise `extra` that the argument setup keeps, from a callee's
  `CountedClightCallRunAboveTo above extra nextExtra`, where `above` holds at the worlds reached
  from the root, to a continuation at the third premise `nextExtra`, which the store of the result
  keeps;
* `CountedClightCallRun.above`: a `CountedClightCallRun` is a `CountedClightCallRunAbove above` at
  the premise that always holds, for every `above`;
* `LocatedEntryRelation.countedCallLetRecursive_of_lowering`: a counted simulation
  of the continuation at headroom `nextHeadroom` and fact `nextFact` extends to the call `let` at
  headroom `headroom` and fact `fact`, when every call of the callee from a state of `fact` is a
  `CountedClightCallRunAbove above` from `headroom` to `nextHeadroom`, where `above` holds at the
  worlds reached from the root;
* `LocatedEntryRelation.countedCallLetRecursive`: its instance for the call of a
  module declaration (`CallLet`);
* `LocatedEntryRelation.countedOrdinaryCallLetRecursive`: its instance for the ordinary call of a
  module function at its void parameters (`OrdinaryCallLet`), whose callee runs from the arguments
  at the parameters that are not void;
* `ParametersAtLeast.of_evalArgs`: variable arguments whose floors meet the callee's floors
  (`CountsAtLeast`) meet them as values (`ParametersAtLeast`);
* `CountedCallees.countedClightCallRun_of_closedCall`: a closed call of a counted callee
  (`Heap/ModuleCall.lean`) on typed arguments that meet its floor is a `CountedClightCallRun` from
  `headroom + cost` to `headroom` that keeps the caller's reads;
* `LocatedEntryRelation.countedCalleeLetRecursive`: the counted call `let` of a
  counted callee in the closed-call semantics of the module.

Here `transport` is a premise; `Heap/CallFloor.lean` proves it for counted callees from the
floors (`CountedCallees.countsAtLeast_after_callLet`).

The counts cross the argument setup by `CountsReady.preserveTarget`, the call by the callee's
counted run, which is used with the caller's locals and the `reserved` blocks, and the store of the
result by `LetCallOutcome.countsReady_of_callMemory` (`Data/ProjLetFact.lean`). All results are
operational refinement statements (claim level (1)).
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/--
`CountedClightCallRun` restricted to the worlds `allocation`, source states `state` and memories
`memory` that satisfy `good`: the call of `function` runs as `CountedClightCallRun` states from
every such state at which `AllocationStateRelation` and `CountsReady headroom` hold, and the final
world, source state and memory satisfy `good` again, next to `CountsReady finalHeadroom`. At the
predicate that always holds it is `CountedClightCallRun` (`CountedClightCallRunAt.true_iff`).
-/
def CountedClightCallRunAt
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (function : Clight.Function)
    (resultTyped : Runtime.Value → Prop)
    (headroom finalHeadroom : Nat)
    (arguments : List Runtime.Value)
    (state finalState : Runtime.State)
    (result : Runtime.Value) : Prop :=
  ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State)
    (argumentValues : List Value) (caller : Clight.Function)
    (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (continuation : ClightSemantics.Continuation (clightModel program runtime))
    (temporary : Clight.Ident),
    AllocationStateRelation projectionIds reserved allocation state memory →
    CountsReady headroom allocation state memory →
    good allocation state memory →
    (∀ block, reserved block → memory.validBlock block) →
    allocation.ArgumentsRelation arguments argumentValues →
    ArgumentsCasted program runtime memory (function.parameters.map Prod.snd) argumentValues →
    ∃ resultValue finalMemory finalAllocation traces,
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.calling (.internal function) argumentValues
          (.call (some temporary) caller callerLocals callerTemps continuation) memory)
        traces
        (.executing caller .skip continuation callerLocals
          (callerTemps.set temporary resultValue) finalMemory) ∧
      allocation.Extends finalAllocation ∧
      memory.PreservesReservedBlocks reserved finalMemory ∧
      AllocationStateRelation projectionIds reserved finalAllocation finalState finalMemory ∧
      CountsReady finalHeadroom finalAllocation finalState finalMemory ∧
      good finalAllocation finalState finalMemory ∧
      finalAllocation.ValueRelation result resultValue ∧
      resultTyped result

/-- `CountedClightCallRunAt` at the predicate that always holds is `CountedClightCallRun`. -/
theorem CountedClightCallRunAt.true_iff {program : CheckedProgram}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {function : Clight.Function} {resultTyped : Runtime.Value → Prop}
    {headroom finalHeadroom : Nat} {arguments : List Runtime.Value}
    {state finalState : Runtime.State} {result : Runtime.Value} :
    CountedClightCallRunAt (fun _ _ _ => True) program runtime projectionIds function resultTyped
        headroom finalHeadroom arguments state finalState result ↔
      CountedClightCallRun program runtime projectionIds function resultTyped headroom
        finalHeadroom arguments state finalState result := by
  constructor
  · intro run reserved allocation memory argumentValues caller callerLocals callerTemps
      continuation temporary relation counts valid related casted
    obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final,
        finalCounts, _, valueRelated, typed⟩ :=
      run reserved allocation memory argumentValues caller callerLocals callerTemps continuation
        temporary relation counts trivial valid related casted
    exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final,
      finalCounts, valueRelated, typed⟩
  · intro run reserved allocation memory argumentValues caller callerLocals callerTemps
      continuation temporary relation counts _ valid related casted
    obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final,
        finalCounts, valueRelated, typed⟩ :=
      run reserved allocation memory argumentValues caller callerLocals callerTemps continuation
        temporary relation counts valid related casted
    exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final,
      finalCounts, trivial, valueRelated, typed⟩

/--
`CountedClightCallRunAt` from the caller worlds of `above` and the states of `good`, to the states
of `after`: the call runs as `CountedClightCallRunAt` states from every set `reserved` of caller
blocks, world `allocation` and memory `memory` with `above reserved allocation memory` and `good`
at the call, and the final world, source state and memory satisfy `after`. A callee that needs
caller blocks with a content, such as placed statics, runs from the caller worlds that hold them; a
callee that reads a caller fact which it does not restore, such as the closure blocks, ends at a
weaker `after`.
-/
def CountedClightCallRunAboveTo
    (above : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (good after : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (function : Clight.Function)
    (resultTyped : Runtime.Value → Prop)
    (headroom finalHeadroom : Nat)
    (arguments : List Runtime.Value)
    (state finalState : Runtime.State)
    (result : Runtime.Value) : Prop :=
  ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State)
    (argumentValues : List Value) (caller : Clight.Function)
    (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (continuation : ClightSemantics.Continuation (clightModel program runtime))
    (temporary : Clight.Ident),
    above reserved allocation memory →
    AllocationStateRelation projectionIds reserved allocation state memory →
    CountsReady headroom allocation state memory →
    good allocation state memory →
    (∀ block, reserved block → memory.validBlock block) →
    allocation.ArgumentsRelation arguments argumentValues →
    ArgumentsCasted program runtime memory (function.parameters.map Prod.snd) argumentValues →
    ∃ resultValue finalMemory finalAllocation traces,
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.calling (.internal function) argumentValues
          (.call (some temporary) caller callerLocals callerTemps continuation) memory)
        traces
        (.executing caller .skip continuation callerLocals
          (callerTemps.set temporary resultValue) finalMemory) ∧
      allocation.Extends finalAllocation ∧
      memory.PreservesReservedBlocks reserved finalMemory ∧
      AllocationStateRelation projectionIds reserved finalAllocation finalState finalMemory ∧
      CountsReady finalHeadroom finalAllocation finalState finalMemory ∧
      after finalAllocation finalState finalMemory ∧
      finalAllocation.ValueRelation result resultValue ∧
      resultTyped result

/-- `CountedClightCallRunAboveTo above good good`: `CountedClightCallRunAt good` from the caller
worlds of `above` only. -/
abbrev CountedClightCallRunAbove
    (above : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) :=
  CountedClightCallRunAboveTo above good good

/-- A `CountedClightCallRunAt` runs from the caller worlds of every `above`. -/
theorem CountedClightCallRunAt.above {program : CheckedProgram}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {function : Clight.Function} {resultTyped : Runtime.Value → Prop}
    {headroom finalHeadroom : Nat} {arguments : List Runtime.Value}
    {state finalState : Runtime.State} {result : Runtime.Value}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (run :
      CountedClightCallRunAt good program runtime projectionIds function resultTyped headroom
        finalHeadroom arguments state finalState result) :
    CountedClightCallRunAbove above good program runtime projectionIds function resultTyped
      headroom finalHeadroom arguments state finalState result :=
  fun reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary _ => run reserved allocation memory argumentValues caller callerLocals callerTemps
      continuation temporary

/-- A `CountedClightCallRun` runs from the caller worlds of every `above`
(`CountedClightCallRunAt.true_iff`, `CountedClightCallRunAt.above`). -/
theorem CountedClightCallRun.above {program : CheckedProgram}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {function : Clight.Function} {resultTyped : Runtime.Value → Prop}
    {headroom finalHeadroom : Nat} {arguments : List Runtime.Value}
    {state finalState : Runtime.State} {result : Runtime.Value}
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (run :
      CountedClightCallRun program runtime projectionIds function resultTyped headroom
        finalHeadroom arguments state finalState result) :
    CountedClightCallRunAbove above (fun _ _ _ => True) program runtime projectionIds function
      resultTyped headroom finalHeadroom arguments state finalState result :=
  (CountedClightCallRunAt.true_iff.2 run).above

/-- A `CountedClightCallRunAboveTo` with a stronger result type, more room at the call and less room
at the return gives one with the weaker result type and the other room. -/
theorem CountedClightCallRunAboveTo.mono {program : CheckedProgram}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {function : Clight.Function} {resultTyped weaker : Runtime.Value → Prop}
    {headroom finalHeadroom larger smaller : Nat} {arguments : List Runtime.Value}
    {state finalState : Runtime.State} {result : Runtime.Value}
    {good after : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (weaken : resultTyped result → weaker result)
    (entry : headroom ≤ larger) (final : smaller ≤ finalHeadroom)
    (run :
      CountedClightCallRunAboveTo above good after program runtime projectionIds function
        resultTyped headroom finalHeadroom arguments state finalState result) :
    CountedClightCallRunAboveTo above good after program runtime projectionIds function weaker
      larger smaller arguments state finalState result := by
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary holds relation counts goodAt valid related casted
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, finalRelation,
      finalCounts, finalAfter, valueRelated, typed⟩ :=
    run reserved allocation memory argumentValues caller callerLocals callerTemps continuation
      temporary holds relation (counts.mono entry) goodAt valid related casted
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, finalRelation,
    finalCounts.mono final, finalAfter, valueRelated, weaken typed⟩

namespace LocatedEntryRelation

/--
**The counted recursive simulation step of a call `let` of a module function at the arguments of
its present parameters, for every lowering of the call, at a further entry premise.**

`countedCallLetRecursiveWith_of_lowering` at a `PresentLetTarget drop` `target` whose function
definition is the internal function `function` (`internal`): the arguments are set up, emitted and
lowered at the entries of the parameters of `target.parameters` that `drop` does not mark
(`presentEntries drop`), at the parameter types `target.parameterTypes`, and the callee's counted
run (`calls`) is from the values of those entries. The proof is the one of the full call: the
setup is the one of the present arguments (`EvalArgs.present`, `every_presentEntries`), and the
parameter types, the return type and the calling convention of `function` are those of `target`
(`target.fundefTyped`). `countedCallLetRecursiveWith_of_lowering` is its case at
`CallLetTarget.toFundef` and `FundefLetTarget.toPresent`, which drops no argument.
-/
theorem countedPresentCallLetRecursiveWith_of_lowering
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    {headroom nextHeadroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    {extra nextExtra : BlockAllocation → Runtime.State → Memory.State → Prop}
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (extraPreserve : KeepsPreserveTarget extra)
    (extraStore :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃sourceState evaluatedState : Runtime.State⦄
        ⦃memory : Memory.State⦄ ⦃loweringState : ToClight.State⦄
        ⦃destination : LetLocal directContext LP64ClightContext.context loweringState declaration⦄
        ⦃result : Runtime.Value⦄
        (outcome :
          LetCallOutcome program runtime projectionIds targetLocals allocation sourceState
            evaluatedState memory destination result),
        nextExtra outcome.laterAllocation evaluatedState outcome.callMemory →
          nextExtra outcome.laterAllocation (evaluatedState.write declaration.fvarId result)
            outcome.finalMemory)
    (aboveAt :
      ∀ {allocation : BlockAllocation} {memory : Memory.State},
        rootAllocation.Extends allocation → rootMemory.PreservesReservedBlocks reserved memory →
          above (fun block => LocalBlock targetLocals block ∨ reserved block) allocation memory)
    {drop : Param .impure → Bool}
    (target : PresentLetTarget drop program directContext lowered.function declaration)
    {function : Clight.Function}
    (internal : target.fundef = .internal function)
    (notTail : Direct.isTailCall directContext (.let declaration next) = false)
    (argumentsSetup :
      CallArgumentsSetups primitives program runtime projectionIds directContext targetLocals
        (presentEntries drop target.parameters target.arguments.toList) target.parameterTypes)
    (callLowering :
      ∀ {loweringState argumentState : ToClight.State}
        (destination :
          LetLocal directContext LP64ClightContext.context loweringState declaration)
        {surfaceArguments : List Surface.Expr} {setup : List Clight.Statement}
        {clightArguments : List Clight.Expr},
        (presentEntries drop target.parameters target.arguments.toList).mapM
            (Direct.emitArg directContext) = .ok surfaceArguments →
        surfaceArguments.length = target.parameterTypes.length →
        (ToClight.lowerExprList LP64ClightContext.context surfaceArguments).run loweringState =
          .ok ((setup, clightArguments), argumentState) →
        ∀ fresh :
          ToClight.FreshTemporaryCertificate LP64ClightContext.context argumentState
            target.resultType,
          ∃ surfaceFunction surfaceResult,
            Direct.emitLet directContext declaration =
                .ok [projectionSurfaceStatement destination surfaceFunction
                  surfaceArguments surfaceResult] ∧
              (ToClight.lowerStatement LP64ClightContext.context
                  (projectionSurfaceStatement destination surfaceFunction
                    surfaceArguments surfaceResult)).run loweringState =
                .ok
                  (.sequence
                    (.sequence (Clight.Statement.makeSeq setup)
                      (.call (some fresh.identifier)
                        (.variable target.identifier
                          (.function target.parameterTypes target.resultType target.convention))
                        clightArguments))
                    (.assign (ToClight.localExpr destination.generatedLocal.binding)
                      (.tempVariable fresh.identifier target.resultType)),
                    fresh.finalState))
    (calls :
      ∀ {sourceState evaluatedState : Runtime.State} {values : List Runtime.Value}
        {result : Runtime.Value},
        fact sourceState →
        SourceStateTyped directContext sourceState →
        EvalArgs (Runtime.model primitives) sourceState target.arguments.toList values →
        primitives.call target.name values sourceState evaluatedState result →
        (∀ fvarId, evaluatedState.read fvarId = sourceState.read fvarId) ∧
          CountedClightCallRunAboveTo above extra nextExtra program runtime projectionIds
            function (fun value => GeneratedValueType value declaration.type) headroom
            nextHeadroom (presentEntries drop target.parameters values) sourceState evaluatedState
            result)
    (transport :
      ∀ {sourceState evaluatedState : Runtime.State} {value : Runtime.Value},
        fact sourceState → CountsFit headroom sourceState →
        EvalLet (Runtime.model primitives) sourceState declaration.type declaration.value
          evaluatedState value →
        nextFact (evaluatedState.write declaration.fvarId value))
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
        projectionIds directContext lowered functionContinuation executionContinuation targetLocals
        rootAllocation sourceJoins sourceResult resultRelation next clightTail root
        (entryPremises := [CountsReady nextHeadroom, fun _ sourceState _ => nextFact sourceState,
          nextExtra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation (.let declaration next) clightTail root
      (entryPremises := [CountsReady headroom, fun _ sourceState _ => fact sourceState, extra]) := by
  have calleeTyped :
      Clight.CType.function (function.parameters.map Prod.snd) function.returnType
          function.callingConvention =
        .function target.parameterTypes target.resultType target.convention := by
    have typed := target.fundefTyped
    rw [internal] at typed
    exact typed
  injection calleeTyped with parameters_eq returnType_eq convention_eq
  rw [← parameters_eq] at argumentsSetup
  rw [← parameters_eq, ← returnType_eq, ← convention_eq] at callLowering
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located counts holds extraHolds sourceTyped rootExtension rootFrame
    sourceExecution
  obtain ⟨evaluatedState, value, valueStep, nextExecution⟩ :=
    (Exec.let_iff _ _ _ _ _ _).mp sourceExecution
  rcases located.entry.leadingLetLocal notTail with ⟨destination⟩
  -- The source call.
  have callStep :
      EvalLet (Runtime.model primitives) sourceState declaration.type
        (.fap target.name target.arguments) evaluatedState value := by
    simpa only [target.value_eq] using valueStep
  obtain ⟨values, sourceArguments, sourceCall⟩ :
      ∃ values,
        EvalArgs (Runtime.model primitives) sourceState target.arguments.toList values ∧
          primitives.call target.name values sourceState evaluatedState value := by
    have invert :
        ∀ {model : RuntimeModel} {state finalState : model.State} {type : Lean.Expr}
          {name : Name} {arguments : Array (Arg .impure)} {result : model.Value},
          EvalLet model state type (.fap name arguments) finalState result →
            ∃ values, EvalArgs model state arguments.toList values ∧
              model.call name values state finalState result := by
      intro model state finalState type name arguments result evaluation
      cases evaluation with
      | fullApply arguments calling => exact ⟨_, arguments, calling⟩
    exact invert callStep
  obtain ⟨keepsReads, run⟩ := calls holds sourceTyped sourceArguments sourceCall
  -- The argument setup.
  rcases located.entry.invariant.lexicalEntry with ⟨lexicalEntry⟩
  have argumentsReady : Every (ArgReady lexicalEntry.scope) target.arguments.toList := by
    have letReady := CertiLean.CodeReady.letDecl_value lexicalEntry.ready
    rw [target.value_eq] at letReady
    exact letReady.2
  obtain ⟨setup⟩ :=
    argumentsSetup sourceTyped (EvalArgs.present sourceArguments drop target.parameters)
      located.entry.invariant.state
      (lexicalEntry.capturedReads.evalArgsRemainingFVarReads
        (every_presentEntries argumentsReady)
        (EvalArgs.present sourceArguments drop target.parameters))
  obtain ⟨destinationBlock, destinationLookup⟩ := located.letTargetLookup destination
  have destinationType :
      destination.generatedLocal.binding.type = function.returnType := by
    have translation :
        ToClight.ofType LP64ClightContext.context target.resultSurfaceType =
          .ok destination.generatedLocal.binding.type :=
      (congrArg (ToClight.ofType LP64ClightContext.context)
        (Except.ok.inj (destination.typeEmission.symm.trans target.resultEmission))).symm.trans
        destination.generatedLocal.typeTranslation
    exact (Except.ok.inj (translation.symm.trans target.resultTranslation)).trans
      returnType_eq.symm
  have byValue :=
    generatedLocal_byValue_of_impureType destination.generatedLocal destination.typeEmission
  let resolution :=
    InternalFunctionProgram.resolveInternal
      ((Laws.globalEnvironment program runtime setup.finalMemory).toProgramGlobalEnvironment
        target.definitionNamesNodup)
      (function := function) rfl (internal ▸ target.member) targetLocals
      (ClightSemantics.FunctionEntry1LocalAllocation.elim
        located.entry.invariant.localEntry.functionAllocation
          (·.localAbsent target.identifierAbsent))
  let fresh :=
    LP64ClightContext.freshIdentifierSupply.certificate setup.finalState
      function.returnType
  obtain ⟨_, _, prefixEmission, statementLowering⟩ :=
    callLowering destination setup.emission (by simpa using setup.length) setup.lowering fresh
  obtain ⟨_, childStatements, _, childEmission, _⟩ :=
    located.entry.emissionReady.ordinaryLet notTail
  let childClight : List Clight.Statement :=
    match (ToClight.lowerStatements LP64ClightContext.context childStatements).run
        fresh.finalState with
    | .ok (statements, _) => statements
    | .error _ => []
  have setupFrame : rootMemory.PreservesReservedBlocks reserved setup.finalMemory :=
    rootFrame.trans
      (setup.preservation.preservesReservedBlocks fun block isReserved =>
        rootFrame.validBlock (reservedValid block isReserved))
  have setupAvoids : setup.laterAllocation.embedding.Avoids reserved :=
    (rootExtension.trans setup.allocationExtension).avoids rootAvoids fun block isReserved =>
      Nat.lt_of_lt_of_le (reservedValid block isReserved) rootBelow
  have setupCounts : CountsReady headroom setup.laterAllocation sourceState setup.finalMemory :=
    counts.preserveTarget located.entry.invariant.state.runtime setup.allocationExtension
      setup.preservation
  have setupExtra : extra setup.laterAllocation sourceState setup.finalMemory :=
    extraPreserve located.entry.invariant.state.runtime setup.allocationExtension
      setup.preservation extraHolds
  -- The call, with the caller's locals and the reserved blocks kept.
  let continuation : ClightSemantics.Continuation (clightModel program runtime) :=
    .sequence (Clight.Statement.sourceSeq (childClight ++ clightTail)) executionContinuation
  obtain ⟨resultValue, callMemory, laterAllocation, callTraces, calleeSteps, extension, frame,
      relation, callCounts, callExtra, valueRelated, valueTyped⟩ :=
    run (fun block => LocalBlock targetLocals block ∨ reserved block) setup.laterAllocation
      setup.finalMemory setup.argumentValues lowered.function targetLocals setup.finalTemps
      (.sequence
        (.assign (ToClight.localExpr destination.generatedLocal.binding)
          (.tempVariable fresh.identifier function.returnType))
        continuation)
      fresh.identifier (aboveAt (rootExtension.trans setup.allocationExtension) setupFrame)
      { setup.finalRelation.runtime with
        avoidsReserved := fun address below member =>
          member.elim (setup.finalRelation.runtime.avoidsReserved address below)
            (setupAvoids address below) }
      setupCounts setupExtra
      (fun block member =>
        member.elim (fun ⟨_, _, lookup⟩ => setup.finalRelation.callerLocals.blockValid lookup)
          (fun isReserved => setupFrame.validBlock (reservedValid block isReserved)))
      setup.argumentsRelated (evalExprList_casted setup.argumentEvaluation)
  have callRelation :
      GeneratedFunctionStateRelation projectionIds program.composites targetLocals
        laterAllocation evaluatedState callMemory :=
    ⟨{ relation with
        avoidsReserved := fun address below member =>
          relation.avoidsReserved address below (Or.inl member) },
      setup.finalRelation.callerLocals.ofPreservesReservedBlocks frame
        (fun lookup => Or.inl ⟨_, _, lookup⟩)⟩
  -- The store into the destination local.
  obtain ⟨finalMemory, assignResult⟩ :=
    callRelation.callerLocals.toStoresAvailable.scalar (value := resultValue) byValue
      destinationLookup
  have assignment :
      Memory.assign program.composites destination.generatedLocal.binding.type callMemory
        destinationBlock (clightModel program runtime).zeroOffset
        (clightModel program runtime).fullBitfield resultValue finalMemory := by
    simpa [clightModel] using assignResult
  have resultCasted :
      ClightSemantics.CastedValue (clightModel program runtime)
        destination.generatedLocal.binding.type resultValue := by
    intro memory
    exact Scalar.cast_canonical (Memory.scalarContext program.composites)
      (valueTyped.canonicalFor destination.typeEmission destination.generatedLocal.typeTranslation
        valueRelated.representation)
  let outcome :
      LetCallOutcome program runtime projectionIds targetLocals setup.laterAllocation sourceState
        evaluatedState setup.finalMemory (setup.rebaseDestination destination) value :=
    { resultValue
      laterAllocation
      callMemory
      finalMemory
      block := destinationBlock
      initialRelation := setup.finalRelation
      allocationExtension := extension
      frame :=
        { frontierMonotone := frame.frontierMonotone
          agrees := fun block member => frame.agrees block (Or.inl member) }
      destinationLookup
      assignment
      valueRelated
      byValue
      casted := resultCasted
      evaluatedRead_eq := keepsReads
      finalRelation :=
        callRelation.writeAssignLocal destinationLookup declaration.fvarId value assignment }
  have childCounts :
      CountsReady nextHeadroom outcome.laterAllocation
        (evaluatedState.write declaration.fvarId value) outcome.finalMemory :=
    outcome.countsReady_of_callMemory callCounts
  -- The target steps of the statement.
  have destinationExprType :
      (ToClight.localExpr destination.generatedLocal.binding).typeOf =
        destination.generatedLocal.binding.type := by
    rw [ToClight.localExpr, destination.generatedLocal.kind]
    rfl
  have lvalue :
      ClightSemantics.EvalLValue (clightModel program runtime) targetLocals
        (setup.finalTemps.set fresh.identifier resultValue) callMemory
        (ToClight.localExpr destination.generatedLocal.binding) destinationBlock
        (clightModel program runtime).zeroOffset (clightModel program runtime).fullBitfield := by
    simpa [ToClight.localExpr, destination.generatedLocal.kind] using
      (ClightSemantics.EvalLValue.local
        (temps := setup.finalTemps.set fresh.identifier resultValue)
        (memory := callMemory) destinationLookup)
  have cast :
      (clightModel program runtime).cast resultValue function.returnType
          (ToClight.localExpr destination.generatedLocal.binding).typeOf callMemory =
        some resultValue := by
    rw [destinationExprType, ← destinationType]
    exact resultCasted callMemory
  have modelAssignment :
      (clightModel program runtime).assign
          (ToClight.localExpr destination.generatedLocal.binding).typeOf callMemory
          destinationBlock (clightModel program runtime).zeroOffset
          (clightModel program runtime).fullBitfield resultValue finalMemory := by
    simpa [ToClight.localExpr, destination.generatedLocal.kind, Clight.Expr.typeOf,
      clightModel] using assignment
  obtain ⟨setupTraces, setupSteps⟩ :=
    (setup.setup_runs lowered.function)
      (.sequence
        (.call (some fresh.identifier)
          (.variable target.identifier (ClightSemantics.functionType function))
          setup.clightArguments)
        (.sequence
          (.assign (ToClight.localExpr destination.generatedLocal.binding)
            (.tempVariable fresh.identifier function.returnType))
          continuation))
  have steps :
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.executing lowered.function
          (.sequence
            (.sequence (Clight.Statement.makeSeq setup.setup)
              (.call (some fresh.identifier)
                (.variable target.identifier (ClightSemantics.functionType function))
                setup.clightArguments))
            (.assign (ToClight.localExpr destination.generatedLocal.binding)
              (.tempVariable fresh.identifier function.returnType)))
          (.sequence (Clight.Statement.sourceSeq (childClight ++ clightTail)) executionContinuation)
          targetLocals targetTemps targetMemory)
        _
        (.executing lowered.function .skip
          (.sequence (Clight.Statement.sourceSeq (childClight ++ clightTail)) executionContinuation)
          targetLocals (setup.finalTemps.set fresh.identifier resultValue) finalMemory) :=
    ClightSemantics.Steps.sequence_then lowered.function _ _ continuation targetLocals
      targetLocals targetTemps (setup.finalTemps.set fresh.identifier resultValue) targetMemory
      callMemory _ _ _
      (ClightSemantics.Steps.sequence_then lowered.function _ _ _ targetLocals targetLocals
        targetTemps setup.finalTemps targetMemory setup.finalMemory _ _ _ setupSteps
        (.cons (.call rfl (resolution.evaluation setup.finalTemps) setup.argumentEvaluation
          resolution.findFunction rfl) calleeSteps))
      (.single (.assign lvalue (.temp (by simp [ClightSemantics.TempEnvironment.set])) cast
        modelAssignment))
  -- The continuation.
  have childFrame :
      rootMemory.PreservesReservedBlocks reserved outcome.finalMemory :=
    (setupFrame.trans
        { frontierMonotone := frame.frontierMonotone
          agrees := fun block member => frame.agrees block (Or.inr member) }).assignLocation
      (assignedMemory := outcome.finalMemory)
      (localsUnreserved outcome.destinationLookup) outcome.assignment
  have evaluatedTyped : SourceStateTyped directContext evaluatedState :=
    fun read => sourceTyped ((keepsReads _).symm.trans read)
  have childTyped :
      SourceStateTyped directContext
        (evaluatedState.write declaration.fvarId value) :=
    evaluatedTyped.writeEmitted destination.localEmission destination.typeEmission valueTyped
  obtain ⟨child⟩ :=
    nextRecursive reservedValid rootAvoids rootBelow localsUnreserved
      (located.afterSetupLetCall (targetTemps := setup.finalTemps) notTail prefixEmission
        statementLowering
        (by
          simp [Clight.StatementList.declaredLabels, Clight.Statement.declaredLabels,
            Clight.Statement.declaredLabels_makeSeq, setup.labelsEmpty])
        setup.variables_eq setup.allocationExtension setup.preservation outcome)
      childCounts (transport holds (CountsFit.of_countsReady counts) valueStep)
      (extraStore outcome callExtra) childTyped
      ((rootExtension.trans setup.allocationExtension).trans outcome.allocationExtension)
      childFrame nextExecution
  have childClight_eq : child.simulation.clightStatements = childClight := by
    have surface_eq : child.simulation.surfaceStatements = childStatements :=
      Except.ok.inj (child.simulation.emission.symm.trans childEmission)
    have childLowering := child.simulation.lowering
    rw [surface_eq] at childLowering
    simp only [childClight, childLowering]
  rw [← childClight_eq] at steps
  let resources :=
    RecursiveSimulation.BasicBlockSuccessor.Resources.singleStatement child.simulation
      (.ordinaryLet notTail valueStep child.simulation.sourceExecution)
      (emitBasicBlock_let_singleton notTail prefixEmission child.simulation.emission)
      statementLowering steps (by simp)
      (recursiveBasicBlockSimulation_sourceSeq_append_ne_skip child)
  exact
    ⟨{
      simulation := resources.toSimulation
      derivation := .successor child.derivation (.ordinaryLet notTail) resources
    }⟩

/--
**The counted recursive simulation step of a call `let`, for every lowering of the call, at a
further entry premise.**

`countedCallLetRecursive_of_lowering` with the third entry premise `extra` on the world, the source
state and the target memory: the callee's run is a `CountedClightCallRunAboveTo above extra
nextExtra` (from the caller worlds of `above`, to states of `nextExtra`), `extra` crosses the
argument setup (`extraPreserve`), `nextExtra` crosses the store of the result (`extraStore`), and
the continuation runs under the premises at `nextHeadroom`, `nextFact` and `nextExtra`. The call
runs with the caller's locals and the `reserved` blocks in a world and memory reached from the
root, where `above` holds by `aboveAt`. The rest is as in
`countedCallLetRecursive_of_lowering`. At `extra` the closure blocks of the source heap
(`EmbeddedClosureHeapRelation`, which the setup keeps by
`EmbeddedClosureHeapRelation.keepsPreserveTarget`) and `nextExtra` the predicate that always holds,
it is the call `let` in a body that applies closures of a callee whose body applies closures
(`Closure/ApplicationLet.lean`).

For a `let` of the generated function `lowered.function` with the `CallLetTarget` `target`, every
counted simulation `CountedLocatedRecursiveWith` of the continuation `next` at headroom
`nextHeadroom` and fact `nextFact` extends to the `let` at headroom `headroom` and fact `fact`, at
every result relation, if

* the `let` is not a self tail call (`notTail`);
* the arguments have a `CallArgumentsSetup` in every state of the `let` (`argumentsSetup`);
* `callLowering` gives the emission and lowering of the `let` as in
  `LocatedRecursiveWith.callLet_of_lowering`;
* every call of `target.name` from a typed source state of `fact`, on the values of the arguments,
  keeps the local reads and is a `CountedClightCallRun` of `target.function` from `headroom` to
  `nextHeadroom` whose result is a value of the `let`'s type (`calls`);
* the evaluation of the `let` from a state of `fact` whose objects have room for `headroom` more
  references (`CountsFit`, from `CountsReady headroom`) ends, with the result written, in a state
  of `nextFact` (`transport`).

The setup keeps every existing block, so it keeps `CountsReady headroom` and the `reserved`
blocks; the callee's counted run is used with the caller's locals and the `reserved` blocks, which
the world after the setup avoids, so the call keeps both and ends with `CountsReady nextHeadroom`;
the result is then stored in the destination local, whose block is neither reserved nor a heap
block.
It is `countedPresentCallLetRecursiveWith_of_lowering` at `target.toFundef.toPresent`.
-/
theorem countedCallLetRecursiveWith_of_lowering
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {functions : Name → Option Clight.Function}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    {headroom nextHeadroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    {extra nextExtra : BlockAllocation → Runtime.State → Memory.State → Prop}
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (extraPreserve : KeepsPreserveTarget extra)
    (extraStore :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃sourceState evaluatedState : Runtime.State⦄
        ⦃memory : Memory.State⦄ ⦃loweringState : ToClight.State⦄
        ⦃destination : LetLocal directContext LP64ClightContext.context loweringState declaration⦄
        ⦃result : Runtime.Value⦄
        (outcome :
          LetCallOutcome program runtime projectionIds targetLocals allocation sourceState
            evaluatedState memory destination result),
        nextExtra outcome.laterAllocation evaluatedState outcome.callMemory →
          nextExtra outcome.laterAllocation (evaluatedState.write declaration.fvarId result)
            outcome.finalMemory)
    (aboveAt :
      ∀ {allocation : BlockAllocation} {memory : Memory.State},
        rootAllocation.Extends allocation → rootMemory.PreservesReservedBlocks reserved memory →
          above (fun block => LocalBlock targetLocals block ∨ reserved block) allocation memory)
    (target : CallLetTarget program directContext lowered.function functions declaration)
    (notTail : Direct.isTailCall directContext (.let declaration next) = false)
    (argumentsSetup :
      CallArgumentsSetups primitives program runtime projectionIds directContext targetLocals
        target.arguments.toList (target.function.parameters.map Prod.snd))
    (callLowering :
      ∀ {loweringState argumentState : ToClight.State}
        (destination :
          LetLocal directContext LP64ClightContext.context loweringState declaration)
        {surfaceArguments : List Surface.Expr} {setup : List Clight.Statement}
        {clightArguments : List Clight.Expr},
        target.arguments.toList.mapM (Direct.emitArg directContext) = .ok surfaceArguments →
        surfaceArguments.length = target.function.parameters.length →
        (ToClight.lowerExprList LP64ClightContext.context surfaceArguments).run loweringState =
          .ok ((setup, clightArguments), argumentState) →
        ∀ fresh :
          ToClight.FreshTemporaryCertificate LP64ClightContext.context argumentState
            target.function.returnType,
          ∃ surfaceFunction surfaceResult,
            Direct.emitLet directContext declaration =
                .ok [projectionSurfaceStatement destination surfaceFunction
                  surfaceArguments surfaceResult] ∧
              (ToClight.lowerStatement LP64ClightContext.context
                  (projectionSurfaceStatement destination surfaceFunction
                    surfaceArguments surfaceResult)).run loweringState =
                .ok
                  (.sequence
                    (.sequence (Clight.Statement.makeSeq setup)
                      (.call (some fresh.identifier)
                        (.variable target.identifier
                          (ClightSemantics.functionType target.function))
                        clightArguments))
                    (.assign (ToClight.localExpr destination.generatedLocal.binding)
                      (.tempVariable fresh.identifier target.function.returnType)),
                    fresh.finalState))
    (calls :
      ∀ {sourceState evaluatedState : Runtime.State} {values : List Runtime.Value}
        {result : Runtime.Value},
        fact sourceState →
        SourceStateTyped directContext sourceState →
        EvalArgs (Runtime.model primitives) sourceState target.arguments.toList values →
        primitives.call target.name values sourceState evaluatedState result →
        (∀ fvarId, evaluatedState.read fvarId = sourceState.read fvarId) ∧
          CountedClightCallRunAboveTo above extra nextExtra program runtime projectionIds
            target.function (fun value => GeneratedValueType value declaration.type) headroom
            nextHeadroom values sourceState evaluatedState result)
    (transport :
      ∀ {sourceState evaluatedState : Runtime.State} {value : Runtime.Value},
        fact sourceState → CountsFit headroom sourceState →
        EvalLet (Runtime.model primitives) sourceState declaration.type declaration.value
          evaluatedState value →
        nextFact (evaluatedState.write declaration.fvarId value))
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
        projectionIds directContext lowered functionContinuation executionContinuation targetLocals
        rootAllocation sourceJoins sourceResult resultRelation next clightTail root
        (entryPremises := [CountsReady nextHeadroom, fun _ sourceState _ => nextFact sourceState,
          nextExtra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation (.let declaration next) clightTail root
      (entryPremises := [CountsReady headroom, fun _ sourceState _ => fact sourceState, extra]) :=
  countedPresentCallLetRecursiveWith_of_lowering extraPreserve extraStore aboveAt
    target.toFundef.toPresent (function := target.function) rfl notTail argumentsSetup
    (fun {_ _} destination {_ _ _} argumentsEmission argumentsLength argumentsLowering fresh =>
      callLowering destination argumentsEmission
        (by simpa [CallLetTarget.toFundef, FundefLetTarget.toPresent] using argumentsLength)
        argumentsLowering fresh)
    calls transport nextRecursive

/--
**The counted recursive simulation step of a call `let`, for every lowering of the call.**

For a `let` of the generated function `lowered.function` with the `CallLetTarget` `target`, every
counted simulation `CountedLocatedRecursiveWith` of the continuation `next` at headroom
`nextHeadroom` and fact `nextFact` extends to the `let` at headroom `headroom` and fact `fact`, at
every result relation, if

* the `let` is not a self tail call (`notTail`);
* the arguments have a `CallArgumentsSetup` in every state of the `let` (`argumentsSetup`);
* `callLowering` gives the emission and lowering of the `let` as in
  `LocatedRecursiveWith.callLet_of_lowering`;
* every call of `target.name` from a typed source state of `fact`, on the values of the arguments,
  keeps the local reads and is a `CountedClightCallRunAbove above` of `target.function` from
  `headroom` to `nextHeadroom` whose result is a value of the `let`'s type (`calls`), where
  `above` holds at every world and memory reached from the root with the caller's locals added to
  the `reserved` blocks (`aboveAt`); at the premise that always holds, every `CountedClightCallRun`
  is one (`CountedClightCallRun.above`);
* the evaluation of the `let` from a state of `fact` whose objects have room for `headroom` more
  references (`CountsFit`, from `CountsReady headroom`) ends, with the result written, in a state
  of `nextFact` (`transport`).

The setup keeps every existing block, so it keeps `CountsReady headroom` and the `reserved`
blocks; the callee's counted run is used with the caller's locals and the `reserved` blocks, which
the world after the setup avoids, so the call keeps both and ends with `CountsReady nextHeadroom`;
the result is then stored in the destination local, whose block is neither reserved nor a heap
block. It is `countedCallLetRecursiveWith_of_lowering` at the further premise that always holds.
-/
theorem countedCallLetRecursive_of_lowering
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {functions : Name → Option Clight.Function}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    {headroom nextHeadroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (aboveAt :
      ∀ {allocation : BlockAllocation} {memory : Memory.State},
        rootAllocation.Extends allocation → rootMemory.PreservesReservedBlocks reserved memory →
          above (fun block => LocalBlock targetLocals block ∨ reserved block) allocation memory)
    (target : CallLetTarget program directContext lowered.function functions declaration)
    (notTail : Direct.isTailCall directContext (.let declaration next) = false)
    (argumentsSetup :
      CallArgumentsSetups primitives program runtime projectionIds directContext targetLocals
        target.arguments.toList (target.function.parameters.map Prod.snd))
    (callLowering :
      ∀ {loweringState argumentState : ToClight.State}
        (destination :
          LetLocal directContext LP64ClightContext.context loweringState declaration)
        {surfaceArguments : List Surface.Expr} {setup : List Clight.Statement}
        {clightArguments : List Clight.Expr},
        target.arguments.toList.mapM (Direct.emitArg directContext) = .ok surfaceArguments →
        surfaceArguments.length = target.function.parameters.length →
        (ToClight.lowerExprList LP64ClightContext.context surfaceArguments).run loweringState =
          .ok ((setup, clightArguments), argumentState) →
        ∀ fresh :
          ToClight.FreshTemporaryCertificate LP64ClightContext.context argumentState
            target.function.returnType,
          ∃ surfaceFunction surfaceResult,
            Direct.emitLet directContext declaration =
                .ok [projectionSurfaceStatement destination surfaceFunction
                  surfaceArguments surfaceResult] ∧
              (ToClight.lowerStatement LP64ClightContext.context
                  (projectionSurfaceStatement destination surfaceFunction
                    surfaceArguments surfaceResult)).run loweringState =
                .ok
                  (.sequence
                    (.sequence (Clight.Statement.makeSeq setup)
                      (.call (some fresh.identifier)
                        (.variable target.identifier
                          (ClightSemantics.functionType target.function))
                        clightArguments))
                    (.assign (ToClight.localExpr destination.generatedLocal.binding)
                      (.tempVariable fresh.identifier target.function.returnType)),
                    fresh.finalState))
    (calls :
      ∀ {sourceState evaluatedState : Runtime.State} {values : List Runtime.Value}
        {result : Runtime.Value},
        fact sourceState →
        SourceStateTyped directContext sourceState →
        EvalArgs (Runtime.model primitives) sourceState target.arguments.toList values →
        primitives.call target.name values sourceState evaluatedState result →
        (∀ fvarId, evaluatedState.read fvarId = sourceState.read fvarId) ∧
          CountedClightCallRunAbove above (fun _ _ _ => True) program runtime projectionIds
            target.function (fun value => GeneratedValueType value declaration.type) headroom
            nextHeadroom values sourceState evaluatedState result)
    (transport :
      ∀ {sourceState evaluatedState : Runtime.State} {value : Runtime.Value},
        fact sourceState → CountsFit headroom sourceState →
        EvalLet (Runtime.model primitives) sourceState declaration.type declaration.value
          evaluatedState value →
        nextFact (evaluatedState.write declaration.fvarId value))
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation nextHeadroom nextFact next root clightTail) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom fact (.let declaration next) root
      clightTail := by
  intro reservedValid rootAvoids rootBelow localsUnreserved _ _ _ _ _ located counts holds
  exact countedCallLetRecursiveWith_of_lowering (extra := fun _ _ _ => True)
    (nextExtra := fun _ _ _ => True) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ => trivial) aboveAt target notTail
    argumentsSetup callLowering calls transport
    (nextRecursive.append_entryPremises [fun _ _ _ => True]) reservedValid rootAvoids rootBelow
    localsUnreserved located counts holds trivial

/--
**The counted recursive simulation step of a call of a module function.**

`countedCallLetRecursive_of_lowering` for the `CallLet` `call` of a module declaration, with the
lowering `CallLet.lowering_setup`.
-/
theorem countedCallLetRecursive
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {functions : Name → Option Clight.Function}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    {headroom nextHeadroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (aboveAt :
      ∀ {allocation : BlockAllocation} {memory : Memory.State},
        rootAllocation.Extends allocation → rootMemory.PreservesReservedBlocks reserved memory →
          above (fun block => LocalBlock targetLocals block ∨ reserved block) allocation memory)
    (call : CallLet program directContext lowered.function functions declaration)
    (notTail : Direct.isTailCall directContext (.let declaration next) = false)
    (argumentsSetup :
      CallArgumentsSetups primitives program runtime projectionIds directContext targetLocals
        call.arguments.toList (call.function.parameters.map Prod.snd))
    (calls :
      ∀ {sourceState evaluatedState : Runtime.State} {values : List Runtime.Value}
        {result : Runtime.Value},
        fact sourceState →
        SourceStateTyped directContext sourceState →
        EvalArgs (Runtime.model primitives) sourceState call.arguments.toList values →
        primitives.call call.name values sourceState evaluatedState result →
        (∀ fvarId, evaluatedState.read fvarId = sourceState.read fvarId) ∧
          CountedClightCallRunAbove above (fun _ _ _ => True) program runtime projectionIds
            call.function (fun value => GeneratedValueType value declaration.type) headroom
            nextHeadroom values sourceState evaluatedState result)
    (transport :
      ∀ {sourceState evaluatedState : Runtime.State} {value : Runtime.Value},
        fact sourceState → CountsFit headroom sourceState →
        EvalLet (Runtime.model primitives) sourceState declaration.type declaration.value
          evaluatedState value →
        nextFact (evaluatedState.write declaration.fvarId value))
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation nextHeadroom nextFact next root clightTail) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom fact (.let declaration next) root
      clightTail :=
  countedCallLetRecursive_of_lowering aboveAt call.toCallLetTarget notTail argumentsSetup
    (by
      intro _ _ destination _ _ _ argumentsEmission argumentsLength argumentsLowering fresh
      exact ⟨_, _, call.lowering_setup destination argumentsEmission argumentsLength
        argumentsLowering fresh⟩)
    calls transport nextRecursive

/--
**The counted recursive simulation step of an ordinary call of a module function at its void
parameters.**

`countedPresentCallLetRecursiveWith_of_lowering` at the further premise that always holds, at
every lexical root `root` and Clight tail `clightTail`, for the `OrdinaryCallLet` `call` whose
function definition is the internal function `function` (`internal`), with the lowering
`OrdinaryCallLet.lowering_setup`: the arguments at the parameters of `call.parameters` that are
not void are set up (`argumentsSetup`), and every call of `call.name` from a typed source state of
`fact` is a `CountedClightCallRunAbove above` of `function` from the values of those arguments
(`calls`).
-/
theorem countedOrdinaryCallLetRecursive
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    {headroom nextHeadroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (aboveAt :
      ∀ {allocation : BlockAllocation} {memory : Memory.State},
        rootAllocation.Extends allocation → rootMemory.PreservesReservedBlocks reserved memory →
          above (fun block => LocalBlock targetLocals block ∨ reserved block) allocation memory)
    (call : OrdinaryCallLet program directContext lowered.function declaration)
    {function : Clight.Function}
    (internal : call.fundef = .internal function)
    (notTail : Direct.isTailCall directContext (.let declaration next) = false)
    (argumentsSetup :
      CallArgumentsSetups primitives program runtime projectionIds directContext targetLocals
        (nonvoidEntries call.parameters call.arguments.toList) call.parameterTypes)
    (calls :
      ∀ {sourceState evaluatedState : Runtime.State} {values : List Runtime.Value}
        {result : Runtime.Value},
        fact sourceState →
        SourceStateTyped directContext sourceState →
        EvalArgs (Runtime.model primitives) sourceState call.arguments.toList values →
        primitives.call call.name values sourceState evaluatedState result →
        (∀ fvarId, evaluatedState.read fvarId = sourceState.read fvarId) ∧
          CountedClightCallRunAbove above (fun _ _ _ => True) program runtime projectionIds
            function (fun value => GeneratedValueType value declaration.type) headroom
            nextHeadroom (nonvoidEntries call.parameters values) sourceState evaluatedState
            result)
    (transport :
      ∀ {sourceState evaluatedState : Runtime.State} {value : Runtime.Value},
        fact sourceState → CountsFit headroom sourceState →
        EvalLet (Runtime.model primitives) sourceState declaration.type declaration.value
          evaluatedState value →
        nextFact (evaluatedState.write declaration.fvarId value))
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation nextHeadroom nextFact next root clightTail) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom fact (.let declaration next) root
      clightTail := by
  intro reservedValid rootAvoids rootBelow localsUnreserved _ _ _ _ _ located counts holds
  exact countedPresentCallLetRecursiveWith_of_lowering (extra := fun _ _ _ => True)
    (nextExtra := fun _ _ _ => True) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ => trivial) aboveAt call.toPresentLetTarget internal notTail
    argumentsSetup
    (by
      intro _ _ destination _ _ _ argumentsEmission _ argumentsLowering fresh
      exact ⟨_, _, call.lowering_setup destination argumentsEmission argumentsLowering fresh⟩)
    calls transport (nextRecursive.append_entryPremises [fun _ _ _ => True]) reservedValid
    rootAvoids rootBelow localsUnreserved located counts holds trivial

end LocatedEntryRelation

/--
Arguments that evaluate from a state of `CountsAtLeast floor`, each a variable whose floor is at
least the floor `calleeFloor` of its parameter, meet `calleeFloor` (`ParametersAtLeast`), over every
primitive set.
-/
theorem ParametersAtLeast.of_evalArgs {primitives : Runtime.Primitives}
    {floor calleeFloor : FVarId → Nat} {source : Runtime.State}
    (atLeast : CountsAtLeast floor source) :
    ∀ {arguments : List (Arg .impure)} {values : List Runtime.Value}
      {parameters : List (Param .impure)},
      EvalArgs (Runtime.model primitives) source arguments values →
      (∀ pair ∈ arguments.zip parameters,
        ∃ fvarId, pair.1 = .fvar fvarId ∧ calleeFloor pair.2.fvarId ≤ floor fvarId) →
      ParametersAtLeast calleeFloor source.heap parameters values
  | _, _, [], _, _ => True.intro
  | [], [], _ :: _, .nil, _ => True.intro
  | argument :: _, value :: _, parameter :: _, .cons head tail, meets => by
      obtain ⟨fvarId, argument_eq, le⟩ :=
        meets (argument, parameter) (by rw [List.zip_cons_cons]; exact List.mem_cons_self)
      subst argument_eq
      refine And.intro ?_
        (ParametersAtLeast.of_evalArgs atLeast tail fun pair member =>
          meets pair (by rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ member))
      intro address positive value_eq
      subst value_eq
      obtain ⟨object, references, lookup, single, bound⟩ :=
        atLeast fvarId address (Nat.lt_of_lt_of_le positive le) head.fvar_read
      exact ⟨object, references, lookup, single, Nat.le_trans le bound⟩

/--
A closed call of `P` over `primitives.call` of a name that the counted callees `callees` of `P`
(`CountedCallees`) map to `counted`, on arguments of the parameter types (`typed`) that meet the
floor of `counted` in the caller's heap (`meets`), keeps the caller's reads and is a
`CountedClightCallRun` of the generated function of `counted` from `headroom + counted.cost` to
`headroom`, whose result has the generated type of the callee's result type
(`lower_countedClightCallRun`).
-/
theorem CountedCallees.countedClightCallRun_of_closedCall
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {P : List (Decl .impure)}
    {callees : Name → Option (CountedCallee certified program runtime projectionIds primitives)}
    (module : CountedCallees P callees)
    {name : Name} {counted : CountedCallee certified program runtime projectionIds primitives}
    (counted_eq : callees name = some counted)
    {arguments : List Runtime.Value} {state finalState : Runtime.State} {result : Runtime.Value}
    (call :
      Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave name arguments state finalState result)
    (typed : ParametersTyped counted.callee.declaration.params.toList arguments)
    (meets :
      ParametersAtLeast counted.floor state.heap counted.callee.declaration.params.toList
        arguments)
    (headroom : Nat) :
    (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
      CountedClightCallRun program runtime projectionIds counted.callee.lowered.function
        (GeneratedValueType · counted.callee.declaration.type) (headroom + counted.cost) headroom
        arguments state finalState result := by
  rcases Source.closedCall_cases call with
    primitive | ⟨d, member, name_eq, body, value, entryState, bodyState, bound, execution, rfl⟩
  · rw [module.primitive _ _ _ _ _ primitive] at counted_eq
    cases counted_eq
  · obtain rfl := module.declaration_eq name counted counted_eq d member name_eq
    have code_eq : DeclValue.code body = .code counted.callee.code :=
      value.symm.trans counted.callee.value
    injection code_eq with body_eq
    subst body_eq
    exact ⟨fun _ => rfl,
      lower_countedClightCallRun module.input_eq counted.callee counted.baseContext_eq
        (counted.ready headroom) typed meets bound
        ((counted.ready headroom).countErasable.of_withCall execution)⟩

namespace LocatedEntryRelation

/--
**The counted call `let` of a counted callee, in the closed-call semantics of the module.**

Let `callees` be the counted callees of the module `P` over `primitives` (`CountedCallees`), and
let the caller's source run use the closed calls of `P` (the primitives `primitives` with the call
relation `Source.closedCall P primitives.call`). For the `CallLet` `call` of a name that `callees`
maps to `counted`, whose Clight function is the generated function of `counted` and whose `let`
is not a self tail call (`notTail`), a counted simulation of the continuation `next` at headroom
`headroom` and fact `nextFact` extends to the `let` at headroom `headroom + counted.cost` and fact
`fact`, if the arguments have the parameter types of `counted`'s declaration (`parameterTypes`) and
a setup (`argumentsSetup`), every result of the callee's result type is a value of the `let`'s type
(`resultTyped`), the argument values meet the callee's floor from every state of `fact` (`meets`;
`ParametersAtLeast.of_evalArgs` gives it from `CountsAtLeast`), and `transport` gives `nextFact`
after the `let` from `fact` and room for `headroom + counted.cost` more references
(`CountsFit`) before it.
-/
theorem countedCalleeLetRecursive
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)}
    {callees : Name → Option (CountedCallee certified program runtime projectionIds primitives)}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult :
      ExecResult
        (Runtime.model
          { primitives with
            call :=
              Source.closedCall (rt := Runtime.model primitives) P primitives.call
                Source.Model.enter Source.Model.leave })}
    {resultRelation :
      ExecResult
          (Runtime.model
            { primitives with
              call :=
                Source.closedCall (rt := Runtime.model primitives) P primitives.call
                  Source.Model.enter Source.Model.leave }) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {functions : Name → Option Clight.Function}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    (module : CountedCallees P callees)
    (call : CallLet program directContext lowered.function functions declaration)
    (notTail : Direct.isTailCall directContext (.let declaration next) = false)
    {counted : CountedCallee certified program runtime projectionIds primitives}
    (counted_eq : callees call.name = some counted)
    (function_eq : call.function = counted.callee.lowered.function)
    (parameterTypes :
      CallParameterTypes directContext call.arguments.toList
        counted.callee.declaration.params.toList)
    (argumentsSetup :
      CallArgumentsSetups
        { primitives with
          call :=
            Source.closedCall (rt := Runtime.model primitives) P primitives.call
              Source.Model.enter Source.Model.leave }
        program runtime projectionIds directContext targetLocals call.arguments.toList
        (call.function.parameters.map Prod.snd))
    (resultTyped :
      ∀ result, GeneratedValueType result counted.callee.declaration.type →
        GeneratedValueType result declaration.type)
    (meets :
      ∀ {sourceState : Runtime.State} {values : List Runtime.Value},
        fact sourceState →
        EvalArgs
            (Runtime.model
              { primitives with
                call :=
                  Source.closedCall (rt := Runtime.model primitives) P primitives.call
                    Source.Model.enter Source.Model.leave })
            sourceState call.arguments.toList values →
        ParametersAtLeast counted.floor sourceState.heap counted.callee.declaration.params.toList
          values)
    (transport :
      ∀ {sourceState evaluatedState : Runtime.State} {value : Runtime.Value},
        fact sourceState → CountsFit (headroom + counted.cost) sourceState →
        EvalLet
            (Runtime.model
              { primitives with
                call :=
                  Source.closedCall (rt := Runtime.model primitives) P primitives.call
                    Source.Model.enter Source.Model.leave })
            sourceState declaration.type declaration.value evaluatedState value →
        nextFact (evaluatedState.write declaration.fvarId value))
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime
        { primitives with
          call :=
            Source.closedCall (rt := Runtime.model primitives) P primitives.call
              Source.Model.enter Source.Model.leave }
        projectionIds directContext lowered functionContinuation executionContinuation
        targetLocals rootAllocation reserved rootMemory sourceJoins sourceResult resultRelation
        headroom nextFact next) :
    CountedLocatedRecursiveWith program runtime
      { primitives with
        call :=
          Source.closedCall (rt := Runtime.model primitives) P primitives.call
            Source.Model.enter Source.Model.leave }
      projectionIds directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation reserved rootMemory sourceJoins sourceResult resultRelation
      (headroom + counted.cost) fact (.let declaration next) :=
  countedCallLetRecursive (above := fun _ _ _ => True) (fun _ _ => trivial) call notTail
    argumentsSetup
    (fun holds sourceTyped evaluation closed => by
      obtain ⟨reads, run⟩ :=
        module.countedClightCallRun_of_closedCall counted_eq closed
          (CallParameterTypes.parametersTyped sourceTyped parameterTypes evaluation)
          (meets holds evaluation) headroom
      rw [function_eq]
      exact ⟨reads, (run.mono (resultTyped _) (Nat.le_refl _) (Nat.le_refl _)).above⟩)
    transport nextRecursive

end LocatedEntryRelation

end CertiLean.CompCert.V318.Concrete.Runtime
