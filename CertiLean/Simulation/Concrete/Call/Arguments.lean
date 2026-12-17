/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Call.Framed
import CertiLean.Simulation.Concrete.Call.Module

/-!
# The arguments of a call and their setup

The arguments of a generated call are variables, read from their generated locals, and erased
arguments, each emitted as `lean_box(0)`. Lowering puts the `lean_box(0)` of an erased argument
in a fresh temporary `t` behind the setup statement `t = lean_box(0);`, so the argument list of a
call lowers to setup statements, one for each erased argument, and argument expressions.

`StatementRuns` is the run of a statement of a generated function on `Concrete.clightModel`
under every continuation. `AllocationRemainingFVarReads.callArgumentsSetup` emits and lowers the
arguments of a call (any list of variables and erased arguments with the types
`CallArgumentTypes`), runs their setup (each `lean_box(0)` by `clight1BoxErasedCallRuns`),
and evaluates the argument expressions afterwards to values related to the source arguments: a
`CallArgumentsSetup`. `lowerStatement_assign_call_of_argumentSetup` lowers the assignment of
a call whose arguments have setup to that setup, the call and the store of its result.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-! ## Runs of statements -/

/--
`StatementRuns program runtime caller locals statement temps memory finalTemps finalMemory`: the
statement `statement` of the function `caller` runs on `Concrete.clightModel` with the locals
`locals`, under every continuation, from the temporaries `temps` and the memory `memory` to
`skip` with the temporaries `finalTemps` and the memory `finalMemory`.
-/
def StatementRuns (program : CheckedProgram) (runtime : Runtime.Interface)
    (caller : Clight.Function)
    (locals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (statement : Clight.Statement)
    (temps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (memory : Memory.State)
    (finalTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (finalMemory : Memory.State) : Prop :=
  ∀ continuation : ClightSemantics.Continuation (clightModel program runtime),
    ∃ traces,
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.executing caller statement continuation locals temps memory) traces
        (.executing caller .skip continuation locals finalTemps finalMemory)

namespace StatementRuns

/-- `skip` runs to itself. -/
theorem skip
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {caller : Clight.Function}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {memory : Memory.State} :
    StatementRuns program runtime caller locals .skip temps memory temps memory :=
  fun _ => ⟨[], .refl _⟩

/-- A sequence runs its first statement and then its second. -/
theorem sequence
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {caller : Clight.Function}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {first second : Clight.Statement}
    {temps middleTemps finalTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {memory middleMemory finalMemory : Memory.State}
    (firstRuns :
      StatementRuns program runtime caller locals first temps memory middleTemps middleMemory)
    (secondRuns :
      StatementRuns program runtime caller locals second middleTemps middleMemory finalTemps
        finalMemory) :
    StatementRuns program runtime caller locals (.sequence first second) temps memory finalTemps
      finalMemory := by
  intro continuation
  obtain ⟨firstTraces, firstSteps⟩ := firstRuns (.sequence second continuation)
  obtain ⟨secondTraces, secondSteps⟩ := secondRuns continuation
  exact ⟨_, ClightSemantics.Steps.sequence_then caller first second continuation locals locals
    temps middleTemps memory middleMemory firstTraces secondTraces _ firstSteps secondSteps⟩

end StatementRuns

/-! ## The lowering of a call after the setup of its arguments -/

/-- Sequencing a concatenation sequences its front and then its back. -/
theorem makeSeqFrom_append (first : Clight.Statement) (front back : List Clight.Statement) :
    Clight.Statement.makeSeqFrom first (front ++ back) =
      Clight.Statement.makeSeqFrom (Clight.Statement.makeSeqFrom first front) back := by
  induction front generalizing first with
  | nil => rfl
  | cons head tail ih => exact ih (.sequence first head)

/-- Sequencing a list followed by two statements sequences the list and then the two. -/
theorem makeSeq_append_pair (front : List Clight.Statement) (first second : Clight.Statement) :
    Clight.Statement.makeSeq (front ++ [first] ++ [second]) =
      .sequence (.sequence (Clight.Statement.makeSeq front) first) second := by
  rw [List.append_assoc]
  exact makeSeqFrom_append .skip front [first, second]

/--
A non-void call whose function lowers without setup and whose arguments lower with the setup
`setup` lowers to `setup` followed by the call into the fresh temporary `result`, and the
expression `result`.
-/
theorem lowerExpr_call_of_argumentSetup
    {context : ToClight.Context}
    {initialState functionState argumentState finalState : ToClight.State}
    {surfaceFunction : Surface.Expr}
    {surfaceArguments : List Surface.Expr}
    {surfaceResult : Surface.CType}
    {clightFunction : Clight.Expr}
    {setup : List Clight.Statement}
    {clightArguments : List Clight.Expr}
    {clightResult : Clight.CType}
    {result : Clight.Ident}
    (nonvoid : surfaceResult ≠ .void)
    (functionLowering :
      (ToClight.lowerExpr context surfaceFunction).run initialState =
        .ok ({ setup := [], value := clightFunction }, functionState))
    (argumentsLowering :
      (ToClight.lowerExprList context surfaceArguments).run functionState =
        .ok ((setup, clightArguments), argumentState))
    (resultLowering : ToClight.ofType context surfaceResult = .ok clightResult)
    (freshLowering :
      (ToClight.freshTemporary context clightResult).run argumentState =
        .ok (result, finalState)) :
    (ToClight.lowerExpr context (.call surfaceFunction surfaceArguments surfaceResult)).run
        initialState =
      .ok
        ({ setup := setup ++ [.call (some result) clightFunction clightArguments]
           value := .tempVariable result clightResult }, finalState) := by
  cases surfaceResult <;> try contradiction
  all_goals
    rw [ToClight.lowerExpr, StateT.run_bind, functionLowering]
    change
      (do
        let loweredArguments ← ToClight.lowerExprList context surfaceArguments
        let resultType ← ToClight.ofType context _
        let fresh ← ToClight.freshTemporary context resultType
        pure ({
          setup :=
            [] ++ loweredArguments.1 ++
              [Clight.Statement.call (some fresh) clightFunction loweredArguments.2]
          value := .tempVariable fresh resultType
        } : ToClight.LoweredExpr)).run functionState = _
    rw [StateT.run_bind, argumentsLowering]
    simp only [resultLowering]
    change
      ((fun fresh : Clight.Ident × ToClight.State =>
          (({
              setup :=
                [] ++ setup ++
                  [Clight.Statement.call (some fresh.1) clightFunction clightArguments]
              value := .tempVariable fresh.1 clightResult
            } : ToClight.LoweredExpr),
            fresh.2)) <$>
        (ToClight.freshTemporary context clightResult).run argumentState) = _
    rw [freshLowering]
    rfl
  all_goals exact nonvoid

/--
The assignment of a non-void call to an l-value that lowers without setup, whose function lowers
without setup and whose arguments lower with the setup `setup`, lowers to `setup`, the call into
the fresh temporary `result` and the store of `result` through the l-value.
-/
theorem lowerStatement_assign_call_of_argumentSetup
    {context : ToClight.Context}
    {initialState leftState functionState argumentState finalState : ToClight.State}
    {surfaceLeft surfaceFunction : Surface.Expr}
    {surfaceArguments : List Surface.Expr}
    {surfaceResult : Surface.CType}
    {clightLeft : ToClight.LValue}
    {clightFunction : Clight.Expr}
    {setup : List Clight.Statement}
    {clightArguments : List Clight.Expr}
    {clightResult : Clight.CType}
    {result : Clight.Ident}
    (nonvoid : surfaceResult ≠ .void)
    (leftLowering :
      (ToClight.lowerLValue context surfaceLeft).run initialState =
        .ok (([], clightLeft), leftState))
    (functionLowering :
      (ToClight.lowerExpr context surfaceFunction).run leftState =
        .ok ({ setup := [], value := clightFunction }, functionState))
    (argumentsLowering :
      (ToClight.lowerExprList context surfaceArguments).run functionState =
        .ok ((setup, clightArguments), argumentState))
    (resultLowering : ToClight.ofType context surfaceResult = .ok clightResult)
    (freshLowering :
      (ToClight.freshTemporary context clightResult).run argumentState =
        .ok (result, finalState)) :
    (ToClight.lowerStatement context
      (.assign surfaceLeft (.call surfaceFunction surfaceArguments surfaceResult))).run
        initialState =
      .ok
        (.sequence
          (.sequence (Clight.Statement.makeSeq setup)
            (.call (some result) clightFunction clightArguments))
          (ToClight.assignLValue clightLeft (.tempVariable result clightResult)),
          finalState) := by
  rw [ToClight.lowerStatement, StateT.run_bind, leftLowering]
  change
    (do
      let right' ← ToClight.lowerExpr context
        (.call surfaceFunction surfaceArguments surfaceResult)
      pure <| Clight.Statement.makeSeq
        ([] ++ right'.setup ++ [ToClight.assignLValue clightLeft right'.value])).run
        leftState = _
  rw [StateT.run_bind,
    lowerExpr_call_of_argumentSetup nonvoid functionLowering argumentsLowering resultLowering
      freshLowering,
    ← makeSeq_append_pair]
  rfl

/-! ## The `lean_box(0)` of an erased argument -/

/-- The lowering of a nonempty expression list puts the head's setup before the tail's. -/
theorem lowerExprList_cons_run
    {head : Surface.Expr}
    {tail : List Surface.Expr}
    {state middleState finalState : ToClight.State}
    {headLowered : ToClight.LoweredExpr}
    {tailSetup : List Clight.Statement}
    {tailExpressions : List Clight.Expr}
    (headLowering :
      (ToClight.lowerExpr LP64ClightContext.context head).run state =
        .ok (headLowered, middleState))
    (tailLowering :
      (ToClight.lowerExprList LP64ClightContext.context tail).run middleState =
        .ok ((tailSetup, tailExpressions), finalState)) :
    (ToClight.lowerExprList LP64ClightContext.context (head :: tail)).run state =
      .ok ((headLowered.setup ++ tailSetup, headLowered.value :: tailExpressions),
        finalState) := by
  rw [ToClight.lowerExprList, StateT.run_bind, headLowering]
  change
    (do
      let tail ← ToClight.lowerExprList LP64ClightContext.context tail
      pure (headLowered.setup ++ tail.1, headLowered.value :: tail.2)).run middleState = _
  rw [StateT.run_bind, tailLowering]
  rfl

/--
The emitted `lean_box(0)` of an erased argument lowers to the setup statement
`t = lean_box(0);`, for the fresh temporary `t` of `fresh`, and the expression `t`.
-/
theorem lowerExpr_boxCall_zero
    {directContext : Direct.Context}
    (compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    {zeroExpression : Surface.Expr}
    (zeroEmission : Direct.natLiteral directContext 0 = .ok zeroExpression)
    {loweringState : ToClight.State}
    (fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context loweringState
        (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)) :
    (ToClight.lowerExpr LP64ClightContext.context (Direct.boxCall zeroExpression)).run
        loweringState =
      .ok
        ({ setup :=
            [.call (some fresh.identifier) (Clight1.Box.functionExpression header)
              [RuntimeRefinement.emittedNatLiteralClightExpr LP64ClightContext.context 0]]
           value :=
            .tempVariable fresh.identifier
              (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) },
          fresh.finalState) := by
  have lowering :=
    ToClight.lower_call_no_setup LP64ClightContext.context loweringState loweringState
      loweringState fresh.finalState
      (Direct.runtimeFunctionWithPrototype Clight1.BoxHeader.boxName .leanObjectPointer
        EmitC.Box.surfaceParameters)
      [zeroExpression] .leanObjectPointer (Clight1.Box.functionExpression header)
      [RuntimeRefinement.emittedNatLiteralClightExpr LP64ClightContext.context 0]
      (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) fresh.identifier
      (by simp [Surface.CType.leanObjectPointer])
      (Clight1.Box.lowerFunction header loweringState)
      (EmitC.Box.lowerNatLiteralArguments directContext LP64ClightContext.context compatibility
        0 zeroExpression loweringState zeroEmission)
      (RuntimeHeaderClight.ofType_leanObjectPointer LP64ClightContext.context)
      fresh.lower
  simpa [Direct.boxCall, Direct.runtimeCallWithPrototype, EmitC.Box.surfaceParameters,
    Direct.boxParameterTypes, Clight1.BoxHeader.boxName] using lowering

/--
The setup statement `t = lean_box(0);` of an erased argument runs, in every function, from a
memory that the generated function state relation `relation` relates in `allocation` to the source
state `source`, at the resolved `lean_box` `target`: to a memory that keeps the existing blocks,
with `t` holding `1`, the LP64 representation of the erased value; the relation holds in a later
world with the same source frontier, which relates the erased value to `1`.
-/
theorem clight1BoxErasedCallRuns
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {source : Runtime.State}
    {memory : Memory.State}
    (relation :
      GeneratedFunctionStateRelation projectionIds program.composites locals allocation source
        memory)
    (target :
      Clight1.BoxCallExecution.ResolvedTarget (clightModel program runtime) locals temps memory
        LP64ClightContext.context header)
    (result : Clight.Ident) :
    ∃ callMemory laterAllocation,
      (∀ caller : Clight.Function,
        StatementRuns program runtime caller locals
          (.call (some result) (Clight1.Box.functionExpression header)
            [RuntimeRefinement.emittedNatLiteralClightExpr LP64ClightContext.context 0])
          temps memory (temps.set result (.long Word64.one)) callMemory) ∧
      memory.PreservesExistingBlocks callMemory ∧
      allocation.Extends laterAllocation ∧
      laterAllocation.sourceNext = allocation.sourceNext ∧
      GeneratedFunctionStateRelation projectionIds program.composites locals laterAllocation
        source callMemory ∧
      laterAllocation.ValueRelation Runtime.Value.erased (.long Word64.one) := by
  obtain ⟨arguments⟩ :=
    BoxExecution.argumentExecutes (targetLocals := locals) (targetTemps := temps)
      (memory := memory) (clight1BoxZeroLiteralSizeCastAvailable program runtime)
  obtain ⟨callMemory, laterAllocation, ⟨body⟩, preservation, extension, sourceFrontier, -,
      callRelation, erasedRelated⟩ :=
    clight1BoxErasedOutcome program runtime projectionIds header.ids relation arguments
  have findFunction :
      (clightModel program runtime).findFunction target.target.functionValue =
        some (.internal (Clight1.BoxHeader.boxFunction LP64ClightContext.context header.ids)) := by
    rw [target.target.findFunction, target.calledFunction_eq]
  refine ⟨callMemory, laterAllocation, ?_, preservation, extension, sourceFrontier, callRelation,
    erasedRelated⟩
  intro caller continuation
  exact ⟨_, .cons
    (ClightSemantics.Step.call target.target.classify target.target.evaluateFunction
      arguments.evaluates findFunction
      (Clight1.InitializationHeader.boxFunction_type LP64ClightContext.context header.ids))
    (body.steps caller result locals temps continuation)⟩

/-! ## The arguments of a call -/

/--
`CallArgumentTypes directContext arguments types`: every argument is a variable whose LCNF type
emits to a Surface C type that translates to the Clight type at the same position of `types`, or
an erased argument (emitted as `lean_box(0)`) at a position of `types` holding `lean_object*`.
-/
inductive CallArgumentTypes (directContext : Direct.Context) :
    List (Arg .impure) → List Clight.CType → Prop where
  | nil : CallArgumentTypes directContext [] []
  | cons {fvarId : FVarId} {sourceType : Lean.Expr} {surfaceType : Surface.CType}
      {type : Clight.CType} {arguments : List (Arg .impure)} {types : List Clight.CType}
      (typeLookup : directContext.localType fvarId = some sourceType)
      (surfaceEmission : Direct.ofImpureType sourceType = .ok surfaceType)
      (typeTranslation : ToClight.ofType LP64ClightContext.context surfaceType = .ok type)
      (tail : CallArgumentTypes directContext arguments types) :
      CallArgumentTypes directContext (.fvar fvarId :: arguments) (type :: types)
  | erased {arguments : List (Arg .impure)} {types : List Clight.CType}
      (tail : CallArgumentTypes directContext arguments types) :
      CallArgumentTypes directContext (.erased :: arguments)
        (RuntimeHeaderClight.objectPointerType LP64ClightContext.context :: types)

/--
`CallArgumentsSetup program runtime projectionIds directContext loweringState locals temps
world source memory arguments types values` is the emission, lowering and run of the arguments
`arguments` of a call, with the source values `values` and the types `types`, from the lowering
state `loweringState`, the temporaries `temps` and the memory `memory`, which the generated
function state relation relates in `allocation` to the source state `source`. The arguments emit to
`surfaceArguments`, one for each type, which lower to the setup statements `setup` (one
`t = lean_box(0);` for each erased argument) and the argument expressions `clightArguments`, with
the final lowering state `finalState`, whose locals and variables are those of `loweringState`,
and the setup declares no labels. After every
statement `first` that runs to `temps` and `memory`, the setup runs on to `finalTemps` and
`finalMemory`, which keeps the existing blocks of `memory` and the temporaries that the lowering
does not allocate; the relation holds there in the later world `laterAllocation`, with the same source
frontier, and the argument expressions evaluate there (with the casts to `types`) to values
related in `laterAllocation` to `values`.
-/
structure CallArgumentsSetup (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (directContext : Direct.Context)
    (loweringState : ToClight.State)
    (locals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (temps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (allocation : BlockAllocation) (source : Runtime.State) (memory : Memory.State)
    (arguments : List (Arg .impure)) (types : List Clight.CType)
    (values : List Runtime.Value) : Type where
  surfaceArguments : List Surface.Expr
  setup : List Clight.Statement
  clightArguments : List Clight.Expr
  finalState : ToClight.State
  finalTemps : ClightSemantics.TempEnvironment (clightModel program runtime)
  finalMemory : Memory.State
  laterAllocation : BlockAllocation
  argumentValues : List Value
  emission : arguments.mapM (Direct.emitArg directContext) = .ok surfaceArguments
  length : surfaceArguments.length = types.length
  lowering :
    (ToClight.lowerExprList LP64ClightContext.context surfaceArguments).run loweringState =
      .ok ((setup, clightArguments), finalState)
  locals_eq : finalState.locals = loweringState.locals
  variables_eq : finalState.variables = loweringState.variables
  labelsEmpty : Clight.StatementList.declaredLabels setup = []
  setupRuns :
    ∀ (caller : Clight.Function) (first : Clight.Statement)
      (firstTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
      (firstMemory : Memory.State),
      StatementRuns program runtime caller locals first firstTemps firstMemory temps memory →
        StatementRuns program runtime caller locals (Clight.Statement.makeSeqFrom first setup)
          firstTemps firstMemory finalTemps finalMemory
  preservation : memory.PreservesExistingBlocks finalMemory
  allocationExtension : allocation.Extends laterAllocation
  sourceFrontier : laterAllocation.sourceNext = allocation.sourceNext
  finalRelation :
    GeneratedFunctionStateRelation projectionIds program.composites locals laterAllocation source
      finalMemory
  argumentEvaluation :
    ClightSemantics.EvalExprList (clightModel program runtime) locals finalTemps finalMemory
      clightArguments types argumentValues
  argumentsRelated : laterAllocation.ArgumentsRelation values argumentValues
  tempsKept :
    ∀ identifier,
      (∀ index, loweringState.nextFresh ≤ index →
        LP64ClightContext.freshIdentifierSupply.identifier index ≠ identifier) →
      finalTemps identifier = temps identifier

/-- The setup of a `CallArgumentsSetup` runs on its own, as the sequence `makeSeq setup`. -/
theorem CallArgumentsSetup.setup_runs
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {source : Runtime.State}
    {memory : Memory.State}
    {arguments : List (Arg .impure)}
    {types : List Clight.CType}
    {values : List Runtime.Value}
    (setup :
      CallArgumentsSetup program runtime projectionIds directContext loweringState locals
        temps allocation source memory arguments types values)
    (caller : Clight.Function) :
    StatementRuns program runtime caller locals (Clight.Statement.makeSeq setup.setup) temps
      memory setup.finalTemps setup.finalMemory :=
  setup.setupRuns caller .skip temps memory StatementRuns.skip

/-- A let local of the lowering state before the arguments of a `CallArgumentsSetup` is a let
local of the lowering state after them, which has the same locals and variables. -/
def CallArgumentsSetup.rebaseDestination
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {source : Runtime.State}
    {memory : Memory.State}
    {arguments : List (Arg .impure)}
    {types : List Clight.CType}
    {values : List Runtime.Value}
    {declaration : LetDecl .impure}
    (setup :
      CallArgumentsSetup program runtime projectionIds directContext loweringState locals
        temps allocation source memory arguments types values)
    (destination :
      LetLocal directContext LP64ClightContext.context loweringState declaration) :
    LetLocal directContext LP64ClightContext.context setup.finalState declaration :=
  LetLocal.rebaseLoweringState
    (fun lookup => by simpa only [setup.locals_eq] using lookup)
    (fun member => by simpa only [setup.variables_eq] using member)
    destination

/--
`CallArgumentsSetups primitives program runtime projectionIds directContext targetLocals arguments
types` states that the arguments `arguments` of a call in a generated function with the local
frame `targetLocals` have a `CallArgumentsSetup` at the types `types` from every typed source
state in which they evaluate, every memory that the generated function state relation relates
there, and the caller's reads of them. `AllocationRemainingFVarReads.callArgumentsSetups` gives it for
every list of erased and variable arguments from a resolved `lean_box`, and
`AllocationRemainingFVarReads.callArgumentsSetups_of_variables` (`Call.Let`) for variable arguments.
-/
def CallArgumentsSetups (primitives : Runtime.Primitives) (program : CheckedProgram)
    (runtime : Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    (directContext : Direct.Context)
    (targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (arguments : List (Arg .impure)) (types : List Clight.CType) : Prop :=
  ∀ {sourceState : Runtime.State} {loweringState : ToClight.State}
    {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation} {memory : Memory.State} {values : List Runtime.Value},
    SourceStateTyped directContext sourceState →
    EvalArgs (Runtime.model primitives) sourceState arguments values →
    GeneratedFunctionStateRelation projectionIds program.composites targetLocals allocation
      sourceState memory →
    AllocationRemainingFVarReads program runtime directContext loweringState targetLocals targetTemps
      allocation memory arguments values →
    Nonempty
      (CallArgumentsSetup program runtime projectionIds directContext loweringState
        targetLocals targetTemps allocation sourceState memory arguments types values)

namespace AllocationRemainingFVarReads

/--
**The arguments of a call, with their setup.** From a memory that the generated function state
relation relates in `allocation` to a typed source state, the caller's reads of the arguments of a
call (any list of variables and erased arguments with the types `types`) give a
`CallArgumentsSetup`: the arguments emit and lower to setup statements, one
`t = lean_box(0);` for each erased argument, which run (at the resolved `lean_box` `target`), and
to argument expressions that evaluate afterwards to values related to the source arguments.
-/
theorem callArgumentsSetup
    {primitives : Runtime.Primitives}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    (target :
      ∀ (temps : ClightSemantics.TempEnvironment (clightModel program runtime))
        (memory : Memory.State),
        Clight1.BoxCallExecution.ResolvedTarget (clightModel program runtime) targetLocals temps
          memory LP64ClightContext.context header)
    {sourceState : Runtime.State}
    (sourceTyped : SourceStateTyped directContext sourceState)
    {arguments : List (Arg .impure)}
    {types : List Clight.CType}
    (argumentTypes : CallArgumentTypes directContext arguments types) :
    ∀ {loweringState : ToClight.State}
      {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
      {allocation : BlockAllocation} {memory : Memory.State} {values : List Runtime.Value},
      EvalArgs (Runtime.model primitives) sourceState arguments values →
      GeneratedFunctionStateRelation projectionIds program.composites targetLocals allocation
        sourceState memory →
      AllocationRemainingFVarReads program runtime directContext loweringState targetLocals
        targetTemps allocation memory arguments values →
      Nonempty
        (CallArgumentsSetup program runtime projectionIds directContext loweringState
          targetLocals targetTemps allocation sourceState memory arguments types values) := by
  induction argumentTypes with
  | nil =>
      intro loweringState targetTemps allocation memory values evaluation relation _
      cases values with
      | nil =>
          exact ⟨{
            surfaceArguments := []
            setup := []
            clightArguments := []
            finalState := loweringState
            finalTemps := targetTemps
            finalMemory := memory
            laterAllocation := allocation
            argumentValues := []
            emission := rfl
            length := rfl
            lowering := by
              rw [ToClight.lowerExprList]
              rfl
            locals_eq := rfl
            variables_eq := rfl
            labelsEmpty := rfl
            setupRuns := fun _ _ _ _ runs => runs
            preservation := Memory.State.PreservesExistingBlocks.refl memory
            allocationExtension := BlockAllocation.Extends.refl allocation
            sourceFrontier := rfl
            finalRelation := relation
            argumentEvaluation := .nil
            argumentsRelated := .nil
            tempsKept := fun _ _ => rfl }⟩
      | cons _ _ =>
          have length := evaluation.length_eq
          simp at length
  | @cons fvarId sourceType surfaceType type arguments types typeLookup surfaceEmission
      typeTranslation _ ih =>
      intro loweringState targetTemps allocation memory values evaluation relation reads
      cases values with
      | nil =>
          have length := evaluation.length_eq
          simp at length
      | cons value values =>
          have headEvaluation := evaluation.head
          have tailEvaluation := evaluation.tail
          obtain ⟨tail⟩ := ih tailEvaluation relation reads.2
          let headRead :
              AllocationCapturedLocalRead program runtime directContext loweringState targetLocals
                targetTemps allocation memory fvarId value := reads.1
          let read :
              AllocationCapturedLocalRead program runtime directContext loweringState targetLocals
                tail.finalTemps tail.laterAllocation tail.finalMemory fvarId value :=
            headRead.transport relation.callerLocals tail.allocationExtension tail.preservation
          have sourceRead : sourceState.read fvarId = some value := headEvaluation.fvar_read
          have actualEmission : Direct.ofImpureType sourceType = .ok read.sourceSurfaceType :=
            Direct.Context.local_type read.argumentEmission typeLookup
          have surface_eq : read.sourceSurfaceType = surfaceType :=
            Except.ok.inj (actualEmission.symm.trans surfaceEmission)
          have type_eq : read.sourceBinding.type = type := by
            have translation := read.sourceTypeTranslation
            rw [surface_eq, typeTranslation] at translation
            exact (Except.ok.inj translation).symm
          have decay :
              ToClight.decayArray (ToClight.localExpr read.sourceBinding) =
                ToClight.localExpr read.sourceBinding := by
            simpa only [RuntimeRefinement.CapturedLocalReadWith.toTargetRead,
              RuntimeRefinement.CapturedLocalTargetRead.generatedLocalBindingCertificate,
              SemanticBridge.GeneratedLocalBindingCertificate.ofResolution] using
              RuntimeRefinement.generatedLocal_decay_of_impureType
                read.toTargetRead.generatedLocalBindingCertificate
                actualEmission
          have expressionType :
              (ToClight.decayArray (ToClight.localExpr read.sourceBinding)).typeOf = type := by
            rw [decay]
            simpa [ToClight.localExpr, read.sourceKind, Clight.Expr.typeOf] using type_eq
          have canonical : Scalar.CanonicalFor read.sourceBinding.type read.targetValue :=
            (sourceTyped.generatedAt sourceRead typeLookup).canonicalFor actualEmission
              read.sourceTypeTranslation read.valueRelated.representation
          have cast :
              (clightModel program runtime).cast read.targetValue
                  (ToClight.decayArray (ToClight.localExpr read.sourceBinding)).typeOf type
                  tail.finalMemory =
                some read.targetValue := by
            rw [expressionType, ← type_eq]
            exact Scalar.cast_canonical (Memory.scalarContext program.composites) canonical
          have emission :
              (Arg.fvar fvarId :: arguments).mapM (Direct.emitArg directContext) =
                .ok (.local read.sourceName read.sourceSurfaceType :: tail.surfaceArguments) := by
            rw [List.mapM_cons]
            simp only [Direct.emitArg, read.argumentEmission, tail.emission]
            rfl
          exact ⟨{
            surfaceArguments := .local read.sourceName read.sourceSurfaceType :: tail.surfaceArguments
            setup := tail.setup
            clightArguments :=
              ToClight.decayArray (ToClight.localExpr read.sourceBinding) :: tail.clightArguments
            finalState := tail.finalState
            finalTemps := tail.finalTemps
            finalMemory := tail.finalMemory
            laterAllocation := tail.laterAllocation
            argumentValues := read.targetValue :: tail.argumentValues
            emission := emission
            length := by simp [tail.length]
            lowering := lowerExprList_cons_run read.toTargetRead.lowerExpression tail.lowering
            locals_eq := tail.locals_eq
            variables_eq := tail.variables_eq
            labelsEmpty := tail.labelsEmpty
            setupRuns := tail.setupRuns
            preservation := tail.preservation
            allocationExtension := tail.allocationExtension
            sourceFrontier := tail.sourceFrontier
            finalRelation := tail.finalRelation
            argumentEvaluation := .cons read.evaluation cast tail.argumentEvaluation
            argumentsRelated := .cons read.valueRelated tail.argumentsRelated
            tempsKept := tail.tempsKept }⟩
  | @erased arguments types _ ih =>
      intro loweringState targetTemps allocation memory values evaluation relation reads
      cases values with
      | nil =>
          have length := evaluation.length_eq
          simp at length
      | cons value values =>
          have value_eq : value = (Runtime.model primitives).erased :=
            evaluation.head.erased_value
          subst value_eq
          have tailEvaluation := evaluation.tail
          obtain ⟨zeroExpression, zeroEmission⟩ :
              ∃ zeroExpression : Surface.Expr,
                Direct.natLiteral directContext 0 = .ok zeroExpression := by
            refine ⟨.integer 0 .none (.int .signed), ?_⟩
            unfold Direct.natLiteral Direct.integerLiteral
            rw [compatibility.target_eq]
            rfl
          let fresh :=
            LP64ClightContext.freshIdentifierSupply.certificate loweringState
              (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)
          have fresh_identifier :
              fresh.identifier =
                LP64ClightContext.freshIdentifierSupply.identifier loweringState.nextFresh :=
            rfl
          have fresh_next : fresh.finalState.nextFresh = loweringState.nextFresh + 1 := rfl
          obtain ⟨callMemory, callAllocation, callRuns, callPreservation, callExtension, callFrontier,
              callRelation, erasedRelated⟩ :=
            clight1BoxErasedCallRuns program runtime header projectionIds relation
              (target targetTemps memory) fresh.identifier
          let tailReads :
              AllocationRemainingFVarReads program runtime directContext fresh.finalState targetLocals
                (targetTemps.set fresh.identifier (.long Word64.one)) callAllocation callMemory
                arguments values :=
            _root_.CertiLean.EmitC.Simulation.ArgReads.rebaseLoweringStatePreserving
              (initialLoweringState := loweringState) (finalLoweringState := fresh.finalState)
              (fun lookup => lookup)
              (AllocationRemainingFVarReads.transport reads.2 relation.callerLocals callExtension
                callPreservation)
          obtain ⟨tail⟩ := ih tailEvaluation callRelation tailReads
          have notFresh :
              ∀ index, fresh.finalState.nextFresh ≤ index →
                LP64ClightContext.freshIdentifierSupply.identifier index ≠ fresh.identifier := by
            intro index later same
            rw [fresh_identifier] at same
            have index_eq := LP64ClightContext.freshIdentifierSupply.identifierInjective same
            rw [fresh_next] at later
            omega
          have headTemp : tail.finalTemps fresh.identifier = some (.long Word64.one) := by
            rw [tail.tempsKept fresh.identifier notFresh]
            simp [ClightSemantics.TempEnvironment.set]
          have emission :
              (Arg.erased :: arguments).mapM (Direct.emitArg directContext) =
                .ok (Direct.boxCall zeroExpression :: tail.surfaceArguments) := by
            rw [List.mapM_cons, SemanticBridge.emitArg_erased zeroEmission, tail.emission]
            rfl
          exact ⟨{
            surfaceArguments := Direct.boxCall zeroExpression :: tail.surfaceArguments
            setup :=
              .call (some fresh.identifier) (Clight1.Box.functionExpression header)
                [RuntimeRefinement.emittedNatLiteralClightExpr LP64ClightContext.context 0] ::
                tail.setup
            clightArguments :=
              .tempVariable fresh.identifier
                  (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) ::
                tail.clightArguments
            finalState := tail.finalState
            finalTemps := tail.finalTemps
            finalMemory := tail.finalMemory
            laterAllocation := tail.laterAllocation
            argumentValues := .long Word64.one :: tail.argumentValues
            emission := emission
            length := by simp [tail.length]
            lowering :=
              lowerExprList_cons_run (lowerExpr_boxCall_zero compatibility header zeroEmission fresh)
                tail.lowering
            locals_eq := tail.locals_eq
            variables_eq := tail.variables_eq
            labelsEmpty := by
              simp [Clight.StatementList.declaredLabels, Clight.Statement.declaredLabels,
                tail.labelsEmpty]
            setupRuns := fun caller first firstTemps firstMemory firstRuns =>
              tail.setupRuns caller _ firstTemps firstMemory
                (StatementRuns.sequence firstRuns (callRuns caller))
            preservation := callPreservation.trans tail.preservation
            allocationExtension := callExtension.trans tail.allocationExtension
            sourceFrontier := tail.sourceFrontier.trans callFrontier
            finalRelation := tail.finalRelation
            argumentEvaluation := .cons (.temp headTemp) (by rfl) tail.argumentEvaluation
            argumentsRelated :=
              .cons (BlockAllocation.ValueRelation.transport tail.allocationExtension erasedRelated)
                tail.argumentsRelated
            tempsKept := by
              intro identifier notAllocated
              have kept :
                  ∀ index, fresh.finalState.nextFresh ≤ index →
                    LP64ClightContext.freshIdentifierSupply.identifier index ≠ identifier := by
                intro index later
                rw [fresh_next] at later
                exact notAllocated index (by omega)
              have distinct : fresh.identifier ≠ identifier := by
                rw [fresh_identifier]
                exact notAllocated loweringState.nextFresh (Nat.le_refl _)
              rw [tail.tempsKept identifier kept]
              simp [ClightSemantics.TempEnvironment.set, Ne.symm distinct] }⟩

/-- `callArgumentsSetup` at every typed source state: the arguments of a call (any list of
erased and variable arguments with the types `types`) have `CallArgumentsSetups` from a resolved
`lean_box` `target`. -/
theorem callArgumentsSetups
    {primitives : Runtime.Primitives}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    (target :
      ∀ (temps : ClightSemantics.TempEnvironment (clightModel program runtime))
        (memory : Memory.State),
        Clight1.BoxCallExecution.ResolvedTarget (clightModel program runtime) targetLocals temps
          memory LP64ClightContext.context header)
    {arguments : List (Arg .impure)}
    {types : List Clight.CType}
    (argumentTypes : CallArgumentTypes directContext arguments types) :
    CallArgumentsSetups primitives program runtime projectionIds directContext targetLocals
      arguments types :=
  fun sourceTyped evaluation relation reads =>
    callArgumentsSetup header compatibility target sourceTyped argumentTypes evaluation relation
      reads

end AllocationRemainingFVarReads

end CertiLean.CompCert.V318.Concrete.Runtime
