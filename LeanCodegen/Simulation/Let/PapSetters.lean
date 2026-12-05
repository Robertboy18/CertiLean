/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Let.PapLowering

/-!
# Lowering and run of the setter statements of a partial-application let

After the allocation `x = lean_alloc_closure((void*)(f), arity, n);`, a partial-application let
`let x := pap f ys` emits one statement `lean_closure_set(x, i, y_i);` per fixed argument
(`ConstructorCorrespondence.emitClosureSetEntry`, the `setterStatements` of `PapLetLowering`):

* `PartialApplicationHeaderClight.ofType_setter` and
  `PartialApplicationHeaderClight.lowerSetterFunction`: the prototype of `lean_closure_set`
  translates to the header's function type and its designator lowers to the header's identifier;
* `lowerClosureSetEntry`: one setter statement lowers to the setup of its argument followed by
  the call of that identifier on the lowered target, the index literal and the lowered argument;
* `ClosureSetArgumentsLowering` and `lowerClosureSetEntries`: the list of setter statements
  lowers entrywise when the arguments lower one after another, each with its setup, from the
  state the previous one ends in (`ClosureSetArgumentsLowering.of_forall`: without setup or state
  change);
* `zipIdx_zip_indices` and `lowerClosureSetEntries_zipIdx`: the setter statements emitted over
  `surfaceArguments.zipIdx` lower over the entries `surfaceArguments.zipIdx.zip loweredArguments`,
  whose indices are `0, 1, …`;
* `PapSetterExecution.steps`: given a `PapSetterExecution` (the resolved setter, the evaluated
  arguments and the external call), one lowered setter statement runs to `skip` after the run of
  the statement before its call, in any Clight model;
* `PapSetterRuns.steps_append`: given a `PapSetterRuns` (for each entry
  the run of its setup and a `PapSetterExecution` from the temporaries and memory after it, the
  memory of each the start of the next), the source sequence of the lowered setter statements,
  followed by any statements, runs to the statements after them (with none after them, to `skip`).

The target is assumed to lower without setup or state change at every state the arguments
lower from; `lowerClosureSetEntries_zipIdx` assumes the same of every argument.
-/

namespace LeanCodegen.EmitC.Simulation

open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC.RuntimeRefinement

/-- The Surface-C prototype of `lean_closure_set` translates to the header's function type. -/
theorem _root_.LeanCodegen.EmitC.PartialApplicationHeaderClight.ofType_setter
    (context : ToClight.Context) :
    ToClight.ofType context (.function .void Direct.objectSetParameterTypes) =
      .ok (EmitC.PartialApplicationHeaderClight.setterFunctionType context) := by
  simp [Direct.objectSetParameterTypes,
    EmitC.PartialApplicationHeaderClight.setterFunctionType,
    EmitC.InitializationHeaderClight.objectSetParameters,
    ToClight.ofType, ToClight.ofTypes,
    RuntimeHeaderClight.ofType_leanObjectPointer,
    InitializationHeaderClight.uint32Type, RuntimeRefinement.leanObjTagResultType,
    ToClight.intType, ToClight.ofSignedness,
    Bind.bind, Pure.pure, Except.bind, Except.pure]

/-- The designator of `lean_closure_set` lowers without setup or state change to the variable
of the header's identifier. -/
theorem _root_.LeanCodegen.EmitC.PartialApplicationHeaderClight.lowerSetterFunction
    {runtimeHeader : Program.HeaderBoundary}
    {context : ToClight.Context}
    (header :
      EmitC.PartialApplicationHeaderClight.HeaderBoundaryCertificate context runtimeHeader)
    (state : ToClight.State) :
    (ToClight.lowerExpr context
      (Direct.runtimeFunctionWithPrototype "lean_closure_set" .void
        Direct.objectSetParameterTypes)).run state =
      .ok
        ({ setup := []
           value :=
             .variable header.setterIdentifier
               (EmitC.PartialApplicationHeaderClight.setterFunctionType context) },
          state) := by
  simpa [Direct.runtimeFunctionWithPrototype, ToClight.decayArray, Clight.Expr.typeOf,
    EmitC.PartialApplicationHeaderClight.setterFunctionType] using
    ToClight.lower_global_expression context state "lean_closure_set"
      (.function .void Direct.objectSetParameterTypes)
      header.setterIdentifier
      (EmitC.PartialApplicationHeaderClight.setterFunctionType context)
      (by simpa [EmitC.PartialApplicationHeaderClight.setterName] using
        header.setterIdentifier_eq)
      (EmitC.PartialApplicationHeaderClight.ofType_setter context)

/--
The checked lowering of the setter statement `lean_closure_set(target, index, argument);` emitted
by `ConstructorCorrespondence.emitClosureSetEntry`, when its target lowers without setup or state
change and its argument lowers with the setup `argumentSetup` into `finalState`, is that setup
followed by the call of the header's `lean_closure_set` on the lowered target, the index literal
and the lowered argument, ending in `finalState`.
-/
theorem lowerClosureSetEntry
    {runtimeHeader : Program.HeaderBoundary}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    (compatibility : NatLiteralTargetCompatibility directContext clightContext)
    (header :
      EmitC.PartialApplicationHeaderClight.HeaderBoundaryCertificate clightContext
        runtimeHeader)
    (state : ToClight.State)
    {finalState : ToClight.State}
    {target argument : Surface.Expr}
    {targetClight argumentClight : Clight.Expr}
    {argumentSetup : List Clight.Statement}
    {index : Nat}
    {statement : Surface.Statement}
    (targetLowering :
      (ToClight.lowerExpr clightContext target).run state =
        .ok ({ setup := [], value := targetClight }, state))
    (argumentLowering :
      (ToClight.lowerExpr clightContext argument).run state =
        .ok ({ setup := argumentSetup, value := argumentClight }, finalState))
    (emission :
      ConstructorCorrespondence.emitClosureSetEntry directContext target (argument, index) =
        .ok statement) :
    (ToClight.lowerStatement clightContext statement).run state =
      .ok
        (Clight.Statement.makeSeq
          (argumentSetup ++
            [.call none
              (.variable header.setterIdentifier
                (EmitC.PartialApplicationHeaderClight.setterFunctionType clightContext))
              [targetClight, emittedNatLiteralClightExpr clightContext index, argumentClight]]),
          finalState) := by
  cases literalEmission : Direct.natLiteral directContext index with
  | error error =>
      simp [ConstructorCorrespondence.emitClosureSetEntry, literalEmission, Bind.bind,
        Except.bind] at emission
  | ok literal =>
      simp only [ConstructorCorrespondence.emitClosureSetEntry, literalEmission, Bind.bind,
        Except.bind, Pure.pure, Except.pure] at emission
      cases emission
      exact
        SemanticBridge.lower_void_call_with_argument_setup clightContext state state finalState
          _ _ _ _ _
          (EmitC.PartialApplicationHeaderClight.lowerSetterFunction header state)
          (ObjectSet.lower_three_expression_list_last_setup clightContext state finalState
            _ _ _ _ _ _ _
            targetLowering
            (lowerEmittedNatLiteral directContext clightContext compatibility index literal
              state literalEmission)
            argumentLowering)

/--
`ClosureSetArgumentsLowering clightContext target targetClight setupOf state lowered finalState`:
the arguments of the entries `lowered` (a surface argument with its index, and the lowered
argument) lower one after another from `state` to `finalState`, the argument of each entry with
the setup `setupOf entry` from the state that the previous one ends in, at each of which the
target lowers to `targetClight` without setup or state change.
-/
inductive ClosureSetArgumentsLowering (clightContext : ToClight.Context) (target : Surface.Expr)
    (targetClight : Clight.Expr)
    (setupOf : (Surface.Expr × Nat) × Clight.Expr → List Clight.Statement) :
    ToClight.State → List ((Surface.Expr × Nat) × Clight.Expr) → ToClight.State → Prop
  | nil (state : ToClight.State) :
      ClosureSetArgumentsLowering clightContext target targetClight setupOf state [] state
  | cons {state middleState finalState : ToClight.State}
      {entry : (Surface.Expr × Nat) × Clight.Expr}
      {entries : List ((Surface.Expr × Nat) × Clight.Expr)}
      (targetLowering :
        (ToClight.lowerExpr clightContext target).run state =
          .ok ({ setup := [], value := targetClight }, state))
      (argumentLowering :
        (ToClight.lowerExpr clightContext entry.1.1).run state =
          .ok ({ setup := setupOf entry, value := entry.2 }, middleState))
      (rest :
        ClosureSetArgumentsLowering clightContext target targetClight setupOf middleState
          entries finalState) :
      ClosureSetArgumentsLowering clightContext target targetClight setupOf state
        (entry :: entries) finalState

/--
When the target lowers and the argument of every entry of `lowered` lowers to the paired Clight
expression without setup or state change at `state`, the arguments lower one after another from
`state` to itself, with no setup.
-/
theorem ClosureSetArgumentsLowering.of_forall
    {clightContext : ToClight.Context}
    {target : Surface.Expr}
    {targetClight : Clight.Expr}
    {state : ToClight.State}
    (targetLowering :
      (ToClight.lowerExpr clightContext target).run state =
        .ok ({ setup := [], value := targetClight }, state))
    {lowered : List ((Surface.Expr × Nat) × Clight.Expr)}
    (argumentsLowering :
      ∀ entry ∈ lowered,
        (ToClight.lowerExpr clightContext entry.1.1).run state =
          .ok ({ setup := [], value := entry.2 }, state)) :
    ClosureSetArgumentsLowering clightContext target targetClight (fun _ => []) state lowered
      state := by
  induction lowered with
  | nil => exact .nil state
  | cons entry lowered inductionHypothesis =>
      exact .cons targetLowering (argumentsLowering entry List.mem_cons_self)
        (inductionHypothesis fun entry member =>
          argumentsLowering entry (List.mem_cons_of_mem _ member))

/--
The checked lowering of the setter statements that `ConstructorCorrespondence.emitClosureSetEntry`
emits for the entries `lowered.map Prod.fst`, when their arguments lower one after another from
`state` to `finalState` (`ClosureSetArgumentsLowering`), is the list of the setups of the
arguments, each followed by the call of the header's `lean_closure_set` on the lowered target, the
index literal of the entry and its lowered argument, ending in `finalState`.
-/
theorem lowerClosureSetEntries
    {runtimeHeader : Program.HeaderBoundary}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    (compatibility : NatLiteralTargetCompatibility directContext clightContext)
    (header :
      EmitC.PartialApplicationHeaderClight.HeaderBoundaryCertificate clightContext
        runtimeHeader)
    {target : Surface.Expr}
    {targetClight : Clight.Expr}
    {setupOf : (Surface.Expr × Nat) × Clight.Expr → List Clight.Statement}
    {state finalState : ToClight.State}
    {lowered : List ((Surface.Expr × Nat) × Clight.Expr)}
    (argumentsLowering :
      ClosureSetArgumentsLowering clightContext target targetClight setupOf state lowered
        finalState)
    {statements : List Surface.Statement}
    (emission :
      (lowered.map Prod.fst).mapM
          (ConstructorCorrespondence.emitClosureSetEntry directContext target) =
        .ok statements) :
    (ToClight.lowerStatements clightContext statements).run state =
      .ok
        (lowered.map fun entry =>
            Clight.Statement.makeSeq
              (setupOf entry ++
                [.call none
                  (.variable header.setterIdentifier
                    (EmitC.PartialApplicationHeaderClight.setterFunctionType clightContext))
                  [targetClight, emittedNatLiteralClightExpr clightContext entry.1.2, entry.2]]),
          finalState) := by
  induction argumentsLowering generalizing statements with
  | nil state =>
      simp only [List.map_nil, List.mapM_nil, Pure.pure, Except.pure] at emission
      cases emission
      rw [ToClight.lowerStatements]
      rfl
  | @cons state middleState finalState entry entries targetLowering argumentLowering rest
      inductionHypothesis =>
      obtain ⟨⟨argument, index⟩, argumentClight⟩ := entry
      cases headEmission :
          ConstructorCorrespondence.emitClosureSetEntry directContext target
            (argument, index) with
      | error error =>
          simp [List.mapM_cons, headEmission, Bind.bind, Except.bind] at emission
      | ok head =>
      cases tailEmission :
          (entries.map Prod.fst).mapM
            (ConstructorCorrespondence.emitClosureSetEntry directContext target) with
      | error error =>
          simp [List.mapM_cons, headEmission, tailEmission, Bind.bind, Except.bind] at emission
      | ok tail =>
      simp only [List.map_cons, List.mapM_cons, headEmission, tailEmission, Bind.bind,
        Except.bind, Pure.pure, Except.pure] at emission
      cases emission
      rw [ToClight.lowerStatements]
      simp only [StateT.run_bind]
      rw [lowerClosureSetEntry compatibility header state targetLowering argumentLowering
        headEmission]
      simp only [Bind.bind, Except.bind]
      rw [inductionHypothesis tailEmission]
      rfl

/--
The positions of the entries `l.zipIdx.zip m` are `0, 1, …, (l.zipIdx.zip m).length - 1` when
`m` is at least as long as `l`.
-/
theorem zipIdx_zip_indices {α β : Type} {l : List α} {m : List β}
    (length : l.length ≤ m.length) :
    (l.zipIdx.zip m).map (fun entry => entry.1.2) = List.range' 0 (l.zipIdx.zip m).length := by
  rw [show (fun entry : (α × Nat) × β => entry.1.2) = Prod.snd ∘ Prod.fst from rfl,
    ← List.map_map, List.map_fst_zip (by simpa using length), List.zipIdx_map_snd,
    List.length_zip, List.length_zipIdx, Nat.min_eq_left length]

/--
The checked lowering of the setter statements `surfaceArguments.zipIdx.mapM
(ConstructorCorrespondence.emitClosureSetEntry directContext target)` of a partial-application let
(the `setterEmission` of `PapLetLowering`), when the target lowers and every entry of
`surfaceArguments.zipIdx.zip loweredArguments`, with `loweredArguments` at least as long as
`surfaceArguments`, lowers its argument to its Clight expression without setup or state change, is
the list of calls of the header's `lean_closure_set` over those entries, whose indices are
`0, 1, …` by `zipIdx_zip_indices`.
-/
theorem lowerClosureSetEntries_zipIdx
    {runtimeHeader : Program.HeaderBoundary}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    (compatibility : NatLiteralTargetCompatibility directContext clightContext)
    (header :
      EmitC.PartialApplicationHeaderClight.HeaderBoundaryCertificate clightContext
        runtimeHeader)
    (state : ToClight.State)
    {target : Surface.Expr}
    {targetClight : Clight.Expr}
    (targetLowering :
      (ToClight.lowerExpr clightContext target).run state =
        .ok ({ setup := [], value := targetClight }, state))
    {surfaceArguments : List Surface.Expr}
    {loweredArguments : List Clight.Expr}
    (length : surfaceArguments.length ≤ loweredArguments.length)
    (argumentsLowering :
      ∀ entry ∈ surfaceArguments.zipIdx.zip loweredArguments,
        (ToClight.lowerExpr clightContext entry.1.1).run state =
          .ok ({ setup := [], value := entry.2 }, state))
    {statements : List Surface.Statement}
    (emission :
      surfaceArguments.zipIdx.mapM
          (ConstructorCorrespondence.emitClosureSetEntry directContext target) =
        .ok statements) :
    (ToClight.lowerStatements clightContext statements).run state =
      .ok
        ((surfaceArguments.zipIdx.zip loweredArguments).map fun entry =>
            .sequence .skip
              (.call none
                (.variable header.setterIdentifier
                  (EmitC.PartialApplicationHeaderClight.setterFunctionType clightContext))
                [targetClight, emittedNatLiteralClightExpr clightContext entry.1.2, entry.2]),
          state) :=
  lowerClosureSetEntries compatibility header
    (ClosureSetArgumentsLowering.of_forall targetLowering argumentsLowering)
    (by rw [List.map_fst_zip (by simpa using length)]; exact emission)

/--
One run of a lowered setter statement `lean_closure_set(target, index, argument);` from
`initialMemory` to `finalMemory`: the resolved `lean_closure_set`, the target, the index literal
and the argument evaluated and converted to its parameter types, and its external call.
-/
structure PapSetterExecution
    {model : ClightSemantics.Model}
    {runtimeHeader : Program.HeaderBoundary}
    {clightContext : ToClight.Context}
    (header :
      EmitC.PartialApplicationHeaderClight.HeaderBoundaryCertificate clightContext
        runtimeHeader)
    (targetClight : Clight.Expr)
    (index : Nat)
    (argumentClight : Clight.Expr)
    (targetLocals : ClightSemantics.LocalEnvironment model)
    (targetTemps : ClightSemantics.TempEnvironment model)
    (initialMemory finalMemory : model.Memory) : Type where
  target :
    PartialApplicationSetterExecution.ResolvedTarget model targetLocals targetTemps
      initialMemory clightContext header
  argumentValues : List model.Value
  arguments :
    ClightSemantics.EvalExprList model targetLocals targetTemps initialMemory
      [targetClight, emittedNatLiteralClightExpr clightContext index, argumentClight]
      (EmitC.RuntimeHeaderClight.objectSetParameters clightContext) argumentValues
  trace : model.Trace
  resultValue : model.Value
  externalCall :
    model.externalCall
      (ToClight.externalFunction clightContext
        EmitC.PartialApplicationHeaderClight.setterName
        (ToClight.externalSignature
          (EmitC.RuntimeHeaderClight.objectSetParameters clightContext) .void
          Clight.defaultCallingConvention))
      argumentValues initialMemory trace resultValue finalMemory

/--
The run of `execution`, after a statement `first` that runs from `firstTemps` and `firstMemory` to
the temporaries `targetTemps` and the memory `initialMemory` of `execution`, takes the sequence of
`first` and the call of the header's `lean_closure_set` (the lowered setter statement of
`lowerClosureSetEntry` when `first` is the setup of its argument) to `skip`, with the trace of the
setter call after those of `first`, the temporaries `targetTemps` and the final memory
`finalMemory`.
-/
theorem PapSetterExecution.steps
    {model : ClightSemantics.Model}
    {runtimeHeader : Program.HeaderBoundary}
    {clightContext : ToClight.Context}
    {header :
      EmitC.PartialApplicationHeaderClight.HeaderBoundaryCertificate clightContext
        runtimeHeader}
    {targetClight : Clight.Expr}
    {index : Nat}
    {argumentClight : Clight.Expr}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {initialMemory finalMemory : model.Memory}
    (execution :
      PapSetterExecution header targetClight index argumentClight targetLocals targetTemps
        initialMemory finalMemory)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (caller : Clight.Function)
    (continuation : ClightSemantics.Continuation model)
    {first : Clight.Statement}
    {firstTemps : ClightSemantics.TempEnvironment model}
    {firstMemory : model.Memory}
    {firstTraces : List model.Trace}
    (firstSteps :
      ClightSemantics.Steps model functionEntry
        (.executing caller first
          (.sequence
            (.call none
                (.variable header.setterIdentifier
                  (EmitC.PartialApplicationHeaderClight.setterFunctionType clightContext))
                [targetClight, emittedNatLiteralClightExpr clightContext index, argumentClight])
            continuation)
          targetLocals firstTemps firstMemory)
        firstTraces
        (.executing caller .skip
          (.sequence
            (.call none
                (.variable header.setterIdentifier
                  (EmitC.PartialApplicationHeaderClight.setterFunctionType clightContext))
                [targetClight, emittedNatLiteralClightExpr clightContext index, argumentClight])
            continuation)
          targetLocals targetTemps initialMemory)) :
    ClightSemantics.Steps model functionEntry
      (.executing caller
        (.sequence first
          (.call none
                (.variable header.setterIdentifier
                  (EmitC.PartialApplicationHeaderClight.setterFunctionType clightContext))
                [targetClight, emittedNatLiteralClightExpr clightContext index, argumentClight]))
        continuation targetLocals firstTemps firstMemory)
      (model.emptyTrace :: firstTraces ++
        [model.emptyTrace, model.emptyTrace, execution.trace, model.emptyTrace])
      (.executing caller .skip continuation targetLocals targetTemps finalMemory) := by
  have findFunction :
      model.findFunction execution.target.target.functionValue =
        some
          (.external
            (ToClight.externalFunction clightContext
              EmitC.PartialApplicationHeaderClight.setterName
              (ToClight.externalSignature
                (EmitC.RuntimeHeaderClight.objectSetParameters clightContext) .void
                Clight.defaultCallingConvention))
            (EmitC.RuntimeHeaderClight.objectSetParameters clightContext) .void
            Clight.defaultCallingConvention) := by
    rw [execution.target.target.findFunction, execution.target.calledFunction_eq]
    rfl
  have evaluateFunction :
      ClightSemantics.EvalExpr model targetLocals targetTemps initialMemory
        (.variable header.setterIdentifier
          (EmitC.PartialApplicationHeaderClight.setterFunctionType clightContext))
        execution.target.target.functionValue :=
    execution.target.target.evaluateFunction
  have call :
      ClightSemantics.Steps model functionEntry
        (.executing caller
          (.call none
                (.variable header.setterIdentifier
                  (EmitC.PartialApplicationHeaderClight.setterFunctionType clightContext))
                [targetClight, emittedNatLiteralClightExpr clightContext index, argumentClight])
          continuation targetLocals targetTemps initialMemory)
        [model.emptyTrace, execution.trace, model.emptyTrace]
        (.executing caller .skip continuation targetLocals targetTemps finalMemory) := by
    clight_steps [execution.target.target.classify, evaluateFunction,
      execution.arguments, findFunction, execution.externalCall]
  exact ClightSemantics.Steps.sequence_then caller first _ continuation targetLocals targetLocals
    firstTemps targetTemps firstMemory initialMemory firstTraces _ _ firstSteps call

/--
`PapSetterRuns header targetClight setupOf functionEntry targetLocals lowered initialTemps
initialMemory finalTemps finalMemory`: the lowered setter statements of the entries `lowered` (a
surface argument with its index, and the lowered argument) run one after another from
`initialTemps` and `initialMemory` to `finalTemps` and `finalMemory`: for each entry, its setup
`setupOf entry` runs (in every caller, under every continuation), and then its setter call by a
`PapSetterExecution` from the temporaries and the memory after that setup.
-/
inductive PapSetterRuns
    {model : ClightSemantics.Model}
    {runtimeHeader : Program.HeaderBoundary}
    {clightContext : ToClight.Context}
    (header :
      EmitC.PartialApplicationHeaderClight.HeaderBoundaryCertificate clightContext
        runtimeHeader)
    (targetClight : Clight.Expr)
    (setupOf : (Surface.Expr × Nat) × Clight.Expr → List Clight.Statement)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (targetLocals : ClightSemantics.LocalEnvironment model) :
    List ((Surface.Expr × Nat) × Clight.Expr) → ClightSemantics.TempEnvironment model →
      model.Memory → ClightSemantics.TempEnvironment model → model.Memory → Type
  | nil (temps : ClightSemantics.TempEnvironment model) (memory : model.Memory) :
      PapSetterRuns header targetClight setupOf functionEntry targetLocals [] temps memory temps
        memory
  | cons {entry : (Surface.Expr × Nat) × Clight.Expr}
      {entries : List ((Surface.Expr × Nat) × Clight.Expr)}
      {temps setupTemps finalTemps : ClightSemantics.TempEnvironment model}
      {memory setupMemory stored finalMemory : model.Memory}
      (setup :
        ∀ (caller : Clight.Function) (continuation : ClightSemantics.Continuation model),
          ∃ traces,
            ClightSemantics.Steps model functionEntry
              (.executing caller (Clight.Statement.makeSeq (setupOf entry)) continuation
                targetLocals temps memory)
              traces
              (.executing caller .skip continuation targetLocals setupTemps setupMemory))
      (execution :
        PapSetterExecution header targetClight entry.1.2 entry.2 targetLocals setupTemps
          setupMemory stored)
      (rest :
        PapSetterRuns header targetClight setupOf functionEntry targetLocals entries setupTemps
          stored finalTemps finalMemory) :
      PapSetterRuns header targetClight setupOf functionEntry targetLocals (entry :: entries)
        temps memory finalTemps finalMemory

/--
The runs `runs` take the source sequence of the lowered setter statements of `lowered`, each the
setup of its entry followed by its setter call, followed by any statements `rest`, to the source
sequence of `rest`, ending in `finalTemps` and `finalMemory` with unchanged locals.
-/
theorem PapSetterRuns.steps_append
    {model : ClightSemantics.Model}
    {runtimeHeader : Program.HeaderBoundary}
    {clightContext : ToClight.Context}
    {header :
      EmitC.PartialApplicationHeaderClight.HeaderBoundaryCertificate clightContext
        runtimeHeader}
    {targetClight : Clight.Expr}
    {setupOf : (Surface.Expr × Nat) × Clight.Expr → List Clight.Statement}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {lowered : List ((Surface.Expr × Nat) × Clight.Expr)}
    {initialTemps finalTemps : ClightSemantics.TempEnvironment model}
    {initialMemory finalMemory : model.Memory}
    (runs :
      PapSetterRuns header targetClight setupOf functionEntry targetLocals lowered initialTemps
        initialMemory finalTemps finalMemory)
    (rest : List Clight.Statement)
    (caller : Clight.Function)
    (continuation : ClightSemantics.Continuation model) :
    ∃ traces,
      ClightSemantics.Steps model functionEntry
        (.executing caller
          (Clight.Statement.sourceSeq
            ((lowered.map fun entry =>
              .sequence (Clight.Statement.makeSeq (setupOf entry))
                (.call none
                  (.variable header.setterIdentifier
                    (EmitC.PartialApplicationHeaderClight.setterFunctionType clightContext))
                  [targetClight, emittedNatLiteralClightExpr clightContext entry.1.2,
                    entry.2])) ++ rest))
          continuation targetLocals initialTemps initialMemory)
        traces
        (.executing caller (Clight.Statement.sourceSeq rest) continuation targetLocals
          finalTemps finalMemory) := by
  induction runs with
  | nil temps memory => exact ⟨[], .refl _⟩
  | @cons entry entries temps setupTemps finalTemps memory setupMemory stored finalMemory setup
      execution tail ih =>
      obtain ⟨traces, tailSteps⟩ := ih
      exact ⟨_, ClightSemantics.Steps.sourceSeq_head caller _ _ continuation targetLocals
        temps memory _ _ (by simp)
        ((execution.steps functionEntry caller _ (setup caller _).choose_spec).trans
          ((ClightSemantics.Steps.skip_afterSourceSeq caller _ continuation targetLocals
            setupTemps stored).trans tailSteps))⟩

end LeanCodegen.EmitC.Simulation
