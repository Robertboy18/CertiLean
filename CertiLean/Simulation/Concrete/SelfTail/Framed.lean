/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Call.Entries
public import CertiLean.Simulation.Concrete.SelfTail.Closed

/-!
# The framed closed self tail recursion of a generated function

A self tail recursive declaration called from another declaration of its module is a
`ModuleCallee`: its body needs a framed located simulation (`FramedLocatedRecursive`), whose
return states preserve the blocks the caller reserves. This module gives the framed body and the
module callee of a self tail recursive declaration, in any module in which the declaration is the
only one with its name:

* The framed restart of a self tail call is `SelfTailRestart` at the root frame
  `⟨reserved, rootMemory, returnType⟩`, and its framed located step is
  `LocatedRecursiveWith.selfTailLet` (`SelfTail/Let.lean`) at that frame.
* `SelfTailCallee.FramedBody` is the framed located body under framed restarts, over any
  primitives: `BodyAt` (`SelfTail/Closed.lean`) at every root frame with the declaration's result
  type.
* `SelfTailCallee.FramedBodyWith` is the framed body under the refinement of the calls of its
  own name as well (`BodyWith`), so its calls of its own name need not be tail calls;
  `BodyAt.bodyWith` makes every `BodyAt` one.
* `SelfTailCallee.clightCallRun_of_startRuns`: a call whose runs from `_start` hold at every
  root frame is a `ClightCallRun` of the lowered function from the entries of the non-`void`
  parameters.
* `SelfTailCallee.startRunsWith`: every closed call of the module runs from `_start` at every
  root frame with the declaration's result type, by induction on the closed calls, the calls of
  its own name refining by `clightCallRun_of_startRuns` at the induction hypothesis.
* `SelfTailCallee.moduleCallee`: the declaration as a `ModuleCallee` of its module. The
  frame-generic `SelfTailCallee.restart` of `SelfTail/Closed.lean` and `startRunsWith`, at the
  root frame of the call, prove its framed restarts.
* `SelfTailCallee.moduleCalleeOfLocated`: the same from a framed body under the refinement of
  every call, given that the closed calls of the other names of the module refine; the
  refinement splits at the declaration's name (`CallsRefine.ofSplit`).
-/

@[expose] public section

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

namespace SelfTailCallee

variable {program : CheckedProgram} {runtime : Runtime.Interface}

/--
The framed located body of `f` over the primitives `primitives`: the body at every root frame
`⟨reserved, rootMemory, f.callee.declaration.type⟩` (`BodyAt`). For every call relation `calls`,
if every self tail call restarts at `_start` (`SelfTailRestart` at that frame, under every Clight
tail), the body is a framed located recursive simulation over the primitives whose calls are
`calls`, at every root, in every continuation, with the returned values at the declaration's
result type.
-/
abbrev FramedBody (f : SelfTailCallee program runtime)
    (primitives : CertiLean.Runtime.Primitives) : Prop :=
  ∀ {reserved : Block → Prop} {rootMemory : Memory.State},
    f.BodyAt (some ⟨reserved, rootMemory, f.callee.declaration.type⟩) primitives

/-- The calls of `calls` of the name `name`. -/
abbrev callsOf (name : Name)
    (calls : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) :
    Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop :=
  fun other arguments state finalState result =>
    other = name ∧ calls other arguments state finalState result

/-- The calls of `calls` of the names other than `name`. -/
abbrev callsExcept (name : Name)
    (calls : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) :
    Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop :=
  fun other arguments state finalState result =>
    other ≠ name ∧ calls other arguments state finalState result

/--
The located body of `f` at the root frame `frame` and the projection identifiers `projectionIds`
in the module `P`, under the refinement of its own calls: for every call relation `calls`
contained in the closed calls of `P` whose calls of `f`'s name refine over `functions` both from
all the arguments and from the arguments of the C parameters (`BothRun` of `callsOf`), if every
self tail call restarts at `_start` at every continuation (`SelfTailRestart frame`), the body is
a located recursive simulation at `frame` over the primitives whose calls are `calls`, with the
result relation of `frame`. The calls of `f`'s name in the body need not be tail calls: the
refinement of those calls is a premise. A body that calls only itself, in tail position, is one
(`BodyAt.bodyWith`).
-/
def BodyWith (f : SelfTailCallee program runtime) (frame : Option RootFrame)
    (primitives : CertiLean.Runtime.Primitives)
    (projectionIds : ProjectionHeaderClight.Identifiers) (P : List (Decl .impure))
    (functions : Name → Option Clight.Function) : Prop :=
  ∀ {calls : Source.CallRel (CertiLean.Runtime.model primitives)}
    {continuation : ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceResult : ExecResult (CertiLean.Runtime.model { primitives with call := calls })},
    (∀ name arguments state finalState result, calls name arguments state finalState result →
      Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
        Source.Model.enter Source.Model.leave name arguments state finalState result) →
    CallsRefineWith (BothRun (ClightCallRun program runtime projectionIds) P) P functions
      (callsOf f.callee.declaration.name calls) →
    (∀ restartContinuation argumentArray resultId,
      SelfTailRestart frame { primitives with call := calls } projectionIds targetLocals
        rootAllocation (f.placement restartContinuation) argumentArray resultId) →
    LocatedRecursiveWith frame none program runtime { primitives with call := calls } projectionIds
      f.callee.directContext f.callee.lowered continuation continuation targetLocals rootAllocation
      JoinEnv.empty sourceResult
      (RootFrame.resultRelation frame
        (ResultRelation program runtime { primitives with call := calls } projectionIds
          continuation.callContinuation targetLocals rootAllocation))
      f.callee.code

/-- A body under the restarts of its self tail calls alone (`BodyAt`) is a body under the
refinement of its own calls (`BodyWith`), at all projection identifiers, in every module. -/
theorem BodyAt.bodyWith {f : SelfTailCallee program runtime} {frame : Option RootFrame}
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function} (body : f.BodyAt frame primitives) :
    f.BodyWith frame primitives projectionIds P functions :=
  fun _ _ restart => body (restart _)

/-- The framed body of `f` in the module `P` under the refinement of its own calls: `BodyWith` at
every root frame `⟨reserved, rootMemory, f.callee.declaration.type⟩`. -/
abbrev FramedBodyWith (f : SelfTailCallee program runtime)
    (primitives : CertiLean.Runtime.Primitives)
    (projectionIds : ProjectionHeaderClight.Identifiers) (P : List (Decl .impure))
    (functions : Name → Option Clight.Function) : Prop :=
  ∀ {reserved : Block → Prop} {rootMemory : Memory.State},
    f.BodyWith (some ⟨reserved, rootMemory, f.callee.declaration.type⟩) primitives projectionIds
      P functions

/-- The lowered body of `f` is the `_start` label over the statements under it. -/
theorem function_body (f : SelfTailCallee program runtime) :
    f.callee.lowered.function.body =
      .label f.callee.placement.entryLabel
        (Clight.Statement.sourceSeq f.callee.placement.bodyStatements) := by
  have outerLowering := f.callee.placement.outerBeforeLowering
  rw [f.callee.outerEmpty, ToClight.lowerStatements] at outerLowering
  have outerResult :=
    Except.ok.inj
      (show Except.ok ([], f.callee.placement.parameterState) = _ from outerLowering)
  have clightOuter_eq : f.callee.placement.clightOuterBefore = [] :=
    (congrArg Prod.fst outerResult).symm
  rw [lowerFunction_generatedStart_body f.callee.placement.definitionBody
      f.callee.placement.parametersLowering f.callee.placement.entryIdentifier
      f.callee.placement.outerBeforeLowering f.callee.placement.bodyLowering
      f.callee.placement.functionLowering,
    clightOuter_eq, List.nil_append, Clight.Statement.sourceSeq_singleton]

/--
**A call of `f` from its runs under `_start`.** When a call of `f`'s name from `state` to
`finalState` with result `result` runs from `_start` at every root frame with the declaration's
result type (`StartRuns` at `some ⟨reserved, rootMemory, f.callee.declaration.type⟩`), and the
arguments have the parameter types, the Clight function of `f` refines the call from the
arguments of its C parameters, the entries of the non-`void` parameters (`ClightCallRun` from
`nonvoidEntries`): the function entry binds the parameters, the body runs under `_start` with
`stop`, and the return reaches the caller's frame.
-/
theorem clightCallRun_of_startRuns (f : SelfTailCallee program runtime)
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {arguments : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (runs :
      ∀ (reserved : Block → Prop) (rootMemory : Memory.State),
        f.StartRuns (some ⟨reserved, rootMemory, f.callee.declaration.type⟩) primitives
          projectionIds f.callee.declaration.name arguments state finalState result)
    (typed : ParametersTyped f.callee.declaration.params.toList arguments) :
    ClightCallRun program runtime projectionIds f.callee.lowered.function
      (GeneratedValueType · f.callee.declaration.type)
      (nonvoidEntries f.callee.declaration.params.toList arguments) state finalState result := by
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary relation reservedValid related casted
  have length_eq :
      f.callee.lowered.function.parameters.length = argumentValues.length := by
    simpa using casted.length_eq
  obtain ⟨entryLocals, entryTemps, entryMemory, entry⟩ :=
    Laws.functionEntry_nonempty program runtime f.callee.lowered.function argumentValues memory
      f.callee.namesNodup f.callee.parametersByValue length_eq
  obtain ⟨preservation, fresh⟩ := functionEntry1_frame entry
  obtain ⟨entryState, bound⟩ :=
    typed.bindParams_exists (primitives := primitives) (Source.Model.enter state)
  obtain ⟨entryHeap, entryNext⟩ := CertiLean.Runtime.State.heap_next_of_bindParams bound
  obtain ⟨entryAllocation, entryExtension, -, later⟩ :=
    (relation.reserveFrontier.ofSameHeap entryHeap entryNext).preserveTarget preservation
  have stateRelation :
      GeneratedFunctionStateRelation projectionIds program.composites entryLocals
        entryAllocation entryState entryMemory :=
    { runtime :=
        { later with
          avoidsReserved := fun address below owned =>
            later.avoidsReserved address below (fresh owned) }
      callerLocals := Memory.functionEntry_localAllocationInvariant program runtime entry }
  have parametersCasted :
      ArgumentsCasted program runtime memory (f.callee.origins.clightParameters.map Prod.snd)
        argumentValues := by
    rw [← f.callee.parameters_eq]
    exact casted
  obtain ⟨reads⟩ :=
    ScopedCapturedReadBoundary.nonempty_of_bindParams (targetTemps := entryTemps)
      (memory := entryMemory) f.callee.parametersNodup f.callee.origins bound
      (related.transport entryExtension) parametersCasted
      (by
        rw [← f.callee.parameters_eq]
        exact f.callee.parametersByValue)
      (fun member readback =>
        entry.parameterDereference (Laws.assignmentSeparation program runtime)
          (Laws.functionEntryLocalBlocksInjective program runtime entry)
          (by rw [f.callee.parameters_eq]; exact member) readback)
  have localEntry :
      JumpLocalEntry (clightModel program runtime) LP64ClightContext.context
        f.callee.directContext f.callee.lowered.function f.startState entryLocals :=
    { loweringIdentifiers := f.callee.loweringIdentifiers
      localNamesInjective := f.callee.localNamesInjective
      localBlocksInjective := Laws.functionEntryLocalBlocksInjective program runtime entry
      functionAllocation :=
        ⟨allocator program runtime, argumentValues, memory, entryTemps, entryMemory, entry⟩ }
  have sourceTyped : SourceStateTyped f.callee.directContext entryState :=
    SourceStateTyped.of_bindParams f.callee.parameterTypes typed
      (SourceStateTyped.enter _ state) bound
  have premises :
      RootFrame.Premises (program := program) (runtime := runtime)
        (some ⟨reserved, memory, f.callee.declaration.type⟩) entryLocals entryAllocation :=
    ⟨reservedValid,
      relation.avoidsReserved_of_extends reservedValid entryExtension,
      by
        rw [relation.targetNext_eq]
        exact BlockEmbedding.Extends.targetBound entryExtension,
      fun lookup isReserved =>
        Nat.lt_irrefl _
          (Nat.lt_of_lt_of_le (reservedValid _ isReserved) (fresh ⟨_, _, lookup⟩))⟩
  obtain ⟨traces, targetValue, finalMemory, steps, ⟨finalAllocation, extension, final,
      valueRelated⟩, kept, resultTyped⟩ :=
    runs reserved memory rfl .stop entryLocals entryTemps entryAllocation entryAllocation
      entryMemory entryState bound stateRelation reads localEntry sourceTyped
      (BlockAllocation.Extends.refl _) premises
      (preservation.preservesReservedBlocks reservedValid)
  simp only [ClightSemantics.Continuation.callContinuation] at steps
  have bodySteps :
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.executing f.callee.lowered.function f.callee.lowered.function.body .stop entryLocals
          entryTemps entryMemory)
        ((clightModel program runtime).emptyTrace :: traces)
        (.returning targetValue .stop finalMemory) := by
    rw [f.function_body]
    exact (ClightSemantics.Steps.single .label).trans steps
  have callerExtension : allocation.Extends finalAllocation := entryExtension.trans extension
  exact
    ⟨targetValue, finalMemory, finalAllocation, _,
      (ClightSemantics.Steps.internal_function f.callee.lowered.function argumentValues .stop
          memory entryMemory entryLocals entryTemps _ _ entry bodySteps).callReturn
        (some temporary) caller callerLocals callerTemps continuation,
      callerExtension, kept,
      { final with
        avoidsReserved := relation.avoidsReserved_of_extends reservedValid callerExtension },
      valueRelated, resultTyped⟩


/--
**The calls of `f`'s name refine in both forms from their runs under `_start`.** In a module `P`
in which `f`'s declaration is the only declaration with its name (`unique`), over primitives that
make no call of that name (`primitiveCalls`), with a map `functions` that sends the name to `f`'s
lowered function (`mapped`): the calls of `f`'s name of a call relation `calls` contained in the
closed calls of `P` (`closedCalls`) that run from `_start` at every root frame with the
declaration's result type (`runs`) refine from the arguments of the C parameters
(`clightCallRun_of_startRuns`) and so from all the arguments (`ClightCallRun.allArguments`), in
every module and for every parameter list, `void` parameters included.
-/
theorem ownCallsRefine (f : SelfTailCallee program runtime)
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    (primitiveCalls :
      ∀ arguments state finalState result,
        ¬ primitives.call f.callee.declaration.name arguments state finalState result)
    (unique : ∀ d ∈ P, d.name = f.callee.declaration.name → d = f.callee.declaration)
    (mapped : functions f.callee.declaration.name = some f.callee.lowered.function)
    {calls : Source.CallRel (CertiLean.Runtime.model primitives)}
    (closedCalls :
      ∀ name arguments state finalState result, calls name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
          Source.Model.enter Source.Model.leave name arguments state finalState result)
    (runs :
      ∀ name arguments state finalState result, calls name arguments state finalState result →
        ∀ (reserved : Block → Prop) (rootMemory : Memory.State),
          f.StartRuns (some ⟨reserved, rootMemory, f.callee.declaration.type⟩) primitives
            projectionIds name arguments state finalState result) :
    CallsRefineWith (BothRun (ClightCallRun program runtime projectionIds) P) P functions
      (callsOf f.callee.declaration.name calls) := by
  intro _ _ _ _ _ ⟨argumentsTyped, named, call⟩
  subst named
  rcases Source.closedCall_cases (closedCalls _ _ _ _ _ call) with
    primitive | ⟨d, dMember, dNamed, _, _, _, _, bound, _, final_eq⟩
  · exact (primitiveCalls _ _ _ _ primitive).elim
  · obtain rfl := unique d dMember dNamed
    subst final_eq
    intro function lookup
    rw [mapped] at lookup
    cases lookup
    have ran := f.clightCallRun_of_startRuns (runs _ _ _ _ _ call) (argumentsTyped _ dMember rfl)
    exact ⟨fun _ => rfl,
      BothRun.mono
        ⟨ClightCallRun.allArguments (bindParams_length_eq_of_some bound)
            f.callee.parameters_length ran,
          .inl ⟨_, dMember, rfl, ran⟩⟩
        fun resultTyped _ => ⟨_, dMember, rfl, resultTyped⟩⟩

/--
**Every closed call of a module runs `f` from `_start`, under the refinement of its own calls**,
at every root frame with the declaration's result type. In a module `P` in which `f`'s
declaration is the only declaration with its name (`unique`), over primitives that make no call
of that name (`primitiveCalls`), with a map `functions` that sends the name to `f`'s lowered
function (`mapped`), when the framed body of `f` holds under the refinement of its own calls
(`FramedBodyWith`), every closed call of `P` is in `f.StartRuns` at every such frame:
`startRunsOn` at the set of those frames, where the calls of `f`'s name under a run of the body
refine by `clightCallRun_of_startRuns` at the induction hypothesis, and its self tail calls
restart by `restart`.
-/
theorem startRunsWith (f : SelfTailCallee program runtime)
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    (body : f.FramedBodyWith primitives projectionIds P functions)
    (primitiveCalls :
      ∀ arguments state finalState result,
        ¬ primitives.call f.callee.declaration.name arguments state finalState result)
    (unique : ∀ d ∈ P, d.name = f.callee.declaration.name → d = f.callee.declaration)
    (mapped : functions f.callee.declaration.name = some f.callee.lowered.function)
    {name : Name} {arguments : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (closed :
      Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
        Source.Model.enter Source.Model.leave name arguments state finalState result) :
    ∀ (reserved : Block → Prop) (rootMemory : Memory.State),
      f.StartRuns (some ⟨reserved, rootMemory, f.callee.declaration.type⟩) primitives
        projectionIds name arguments state finalState result :=
  fun reserved rootMemory =>
    f.startRunsOn
      (frames := fun frame =>
        ∃ (reserved : Block → Prop) (rootMemory : Memory.State),
          frame = some ⟨reserved, rootMemory, f.callee.declaration.type⟩)
      (fun closedCalls runs _ ⟨frameReserved, frameMemory, same⟩ => by
        subst same
        exact body closedCalls
          (f.ownCallsRefine primitiveCalls unique mapped closedCalls
            fun _ _ _ _ _ call reserved rootMemory =>
              runs _ _ _ _ _ call _ ⟨reserved, rootMemory, rfl⟩)
          fun _ argumentArray resultId =>
            f.restart
              (fun _ _ _ _ _ call => runs _ _ _ _ _ call _ ⟨frameReserved, frameMemory, rfl⟩)
              argumentArray resultId)
      primitiveCalls unique closed _ ⟨reserved, rootMemory, rfl⟩

/--
**A self tail recursive declaration as a declaration of its module.** In a module `P` in which
`f`'s declaration is the only declaration with its name, over primitives that make no call of
that name, with a map `functions` that sends the name to `f`'s lowered function, the framed body
of `f` under the refinement of its own calls (`FramedBodyWith`) makes it a `ModuleCallee`: a call
relation contained in the closed calls of `P` has its calls in `f.StartRuns` at every root frame
with the declaration's result type (`startRunsWith`), which give the refinement of the calls of
`f`'s name in both forms (`ownCallsRefine`) and the framed restarts of the body (`restart`).
-/
def moduleCallee (f : SelfTailCallee program runtime)
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    (framedBody : f.FramedBodyWith primitives projectionIds P functions)
    (primitiveCalls :
      ∀ arguments state finalState result,
        ¬ primitives.call f.callee.declaration.name arguments state finalState result)
    (unique : ∀ d ∈ P, d.name = f.callee.declaration.name → d = f.callee.declaration)
    (mapped : functions f.callee.declaration.name = some f.callee.lowered.function) :
    ModuleCallee program runtime projectionIds P primitives functions f.callee.declaration where
  callee := f.callee
  declaration_eq := rfl
  functionLookup := mapped
  recursive _ closed _ _ _ reserved rootMemory _ _ :=
    framedBody closed
      (f.ownCallsRefine primitiveCalls unique mapped closed fun _ _ _ _ _ call =>
        f.startRunsWith framedBody primitiveCalls unique mapped (closed _ _ _ _ _ call))
      fun _ argumentArray resultId =>
        f.restart
          (fun _ _ _ _ _ call =>
            f.startRunsWith framedBody primitiveCalls unique mapped (closed _ _ _ _ _ call)
              reserved rootMemory)
          argumentArray resultId

end SelfTailCallee

/-- Calls refine at a run predicate `run` (`CallsRefine` at `ClightCallRun`, `CallsRefineEntries`
at `EntriesRun`, ...) if their calls of one name refine at `run` (`SelfTailCallee.callsOf`) and
their calls of the other names refine at `run` (`SelfTailCallee.callsExcept`). -/
theorem CallsRefine.ofSplit
    {run :
      Name → Clight.Function → (CertiLean.Runtime.Value → Prop) →
        List CertiLean.Runtime.Value → CertiLean.Runtime.State → CertiLean.Runtime.State →
          CertiLean.Runtime.Value → Prop}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function} {name : Name}
    {calls : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (own : CallsRefineWith run P functions (SelfTailCallee.callsOf name calls))
    (rest : CallsRefineWith run P functions (SelfTailCallee.callsExcept name calls)) :
    CallsRefineWith run P functions calls := by
  intro other arguments state finalState result call
  by_cases same : other = name
  · exact own other arguments state finalState result ⟨call.1, same, call.2⟩
  · exact rest other arguments state finalState result ⟨call.1, same, call.2⟩

namespace SelfTailCallee

variable {program : CheckedProgram} {runtime : Runtime.Interface}

/--
**A self tail recursive declaration as a declaration of its module, from its body under the
refinement of every call.** As `moduleCallee`, but the framed located body of `f` may use the
refinement of every call of its call relation, not only of its own calls, if the closed calls of
`P` of the names other than `f`'s refine (`others`): inside the knot, the calls of `f`'s name
refine by the induction and the other calls by `others` (`CallsRefine.ofSplit`).
-/
def moduleCalleeOfLocated (f : SelfTailCallee program runtime)
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    (located :
      ∀ {reserved : Block → Prop} {rootMemory : Memory.State}
        {calls : Source.CallRel (CertiLean.Runtime.model primitives)}
        {continuation : ClightSemantics.Continuation (clightModel program runtime)}
        {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
        {rootAllocation : BlockAllocation}
        {sourceResult : ExecResult (CertiLean.Runtime.model { primitives with call := calls })},
        (∀ name arguments state finalState result, calls name arguments state finalState result →
          Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
            Source.Model.enter Source.Model.leave name arguments state finalState result) →
        CallsRefine program runtime projectionIds P functions calls →
        (∀ restartContinuation argumentArray resultId,
          SelfTailRestart (some ⟨reserved, rootMemory, f.callee.declaration.type⟩)
            { primitives with call := calls } projectionIds targetLocals rootAllocation
            (f.placement restartContinuation) argumentArray resultId) →
        LocatedRecursiveWith (some ⟨reserved, rootMemory, f.callee.declaration.type⟩) none
          program runtime { primitives with call := calls } projectionIds f.callee.directContext
          f.callee.lowered continuation continuation targetLocals rootAllocation JoinEnv.empty
          sourceResult
          (RootFrame.resultRelation (some ⟨reserved, rootMemory, f.callee.declaration.type⟩)
            (ResultRelation program runtime { primitives with call := calls } projectionIds
              continuation.callContinuation targetLocals rootAllocation))
          f.callee.code)
    (others : CallsRefine program runtime projectionIds P functions
      (callsExcept f.callee.declaration.name fun name arguments state finalState result =>
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
          Source.Model.enter Source.Model.leave name arguments state finalState result))
    (primitiveCalls :
      ∀ arguments state finalState result,
        ¬ primitives.call f.callee.declaration.name arguments state finalState result)
    (unique : ∀ d ∈ P, d.name = f.callee.declaration.name → d = f.callee.declaration)
    (mapped : functions f.callee.declaration.name = some f.callee.lowered.function) :
    ModuleCallee program runtime projectionIds P primitives functions f.callee.declaration :=
  f.moduleCallee
    (fun closed own restarts =>
      located closed
        (CallsRefine.ofSplit (own.imp fun _ _ _ _ _ _ _ ran => ran.1)
          (others.mono fun _ _ _ _ _ call => ⟨call.1, closed _ _ _ _ _ call.2⟩))
        restarts)
    primitiveCalls unique mapped

end SelfTailCallee

end CertiLean.CompCert.V318.Concrete.Runtime
