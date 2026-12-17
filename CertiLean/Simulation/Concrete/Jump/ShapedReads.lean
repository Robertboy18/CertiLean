/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.Contract.JoinedCall
import CertiLean.Simulation.Concrete.Jump.ShapedCallsRun

/-!
# Bodies with join points, object `cases`, calls and field reads under an entry premise

* `JoinDataStep.premisedStep`: the step of every projection and unbox `let` (`JoinDataStep`)
  under every nonempty list of entry premises that survive the `let` assignments
  (`KeepsLetAssign`), in the form of the `stepRecursive` premise of
  `JoinBodyReady.premisedRecursive`, at every invariant, result relation, Clight tail and lexical
  root: `LocatedRecursiveWith.letCall` with `LocatedEntryRelation.projectionLetSimulation` or
  `LocatedEntryRelation.unboxLetSimulation`.
* `StepPrefix` and `StepPrefix.recursive`: a prefix of `let`s with a step predicate that keep an
  invariant, and the simulation of the body from that of the rest and one step simulation per
  `let`, for every invariant, step predicate and list of entry premises.
* `JoinedCallee.shapedCallRunAt`: a callee whose body is a prefix `StepPrefix` before a join body
  that `JoinBodyReady.checkWith` accepts at the heap-shape tests of `shapes`, with the call `let`s
  of the module, no leaf and a `let` check whose `let`s are calls (`JoinCallStep`, ordinary or
  extern), projections and unboxes (`JoinDataStep`) or `let`s of a class with its own step, at
  every runtime with the object-tag layer, has the `ClightCallRunBetween pre good` of its lowered
  function, for every entry premise `good` with the laws of the join route (`JoinLaws`) and every
  caller premise `pre` that implies `good` and the premises `extra` of the prefix:
  `StepPrefix.recursive` under `good :: extra`, then `JoinBodyReady.premisedRecursive` at the
  invariant `HeapInvariant shapes` and the entry premise `good`, with the object `cases` step
  `ObjectCasesPremised.of_objectTag`. At the empty prefix it is the `ClightCallRunAt good`.
* `JoinedCallee.scalarHeapShapedCallRunAt`: its instance at `ScalarHeapReady`
  (`ScalarHeapReady.joinLaws`), whose third class of `let`s is the scalar and `size_t` field reads
  (`ScalarPrefix.readCheck`).
* `JoinedCallee.shapedRefinesAt`: the same callee refines in the model of the closed calls of
  its declaration under every entry premise with `JoinLaws` (`exec_restrict`,
  `Source.closedCall_cases`); `JoinedCallee.scalarHeapShapedRefines` is it at
  `ScalarHeapReady.joinLaws`, as a `ScalarShapedCallRefines` (`ClightCallRunBetween.readyCallRun`).

The `example` gives the premises `closed`, `calls`, `callsShaped` and `letSound` of
`scalarHeapShapedCallRunAt` values at the primitives of the source model, the linked header
externs and the `let` check `ScalarPrefix.readCheck`. All results
hold for every program, runtime, primitive set, call relation, `let` check, shape context and
body (claim level 1).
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
open CertiLean.Simulation.Concrete.Heap

/--
**The step of every projection and unbox `let` under entry premises**, in the form of the
`stepRecursive` premise of `JoinBodyReady.premisedRecursive`: given the emitted names of the
function (`functionNames`), the LP64 literal target of the emitter context (`compatibility`) and
the boxing facts of `primitives` (`boxing`), a `let` with `JoinDataStep` that keeps the invariant
extends the simulation of its continuation under every join environment that extends `env` to the
`let`, at every result relation, Clight tail and lexical root, under every nonempty list
`premises` of entry premises (`nonempty`) that survive the `let` assignments (`keeps`). A
projection runs `LocatedEntryRelation.projectionLetSimulation` and an unbox
`LocatedEntryRelation.unboxLetSimulation`, both through `LocatedRecursiveWith.letCall`. For every
program, body and primitive set.
-/
theorem JoinDataStep.premisedStep
    {reserved : Block → Prop} {rootMemory : Memory.State} {returnType : Expr}
    {invariant : Runtime.State → Prop} {program : CheckedProgram} {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives} {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context} {lowered : ToClight.LoweredFunction}
    {functionContinuation returnContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {root : Option LexicalRoot}
    {premises : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime) (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility : NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (boxing : Runtime.BoxingRefinement primitives)
    (nonempty : premises ≠ [])
    (keeps : ∀ premise ∈ premises, KeepsLetAssign premise) :
    ∀ ⦃declaration : LetDecl .impure⦄, JoinDataStep program projectionIds declaration →
      LetPreserves invariant primitives declaration →
      ∀ ⦃env : JoinEnv⦄ ⦃next : Code .impure⦄
        ⦃executionContinuation : ClightSemantics.Continuation (clightModel program runtime)⦄,
        executionContinuation.callContinuation = returnContinuation →
        ∀ (clightTail : List Clight.Statement),
          (∀ ⦃sourceJoins : JoinEnv⦄, JoinEnv.Extends sourceJoins env →
            ∀ sourceResult : ExecResult (Runtime.model primitives),
              LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some invariant)
                program runtime primitives projectionIds directContext lowered
                functionContinuation executionContinuation targetLocals rootAllocation
                sourceJoins sourceResult resultRelation next clightTail root
                (entryPremises := premises)) →
          ∀ ⦃sourceJoins : JoinEnv⦄, JoinEnv.Extends sourceJoins env →
            ∀ sourceResult : ExecResult (Runtime.model primitives),
              LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some invariant)
                program runtime primitives projectionIds directContext lowered
                functionContinuation executionContinuation targetLocals rootAllocation
                sourceJoins sourceResult resultRelation (.let declaration next) clightTail root
                (entryPremises := premises) := by
  intro declaration step preserves _ _ _ _ _ nextRecursive _ sourceExtends sourceResult
  obtain ⟨_, readyMember⟩ := List.exists_mem_of_ne_nil premises nonempty
  cases step with
  | projection projectionIds_eq certificate composites_eq valueShape objectType =>
      subst projectionIds_eq
      exact LocatedRecursiveWith.letCall readyMember keeps preserves
        (fun located _ sourceTyped sourceExecution nextSimulation =>
          LocatedEntryRelation.projectionLetSimulation certificate composites_eq functionNames
            compatibility valueShape objectType located sourceTyped sourceExecution
            fun outcome _ _ valueStep preservation childLocated childTyped nextExecution =>
              nextSimulation outcome valueStep preservation childLocated childTyped
                nextExecution)
        (nextRecursive sourceExtends sourceResult)
  | unbox projectionIds_eq certificate scalar valueShape declarationType =>
      subst projectionIds_eq
      exact LocatedRecursiveWith.letCall readyMember keeps preserves
        (fun located _ sourceTyped sourceExecution nextSimulation =>
          LocatedEntryRelation.unboxLetSimulation certificate functionNames boxing scalar
            valueShape declarationType located sourceTyped sourceExecution nextSimulation)
        (nextRecursive sourceExtends sourceResult)

/--
`JoinLaws projectionIds good`: the laws of an entry premise `good` (on a world, a source state and
a target memory) that the steps of the join route keep. `good` survives target-only activity that
keeps every existing block (`target`), a jump (`jump`), a `let` run as a call with an assignment
into a local block (`letAssign`), the store of a call's result into its destination local at the
call's outcome (`store`), and the release of the local blocks at a return, for a source state
related at `projectionIds` with those blocks reserved (`release`), and reads the source state only
through its heap (`heap`). `ScalarHeapReady.joinLaws` is an instance.
-/
structure JoinLaws (projectionIds : ProjectionHeaderClight.Identifiers)
    (good : BlockAllocation → Runtime.State → Memory.State → Prop) : Prop where
  /-- `good` survives target-only activity that keeps every existing block. -/
  target : KeepsPreserveTarget good
  /-- `good` survives a jump. -/
  jump : KeepsJump good
  /-- `good` survives a `let` run as a call and an assignment into a local block. -/
  letAssign : KeepsLetAssign good
  /-- `good` reads the source state only through its heap. -/
  heap :
    ∀ {allocation : BlockAllocation} {state later : Runtime.State} {memory : Memory.State},
      good allocation state memory → later.heap = state.heap → good allocation later memory
  /-- `good` survives the store of a call's result into its destination local. -/
  store :
    ∀ {program : CheckedProgram} {runtime : Runtime.Interface}
      {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
      {allocation : BlockAllocation} {sourceState evaluatedState : Runtime.State}
      {memory : Memory.State} {directContext : Direct.Context} {loweringState : ToClight.State}
      {declaration : LetDecl .impure}
      {destination : LetLocal directContext LP64ClightContext.context loweringState declaration}
      {result : Runtime.Value}
      (outcome :
        LetCallOutcome program runtime projectionIds targetLocals allocation sourceState
          evaluatedState memory destination result),
      good outcome.laterAllocation evaluatedState outcome.callMemory →
        good outcome.laterAllocation (evaluatedState.write declaration.fvarId result)
          outcome.finalMemory
  /-- `good` survives the release of the local blocks at a return. -/
  release :
    ∀ {composites : CompositeEnvironment} {locals : ClightSemantics.LocalEnvironmentData Block}
      {allocation : BlockAllocation} {state : Runtime.State} {memory freed : Memory.State},
      AllocationStateRelation projectionIds (LocalBlock locals) allocation state freed →
        memory.freeList (blocksOfLocals composites locals) = some freed →
        good allocation state memory → good allocation state freed

/-- `StepPrefix invariant primitives step code rest`: `code` is `rest` after a prefix of `let`s that
satisfy `step` and keep `invariant` (`LetPreserves`). -/
inductive StepPrefix (invariant : Runtime.State → Prop) (primitives : Runtime.Primitives)
    (step : LetDecl .impure → Prop) : Code .impure → Code .impure → Prop where
  /-- The empty prefix. -/
  | done {code : Code .impure} : StepPrefix invariant primitives step code code
  /-- A `let` with `step` that keeps `invariant` before a prefix. -/
  | cons {declaration : LetDecl .impure} {next rest : Code .impure} :
      step declaration → LetPreserves invariant primitives declaration →
      StepPrefix invariant primitives step next rest →
      StepPrefix invariant primitives step (.let declaration next) rest

/--
**A prefix of `let`s with step simulations.** Let every `let` with `step` that keeps `invariant`
extend the simulation of its continuation under every join environment that extends `env` to the
`let` (`stepRecursive`, the form of the steps `ScalarPrefix.premisedReadStep` and
`JoinDataStep.premisedStep` at one continuation and Clight tail). Along a prefix `StepPrefix` from
`code` to `rest` (`spine`), the simulation of `rest` under every join environment that extends
`env` (`restRecursive`) gives that of `code`, at the same root frame, invariant, continuations,
result relation, Clight tail, lexical root and list of entry premises. Claim level (1), for every
program, body, step predicate and prefix.
-/
theorem StepPrefix.recursive
    {reserved : Block → Prop} {rootMemory : Memory.State} {returnType : Expr}
    {invariant : Runtime.State → Prop} {program : CheckedProgram} {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives} {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context} {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {clightTail : List Clight.Statement} {root : Option LexicalRoot}
    {premises : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    {step : LetDecl .impure → Prop} {env : JoinEnv} {code rest : Code .impure}
    (stepRecursive :
      ∀ ⦃declaration : LetDecl .impure⦄, step declaration →
        LetPreserves invariant primitives declaration → ∀ ⦃next : Code .impure⦄,
          (∀ ⦃sourceJoins : JoinEnv⦄, JoinEnv.Extends sourceJoins env →
            ∀ sourceResult : ExecResult (Runtime.model primitives),
              LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some invariant)
                program runtime primitives projectionIds directContext lowered
                functionContinuation executionContinuation targetLocals rootAllocation
                sourceJoins sourceResult resultRelation next clightTail root
                (entryPremises := premises)) →
          ∀ ⦃sourceJoins : JoinEnv⦄, JoinEnv.Extends sourceJoins env →
            ∀ sourceResult : ExecResult (Runtime.model primitives),
              LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some invariant)
                program runtime primitives projectionIds directContext lowered
                functionContinuation executionContinuation targetLocals rootAllocation
                sourceJoins sourceResult resultRelation (.let declaration next) clightTail root
                (entryPremises := premises))
    (spine : StepPrefix invariant primitives step code rest)
    (restRecursive :
      ∀ ⦃sourceJoins : JoinEnv⦄, JoinEnv.Extends sourceJoins env →
        ∀ sourceResult : ExecResult (Runtime.model primitives),
          LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some invariant)
            program runtime primitives projectionIds directContext lowered
            functionContinuation executionContinuation targetLocals rootAllocation
            sourceJoins sourceResult resultRelation rest clightTail root
            (entryPremises := premises)) :
    ∀ ⦃sourceJoins : JoinEnv⦄, JoinEnv.Extends sourceJoins env →
      ∀ sourceResult : ExecResult (Runtime.model primitives),
        LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some invariant)
          program runtime primitives projectionIds directContext lowered
          functionContinuation executionContinuation targetLocals rootAllocation
          sourceJoins sourceResult resultRelation code clightTail root
          (entryPremises := premises) := by
  induction spine with
  | done => exact restRecursive
  | cons accepted preserves _ nextRecursive =>
      exact stepRecursive accepted preserves (nextRecursive restRecursive)

/--
**The internal call of a callee with a prefix of `let`s before a body with join points, object
`cases`, calls and projections, from a caller premise `pre` to an entry premise `good`.** Let
`callee` be a callee at a runtime with the object-tag layer `layer`, with the program and header
facts of `JoinBodyReady.premisedRecursive` at its lowered function, the root `stop` and the lexical
root of its parameters and body, the emitted names of its function and the concrete boxing steps
(`boxing`). Let `good` have the laws of the join route (`laws`, `JoinLaws`). Let the body of
`callee` be `rest` after a prefix of `let`s with the step predicate `step` that keep
`HeapInvariant shapes` (`spine`, `StepPrefix`), each with a step simulation under the entry
premises `good :: extra` (`stepRecursive`). When `JoinBodyReady.checkWith` accepts `rest` with the
heap-shape tests of `shapes`, no leaf and the `let` check `letCheck` (`checked`), whose accepted
`let`s are calls of `JoinCallStep`, projections and unboxes of `JoinDataStep` or `let`s of a class
`other` with the step `otherStep` in the form of the `stepRecursive` premise of
`JoinBodyReady.premisedRecursive` under `[good]` (`letSound`), every run of the body under the calls
`R` from the binding `entryState` of the parameters in the frame `Source.Model.enter state`, typed
by the body's context and with `HeapInvariant shapes` (`entryFact`), to `result` in `bodyState`
gives the `ClightCallRunBetween pre good` of `callee.lowered.function` from `state` to
`Source.Model.leave state bodyState`, for every caller premise `pre` that implies `good`
(`preGood`) and gives the premises `extra` at the entry (`entryExtra`), and every call relation
`R` in the closed calls of `P` (`closed`) that is shaped (`callsShaped`) and whose typed calls
refine under `good` (`calls`). It is `ClightCallRunBetween.of_joinedRecursive` at `premise :=
good`: `StepPrefix.recursive` runs the prefix under `good :: extra`, and the rest is
`JoinBodyReady.premisedRecursive` at `HeapInvariant shapes` under `[good]`, after
`LocatedRecursiveWith.append_entryPremises`: the object `cases` are
`ObjectCasesPremised.of_objectTag`, the calls `JoinCallStep.stepRecursiveAt`, the projections and
unboxes `JoinDataStep.premisedStep`, the `other` `let`s `otherStep` and the returns
`LocatedRecursiveWith.returnLocal_at`. At the empty prefix (`StepPrefix.done`), no further
premises and `pre := good` it is the `ClightCallRunAt good` of the callee. Claim level (1), for
every program, runtime with the layer, primitive set, call relation, entry premise with those laws,
caller premise, `let` check, step predicate, shape context and body with such a prefix.
-/
theorem JoinedCallee.shapedCallRunAt {program : CheckedProgram}
    {runtime : Runtime.Interface} (callee : JoinedCallee program runtime)
    {primitives : Runtime.Primitives}
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context runtimeHeader main}
    {functionDeclaration : Decl .impure}
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program runtime functionDeclaration
        callee.directContext callee.lowered.function)
    (header : Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (literalHeader :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context runtimeHeader)
    (structural :
      JumpStructuralEnvironment program runtime
        Program.GeneratedMainInlineHeader.identifiers.projection callee.directContext
        callee.lowered .stop (some ⟨callee.declaration.params.toList, callee.code⟩))
    (compatibility : NatLiteralTargetCompatibility callee.directContext LP64ClightContext.context)
    (literalEnvironment :
      ScalarLiteralProgramEnvironment certified functionDeclaration callee.directContext)
    (literalRefinement : Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxing : Runtime.BoxingRefinement primitives)
    (layer : ObjectTagLayer program runtime)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime) (clightContext := LP64ClightContext.context)
        callee.directContext callee.lowered.function)
    {good : BlockAllocation → Runtime.State → Memory.State → Prop}
    (laws : JoinLaws Program.GeneratedMainInlineHeader.identifiers.projection good)
    {functions : Name → Option Clight.Function} {P : List (Decl .impure)}
    {R : Source.CallRel (Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    (calls :
      CallsRefineAt good program runtime
        Program.GeneratedMainInlineHeader.identifiers.projection P functions R)
    {signature : ShapeSignature} {shapes : ShapeContext}
    (callsShaped : CallsShaped P signature R)
    {other : LetDecl .impure → Prop}
    (otherStep :
      ∀ {reserved : Block → Prop} {rootMemory : Memory.State}
        {functionContinuation returnContinuation :
          ClightSemantics.Continuation (clightModel program runtime)}
        {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
        {rootAllocation : BlockAllocation}
        {resultRelation :
          ExecResult (Runtime.model { primitives with call := R }) →
            ClightSemantics.State (clightModel program runtime) → Prop}
        ⦃declaration : LetDecl .impure⦄, other declaration →
        LetPreserves (HeapInvariant shapes) { primitives with call := R } declaration →
        ∀ ⦃env : JoinEnv⦄ ⦃next : Code .impure⦄
          ⦃executionContinuation : ClightSemantics.Continuation (clightModel program runtime)⦄,
          executionContinuation.callContinuation = returnContinuation →
          ∀ (clightTail : List Clight.Statement),
            (∀ ⦃sourceJoins : JoinEnv⦄, JoinEnv.Extends sourceJoins env →
              ∀ sourceResult : ExecResult (Runtime.model { primitives with call := R }),
                LocatedRecursiveWith (some ⟨reserved, rootMemory, callee.declaration.type⟩)
                  (some (HeapInvariant shapes)) program runtime { primitives with call := R }
                  Program.GeneratedMainInlineHeader.identifiers.projection callee.directContext
                  callee.lowered functionContinuation executionContinuation targetLocals
                  rootAllocation sourceJoins sourceResult resultRelation next clightTail
                  (some ⟨callee.declaration.params.toList, callee.code⟩)
                  (entryPremises := [good])) →
            ∀ ⦃sourceJoins : JoinEnv⦄, JoinEnv.Extends sourceJoins env →
              ∀ sourceResult : ExecResult (Runtime.model { primitives with call := R }),
                LocatedRecursiveWith (some ⟨reserved, rootMemory, callee.declaration.type⟩)
                  (some (HeapInvariant shapes)) program runtime { primitives with call := R }
                  Program.GeneratedMainInlineHeader.identifiers.projection callee.directContext
                  callee.lowered functionContinuation executionContinuation targetLocals
                  rootAllocation sourceJoins sourceResult resultRelation (.let declaration next)
                  clightTail (some ⟨callee.declaration.params.toList, callee.code⟩)
                  (entryPremises := [good]))
    {letCheck : LetDecl .impure → Bool}
    (letSound :
      ∀ declaration, letCheck declaration = true →
        JoinCallStep program primitives callee.directContext callee.lowered.function functions P
            declaration ∨
          JoinDataStep program Program.GeneratedMainInlineHeader.identifiers.projection
              declaration ∨
            other declaration)
    {extra : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    {step : LetDecl .impure → Prop} {rest : Code .impure}
    (checked :
      JoinBodyReady.checkWith
          (fun declaration => declaration.params.toList.all fun parameter =>
            (shapes parameter.fvarId).isNone)
          (fun declaration =>
            letShapedWith P signature shapes true declaration.fvarId declaration.value)
          (constructorShaped shapes) callee.directContext callee.declaration.type
          (fun _ => false) letCheck [] rest =
        true)
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (bound :
      bindParams (Runtime.model { primitives with call := R }) callee.declaration.params.toList
        arguments (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (entryFact : HeapInvariant shapes entryState)
    (execution :
      Exec (Runtime.model { primitives with call := R }) JoinEnv.empty entryState callee.code
        (.returned result bodyState))
    (stepRecursive :
      ∀ {reserved : Block → Prop} {rootMemory : Memory.State}
        {functionContinuation returnContinuation :
          ClightSemantics.Continuation (clightModel program runtime)}
        {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
        {rootAllocation : BlockAllocation}
        {resultRelation :
          ExecResult (Runtime.model { primitives with call := R }) →
            ClightSemantics.State (clightModel program runtime) → Prop}
        ⦃declaration : LetDecl .impure⦄, step declaration →
        LetPreserves (HeapInvariant shapes) { primitives with call := R } declaration →
        ∀ ⦃env : JoinEnv⦄ ⦃next : Code .impure⦄
          ⦃executionContinuation : ClightSemantics.Continuation (clightModel program runtime)⦄,
          executionContinuation.callContinuation = returnContinuation →
          ∀ (clightTail : List Clight.Statement),
            (∀ ⦃sourceJoins : JoinEnv⦄, JoinEnv.Extends sourceJoins env →
              ∀ sourceResult : ExecResult (Runtime.model { primitives with call := R }),
                LocatedRecursiveWith (some ⟨reserved, rootMemory, callee.declaration.type⟩)
                  (some (HeapInvariant shapes)) program runtime { primitives with call := R }
                  Program.GeneratedMainInlineHeader.identifiers.projection callee.directContext
                  callee.lowered functionContinuation executionContinuation targetLocals
                  rootAllocation sourceJoins sourceResult resultRelation next clightTail
                  (some ⟨callee.declaration.params.toList, callee.code⟩)
                  (entryPremises := good :: extra)) →
            ∀ ⦃sourceJoins : JoinEnv⦄, JoinEnv.Extends sourceJoins env →
              ∀ sourceResult : ExecResult (Runtime.model { primitives with call := R }),
                LocatedRecursiveWith (some ⟨reserved, rootMemory, callee.declaration.type⟩)
                  (some (HeapInvariant shapes)) program runtime { primitives with call := R }
                  Program.GeneratedMainInlineHeader.identifiers.projection callee.directContext
                  callee.lowered functionContinuation executionContinuation targetLocals
                  rootAllocation sourceJoins sourceResult resultRelation (.let declaration next)
                  clightTail (some ⟨callee.declaration.params.toList, callee.code⟩)
                  (entryPremises := good :: extra))
    (spine :
      StepPrefix (HeapInvariant shapes) { primitives with call := R } step callee.code rest)
    {pre : BlockAllocation → Runtime.State → Memory.State → Prop}
    (preGood :
      ∀ allocation sourceState memory, pre allocation sourceState memory →
        good allocation sourceState memory)
    (entryExtra :
      ∀ premise ∈ extra, ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
        ⦃memory laterMemory : Memory.State⦄,
        AllocationStateRelation Program.GeneratedMainInlineHeader.identifiers.projection reserved
            allocation state memory →
          pre allocation state memory → allocation.Extends laterAllocation →
          memory.PreservesExistingBlocks laterMemory →
          premise laterAllocation entryState laterMemory) :
    ClightCallRunBetween pre good program runtime
      Program.GeneratedMainInlineHeader.identifiers.projection callee.lowered.function
      (GeneratedValueType · callee.declaration.type) arguments state
      (Source.Model.leave state bodyState) result := by
  obtain ⟨includes, ids, slice, identifier, leanObjectType⟩ := layer
  obtain ⟨base, runtime_eq⟩ : ∃ base, runtime = IsScalarRuntimeLayer.extend base :=
    ⟨runtime, (IsScalarRuntimeLayer.extend_eq_of_includes includes).symm⟩
  subst runtime_eq
  have single : ∀ {keeps : (BlockAllocation → Runtime.State → Memory.State → Prop) → Prop},
      keeps good → ∀ premise ∈ [good], keeps premise := by
    intro _ kept premise member
    rcases List.mem_singleton.mp member with rfl
    exact kept
  exact ClightCallRunBetween.of_joinedRecursive callee (primitives := { primitives with call := R })
    (invariant := some (HeapInvariant shapes)) (premise := good) (extra := extra)
    (fun _ _ _ _ entryLocals allocated _ _ clightTail =>
      StepPrefix.recursive
        (fun _ accepted preserves _ nextRecursive =>
          stepRecursive accepted preserves rfl clightTail nextRecursive)
        spine
        (fun _ extension sourceResult => LocatedRecursiveWith.append_entryPremises
          (entryPremises := [good]) extra
          (JoinBodyReady.premisedRecursive (primitives := { primitives with call := R })
            (casesPremised :=
              ObjectCasesPremised.of_objectTag slice identifier leanObjectType compatibility
                (functionNames.objectTagLocalAbsent allocated
                    (GeneratedMain.InlineHeaderClight.objectTagIdentifiers ids)
                  identifier)
                (single laws.target))
            argumentsEnvironment header literalHeader structural compatibility literalEnvironment
            literalRefinement (single laws.jump)
            (single laws.letAssign)
            (fun _ returned _ sameCall _ _ _ => by
              rw [← sameCall]
              exact LocatedRecursiveWith.returnLocal_at
                (fun _ _ _ _ relation released holds => laws.release relation released holds)
                returned)
            (fun _ impossible => impossible.elim)
            (fun _ step => step.elim
              (fun call =>
                JoinCallStep.stepRecursiveAt
                  (fun _ _ _ _ _ relation _ _ extension _ preservation ready =>
                    laws.target relation.runtime extension preservation ready)
                  (fun _ _ _ _ _ _ _ _ outcome _ _ ready => laws.store outcome ready) closed calls
                  call)
              fun rest => rest.elim
                (fun data =>
                  JoinDataStep.premisedStep (primitives := { primitives with call := R })
                    functionNames compatibility ⟨boxing.box, boxing.unbox⟩ (List.cons_ne_nil _ _)
                    (single laws.letAssign) data)
                fun extra => otherStep extra)
            (JoinBodyReady.checkShaped_sound (primitives := { primitives with call := R })
              (leaf := fun _ => False) literalRefinement ⟨boxing.box, boxing.unbox⟩
              (fun _ => callsShaped) (fun _ impossible => Bool.false_ne_true impossible)
              letSound [] rest checked)
            (fun _ _ found => by simp [JoinEnv.ofList, JoinEnv.empty] at found) rfl clightTail
            extension sourceResult))
        (JoinEnv.Extends.empty JoinEnv.empty) (.returned result bodyState))
    bound typed entryFact
    (fun _ _ _ _ _ relation holds extension preservation premise member => by
      rcases List.mem_cons.mp member with rfl | member
      · exact laws.heap (laws.target relation extension preservation (preGood _ _ _ holds))
          (Runtime.State.heap_next_of_bindParams bound).1
      · exact entryExtra premise member relation holds extension preservation)
    execution fun _ _ holds => laws.heap holds rfl

/-- `ScalarHeapReady` has the laws of the join route at every projection identifiers:
`ScalarHeapReady.keepsPreserveTarget`, `ScalarHeapReady.keepsJump` and
`ScalarHeapReady.keepsLetAssign`, it reads the source state only through its heap, and the store of
a call's result and the release of the local blocks keep it (`ScalarHeapReady.afterCallStore`,
`EmbeddedConstructorScalarHeapRelation.freeLocals`). -/
theorem ScalarHeapReady.joinLaws {projectionIds : ProjectionHeaderClight.Identifiers} :
    JoinLaws projectionIds ScalarHeapReady where
  target := ScalarHeapReady.keepsPreserveTarget
  jump := ScalarHeapReady.keepsJump
  letAssign := ScalarHeapReady.keepsLetAssign
  heap := fun ready same => by unfold ScalarHeapReady at ready ⊢; rw [same]; exact ready
  store := fun outcome ready => ScalarHeapReady.afterCallStore outcome ready
  release := fun relation released holds =>
    EmbeddedConstructorScalarHeapRelation.freeLocals holds relation released

/--
**The internal call of a callee with join points, object `cases`, calls and field reads keeps the
scalar areas of the heap.** `JoinedCallee.shapedCallRunAt` at `good := ScalarHeapReady`, whose laws
are `ScalarHeapReady.joinLaws`, with the
scalar and `size_t` field reads of `ScalarPrefix.readCheck` as the class `other`
(`ScalarPrefix.premisedReadStep`, at the generated-main definitions, composite environment and
scalar getters of the program and little-endian primitives). Claim level (1), for every program,
runtime with the object-tag layer, primitive set, call relation, `let` check, shape context and
body.
-/
theorem JoinedCallee.scalarHeapShapedCallRunAt {program : CheckedProgram}
    {runtime : Runtime.Interface} (callee : JoinedCallee program runtime)
    {primitives : Runtime.Primitives}
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context runtimeHeader main}
    {functionDeclaration : Decl .impure}
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program runtime functionDeclaration
        callee.directContext callee.lowered.function)
    (header : Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (literalHeader :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context runtimeHeader)
    (structural :
      JumpStructuralEnvironment program runtime
        Program.GeneratedMainInlineHeader.identifiers.projection callee.directContext
        callee.lowered .stop (some ⟨callee.declaration.params.toList, callee.code⟩))
    (compatibility : NatLiteralTargetCompatibility callee.directContext LP64ClightContext.context)
    (literalEnvironment :
      ScalarLiteralProgramEnvironment certified functionDeclaration callee.directContext)
    (literalRefinement : Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxing : Runtime.BoxingRefinement primitives)
    (layer : ObjectTagLayer program runtime)
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq : program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (getters : GetterMembers program)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime) (clightContext := LP64ClightContext.context)
        callee.directContext callee.lowered.function)
    (littleEndian : primitives.byteOrder = .little)
    {functions : Name → Option Clight.Function} {P : List (Decl .impure)}
    {R : Source.CallRel (Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    (calls :
      CallsRefineAt ScalarHeapReady program runtime
        Program.GeneratedMainInlineHeader.identifiers.projection P functions R)
    {signature : ShapeSignature} {shapes : ShapeContext}
    (callsShaped : CallsShaped P signature R)
    {letCheck : LetDecl .impure → Bool}
    (letSound :
      ∀ declaration, letCheck declaration = true →
        JoinCallStep program primitives callee.directContext callee.lowered.function functions P
            declaration ∨
          JoinDataStep program Program.GeneratedMainInlineHeader.identifiers.projection
              declaration ∨
            ScalarPrefix.readCheck declaration = true)
    (checked :
      JoinBodyReady.checkWith
          (fun declaration => declaration.params.toList.all fun parameter =>
            (shapes parameter.fvarId).isNone)
          (fun declaration =>
            letShapedWith P signature shapes true declaration.fvarId declaration.value)
          (constructorShaped shapes) callee.directContext callee.declaration.type
          (fun _ => false) letCheck [] callee.code =
        true)
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (bound :
      bindParams (Runtime.model { primitives with call := R }) callee.declaration.params.toList
        arguments (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (entryFact : HeapInvariant shapes entryState)
    (execution :
      Exec (Runtime.model { primitives with call := R }) JoinEnv.empty entryState callee.code
        (.returned result bodyState)) :
    ClightCallRunAt ScalarHeapReady program runtime
      Program.GeneratedMainInlineHeader.identifiers.projection callee.lowered.function
      (GeneratedValueType · callee.declaration.type) arguments state
      (Source.Model.leave state bodyState) result :=
  callee.shapedCallRunAt argumentsEnvironment header literalHeader structural compatibility
    literalEnvironment literalRefinement boxing layer functionNames ScalarHeapReady.joinLaws
    closed calls callsShaped
    (fun read => ScalarPrefix.premisedReadStep (primitives := { primitives with call := R })
      certificate composites_eq getters functionNames compatibility littleEndian
      (List.mem_singleton_self _) (fun premise member => by
        rcases List.mem_singleton.mp member with rfl
        exact ScalarHeapReady.keepsLetAssign) read)
    letSound checked bound typed entryFact execution
    (step := fun _ => False) (extra := []) (fun impossible => False.elim impossible) .done
    (fun _ _ _ held => held) (fun _ member => absurd member List.not_mem_nil)

/- The premises of `JoinedCallee.scalarHeapShapedCallRunAt` at the primitives of the source model:
every primitive step is a closed call (`Source.closedCall_prim`), the linked header externs refine
under `ScalarHeapReady` (`Header.callsRefineAt_externLinks`), the calls of the source model are
shaped when the signature claims no result shape for them (`CallsShaped.prim`), and the field reads
of `ScalarPrefix.readCheck` are the third kind of `let`. -/
example {program : CheckedProgram} {runtime : Runtime.Interface}
    (callee : JoinedCallee program runtime)
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context runtimeHeader main)
    (checkedProgramInput : program.input = certified.program)
    {functionDeclaration : Decl .impure}
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program runtime functionDeclaration
        callee.directContext callee.lowered.function)
    (header : Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (literalHeader :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context runtimeHeader)
    (structural :
      JumpStructuralEnvironment program runtime
        Program.GeneratedMainInlineHeader.identifiers.projection callee.directContext
        callee.lowered .stop (some ⟨callee.declaration.params.toList, callee.code⟩))
    (compatibility : NatLiteralTargetCompatibility callee.directContext LP64ClightContext.context)
    (literalEnvironment :
      ScalarLiteralProgramEnvironment certified functionDeclaration callee.directContext)
    (literalRefinement : Runtime.LiteralRefinement Source.Model.prims RuntimeLimits.lean64)
    (boxing : Runtime.BoxingRefinement Source.Model.prims)
    (layer : ObjectTagLayer program runtime)
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq : program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (getters : GetterMembers program)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime) (clightContext := LP64ClightContext.context)
        callee.directContext callee.lowered.function)
    (littleEndian : Source.Model.prims.byteOrder = .little)
    {P : List (Decl .impure)} {links : List (Name × Clight.Function)}
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (undeclared : ∀ d ∈ P, d.name ∉ Source.primNames)
    {signature : ShapeSignature} {shapes : ShapeContext}
    (results : ∀ name, name ∈ Source.primNames → signature.result name = none)
    (checked :
      JoinBodyReady.checkWith
          (fun declaration => declaration.params.toList.all fun parameter =>
            (shapes parameter.fvarId).isNone)
          (fun declaration =>
            letShapedWith P signature shapes true declaration.fvarId declaration.value)
          (constructorShaped shapes) callee.directContext callee.declaration.type
          (fun _ => false) ScalarPrefix.readCheck [] callee.code =
        true)
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (bound :
      bindParams (Runtime.model { Source.Model.prims with call := Source.Model.prim })
        callee.declaration.params.toList arguments (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (entryFact : HeapInvariant shapes entryState)
    (execution :
      Exec (Runtime.model { Source.Model.prims with call := Source.Model.prim }) JoinEnv.empty
        entryState callee.code (.returned result bodyState)) :
    ClightCallRunAt ScalarHeapReady program runtime
      Program.GeneratedMainInlineHeader.identifiers.projection callee.lowered.function
      (GeneratedValueType · callee.declaration.type) arguments state
      (Source.Model.leave state bodyState) result :=
  callee.scalarHeapShapedCallRunAt argumentsEnvironment header literalHeader structural
    compatibility literalEnvironment literalRefinement boxing layer certificate composites_eq
    getters functionNames littleEndian (fun _ _ _ _ _ call => Source.closedCall_prim call)
    (Header.callsRefineAt_externLinks certified program checkedProgramInput literalHeader runtime
      Program.GeneratedMainInlineHeader.identifiers.projection linked undeclared
      (fun _ _ _ _ _ _ relation ready extension preservation =>
        ScalarHeapReady.keepsPreserveTarget relation extension preservation ready))
    (CallsShaped.prim results) (letCheck := ScalarPrefix.readCheck)
    (fun _ read => .inr (.inr read)) checked bound typed entryFact execution

/--
**A callee with join points, object `cases`, calls and `let`s of a class `other` refines in the
model of its closed calls under every entry premise with the laws of the join route (claim level
1).** Let `callee`, the entry premise `good` with its laws (`laws`, `JoinLaws`) and the step of the
`other` `let`s (`otherStep`, at every call relation) be as in `JoinedCallee.shapedCallRunAt` at
`primitives` with the partial applications of the module `[callee.declaration]`, and let every
`let` that `letCheck` accepts be a call `let` of that module over `functions` (`JoinCallStep`), a
projection or unbox `let` (`JoinDataStep`) or a `let` of `other` (`letSound`). Let the calls of
`primitives` be shaped (`primitiveShaped`), let the closed calls of the declaration over
`primitives` refine over `functions` under `good` (`refined`), and let no `let` of the body apply
a function named as the declaration (`selfFree`). When `JoinBodyReady.checkWith` accepts its body
with the heap-shape tests of `shapes` and the `let` check `letCheck` (`checked`), every run of the
body in the model of the closed calls, from arguments with the generated parameter types and the
parameter shapes of `shapes` in a heap below its frontier, gives the `ClightCallRunAt good` of
`callee.lowered.function`: the run is a run under the closed calls of the other names
(`exec_restrict`), which are calls of `primitives` (`Source.closedCall_cases`), so
`JoinedCallee.shapedCallRunAt` applies. For every program, runtime with the object-tag layer,
primitive set, entry premise with those laws, class `other`, `let` check, shape context and body.
-/
theorem JoinedCallee.shapedRefinesAt {program : CheckedProgram}
    {runtime : Runtime.Interface} (callee : JoinedCallee program runtime)
    {primitives : Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    {signature : ShapeSignature} {shapes : ShapeContext}
    {letCheck : LetDecl .impure → Bool}
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context runtimeHeader main}
    {functionDeclaration : Decl .impure}
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program runtime functionDeclaration
        callee.directContext callee.lowered.function)
    (header : Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (literalHeader :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context runtimeHeader)
    (structural :
      JumpStructuralEnvironment program runtime
        Program.GeneratedMainInlineHeader.identifiers.projection callee.directContext
        callee.lowered .stop (some ⟨callee.declaration.params.toList, callee.code⟩))
    (compatibility : NatLiteralTargetCompatibility callee.directContext LP64ClightContext.context)
    (literalEnvironment :
      ScalarLiteralProgramEnvironment certified functionDeclaration callee.directContext)
    (literalRefinement : Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxing : Runtime.BoxingRefinement primitives)
    (layer : ObjectTagLayer program runtime)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime) (clightContext := LP64ClightContext.context)
        callee.directContext callee.lowered.function)
    {good : BlockAllocation → Runtime.State → Memory.State → Prop}
    (laws : JoinLaws Program.GeneratedMainInlineHeader.identifiers.projection good)
    {other : LetDecl .impure → Prop}
    (otherStep :
      ∀ {R : Source.CallRel
          (Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls [callee.declaration])))}
        {reserved : Block → Prop} {rootMemory : Memory.State}
        {functionContinuation returnContinuation :
          ClightSemantics.Continuation (clightModel program runtime)}
        {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
        {rootAllocation : BlockAllocation}
        {resultRelation :
          ExecResult
              (Runtime.model
                { (primitives.withPartialApply (GlobalInfo.ofDecls [callee.declaration])) with
                  call := R }) →
            ClightSemantics.State (clightModel program runtime) → Prop}
        ⦃declaration : LetDecl .impure⦄, other declaration →
        LetPreserves (HeapInvariant shapes)
          { (primitives.withPartialApply (GlobalInfo.ofDecls [callee.declaration])) with
            call := R }
          declaration →
        ∀ ⦃env : JoinEnv⦄ ⦃next : Code .impure⦄
          ⦃executionContinuation : ClightSemantics.Continuation (clightModel program runtime)⦄,
          executionContinuation.callContinuation = returnContinuation →
          ∀ (clightTail : List Clight.Statement),
            (∀ ⦃sourceJoins : JoinEnv⦄, JoinEnv.Extends sourceJoins env →
              ∀ sourceResult :
                  ExecResult
                    (Runtime.model
                      { (primitives.withPartialApply (GlobalInfo.ofDecls [callee.declaration])) with
                        call := R }),
                LocatedRecursiveWith (some ⟨reserved, rootMemory, callee.declaration.type⟩)
                  (some (HeapInvariant shapes)) program runtime
                  { (primitives.withPartialApply (GlobalInfo.ofDecls [callee.declaration])) with
                    call := R }
                  Program.GeneratedMainInlineHeader.identifiers.projection callee.directContext
                  callee.lowered functionContinuation executionContinuation targetLocals
                  rootAllocation sourceJoins sourceResult resultRelation next clightTail
                  (some ⟨callee.declaration.params.toList, callee.code⟩)
                  (entryPremises := [good])) →
            ∀ ⦃sourceJoins : JoinEnv⦄, JoinEnv.Extends sourceJoins env →
              ∀ sourceResult :
                  ExecResult
                    (Runtime.model
                      { (primitives.withPartialApply (GlobalInfo.ofDecls [callee.declaration])) with
                        call := R }),
                LocatedRecursiveWith (some ⟨reserved, rootMemory, callee.declaration.type⟩)
                  (some (HeapInvariant shapes)) program runtime
                  { (primitives.withPartialApply (GlobalInfo.ofDecls [callee.declaration])) with
                    call := R }
                  Program.GeneratedMainInlineHeader.identifiers.projection callee.directContext
                  callee.lowered functionContinuation executionContinuation targetLocals
                  rootAllocation sourceJoins sourceResult resultRelation (.let declaration next)
                  clightTail (some ⟨callee.declaration.params.toList, callee.code⟩)
                  (entryPremises := [good]))
    (letSound :
      ∀ declaration, letCheck declaration = true →
        JoinCallStep program (primitives.withPartialApply (GlobalInfo.ofDecls [callee.declaration]))
            callee.directContext callee.lowered.function functions
            [callee.declaration] declaration ∨
          JoinDataStep program Program.GeneratedMainInlineHeader.identifiers.projection
              declaration ∨
            other declaration)
    (refined :
      CallsRefineAt good program runtime
        Program.GeneratedMainInlineHeader.identifiers.projection [callee.declaration] functions
        (primitives.closeCalls [callee.declaration]).call)
    (primitiveShaped : CallsShaped [callee.declaration] signature primitives.call)
    (selfFree :
      letsAll
          (fun declaration =>
            match declaration.value with
            | .fap name _ => name != callee.declaration.name
            | _ => true)
          callee.code =
        true)
    (checked :
      JoinBodyReady.checkWith
          (fun declaration => declaration.params.toList.all fun parameter =>
            (shapes parameter.fvarId).isNone)
          (fun declaration =>
            letShapedWith [callee.declaration] signature shapes true declaration.fvarId
              declaration.value)
          (constructorShaped shapes) callee.directContext callee.declaration.type
          (fun _ => false) letCheck [] callee.code =
        true)
    (arguments : List Runtime.Value) (state entryState bodyState : Runtime.State)
    (result : Runtime.Value)
    (typedArguments : ParametersTyped callee.declaration.params.toList arguments)
    (shaped : ParametersShaped shapes state.heap callee.declaration.params.toList arguments)
    (below : state.HeapBelowNext)
    (bound :
      bindParams (Runtime.model (primitives.closeCalls [callee.declaration]))
        callee.declaration.params.toList arguments (Source.Model.enter state) = some entryState)
    (execution :
      Exec (Runtime.model (primitives.closeCalls [callee.declaration])) JoinEnv.empty entryState
        callee.code (.returned result bodyState)) :
    ClightCallRunAt good program runtime
      Program.GeneratedMainInlineHeader.identifiers.projection callee.lowered.function
      (GeneratedValueType · callee.declaration.type) arguments state
      (Source.Model.leave state bodyState) result := by
  have others :
      CertiLean.Source.Ownership.Invariant.LetsHold
        (fun declaration => ∀ name arguments, declaration.value = .fap name arguments →
          name ≠ callee.declaration.name)
        callee.code :=
    CertiLean.Source.Ownership.Invariant.LetsHold.imp
      (fun declaration accepted name arguments value_eq => by
        rw [value_eq] at accepted
        simpa using accepted)
      callee.code (letsAll_sound callee.code selfFree)
  have restricted :=
    CertiLean.Source.Ownership.Invariant.exec_restrict
      (S := fun name => name ≠ callee.declaration.name) execution
      (fun _ _ found => by simp [JoinEnv.empty] at found) others
  exact callee.shapedCallRunAt
      (primitives := primitives.withPartialApply (GlobalInfo.ofDecls [callee.declaration]))
    (P := [callee.declaration])
    (R := fun name arguments state finalState result =>
      (primitives.closeCalls [callee.declaration]).call name arguments state finalState result ∧
        name ≠ callee.declaration.name)
    argumentsEnvironment header literalHeader structural compatibility literalEnvironment
    literalRefinement ⟨boxing.box, boxing.unbox⟩ layer functionNames laws
    (fun _ _ _ _ _ call => call.1)
    (fun name arguments state finalState result call =>
      refined name arguments state finalState result ⟨call.1, call.2.1⟩)
    (CallsShaped.mono
      (fun _ _ _ _ _ call =>
        (Source.closedCall_cases call.1).resolve_right fun ⟨_, member, named, _⟩ => by
          rw [List.mem_singleton] at member
          subst member
          exact call.2 named.symm)
      primitiveShaped)
    (fun extra => otherStep extra) letSound checked
    ((Source.bindParams_withCall (rt := Runtime.model (primitives.closeCalls [callee.declaration]))
        (fun name arguments state finalState result =>
          (primitives.closeCalls [callee.declaration]).call name arguments state finalState result ∧
            name ≠ callee.declaration.name) _ _ _).trans bound)
    (SourceStateTyped.of_bindParams callee.parameterTypes typedArguments
      (SourceStateTyped.enter _ _) bound)
    (HeapInvariant.bindParams_enter shaped below bound) restricted
    (step := fun _ => False) (extra := []) (fun impossible => False.elim impossible) .done
    (fun _ _ _ held => held) (fun _ member => absurd member List.not_mem_nil)

/--
**A callee with join points, object `cases`, calls and field reads refines in the model of its
closed calls from every caller memory with `ScalarHeapReady` (claim level 1).** Let `callee` be a
callee as in `JoinedCallee.scalarHeapShapedCallRunAt` for the module `[callee.declaration]`, and
let every `let` that `letCheck` accepts be a call `let` of that module over `functions` at
`primitives` with the partial applications at its arity (`JoinCallStep`), a projection or unbox
`let` (`JoinDataStep`) or a field read of `ScalarPrefix.readCheck` (`letSound`). Let the calls of
`primitives` be shaped (`primitiveShaped`), let the closed calls of the declaration over
`primitives` refine over `functions` under `ScalarHeapReady` (`refined`), and let no `let` of the
body apply a function named as the declaration (`selfFree`). When `JoinBodyReady.checkWith`
accepts its body with the heap-shape tests of `shapes` and the `let` check `letCheck`
(`checked`), the callee has `ScalarShapedCallRefines` of `callee.lowered.function` over
`primitives` at every claim context `claims`: `JoinedCallee.shapedRefinesAt` at
`ScalarHeapReady.joinLaws` with the field reads `ScalarPrefix.premisedReadStep` as the third kind
of `let` gives its `ClightCallRunAt ScalarHeapReady` (`ClightCallRunBetween.readyCallRun`). For
every program, runtime with the object-tag layer, primitive set, `let` check, shape context, claim
context and body.
-/
theorem JoinedCallee.scalarHeapShapedRefines {program : CheckedProgram}
    {runtime : Runtime.Interface} (callee : JoinedCallee program runtime)
    {primitives : Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    {signature : ShapeSignature} {shapes : ShapeContext}
    {letCheck : LetDecl .impure → Bool}
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context runtimeHeader main}
    {functionDeclaration : Decl .impure}
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program runtime functionDeclaration
        callee.directContext callee.lowered.function)
    (header : Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (literalHeader :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context runtimeHeader)
    (structural :
      JumpStructuralEnvironment program runtime
        Program.GeneratedMainInlineHeader.identifiers.projection callee.directContext
        callee.lowered .stop (some ⟨callee.declaration.params.toList, callee.code⟩))
    (compatibility : NatLiteralTargetCompatibility callee.directContext LP64ClightContext.context)
    (literalEnvironment :
      ScalarLiteralProgramEnvironment certified functionDeclaration callee.directContext)
    (literalRefinement : Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxing : Runtime.BoxingRefinement primitives)
    (layer : ObjectTagLayer program runtime)
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq : program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (getters : GetterMembers program)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime) (clightContext := LP64ClightContext.context)
        callee.directContext callee.lowered.function)
    (littleEndian : primitives.byteOrder = .little)
    (letSound :
      ∀ declaration, letCheck declaration = true →
        JoinCallStep program (primitives.withPartialApply (GlobalInfo.ofDecls [callee.declaration]))
            callee.directContext callee.lowered.function functions [callee.declaration]
            declaration ∨
          JoinDataStep program Program.GeneratedMainInlineHeader.identifiers.projection
              declaration ∨
            ScalarPrefix.readCheck declaration = true)
    (refined :
      CallsRefineAt ScalarHeapReady program runtime
        Program.GeneratedMainInlineHeader.identifiers.projection [callee.declaration] functions
        (primitives.closeCalls [callee.declaration]).call)
    (primitiveShaped : CallsShaped [callee.declaration] signature primitives.call)
    (selfFree :
      letsAll
          (fun declaration =>
            match declaration.value with
            | .fap name _ => name != callee.declaration.name
            | _ => true)
          callee.code =
        true)
    (checked :
      JoinBodyReady.checkWith
          (fun declaration => declaration.params.toList.all fun parameter =>
            (shapes parameter.fvarId).isNone)
          (fun declaration =>
            letShapedWith [callee.declaration] signature shapes true declaration.fvarId
              declaration.value)
          (constructorShaped shapes) callee.directContext callee.declaration.type
          (fun _ => false) letCheck [] callee.code =
        true)
    (claims : ClaimContext) :
    ScalarShapedCallRefines program runtime
      Program.GeneratedMainInlineHeader.identifiers.projection primitives shapes claims
      [callee.declaration] callee.lowered.function callee.declaration callee.code := by
  intro arguments state entryState bodyState result typedArguments shaped _ bound execution
  refine ReadyCallRun.of_heapBelowNext fun below => ?_
  exact ClightCallRunBetween.readyCallRun (callee.shapedRefinesAt argumentsEnvironment header
    literalHeader structural compatibility literalEnvironment literalRefinement boxing layer
    functionNames ScalarHeapReady.joinLaws
    (fun {R _ _ _ _ _ _ _} _ read => ScalarPrefix.premisedReadStep
      (primitives := { primitives.withPartialApply (GlobalInfo.ofDecls [callee.declaration]) with
        call := R })
      certificate composites_eq getters functionNames compatibility littleEndian
      (List.mem_singleton_self _) (fun premise member => by
        rcases List.mem_singleton.mp member with rfl
        exact ScalarHeapReady.keepsLetAssign) read)
    letSound refined primitiveShaped selfFree checked arguments state entryState bodyState result
    typedArguments shaped below bound execution)

end CertiLean.CompCert.V318.Concrete.Runtime
