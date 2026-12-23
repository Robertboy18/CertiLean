/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.Contract.Route
import CertiLean.Simulation.Concrete.Body.ScalarShapedCall
import CertiLean.Simulation.Concrete.Jump.PremisedReady
import CertiLean.Simulation.Concrete.Jump.Returning

/-!
# The internal call of a callee with join points under a predicate of the memory

`ClightCallRunAt.of_joinedRecursive` is `ClightCallRunAt.of_locatedRecursive` for a callee whose
body may declare join points (`JoinedCallee`): from a located recursive simulation of the body at
the entry premise `premise` and the result relation `ResultRelationAt premise`, the call of the
lowered function runs under the predicate `good` of the caller's world, state and memory, by
`JoinedCallee.returning_keptWith`. At `good := premise := ScalarHeapReady` the call keeps the
scalar areas of the heap for the caller; the `example` below is that instance for a body that
returns a local (`LocatedRecursiveWith.returnLocal_at`), and gives every premise of
`of_joinedRecursive` a concrete value. It is the instance at `pre := post := good` and no further
entry premise of `ClightCallRunBetween.of_joinedRecursive`, whose body simulation runs under a list
`premise :: extra` of entry premises, of which only `premise` holds at the return: a body may use
the premises of `extra` (as `ScalarHeapReady` for field reads) before steps that do not keep them.
That one is the instance of `ClightCallRunBetween.of_joinedRecursive_warm`, the call from the caller
worlds of a premise on their reserved blocks (as the filled cells of closed terms), at no premise.
The `example` after the first one is that form at `extra := [ScalarHeapReady]` for a body that
returns a local.

`JoinedCallee.scalarHeapCallRunAt` is the instance for every body that `JoinBodyReady.check`
accepts under no join declaration: `JoinBodyReady.premisedRecursive` at the entry premise
`ScalarHeapReady` simulates its join declarations, jumps and literal `let`s, and the caller
simulates its leaves and other `let` steps under the same premise. The call then keeps
`ScalarHeapReady` for the caller (`ClightCallRunAt ScalarHeapReady`). The second `example` gives
it a body with no leaf whose other `let` steps are the field reads of `ScalarPrefix.readCheck`.

`JoinedCallee.scalarHeapCallRunAt_of_steps` discharges both: for a body with no leaf whose `let`
steps are calls (`JoinCallStep`, ordinary or extern) and field reads, at the projection
identifiers of the generated header, from the calls that refine under `ScalarHeapReady`. The last
`example` gives its premises values at the primitives of the source model and the linked header
externs. The results hold for every program, runtime, primitives and callee.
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
**The internal call of a callee whose body declares join points, between two predicates of the
memory, under a list of entry premises, from the caller worlds of a premise.**

`ClightCallRunBetween.of_locatedRecursive` for a `JoinedCallee`, from the caller worlds whose
reserved blocks satisfy `warm`: when the body `callee.code` has a located recursive simulation
called with `stop` on the source states that satisfy `invariant`, at the entry premises
`premise :: extra` and the result relation `ResultRelationAt premise`, at the roots of every caller
world of `pre` and `warm` with valid reserved blocks and every entry locals with the local allocation
of the function entry (`ClightSemantics.FunctionEntry1LocalAllocation`, which the object `cases` step
uses), when every entry premise holds at the entry of the callee after every world extension and
memory change that keeps every existing block of a caller world of `pre` (`entryPremise`), and
`premise` at the final world, state and memory of the body gives `post` at
`Source.Model.leave state bodyState` (`finalPost`), the call of `callee.lowered.function` runs from
every caller world of `pre` and `warm` to `Source.Model.leave state bodyState` with `result`, of the
generated type `callee.declaration.type`, and ends in `post`: `JoinedCallee.returning_keptWith` at
`kept := reserved` with the final fact `premise` at `bodyState`, and the return to the caller. The
premises of `extra` hold at the entry only: a body may use them before a step that does not keep
them, and the call keeps only `post`.
-/
theorem ClightCallRunBetween.of_joinedRecursive_warm
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (callee : JoinedCallee program runtime)
    {primitives : Runtime.Primitives}
    {invariant : Option (Runtime.State → Prop)}
    {pre post premise : BlockAllocation → Runtime.State → Memory.State → Prop}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {extra : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (recursive :
      ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State),
        pre allocation state memory → (∀ block, reserved block → memory.validBlock block) →
        warm reserved allocation memory →
      ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)),
        ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
            callee.lowered.function entryLocals →
      ∀ (rootAllocation : BlockAllocation), allocation.Extends rootAllocation →
        ∀ clightTail : List Clight.Statement,
          LocatedRecursiveWith (some ⟨reserved, memory, callee.declaration.type⟩) invariant
            program runtime primitives projectionIds callee.directContext callee.lowered .stop
            .stop entryLocals rootAllocation JoinEnv.empty (.returned result bodyState)
            (RootFrame.resultRelation (some ⟨reserved, memory, callee.declaration.type⟩)
              (ResultRelationAt premise program runtime primitives projectionIds
                (ClightSemantics.Continuation.stop).callContinuation entryLocals rootAllocation))
            callee.code clightTail (some ⟨callee.declaration.params.toList, callee.code⟩)
            (premise :: extra))
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (entryFact : InvariantHolds invariant entryState)
    (entryPremise :
      ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
        ⦃memory laterMemory : Memory.State⦄,
        AllocationStateRelation projectionIds reserved allocation state memory →
        pre allocation state memory → allocation.Extends laterAllocation →
        memory.PreservesExistingBlocks laterMemory →
        ∀ entryPremise ∈ premise :: extra, entryPremise laterAllocation entryState laterMemory)
    (execution :
      Exec (Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState))
    (finalPost :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃memory : Memory.State⦄,
        premise allocation bodyState memory →
          post allocation (Source.Model.leave state bodyState) memory) :
    ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State)
      (argumentValues : List Value) (caller : Clight.Function)
      (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
      (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
      (continuation : ClightSemantics.Continuation (clightModel program runtime))
      (temporary : Clight.Ident),
      AllocationStateRelation projectionIds reserved allocation state memory →
      pre allocation state memory →
      (∀ block, reserved block → memory.validBlock block) →
      warm reserved allocation memory →
      allocation.ArgumentsRelation arguments argumentValues →
      ArgumentsCasted program runtime memory (callee.lowered.function.parameters.map Prod.snd)
        argumentValues →
      ∃ resultValue finalMemory finalAllocation traces,
        ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.calling (.internal callee.lowered.function) argumentValues
            (.call (some temporary) caller callerLocals callerTemps continuation) memory)
          traces
          (.executing caller .skip continuation callerLocals
            (callerTemps.set temporary resultValue) finalMemory) ∧
        allocation.Extends finalAllocation ∧
        memory.PreservesReservedBlocks reserved finalMemory ∧
        AllocationStateRelation projectionIds reserved finalAllocation
          (Source.Model.leave state bodyState) finalMemory ∧
        post finalAllocation (Source.Model.leave state bodyState) finalMemory ∧
        finalAllocation.ValueRelation result resultValue ∧
        GeneratedValueType result callee.declaration.type := by
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary relation holds reservedValid warmed related casted
  have length : callee.declaration.params.toList.length = arguments.length :=
    bindParams_length_eq_of_some bound
  have all :
      (callee.declaration.params.toList.filter fun parameter => !parameter.type.isVoid).length =
        callee.declaration.params.toList.length := by
    rw [callee.parameters_length, length, related.length_eq, ← casted.length_eq, List.length_map]
  have keep : (callee.declaration.params.toList.filter fun parameter => !parameter.type.isVoid) =
      callee.declaration.params.toList :=
    filter_nonvoid_of_nonvoid fun parameter member => by
      simpa using List.length_filter_eq_length_iff.1 all parameter member
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame,
      finalRelation, kept, valueRelated, resultTyped⟩ :=
    callee.returning_keptWith (invariant := invariant) (kept := reserved)
      (final := fun allocation memory => premise allocation bodyState memory)
      (fun entryLocals allocated rootAllocation rootExtension clightTail _ => keep.symm ▸
        recursive reserved allocation memory holds reservedValid warmed entryLocals allocated
          rootAllocation rootExtension clightTail)
      (fun _ _ target resultRelated => by
        cases target with
        | returning resultValue returnContinuation finalMemory =>
            obtain ⟨⟨rfl, -⟩, returned⟩ := resultRelated
            obtain ⟨finalAllocation, extension, finalRelation, valueRelated, kept⟩ :=
              returned _ _ _ _ _ rfl rfl
            exact
              ⟨resultValue, finalMemory, finalAllocation, rfl, extension, finalRelation, kept,
                valueRelated⟩
        | _ =>
            obtain ⟨impossible, -⟩ := resultRelated
            cases impossible)
      bound typed entryFact execution relation reservedValid
      (related.nonvoid length callee.parameters_length casted) casted
      fun _ _ entryExtension preservation => entryPremise relation holds entryExtension preservation
  exact
    ⟨resultValue, finalMemory, finalAllocation, _,
      steps.callReturn (some temporary) caller callerLocals callerTemps continuation, extension,
      frame, finalRelation, finalPost kept, valueRelated, resultTyped⟩

/--
**The internal call of a callee whose body declares join points, between two predicates of the
memory, under a list of entry premises.** `ClightCallRunBetween.of_joinedRecursive_warm` at the
premise that every caller world satisfies: the call of `callee.lowered.function` has a
`ClightCallRunBetween pre post` from `state` to `Source.Model.leave state bodyState` with `result`,
of the generated type `callee.declaration.type`.
-/
theorem ClightCallRunBetween.of_joinedRecursive
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (callee : JoinedCallee program runtime)
    {primitives : Runtime.Primitives}
    {invariant : Option (Runtime.State → Prop)}
    {pre post premise : BlockAllocation → Runtime.State → Memory.State → Prop}
    {extra : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (recursive :
      ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State),
        pre allocation state memory →
      ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)),
        ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
            callee.lowered.function entryLocals →
      ∀ (rootAllocation : BlockAllocation), allocation.Extends rootAllocation →
        ∀ clightTail : List Clight.Statement,
          LocatedRecursiveWith (some ⟨reserved, memory, callee.declaration.type⟩) invariant
            program runtime primitives projectionIds callee.directContext callee.lowered .stop
            .stop entryLocals rootAllocation JoinEnv.empty (.returned result bodyState)
            (RootFrame.resultRelation (some ⟨reserved, memory, callee.declaration.type⟩)
              (ResultRelationAt premise program runtime primitives projectionIds
                (ClightSemantics.Continuation.stop).callContinuation entryLocals rootAllocation))
            callee.code clightTail (some ⟨callee.declaration.params.toList, callee.code⟩)
            (premise :: extra))
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (entryFact : InvariantHolds invariant entryState)
    (entryPremise :
      ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
        ⦃memory laterMemory : Memory.State⦄,
        AllocationStateRelation projectionIds reserved allocation state memory →
        pre allocation state memory → allocation.Extends laterAllocation →
        memory.PreservesExistingBlocks laterMemory →
        ∀ entryPremise ∈ premise :: extra, entryPremise laterAllocation entryState laterMemory)
    (execution :
      Exec (Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState))
    (finalPost :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃memory : Memory.State⦄,
        premise allocation bodyState memory →
          post allocation (Source.Model.leave state bodyState) memory) :
    ClightCallRunBetween pre post program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) arguments state
      (Source.Model.leave state bodyState) result :=
  fun reserved allocation memory argumentValues caller callerLocals callerTemps continuation
      temporary relation holds reservedValid related casted =>
    ClightCallRunBetween.of_joinedRecursive_warm callee (warm := fun _ _ _ => True)
      (fun reserved allocation memory holds _ _ => recursive reserved allocation memory holds)
      bound typed entryFact entryPremise execution finalPost reserved allocation memory
      argumentValues caller callerLocals callerTemps continuation temporary relation holds
      reservedValid trivial related casted

/--
**The internal call of a callee whose body declares join points, under a predicate of the
memory.** `ClightCallRunBetween.of_joinedRecursive` at `pre := post := good` and no further entry
premise: from a located recursive simulation of the body at the entry premise `premise` and the
result relation `ResultRelationAt premise`, when `premise` holds at the entry of the callee after
every world extension and memory change that keeps every existing block of a caller world of
`good` (`entryPremise`), and `premise` at the final world, state and memory of the body gives
`good` at `Source.Model.leave state bodyState` (`finalGood`), the call of
`callee.lowered.function` has a `ClightCallRunAt good` from `state` to
`Source.Model.leave state bodyState` with `result`.
-/
theorem ClightCallRunAt.of_joinedRecursive
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (callee : JoinedCallee program runtime)
    {primitives : Runtime.Primitives}
    {invariant : Option (Runtime.State → Prop)}
    {good premise : BlockAllocation → Runtime.State → Memory.State → Prop}
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (recursive :
      ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State),
        good allocation state memory →
      ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)),
        ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
            callee.lowered.function entryLocals →
      ∀ (rootAllocation : BlockAllocation), allocation.Extends rootAllocation →
        ∀ clightTail : List Clight.Statement,
          LocatedRecursiveWith (some ⟨reserved, memory, callee.declaration.type⟩) invariant
            program runtime primitives projectionIds callee.directContext callee.lowered .stop
            .stop entryLocals rootAllocation JoinEnv.empty (.returned result bodyState)
            (RootFrame.resultRelation (some ⟨reserved, memory, callee.declaration.type⟩)
              (ResultRelationAt premise program runtime primitives projectionIds
                (ClightSemantics.Continuation.stop).callContinuation entryLocals rootAllocation))
            callee.code clightTail (some ⟨callee.declaration.params.toList, callee.code⟩)
            [premise])
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (entryFact : InvariantHolds invariant entryState)
    (entryPremise :
      ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
        ⦃memory laterMemory : Memory.State⦄,
        AllocationStateRelation projectionIds reserved allocation state memory →
        good allocation state memory → allocation.Extends laterAllocation →
        memory.PreservesExistingBlocks laterMemory → premise laterAllocation entryState laterMemory)
    (execution :
      Exec (Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState))
    (finalGood :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃memory : Memory.State⦄,
        premise allocation bodyState memory →
          good allocation (Source.Model.leave state bodyState) memory) :
    ClightCallRunAt good program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) arguments state
      (Source.Model.leave state bodyState) result :=
  ClightCallRunBetween.of_joinedRecursive callee recursive bound typed entryFact
    (fun _ _ _ _ _ relation holds extension preservation _ member => by
      rcases List.mem_singleton.mp member with rfl
      exact entryPremise relation holds extension preservation)
    execution finalGood

/-- The call of a callee with join points whose body returns a local of the representation of its
result type keeps `ScalarHeapReady` for the caller: `ClightCallRunAt.of_joinedRecursive` at
`good := premise := ScalarHeapReady` with the body simulation `LocatedRecursiveWith.returnLocal_at`
(`EmbeddedConstructorScalarHeapRelation.freeLocals`). An instance of every premise of
`of_joinedRecursive`. -/
example {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (callee : JoinedCallee program runtime) {primitives : Runtime.Primitives}
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value} {fvarId : FVarId} (returns : callee.code = .return fvarId)
    (ready : ReturnTypeReadiness.ReturnReady callee.directContext callee.declaration.type fvarId)
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (execution :
      Exec (Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState)) :
    ClightCallRunAt ScalarHeapReady program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) arguments state
      (Source.Model.leave state bodyState) result :=
  ClightCallRunAt.of_joinedRecursive callee (invariant := none)
    (fun _ _ _ _ _ _ _ _ _ => by
      rw [returns]
      exact LocatedRecursiveWith.returnLocal_at
        (fun _ _ _ _ relation released holds =>
          EmbeddedConstructorScalarHeapRelation.freeLocals holds relation released)
        ready)
    bound typed trivial
    (fun _ _ _ _ _ relation holds extension preservation =>
      holds.of_bindParams relation bound extension preservation)
    execution fun _ _ holds => holds

/-- A call of a callee with join points whose body returns a local of the representation of its
result type, from the caller premise `ScalarHeapReady` to no fact:
`ClightCallRunBetween.of_joinedRecursive` at the entry premises
`[fun _ _ _ => True, ScalarHeapReady]`, with the body simulation
`LocatedRecursiveWith.returnLocal_at` at the first one after
`LocatedRecursiveWith.append_entryPremises`. An instance of every premise of the general form with
a premise in `extra`. -/
example {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (callee : JoinedCallee program runtime) {primitives : Runtime.Primitives}
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value} {fvarId : FVarId} (returns : callee.code = .return fvarId)
    (ready : ReturnTypeReadiness.ReturnReady callee.directContext callee.declaration.type fvarId)
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (execution :
      Exec (Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState)) :
    ClightCallRunBetween ScalarHeapReady (fun _ _ _ => True) program runtime projectionIds
      callee.lowered.function (GeneratedValueType · callee.declaration.type) arguments state
      (Source.Model.leave state bodyState) result :=
  ClightCallRunBetween.of_joinedRecursive callee (invariant := none)
    (premise := fun _ _ _ => True) (extra := [ScalarHeapReady])
    (fun _ _ _ _ _ _ _ _ _ => by
      rw [returns]
      refine LocatedRecursiveWith.append_entryPremises (entryPremises := [fun _ _ _ => True])
        [ScalarHeapReady] ?_
      exact LocatedRecursiveWith.returnLocal_at (fun _ _ _ _ _ _ _ => trivial) ready)
    bound typed trivial
    (fun _ _ _ _ _ relation holds extension preservation premise member => by
      rcases List.mem_cons.mp member with rfl | member
      · trivial
      · rcases List.mem_singleton.mp member with rfl
        exact holds.of_bindParams relation bound extension preservation)
    execution fun _ _ _ => trivial

/--
**The internal call of a callee with join points that keeps the scalar areas of the heap.** Let
`callee` be a callee whose body `callee.code` is accepted by `JoinBodyReady.check` under no join
declaration at its emitter context and result type (`checked`), with the program and header facts
of `JoinBodyReady.premisedRecursive` at its lowered function, the root `stop` and the lexical root
of its parameters and body, and whose leaves and `let` steps have the located recursive simulation
at the entry premise `ScalarHeapReady` and the result relation `ResultRelationAt ScalarHeapReady`,
at every entry locals, root world, `reserved` blocks and root memory (`leafRecursive`,
`stepRecursive`). When `bindParams` binds the parameters of `callee.declaration` to `arguments` in
the frame `Source.Model.enter state`, giving a source state typed by the body's context, and the
body runs from it to `result` in `bodyState`, the Clight function `callee.lowered.function` has a
`ClightCallRunAt ScalarHeapReady` from `state` to `Source.Model.leave state bodyState` with
`result`: `ClightCallRunAt.of_joinedRecursive` at `good := premise := ScalarHeapReady` with the
body simulation of `JoinBodyReady.premisedRecursive` at `JoinBodyReady.check_sound`, whose returns
are `LocatedRecursiveWith.returnLocal_at`, and the entry premise `ScalarHeapReady.of_bindParams`.
For every callee and body.
-/
theorem JoinedCallee.scalarHeapCallRunAt
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (callee : JoinedCallee program runtime) {primitives : Runtime.Primitives}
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
      JumpStructuralEnvironment program runtime projectionIds callee.directContext callee.lowered
        .stop (some ⟨callee.declaration.params.toList, callee.code⟩))
    (compatibility : NatLiteralTargetCompatibility callee.directContext LP64ClightContext.context)
    (literalEnvironment :
      ScalarLiteralProgramEnvironment certified functionDeclaration callee.directContext)
    (literalRefinement : Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {leafCheck : Code .impure → Bool} {leaf : Code .impure → Prop}
    (leafSound : ∀ code, leafCheck code = true → leaf code)
    {letCheck : LetDecl .impure → Bool} {letStep : LetDecl .impure → Prop}
    (letSound : ∀ declaration, letCheck declaration = true → letStep declaration)
    (leafRecursive :
      ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
        (rootAllocation : BlockAllocation) (reserved : Block → Prop) (rootMemory : Memory.State)
        ⦃code : Code .impure⦄, leaf code →
        ∀ ⦃executionContinuation : ClightSemantics.Continuation (clightModel program runtime)⦄,
          executionContinuation.callContinuation =
              (ClightSemantics.Continuation.stop).callContinuation →
          ∀ (clightTail : List Clight.Statement) (sourceJoins : JoinEnv)
            (sourceResult : ExecResult (Runtime.model primitives)),
            LocatedRecursiveWith (some ⟨reserved, rootMemory, callee.declaration.type⟩)
              (some fun _ => True) program runtime primitives projectionIds callee.directContext
              callee.lowered .stop executionContinuation entryLocals rootAllocation sourceJoins
              sourceResult
              (RootFrame.resultRelation (some ⟨reserved, rootMemory, callee.declaration.type⟩)
                (ResultRelationAt ScalarHeapReady program runtime primitives projectionIds
                  (ClightSemantics.Continuation.stop).callContinuation entryLocals
                  rootAllocation))
              code clightTail (some ⟨callee.declaration.params.toList, callee.code⟩)
              (entryPremises := [ScalarHeapReady]))
    (stepRecursive :
      ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
        (rootAllocation : BlockAllocation) (reserved : Block → Prop) (rootMemory : Memory.State)
        ⦃declaration : LetDecl .impure⦄, letStep declaration →
        LetPreserves (fun _ => True) primitives declaration →
        ∀ ⦃env : JoinEnv⦄ ⦃next : Code .impure⦄
          ⦃executionContinuation : ClightSemantics.Continuation (clightModel program runtime)⦄,
          executionContinuation.callContinuation =
              (ClightSemantics.Continuation.stop).callContinuation →
          ∀ (clightTail : List Clight.Statement),
            (∀ ⦃sourceJoins : JoinEnv⦄, JoinEnv.Extends sourceJoins env →
              ∀ sourceResult : ExecResult (Runtime.model primitives),
                LocatedRecursiveWith (some ⟨reserved, rootMemory, callee.declaration.type⟩)
                  (some fun _ => True) program runtime primitives projectionIds
                  callee.directContext callee.lowered .stop executionContinuation entryLocals
                  rootAllocation sourceJoins sourceResult
                  (RootFrame.resultRelation (some ⟨reserved, rootMemory, callee.declaration.type⟩)
                    (ResultRelationAt ScalarHeapReady program runtime primitives projectionIds
                      (ClightSemantics.Continuation.stop).callContinuation entryLocals
                      rootAllocation))
                  next clightTail (some ⟨callee.declaration.params.toList, callee.code⟩)
                  (entryPremises := [ScalarHeapReady])) →
            ∀ ⦃sourceJoins : JoinEnv⦄, JoinEnv.Extends sourceJoins env →
              ∀ sourceResult : ExecResult (Runtime.model primitives),
                LocatedRecursiveWith (some ⟨reserved, rootMemory, callee.declaration.type⟩)
                  (some fun _ => True) program runtime primitives projectionIds
                  callee.directContext callee.lowered .stop executionContinuation entryLocals
                  rootAllocation sourceJoins sourceResult
                  (RootFrame.resultRelation (some ⟨reserved, rootMemory, callee.declaration.type⟩)
                    (ResultRelationAt ScalarHeapReady program runtime primitives projectionIds
                      (ClightSemantics.Continuation.stop).callContinuation entryLocals
                      rootAllocation))
                  (.let declaration next) clightTail
                  (some ⟨callee.declaration.params.toList, callee.code⟩)
                  (entryPremises := [ScalarHeapReady]))
    (checked :
      JoinBodyReady.check callee.directContext callee.declaration.type leafCheck letCheck []
        callee.code = true)
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (execution :
      Exec (Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState)) :
    ClightCallRunAt ScalarHeapReady program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) arguments state
      (Source.Model.leave state bodyState) result :=
  ClightCallRunAt.of_joinedRecursive callee (invariant := some fun _ => True)
    (fun reserved _ memory _ entryLocals _ rootAllocation _ clightTail =>
      JoinBodyReady.premisedRecursive argumentsEnvironment header literalHeader structural
        compatibility literalEnvironment literalRefinement
        (fun premise member => by
          rcases List.mem_singleton.mp member with rfl
          exact ScalarHeapReady.keepsJump)
        (fun premise member => by
          rcases List.mem_singleton.mp member with rfl
          exact ScalarHeapReady.keepsLetAssign)
        (fun _ returned _ sameCall _ _ _ => by
          rw [← sameCall]
          exact LocatedRecursiveWith.returnLocal_at
            (fun _ _ _ _ relation released holds =>
              EmbeddedConstructorScalarHeapRelation.freeLocals holds relation released)
            returned)
        (leafRecursive entryLocals rootAllocation reserved memory)
        (stepRecursive entryLocals rootAllocation reserved memory)
        (JoinBodyReady.check_sound (primitives := primitives) leafSound letSound [] callee.code
          checked)
        (fun _ _ found => by simp [JoinEnv.ofList, JoinEnv.empty] at found) rfl clightTail
        (JoinEnv.Extends.empty JoinEnv.empty) (.returned result bodyState))
    bound typed trivial
    (fun _ _ _ _ _ relation holds extension preservation =>
      holds.of_bindParams relation bound extension preservation)
    execution fun _ _ holds => holds

/- `JoinedCallee.scalarHeapCallRunAt` for a body with no leaf whose other `let` steps are the field
reads of `ScalarPrefix.readCheck` (`ScalarPrefix.premisedReadStep`), at the projection identifiers
of the generated header. -/
example {program : CheckedProgram} {runtime : Runtime.Interface}
    (callee : JoinedCallee program runtime) {primitives : Runtime.Primitives}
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
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq : program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (getters : GetterMembers program)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime) (clightContext := LP64ClightContext.context)
        callee.directContext callee.lowered.function)
    (littleEndian : primitives.byteOrder = .little)
    (checked :
      JoinBodyReady.check callee.directContext callee.declaration.type (fun _ => false)
        ScalarPrefix.readCheck [] callee.code = true)
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (execution :
      Exec (Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState)) :
    ClightCallRunAt ScalarHeapReady program runtime
      Program.GeneratedMainInlineHeader.identifiers.projection callee.lowered.function
      (GeneratedValueType · callee.declaration.type) arguments state
      (Source.Model.leave state bodyState) result :=
  callee.scalarHeapCallRunAt argumentsEnvironment header literalHeader structural compatibility
    literalEnvironment literalRefinement (leaf := fun _ => False)
    (fun _ impossible => Bool.false_ne_true impossible)
    (letStep := fun declaration => ScalarPrefix.readCheck declaration = true) (fun _ read => read)
    (fun _ _ _ _ _ impossible => False.elim impossible)
    (fun _ _ _ _ =>
      ScalarPrefix.premisedReadStep certificate composites_eq getters functionNames compatibility
        littleEndian (List.mem_singleton.mpr rfl)
        (fun premise member => by
          rcases List.mem_singleton.mp member with rfl
          exact ScalarHeapReady.keepsLetAssign))
    checked bound typed execution

/--
**The internal call of a callee with join points whose `let` steps are calls and field reads
keeps the scalar areas of the heap.** `JoinedCallee.scalarHeapCallRunAt` with no leaf, at the
projection identifiers of the generated header and the call relation `R` of `P`, for a body that
`JoinBodyReady.check` accepts with a `let` check whose `let`s are calls of `JoinCallStep`
(ordinary or extern) or field reads of `ScalarPrefix.readCheck` (`letSound`): the calls are
`JoinCallStep.scalarHeapStepRecursive`, from `closed` and the calls of `R` that refine under
`ScalarHeapReady` (`calls`; for the linked header externs, `Header.callsRefineAt_externLinks`),
and the reads `ScalarPrefix.premisedReadStep`. For every callee, body and call relation.
-/
theorem JoinedCallee.scalarHeapCallRunAt_of_steps {program : CheckedProgram}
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
    {letCheck : LetDecl .impure → Bool}
    (letSound :
      ∀ declaration, letCheck declaration = true →
        JoinCallStep program primitives callee.directContext callee.lowered.function functions P
            declaration ∨
          ScalarPrefix.readCheck declaration = true)
    (checked :
      JoinBodyReady.check callee.directContext callee.declaration.type (fun _ => false) letCheck
        [] callee.code = true)
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (bound :
      bindParams (Runtime.model { primitives with call := R }) callee.declaration.params.toList
        arguments (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (execution :
      Exec (Runtime.model { primitives with call := R }) JoinEnv.empty entryState callee.code
        (.returned result bodyState)) :
    ClightCallRunAt ScalarHeapReady program runtime
      Program.GeneratedMainInlineHeader.identifiers.projection callee.lowered.function
      (GeneratedValueType · callee.declaration.type) arguments state
      (Source.Model.leave state bodyState) result :=
  callee.scalarHeapCallRunAt (primitives := { primitives with call := R }) argumentsEnvironment
    header literalHeader structural compatibility literalEnvironment literalRefinement
    (leaf := fun _ => False) (fun _ impossible => Bool.false_ne_true impossible) letSound
    (fun _ _ _ _ _ impossible => False.elim impossible)
    (fun _ _ _ _ _ step =>
      step.elim (fun call => JoinCallStep.scalarHeapStepRecursive closed calls call) fun read =>
        ScalarPrefix.premisedReadStep (primitives := { primitives with call := R }) certificate
          composites_eq getters functionNames compatibility littleEndian
          (List.mem_singleton.mpr rfl)
          (fun premise member => by
            rcases List.mem_singleton.mp member with rfl
            exact ScalarHeapReady.keepsLetAssign)
          read)
    checked bound typed execution

/- The premises of `JoinedCallee.scalarHeapCallRunAt_of_steps` at the primitives of the source
model: every primitive step is a closed call (`Source.closedCall_prim`) and the linked header
externs refine under `ScalarHeapReady` (`Header.callsRefineAt_externLinks`), here for a body whose
`let` steps are field reads. -/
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
    (checked :
      JoinBodyReady.check callee.directContext callee.declaration.type (fun _ => false)
        ScalarPrefix.readCheck [] callee.code = true)
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (bound :
      bindParams (Runtime.model { Source.Model.prims with call := Source.Model.prim })
        callee.declaration.params.toList arguments (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (execution :
      Exec (Runtime.model { Source.Model.prims with call := Source.Model.prim }) JoinEnv.empty
        entryState callee.code (.returned result bodyState)) :
    ClightCallRunAt ScalarHeapReady program runtime
      Program.GeneratedMainInlineHeader.identifiers.projection callee.lowered.function
      (GeneratedValueType · callee.declaration.type) arguments state
      (Source.Model.leave state bodyState) result :=
  callee.scalarHeapCallRunAt_of_steps argumentsEnvironment header literalHeader structural
    compatibility literalEnvironment literalRefinement certificate composites_eq getters
    functionNames littleEndian (fun _ _ _ _ _ call => Source.closedCall_prim call)
    (Header.callsRefineAt_externLinks certified program checkedProgramInput literalHeader runtime
      Program.GeneratedMainInlineHeader.identifiers.projection linked undeclared
      (fun _ _ _ _ _ _ relation ready extension preservation =>
        ScalarHeapReady.keepsPreserveTarget relation extension preservation ready))
    (letCheck := ScalarPrefix.readCheck) (fun _ read => .inr read) checked bound typed execution

end CertiLean.CompCert.V318.Concrete.Runtime
