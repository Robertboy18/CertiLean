/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Heap.CountedSteps

/-!
# Counted bodies at the zero floor

The runs of a body with nonpersistent increments from callers whose memory has the counts
(`CountsReady 0`), at headroom 0: stuck counts are accepted and the increments ask no room.

* `CountedBodyReady.countedFramedLocatedRecursive_zero`: a `CountedBodyReady` body without shapes
  at the zero floor, at every headroom, has a `CountedFramedLocatedRecursive` simulation at
  headroom 0 and the fact `fun _ => True`: its entry asks only `CountsReady 0`, which asks no room
  beyond the encoding (`RefCount.Encodes.incrementFits_zero`), not `HeapInvariant` nor
  `CountsAbove`, and its increments ask no room (`LocatedEntryRelation.framedIncRecursive_zero`).
* `CountedBodyReady.entryCountedCallRun_zero`: such a body of a generated callee, run under the
  primitive calls of `primitives` (not under the closed calls of a module), is an
  `EntryCountedCallRun` at headroom 0: a `ClightCallRun` from every caller whose memory has the
  counts of the source state, stuck counts accepted, in writable count words (`CountsReady 0`).
* `CountedBodyReady.calleeBodyReadyAt`: a `CountedBodyReady` body without shapes at the zero floor
  is `CalleeBodyReadyAt … true`, the bodies that `BodyModule.validateAt` at `counted = true`
  certifies (`BodyModule.validateAt_sound`).
* `CountedClightCallRun.entryCountedCallRun`: a `CountedClightCallRun` is an `EntryCountedCallRun`
  at its entry headroom.
* `CalleeBodyReadyAt.countedClightCallRun_zero`: a body of a generated callee certified by
  `CalleeBodyReadyAt … counted`, for either value of `counted`, run under a call relation `R` of
  closed calls of the module over `primitives` (the primitive calls, or the closed calls of the
  module) whose typed calls are counted runs at headroom 0 (`CountedCallsRefine … 0 R`), is a
  `CountedClightCallRun` from headroom 0 to headroom 0 from the arguments of the parameters that
  are not void (`nonvoidEntries`): the counts of the caller's memory reach the callee's entry and
  `CountsReady 0` holds again after the return.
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
open CertiLean.Simulation.Concrete.Heap

namespace CountedBodyReady

/--
**The counted framed simulation of a body without shapes at the zero floor.**

Under the premises of `CalleeBodyReady.framedLocatedRecursive` (the callee `callee` of the module
`P` in the program assembled from `certified`, and a call relation `R` of closed calls whose typed
calls refine), every body `code` with `CountedBodyReady … shapes false headroom floor code` at a
floor that is zero at every local (`zero`), whose returns have the representation of `returnType`,
has a `CountedFramedLocatedRecursive` simulation in `callee.lowered` at `returnType` over the
primitives with calls `R`, at headroom 0 (for every `headroom`) and the fact `fun _ => True`, at
every function and execution continuation, root world, `reserved` blocks, root memory, join
environment and source result. Its count premise is `CountsReady 0`, which asks no room beyond the
encoding (`RefCount.Encodes.incrementFits_zero`) and accepts stuck counts. Its body has no single
decrement (`0 < floor x` fails), and its increments ask no room
(`LocatedEntryRelation.framedIncRecursive_zero`: a count without room ends `RefCount.stuck`, which
`CountsReady 0` accepts).
-/
theorem countedFramedLocatedRecursive_zero
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)}
    {primitives : Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    {callee : GeneratedCallee program runtime}
    {shapes : ShapeContext}
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {R : Source.CallRel (Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    (refined : CallsRefine program runtime projectionIds P functions R)
    (entries : CallsRefineEntries program runtime projectionIds P functions R)
    {shapedBody : Bool} {headroom : Nat} {floor : FVarId → Nat} {code : Code .impure}
    (ready :
      CountedBodyReady certified program runtime projectionIds P primitives functions callee
        shapes shapedBody headroom floor code)
    (unshaped : shapedBody = false)
    (zero : ∀ fvarId, floor fvarId = 0)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType code)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model { primitives with call := R })} :
    CountedFramedLocatedRecursive program runtime { primitives with call := R } projectionIds
      callee.directContext callee.lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory returnType sourceJoins sourceResult 0
      (fun _ => True) code := by
  have directTarget : callee.directContext.target = Surface.TargetModel.lp64 := by
    rw [callee.context_eq, baseContext_eq]
    exact certified.clight.source.envelope.functionSection.directTarget_eq
  induction ready with
  | ready ready =>
      exact CountedFramedLocatedRecursive.of_framed _ _
        (CalleeBodyReady.framedLocatedRecursive checkedProgramInput baseContext_eq closed
          refined (fun _ _ => entries) ready returnsReady)
  | shaped => simp at unshaped
  | inc includes header small _ nextRecursive =>
      exact
        LocatedEntryRelation.framedIncRecursive_zero (certified := certified)
          includes checkedProgramInput header directTarget callee.functionNames small
          (fun _ _ _ => trivial) (nextRecursive unshaped zero returnsReady.increment_next)
  | dec _ _ _ _ positive => simp [zero] at positive
  | checkedDec _ _ _ _ _ positive => simp [zero] at positive
  | persistentInc _ nextRecursive =>
      exact
        LocatedEntryRelation.countedPersistentIncRecursive
          (nextRecursive unshaped zero returnsReady.increment_next)
  | persistentDec decrementRefinement _ nextRecursive =>
      exact
        LocatedEntryRelation.countedPersistentDecRecursive
          (primitives := { primitives with call := R })
          ⟨decrementRefinement.decrement, decrementRefinement.delete⟩
          (nextRecursive unshaped zero returnsReady.decrement_next)

/--
**A counted body without shapes at the zero floor, under the primitive calls (claim level 1).**

Let `callee` be a generated callee of the module `P` in the program assembled from `certified`
(`checkedProgramInput`), emitted in the context of the function section `resolved`, whose body
`callee.code` is `CountedBodyReady` without shapes at `headroom` and the zero floor, over the
primitives `primitives` whose typed calls refine over `functions` (`CallsRefine`). Then every
terminating run of `callee.code` in the model of `primitives` (whose calls are the primitive calls
`primitives.call`, not the closed calls of `P`), entered with arguments of the parameter types
bound in the frame `Source.Model.enter state`, to `result` in `bodyState`, is an
`EntryCountedCallRun` of `callee.lowered.function` at headroom 0 from `state` to
`Source.Model.leave state bodyState` with `result`, which has the generated type of the
declaration's result type: a `ClightCallRun` from every caller whose memory has the counts of
`state` and a writable count word in every object (`CountsReady 0`, which asks no room beyond the
encoding, `RefCount.Encodes.incrementFits_zero`; stuck counts accepted), with no room for the
`headroom` increments of the body.
-/
theorem entryCountedCallRun_zero
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    (checkedProgramInput : program.input = certified.program)
    (refined : CallsRefine program runtime projectionIds P functions primitives.call)
    (entries : CallsRefineEntries program runtime projectionIds P functions primitives.call)
    (callee : GeneratedCallee program runtime)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {shapes : ShapeContext} {headroom : Nat}
    (ready :
      CountedBodyReady certified program runtime projectionIds P primitives functions callee
        shapes false headroom (fun _ => 0) callee.code)
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (execution :
      Exec (Runtime.model primitives) .empty entryState callee.code
        (.returned result bodyState)) :
    EntryCountedCallRun program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) 0 arguments state
      (Source.Model.leave state bodyState) result := by
  have entryTyped : SourceStateTyped callee.directContext entryState :=
    SourceStateTyped.of_bindParams callee.parameterTypes typed
      (SourceStateTyped.enter callee.directContext state) bound
  exact EntryCountedCallRun.of_countedFramedLocatedRecursive callee
    (primitives := primitives) (fact := fun _ => True)
    (fun _ _ _ _ _ =>
      ready.countedFramedLocatedRecursive_zero checkedProgramInput baseContext_eq
        (R := primitives.call) (fun _ _ _ _ _ call => Source.closedCall_prim call) refined entries
        rfl
        (fun _ => rfl) callee.returnTypesReady)
    bound entryTyped trivial execution

/-- A `CountedBodyReady` body without shapes at the zero floor is certified by
`CalleeBodyReadyAt … true`: a `CalleeBodyReady` body by `CalleeBodyReady.counted`, an increment
`inc x n c false` with `n ≤ 0x10000` by `CalleeBodyReadyAt.inc`, the persistent increments and
decrements by the constructors of the same name, and no single decrement is at the zero floor
(`0 < floor x` fails). -/
theorem calleeBodyReadyAt
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    {callee : GeneratedCallee program runtime} {shapes : ShapeContext}
    {shapedBody : Bool} {headroom : Nat} {floor : FVarId → Nat} {code : Code .impure}
    (ready :
      CountedBodyReady certified program runtime projectionIds P primitives functions callee
        shapes shapedBody headroom floor code)
    (unshaped : shapedBody = false)
    (zero : ∀ fvarId, floor fvarId = 0) :
    CalleeBodyReadyAt certified program runtime projectionIds P primitives functions callee true []
      code := by
  induction ready with
  | ready ready => exact ready.counted
  | shaped => simp at unshaped
  | inc includes header small _ nextReady =>
      exact .inc rfl includes header small (nextReady unshaped zero)
  | dec _ _ _ _ positive => simp [zero] at positive
  | checkedDec _ _ _ _ _ positive => simp [zero] at positive
  | persistentInc _ nextReady => exact .persistentInc (nextReady unshaped zero)
  | persistentDec decrementRefinement _ nextReady =>
      exact .persistentDec decrementRefinement (nextReady unshaped zero)

end CountedBodyReady

/-- A `CountedClightCallRun` from `headroom` to `finalHeadroom` is an `EntryCountedCallRun` at
`headroom`: it drops the counts after the return (`CountsReady finalHeadroom`). -/
theorem CountedClightCallRun.entryCountedCallRun
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped : Runtime.Value → Prop} {headroom finalHeadroom : Nat}
    {arguments : List Runtime.Value} {state finalState : Runtime.State} {result : Runtime.Value}
    (run :
      CountedClightCallRun program runtime projectionIds function resultTyped headroom
        finalHeadroom arguments state finalState result) :
    EntryCountedCallRun program runtime projectionIds function resultTyped headroom arguments
      state finalState result := by
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary relation counts valid related casted
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extended, preserved,
      finalRelation, _, value, typed⟩ :=
    run reserved allocation memory argumentValues caller callerLocals callerTemps continuation
      temporary relation counts valid related casted
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extended, preserved,
    finalRelation, value, typed⟩

/--
An `EntryCountedCallRun` of a Clight function with one C parameter per parameter of `parameters`
that is not void, from the entries of a list `arguments` (one entry per parameter) at the
parameters that are not void (`nonvoidEntries`), is its `EntryCountedCallRun` from `arguments`:
argument values related to `arguments` and cast to the C parameters are as many as the parameters
that are not void and as the parameters, so no parameter is void and `nonvoidEntries` keeps every
argument (`BlockAllocation.ArgumentsRelation.nonvoid`). With a void parameter there are no such
argument values, and the conclusion holds vacuously.
-/
theorem EntryCountedCallRun.allArguments {program : CheckedProgram}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {function : Clight.Function} {resultTyped : Runtime.Value → Prop} {headroom : Nat}
    {parameters : List (Param .impure)} {arguments : List Runtime.Value}
    {state finalState : Runtime.State} {result : Runtime.Value}
    (length : parameters.length = arguments.length)
    (filtered :
      (parameters.filter fun parameter => !parameter.type.isVoid).length =
        function.parameters.length)
    (run :
      EntryCountedCallRun program runtime projectionIds function resultTyped headroom
        (nonvoidEntries parameters arguments) state finalState result) :
    EntryCountedCallRun program runtime projectionIds function resultTyped headroom arguments
      state finalState result :=
  fun reserved allocation memory argumentValues caller callerLocals callerTemps continuation
      temporary relation counts valid related casted =>
    run reserved allocation memory argumentValues caller callerLocals callerTemps continuation
      temporary relation counts valid (related.nonvoid length filtered casted) casted

/--
**A certified body of a generated callee under counted primitive calls (claim level 1).**

Let `callee` be a generated callee of the module `P` in the program assembled from `certified`
(`checkedProgramInput`), emitted in the context of the function section `resolved`, whose body
`callee.code` is certified by `CalleeBodyReadyAt … counted` for either value of `counted`, over the
primitives `primitives`, and let `R` be a call relation contained in the closed calls of `P` over
`primitives.call` (`closed`: the primitive calls `primitives.call`, by `Source.closedCall_prim`, or
the closed calls themselves) whose typed calls are counted runs over `functions` at headroom 0
(`CountedCallsRefine … 0 R`), also from the arguments that the C functions take when the callee's
name is the name of a declaration of `P` and another declaration of `P` has a different name
(`entries`, which a module of one declaration satisfies at once). Then
every terminating run of `callee.code` in the model of `primitives` with the calls `R`, entered
with arguments of the parameter types bound in the frame
`Source.Model.enter state`, to `result` in `bodyState`, is a `CountedClightCallRun` of
`callee.lowered.function` from headroom 0 to headroom 0 from the arguments of the parameters that
are not void (`nonvoidEntries`, the arguments that the C function takes), from `state` to
`Source.Model.leave state bodyState` with `result`, which has the generated type of the
declaration's result type: from every caller whose memory has the counts of `state` in writable
count words, stuck counts accepted (`CountsReady 0`, which asks no room beyond the encoding,
`RefCount.Encodes.incrementFits_zero`), the call returns with `CountsReady 0` of the final state.
The nonpersistent increments of the body ask no room (`countedIncRecursive_zero`: a count without
room saturates to `RefCount.stuck`), by `CalleeBodyReadyWith.countedReturnRecursive` at headroom 0.
-/
theorem CalleeBodyReadyAt.countedClightCallRun_zero
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    (checkedProgramInput : program.input = certified.program)
    {R : Source.CallRel (Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    (refined : CountedCallsRefine program runtime projectionIds P functions 0 R)
    (callee : GeneratedCallee program runtime)
    (entries :
      (∃ d ∈ P, d.name = callee.declaration.name) → (∃ d ∈ P, d.name ≠ callee.declaration.name) →
        CountedCallsRefineEntries program runtime projectionIds P functions 0 R)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {counted : Bool}
    (ready :
      CalleeBodyReadyAt certified program runtime projectionIds P primitives functions callee
        counted [] callee.code)
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (bound :
      bindParams (Runtime.model { primitives with call := R }) callee.declaration.params.toList
        arguments (Source.Model.enter state) = some entryState)
    (execution :
      Exec (Runtime.model { primitives with call := R }) .empty entryState callee.code
        (.returned result bodyState)) :
    CountedClightCallRun program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) 0 0
      (nonvoidEntries callee.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result := by
  have entryTyped : SourceStateTyped callee.directContext entryState :=
    SourceStateTyped.of_bindParams callee.parameterTypes typed
      (SourceStateTyped.enter callee.directContext state) bound
  refine CountedClightCallReturn.callRun ?_
  exact CountedClightCallReturn.of_countedReturnRecursive callee
    (primitives := { primitives with call := R }) (fact := fun _ => True)
    (fun _ _ _ _ _ =>
      CalleeBodyReadyWith.countedReturnRecursive checkedProgramInput baseContext_eq closed refined
        entries (by decide) (Nat.le_refl 0) (fun _ => rfl) ready callee.returnTypesReady
        (statics := ⟨[], fun _ => .tagged 0⟩) (value := fun _ => .tagged 0)
        (fun _ member => nomatch member) (fun member => nomatch member)
        (fun _ member => nomatch member) (fun _ member => nomatch member)
        (fun _ member => nomatch member))
    bound entryTyped trivial execution

end CertiLean.CompCert.V318.Concrete.Runtime
