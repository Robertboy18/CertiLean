/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.Callee
public import CertiLean.Simulation.Contract.Call

/-!
# The call knot under an invariant

`callsRefine_closeCalls` (Simulation/Concrete/Call/Module.lean) closes the calls of a module:
from the refinement of its primitive calls at every world (`CallsRefine`) and of its bodies
(`BodiesRefine`), every typed closed call is a `ModuleCallRun`. The calls of the `Nat`
comparisons refine only at the worlds and memories that the ghost of the contracts ties
(`CallsRefineAt (MpzTied ghost entry)`, `NatComparison.callsRefineAt_prim`), so this module
states the knot at an invariant `good` of the world, the source state and the memory
(`ClightCallRunAt`, `ModuleCallRunAt` and `CallsRefineAt`, Simulation/Concrete/Call/Module.lean):

* `ClightCallRunAt.mono`: a call run under `good` with a weaker result predicate;
* `ClightCallRunAt.of_related` and its case `ClightCallRunAt.of_good`: a call run under one tie is
  one under another that the state relation of the call makes equivalent;
* `BodiesRefineAt good`: `BodiesRefine` with the call relations whose typed calls refine
  under `good` and the bodies' call runs under `good`, from the arguments of the parameters that
  are not void (`nonvoidEntries`);
* `ClightCallRunAt.allArguments`: such a run of a function with one C parameter per parameter
  that is not void is its run from all arguments;
* `moduleCallRunAt_of_closedCall` and `callsRefineAt_closeCalls`: from
  `CallsRefineAt good` of the primitive calls, `BodiesRefineAt good` and functions with one C
  parameter per parameter that is not void, every typed closed call is a `ModuleCallRunAt good`,
  by `Source.closedCall_induction` as for `moduleCallRun_of_closedCall`;
* `ModuleCallRunOn pre good`, `CallsRefineOn pre good`, `BodiesRefineOn pre good` and the knot
  `moduleCallRunOn_of_closedCall`: the same from the calls of a precondition `pre` of the called
  name, the arguments and the caller state, with the bodies' runs from all arguments;
  `moduleCallRunAt_of_closedCall` is the knot at `pre = fun _ _ _ => True` (`CallsRefineAt.on`,
  `ModuleCallRunOn.at`) after `ClightCallRunAt.allArguments`.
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
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge

/-- A call run under `good` is one with every result predicate that its result predicate gives
for the result (`ClightCallRunBetween.mono`). -/
theorem ClightCallRunAt.mono
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped weaker : CertiLean.Runtime.Value → Prop}
    {arguments : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (weaken : resultTyped result → weaker result)
    (run :
      ClightCallRunAt good program runtime projectionIds function resultTyped arguments state
        finalState result) :
    ClightCallRunAt good program runtime projectionIds function weaker arguments state
      finalState result :=
  ClightCallRunBetween.mono weaken (fun holds => holds) (fun holds => holds) run

section Tie

variable {good other : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
  {resultTyped : CertiLean.Runtime.Value → Prop} {arguments : List CertiLean.Runtime.Value}
  {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}

/-- A call run under `good` is one under `other` when the state relation of the call gives each from
the other: `good` from `other` at the call, and `other` from `good` at its end. -/
theorem ClightCallRunAt.of_related
    (before : ∀ ⦃reserved allocation memory⦄,
      AllocationStateRelation projectionIds reserved allocation state memory →
        other allocation state memory → good allocation state memory)
    (after : ∀ ⦃reserved allocation memory⦄,
      AllocationStateRelation projectionIds reserved allocation finalState memory →
        good allocation finalState memory → other allocation finalState memory)
    (run : ClightCallRunAt good program runtime projectionIds function resultTyped arguments state
      finalState result) :
    ClightCallRunAt other program runtime projectionIds function resultTyped arguments state
      finalState result :=
  fun _ _ _ _ _ _ _ _ _ relation holds valid related casted =>
    have ⟨value, memory, world, traces, steps, extension, frame, final, held, rest⟩ :=
      run _ _ _ _ _ _ _ _ _ relation (before relation holds) valid related casted
    ⟨value, memory, world, traces, steps, extension, frame, final, after final held, rest⟩

/-- A call run under `good` is a call run under `other` when `other` gives `good` at the call and
`good` gives `other` at its end. -/
theorem ClightCallRunAt.of_good
    (before : ∀ ⦃allocation callState memory⦄,
      other allocation callState memory → good allocation callState memory)
    (after : ∀ ⦃allocation callState memory⦄,
      good allocation callState memory → other allocation callState memory)
    (run :
      ClightCallRunAt good program runtime projectionIds function resultTyped arguments state
        finalState result) :
    ClightCallRunAt other program runtime projectionIds function resultTyped arguments state
      finalState result :=
  run.of_related (fun _ _ _ _ held => before held) fun _ _ _ _ held => after held

end Tie

/--
`BodiesRefine` under the invariant `good` of the memory: for every call relation `R` contained in
the closed calls of the module `P` whose typed calls refine under `good` (`CallsRefineAt`), every
terminating run of the body of a declaration of `P` under `R`, entered with arguments of the
parameter types, is a `ClightCallRunAt good` of the declaration's function in `functions` from the
arguments of the parameters that are not void (`nonvoidEntries`), the arguments that the C function
takes, whose result has the generated type of the declaration's result type.
-/
def BodiesRefineAt
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure))
    (primitives : CertiLean.Runtime.Primitives)
    (functions : Name → Option Clight.Function) : Prop :=
  ∀ R : Source.CallRel (CertiLean.Runtime.model primitives),
    (∀ name arguments state finalState result, R name arguments state finalState result →
      Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
        Source.Model.enter Source.Model.leave name arguments state finalState result) →
    CallsRefineAt good program runtime projectionIds P functions R →
    ∀ d ∈ P, ∀ body, d.value = .code body → ∀ function, functions d.name = some function →
      ∀ arguments state entryState result bodyState,
        ParametersTyped d.params.toList arguments →
        bindParams (CertiLean.Runtime.model primitives) d.params.toList arguments
            (Source.Model.enter state) = some entryState →
        Exec (Source.withCall (CertiLean.Runtime.model primitives) R) .empty entryState body
            (.returned result bodyState) →
        ClightCallRunAt good program runtime projectionIds function
          (GeneratedValueType · d.type) (nonvoidEntries d.params.toList arguments) state
          (Source.Model.leave state bodyState) result

/--
`BodiesRefineAt` with one more premise on the call relation `R`: its typed calls of a declaration
of `P` also refine from the arguments the C function takes (`EntriesRun`). At a void parameter the
all-arguments premise `CallsRefineAt` says nothing, and this one carries the calls.
-/
def BodiesRefineAtEntries
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure))
    (primitives : CertiLean.Runtime.Primitives)
    (functions : Name → Option Clight.Function) : Prop :=
  ∀ R : Source.CallRel (CertiLean.Runtime.model primitives),
    (∀ name arguments state finalState result, R name arguments state finalState result →
      Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
        Source.Model.enter Source.Model.leave name arguments state finalState result) →
    CallsRefineAt good program runtime projectionIds P functions R →
    CallsRefineWith (fun name => EntriesRun (ClightCallRunAt good program runtime projectionIds) P
      name) P functions R →
    ∀ d ∈ P, ∀ body, d.value = .code body → ∀ function, functions d.name = some function →
      ∀ arguments state entryState result bodyState,
        ParametersTyped d.params.toList arguments →
        bindParams (CertiLean.Runtime.model primitives) d.params.toList arguments
            (Source.Model.enter state) = some entryState →
        Exec (Source.withCall (CertiLean.Runtime.model primitives) R) .empty entryState body
            (.returned result bodyState) →
        ClightCallRunAt good program runtime projectionIds function
          (GeneratedValueType · d.type) (nonvoidEntries d.params.toList arguments) state
          (Source.Model.leave state bodyState) result

/-- `BodiesRefineAt` gives `BodiesRefineAtEntries`, which only adds a premise. -/
theorem BodiesRefineAt.entries
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    (bodies : BodiesRefineAt good program runtime projectionIds P primitives functions) :
    BodiesRefineAtEntries good program runtime projectionIds P primitives functions :=
  fun R closed refined _ => bodies R closed refined

/--
A run of a Clight function with one C parameter per non-void parameter of `parameters` under the
invariant `good`, from the non-void entries (`nonvoidEntries`) of a list `arguments` with one entry
per parameter, is its run from `arguments` (`ClightCallRunBetween.allArguments`). -/
theorem ClightCallRunAt.allArguments
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped : CertiLean.Runtime.Value → Prop} {parameters : List (Param .impure)}
    {arguments : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value} (length : parameters.length = arguments.length)
    (filtered : (parameters.filter (!·.type.isVoid)).length = function.parameters.length)
    (run : ClightCallRunAt good program runtime projectionIds function resultTyped
      (nonvoidEntries parameters arguments) state finalState result) :
    ClightCallRunAt good program runtime projectionIds function resultTyped arguments state
      finalState result :=
  ClightCallRunBetween.allArguments length filtered run

/-- `ModuleCallRunAt` from the calls of the precondition `pre`: a source call of `name` that
`functions` maps to a Clight function keeps every local read of the caller, and, when `pre` holds
of `name`, the arguments and the caller state, the mapped function has a `ClightCallRunAt good`
for it whose result has the type of a declaration of the module `P` named `name`. -/
def ModuleCallRunOn
    (pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (P : List (Decl .impure))
    (functions : Name → Option Clight.Function) (name : Name)
    (arguments : List CertiLean.Runtime.Value) (state finalState : CertiLean.Runtime.State)
    (result : CertiLean.Runtime.Value) : Prop :=
  ∀ function, functions name = some function →
    (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
      (pre name arguments state →
        ClightCallRunAt good program runtime projectionIds function (ModuleResultTyped P name)
          arguments state finalState result)

/-- `CallsRefineAt` from the calls of the precondition `pre`: every typed call of the call
relation `calls` for the module `P` is a `ModuleCallRunOn pre good` for `functions`. -/
def CallsRefineOn
    (pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (P : List (Decl .impure))
    (functions : Name → Option Clight.Function)
    (calls :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) : Prop :=
  ∀ name arguments state finalState result,
    typedCalls P calls name arguments state finalState result →
      ModuleCallRunOn pre good program runtime projectionIds P functions name arguments state
        finalState result

/-- `BodiesRefineAt` from the calls of the precondition `pre`: for every call relation `R` contained
in the closed calls of the module `P` whose typed calls refine under `good` from the calls of
`pre` (`CallsRefineOn`), every terminating run of the body of a declaration `d` of `P` under `R`,
entered with arguments of the parameter types from a caller state at which `pre` holds of
`d.name` and the arguments, is a `ClightCallRunAt good` of the declaration's function in
`functions` whose result has the generated type of the declaration's result type. -/
def BodiesRefineOn
    (pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (P : List (Decl .impure))
    (primitives : CertiLean.Runtime.Primitives) (functions : Name → Option Clight.Function) :
    Prop :=
  ∀ R : Source.CallRel (CertiLean.Runtime.model primitives),
    (∀ name arguments state finalState result, R name arguments state finalState result →
      Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
        Source.Model.enter Source.Model.leave name arguments state finalState result) →
    CallsRefineOn pre good program runtime projectionIds P functions R →
    ∀ d ∈ P, ∀ body, d.value = .code body → ∀ function, functions d.name = some function →
      ∀ arguments state entryState result bodyState,
        ParametersTyped d.params.toList arguments →
        pre d.name arguments state →
        bindParams (CertiLean.Runtime.model primitives) d.params.toList arguments
            (Source.Model.enter state) = some entryState →
        Exec (Source.withCall (CertiLean.Runtime.model primitives) R) .empty entryState body
            (.returned result bodyState) →
        ClightCallRunAt good program runtime projectionIds function
          (GeneratedValueType · d.type) arguments state (Source.Model.leave state bodyState)
          result

/-- Calls that refine under `good` (`CallsRefineAt`) refine under `good` from the calls of every
precondition `pre` (`CallsRefineOn`). -/
theorem CallsRefineAt.on
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    {calls :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (refines : CallsRefineAt good program runtime projectionIds P functions calls) :
    CallsRefineOn pre good program runtime projectionIds P functions calls :=
  fun name arguments state finalState result called function mapped =>
    ⟨(refines name arguments state finalState result called function mapped).1,
      fun _ => (refines name arguments state finalState result called function mapped).2⟩

/-- A `ModuleCallRunOn pre good` at a call of `pre` is a `ModuleCallRunAt good`. -/
theorem ModuleCallRunOn.at
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function} {name : Name}
    {arguments : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (run :
      ModuleCallRunOn pre good program runtime projectionIds P functions name arguments state
        finalState result)
    (holds : pre name arguments state) :
    ModuleCallRunAt good program runtime projectionIds P functions name arguments state
      finalState result := fun function mapped =>
  ⟨(run function mapped).1, (run function mapped).2 holds⟩

/--
**The call knot from the calls of a precondition.** If the typed primitive calls refine under
`good` from the calls of `pre` (`CallsRefineOn pre good P functions primitives.call`) and so do
the bodies of `P` (`BodiesRefineOn`), every typed closed call of `P` over `primitives.call` is a
`ModuleCallRunOn pre good`, by `Source.closedCall_induction`: `pre` is needed only at the calls.
-/
theorem moduleCallRunOn_of_closedCall
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    (primitiveRuns :
      CallsRefineOn pre good program runtime projectionIds P functions primitives.call)
    (bodies : BodiesRefineOn pre good program runtime projectionIds P primitives functions)
    {name : Name} {arguments : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (call :
      typedCalls P
        (Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
          Source.Model.enter Source.Model.leave)
        name arguments state finalState result) :
    ModuleCallRunOn pre good program runtime projectionIds P functions name arguments state
      finalState result := by
  refine Source.closedCall_induction
    (T := fun name arguments state finalState result =>
      ModuleArgumentsTyped P name arguments →
        ModuleCallRunOn pre good program runtime projectionIds P functions name arguments state
          finalState result)
    ?_ ?_ call.2 call.1
  · intro name arguments state finalState result primitive typed
    exact primitiveRuns name arguments state finalState result ⟨typed, primitive⟩
  · intro R closed refined d member body value arguments state entryState result bodyState
      bound execution typed function mapped
    exact ⟨fun _ => rfl, fun holds =>
      (bodies R closed (fun _ _ _ _ _ call => refined _ _ _ _ _ call.2 call.1) d member body value
        function mapped arguments state entryState result bodyState (typed d member rfl) holds
        bound execution).mono fun resultTyped _ => ⟨d, member, rfl, resultTyped⟩⟩

/--
**The call knot under an invariant of the memory.** If the typed primitive calls refine under `good`
(`CallsRefineAt good P functions primitives.call`) and the bodies of `P` refine under `good`
(`BodiesRefineAt`), and every function that `functions` maps a declaration of `P` to has one C
parameter per parameter of it that is not void (`length`), every typed closed call of `P` over
`primitives.call` is a `ModuleCallRunAt good`: it keeps the caller's local reads, and the function
that `functions` maps the called name to runs on Clight from every caller world and state of
`good`, to a final world and state of `good`, with a result of the generated type of the called
declaration's result type (`ClightCallRunAt.allArguments`). It is
`moduleCallRunOn_of_closedCall` at `pre = fun _ _ _ => True`.
-/
theorem moduleCallRunAt_of_closedCall
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    (primitiveRuns :
      CallsRefineAt good program runtime projectionIds P functions primitives.call)
    (bodies : BodiesRefineAt good program runtime projectionIds P primitives functions)
    (length : ∀ d ∈ P, ∀ function, functions d.name = some function →
      (d.params.toList.filter (!·.type.isVoid)).length = function.parameters.length)
    {name : Name} {arguments : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (call :
      typedCalls P
        (Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
          Source.Model.enter Source.Model.leave)
        name arguments state finalState result) :
    ModuleCallRunAt good program runtime projectionIds P functions name arguments state
      finalState result :=
  (moduleCallRunOn_of_closedCall (pre := fun _ _ _ => True)
    primitiveRuns.on
    (fun R closed refined d member body value function mapped arguments state entryState result
        bodyState typed _ bound execution =>
      ClightCallRunAt.allArguments (bindParams_length_eq_of_some bound)
        (length d member function mapped)
        (bodies R closed (fun _ _ _ _ _ called => (refined _ _ _ _ _ called).at trivial) d member
          body value function mapped arguments state entryState result bodyState typed bound
          execution))
    call).at trivial

/-- Under the hypotheses of `moduleCallRunAt_of_closedCall` for the primitives with the partial
applications at the arities of `P`, the typed calls of the model of `closeCalls P primitives`
refine under `good`. -/
theorem callsRefineAt_closeCalls
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    (primitiveRuns :
      CallsRefineAt good program runtime projectionIds P functions primitives.call)
    (bodies :
      BodiesRefineAt good program runtime projectionIds P
        (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions)
    (length : ∀ d ∈ P, ∀ function, functions d.name = some function →
      (d.params.toList.filter (!·.type.isVoid)).length = function.parameters.length) :
    CallsRefineAt good program runtime projectionIds P functions
      (primitives.closeCalls P).call :=
  fun _ _ _ _ _ call =>
    moduleCallRunAt_of_closedCall
      (primitives := primitives.withPartialApply (GlobalInfo.ofDecls P)) primitiveRuns bodies length
      call

/-- **The knot from the arguments that the C functions take, under `good`.** When the typed calls
of `primitives` refine under `good` from the arguments that the C functions take
(`primitiveRuns`; `CallsRefineWith.entries` gives them for primitives whose names no declaration
of `P` has), the C function of every declaration of `P` has one parameter per non-void
parameter (`length`), and the bodies of `P` over the primitives with the partial applications at
the arities of `P` refine at the entries knot (`BodiesRefineAtEntries`), then the typed calls of
the model of `closeCalls P primitives` refine under `good` from the arguments that the C functions
take (`EntriesRun`): `callsRefineWith_closeCalls` at `EntriesRun`, where the bodies get the
all-arguments premise from the entries one (`CallsRefineWith.ofEntries`). -/
theorem callsRefineEntriesAt_closeCalls
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    (primitiveRuns :
      CallsRefineWith
        (fun name => EntriesRun (ClightCallRunAt good program runtime projectionIds) P name) P
        functions primitives.call)
    (length : ∀ d ∈ P, ∀ function, functions d.name = some function →
      (d.params.toList.filter (!·.type.isVoid)).length = function.parameters.length)
    (bodies :
      BodiesRefineAtEntries good program runtime projectionIds P
        (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions) :
    CallsRefineWith
      (fun name => EntriesRun (ClightCallRunAt good program runtime projectionIds) P name) P
      functions (primitives.closeCalls P).call :=
  callsRefineWith_closeCalls
    (run := fun name => EntriesRun (ClightCallRunAt good program runtime projectionIds) P name)
    (fun _ _ _ _ _ _ _ _ weaken entries => EntriesRun.imp entries fun _ ran => ran.mono weaken)
    primitiveRuns
    (fun _ closed refined d member body value function mapped arguments state entryState result
        bodyState typed bound execution =>
      .inl ⟨d, member, rfl, bodies _ closed
        (CallsRefineWith.ofEntries (run := ClightCallRunAt good program runtime projectionIds)
          (fun _ _ _ _ _ _ _ length filtered ran => ClightCallRunAt.allArguments length filtered
            ran)
          length refined)
        refined d member body value function mapped arguments state entryState result bodyState
        typed bound execution⟩)

/--
`BodiesRefineOn` with one more premise on the call relation `R`: its typed calls of a declaration
of `P` at which `pre` holds also refine from the arguments the C function takes (`EntriesRun`), and
every terminating run of the body of a declaration `d` of `P` under `R` from a caller state at
which `pre` holds of `d.name` and the arguments runs the declaration's function from the arguments
of the parameters of `d` that are not void (`nonvoidEntries`). It is `BodiesRefineAtEntries` from
the calls of the precondition `pre`.
-/
def BodiesRefineOnEntries
    (pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (P : List (Decl .impure))
    (primitives : CertiLean.Runtime.Primitives) (functions : Name → Option Clight.Function) :
    Prop :=
  ∀ R : Source.CallRel (CertiLean.Runtime.model primitives),
    (∀ name arguments state finalState result, R name arguments state finalState result →
      Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
        Source.Model.enter Source.Model.leave name arguments state finalState result) →
    CallsRefineOn pre good program runtime projectionIds P functions R →
    CallsRefineWith
      (fun name function resultTyped arguments state finalState result =>
        pre name arguments state →
          EntriesRun (ClightCallRunAt good program runtime projectionIds) P name function
            resultTyped arguments state finalState result)
      P functions R →
    ∀ d ∈ P, ∀ body, d.value = .code body → ∀ function, functions d.name = some function →
      ∀ arguments state entryState result bodyState,
        ParametersTyped d.params.toList arguments →
        pre d.name arguments state →
        bindParams (CertiLean.Runtime.model primitives) d.params.toList arguments
            (Source.Model.enter state) = some entryState →
        Exec (Source.withCall (CertiLean.Runtime.model primitives) R) .empty entryState body
            (.returned result bodyState) →
        ClightCallRunAt good program runtime projectionIds function
          (GeneratedValueType · d.type) (nonvoidEntries d.params.toList arguments) state
          (Source.Model.leave state bodyState) result

/-- Typed calls that refine under `good` from the calls of `pre` and from the arguments that the C
functions take (`EntriesRun`) refine under `good` from the calls of `pre` (`CallsRefineOn`), when
every function that `functions` maps a declaration of `P` to has one C parameter per non-void
parameter of it (`length`): `CallsRefineWith.ofEntries` at the calls at which `pre` holds. -/
theorem CallsRefineOn.ofEntries
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    {calls :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (length :
      ∀ d ∈ P, ∀ function, functions d.name = some function →
        (d.params.toList.filter fun parameter => !parameter.type.isVoid).length =
          function.parameters.length)
    (refined :
      CallsRefineWith
        (fun name function resultTyped arguments state finalState result =>
          pre name arguments state →
            EntriesRun (ClightCallRunAt good program runtime projectionIds) P name function
              resultTyped arguments state finalState result)
        P functions calls) :
    CallsRefineOn pre good program runtime projectionIds P functions calls :=
  fun name arguments state finalState result typed function mapped =>
    ⟨(refined name arguments state finalState result typed function mapped).1, fun holds =>
      (CallsRefineWith.ofEntries (run := ClightCallRunAt good program runtime projectionIds)
        (calls := fun name arguments state finalState result =>
          calls name arguments state finalState result ∧ pre name arguments state)
        (fun _ _ _ _ _ _ _ length filtered ran => ClightCallRunAt.allArguments length filtered ran)
        length
        (fun _ _ _ _ _ typed function mapped =>
          have ⟨reads, ran⟩ := refined _ _ _ _ _ ⟨typed.1, typed.2.1⟩ function mapped
          ⟨reads, ran typed.2.2⟩)
        name arguments state finalState result ⟨typed.1, typed.2, holds⟩ function mapped).2⟩

/-- Typed calls of names that no declaration of `P` has (`outside`) that refine under `good` from
the calls of `pre` (`CallsRefineOn`) refine, at a call of `pre`, from the arguments that the C
functions take: `EntriesRun` at a name that `P` does not declare is the run from all the
arguments. -/
theorem CallsRefineOn.entries
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    {calls :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (outside :
      ∀ name arguments state finalState result, calls name arguments state finalState result →
        ∀ d ∈ P, d.name ≠ name)
    (refined : CallsRefineOn pre good program runtime projectionIds P functions calls) :
    CallsRefineWith
      (fun name function resultTyped arguments state finalState result =>
        pre name arguments state →
          EntriesRun (ClightCallRunAt good program runtime projectionIds) P name function
            resultTyped arguments state finalState result)
      P functions calls :=
  fun name arguments state finalState result typed function mapped =>
    have ⟨reads, ran⟩ := refined name arguments state finalState result typed function mapped
    ⟨reads, fun holds => .inr ⟨outside name arguments state finalState result typed.2, ran holds⟩⟩

/-- **The knot from the arguments that the C functions take, from the calls of a precondition.**
When the typed calls of `primitives` refine under `good` from the calls of `pre` and from the
arguments that the C functions take (`primitiveRuns`; `CallsRefineOn.entries` gives them for
primitives whose names no declaration of `P` has), the C function of every declaration of `P` has
one parameter per non-void parameter (`length`), and the bodies of `P` over the primitives with
the partial applications at the arities of `P` refine in both argument forms
(`BodiesRefineOnEntries`), then the typed calls of the model of `closeCalls P primitives` refine
under `good` from the calls of `pre` and from the arguments that the C functions take:
`callsRefineWith_closeCalls`, where the bodies get the all-arguments premise from the entries one
(`CallsRefineOn.ofEntries`). -/
theorem callsRefineEntriesOn_closeCalls
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    (primitiveRuns :
      CallsRefineWith
        (fun name function resultTyped arguments state finalState result =>
          pre name arguments state →
            EntriesRun (ClightCallRunAt good program runtime projectionIds) P name function
              resultTyped arguments state finalState result)
        P functions primitives.call)
    (length :
      ∀ d ∈ P, ∀ function, functions d.name = some function →
        (d.params.toList.filter fun parameter => !parameter.type.isVoid).length =
          function.parameters.length)
    (bodies :
      BodiesRefineOnEntries pre good program runtime projectionIds P
        (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions) :
    CallsRefineWith
      (fun name function resultTyped arguments state finalState result =>
        pre name arguments state →
          EntriesRun (ClightCallRunAt good program runtime projectionIds) P name function
            resultTyped arguments state finalState result)
      P functions (primitives.closeCalls P).call :=
  callsRefineWith_closeCalls
    (run := fun name function resultTyped arguments state finalState result =>
      pre name arguments state →
        EntriesRun (ClightCallRunAt good program runtime projectionIds) P name function
          resultTyped arguments state finalState result)
    (fun _ _ _ _ _ _ _ _ weaken entries holds =>
      EntriesRun.imp (entries holds) fun _ ran => ran.mono weaken)
    primitiveRuns
    (fun _ closed refined d member body value function mapped arguments state entryState result
        bodyState typed bound execution holds =>
      .inl ⟨d, member, rfl, bodies _ closed (CallsRefineOn.ofEntries length refined) refined d
        member body value function mapped arguments state entryState result bodyState typed holds
        bound execution⟩)

end CertiLean.CompCert.V318.Concrete.Runtime
