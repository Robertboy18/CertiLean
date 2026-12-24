/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Data.LetCall
import CertiLean.Simulation.Concrete.HeapImage
import CertiLean.Source.Model

/-!
# Calls between the declarations of one module

The bottom-half runtime `Runtime.model primitives` answers every full application `.fap g args`
with the primitive relation `primitives.call`. For a module `P`, `Runtime.Primitives.closeCalls P
primitives` replaces it by the closed call relation `Source.closedCall P primitives.call
Source.Model.enter Source.Model.leave`: a call of a declaration of `P` runs its body in a fresh
frame (`enter`: no locals, the caller's heap) and returns to the caller's locals (`leave`), and
every other call is a step of `primitives.call`. It also answers every partial application
`.pap g args` with the concrete closure allocation `Runtime.closurePartialApply` at the arities
of the declarations of `P` (`GlobalInfo.ofDecls P`), in the closed model and in every body run of
the closed call relation. The resulting model is, by definition,
`Source.withCall (Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P)))
(Source.closedCall …)`, the model in which the top half (`CertiLean.Source`) states its results,
with these partial applications.

The target side of one call:

* `ClightCallRun`: the Clight function `function`, called on argument values related to the source
  arguments and fixed by the casts to its parameter types (`ArgumentsCasted`) from a memory
  related to the caller's source state (in a world `allocation`, with the caller's blocks `reserved`
  valid and avoided by the world), runs back to the caller's frame with
  its result in the call's temporary, in a memory that preserves the caller's blocks `reserved`
  (`Memory.State.PreservesReservedBlocks`; the callee may write the heap) and is related to the
  source state after the call in an extending world, with the result related and satisfying the
  result predicate `resultTyped` of the run (`ClightCallRun.mono` weakens it). Its conclusion is
  `ClightCallReturns`, the return of one call into a temporary, which other call results state too.
* `AllocationStateRelation.leave`: the block-world relation reads only the heap and the next address
  of the source state (`AllocationStateRelation.ofSameHeap`), so it holds at `leave state bodyState`
  whenever it holds at the callee's final state `bodyState`.
* `ParametersTyped`, `ModuleArgumentsTyped P`: argument values of the generated types of the
  LCNF parameters of a declaration, or of every declaration of `P` with a given name. The Clight
  side cannot fix these types (`uint64_t` and `size_t` are both `unsigned long`, and a `uint8_t`
  value is also a related `uint16_t` value), so only typed calls are simulated.
* `typedCalls P calls`: the calls of `calls` on arguments typed for `P`. A call `let` accepted by
  the call-let readiness checker (`CallParameterTypes`, checked by the kernel with
  `CallParameterTypes.checkModule`) makes only typed calls from a typed source state
  (`CallParameterTypes.typedCalls`).
* `ModuleResultTyped P name`: a result of a call of `name` has the generated type of the result
  type of a declaration of `P` named `name`, when `P` has one.
* `ModuleCallRun P functions`: for a call of a name that `functions` maps to a Clight function,
  the call keeps the caller's local reads and that function has a `ClightCallRun` for it whose
  result has the type of the called declaration (`ModuleResultTyped P name`).
* `CallsRefine P functions R`: every typed call of `R` (`typedCalls P R`) is a `ModuleCallRun`.
* `BodiesRefine P functions`: the body simulation of every declaration of `P`, for every call
  relation `R` contained in the closed relation whose typed calls refine
  (`CallsRefine P functions R`): every terminating run of the body under `R` on typed arguments
  gives a `ClightCallRun` of the declaration's function from the caller state to `leave`, with
  the result of the generated type of the declaration's result type.

`moduleCallRun_of_closedCall` ties the knot by induction over `Source.closedCall`
(`Source.closedCall_induction`): if the typed primitive calls refine (`CallsRefine.of_eq_none`
when they answer no name with a lowered function, `CallsRefine.or` over two maps joined) and every
body refines, every typed closed call
is a `ModuleCallRun`, with no further premise;
`callsRefine_closeCalls` states this for the calls of `Runtime.model (closeCalls P primitives)`.
`ClightCallRunAt.resultTyped_of_relation` reads the result predicate of a run off one
related caller state that satisfies the run's invariant; `ClightCallRunWhen.resultTyped_of_relation`
and `ClightCallRun.resultTyped_of_relation` are its instances.

`ClightCallRunAt good`, `ModuleCallRunAt good` and `CallsRefineAt good` are `ClightCallRun`,
`ModuleCallRun` and `CallsRefine` for the worlds, source states and memories that satisfy an
invariant `good`, which the call keeps. `ClightCallRunWhen good`, `ModuleCallRunWhen good` and
`CallsRefineWhen good` are their instances at an invariant that does not read the memory.
`ClightCallRun.when` and `CallsRefine.when` give them for every invariant the calls keep,
`good := fun _ _ => True` included; `CallsRefineAt.or` joins two function maps under every
invariant. The contract route uses them at the memory-reading invariant `MpzTied ghost entry`
(Simulation/Contract.lean).

`FundefCallRunAt good … fundef parameterTypes …` is `ClightCallRunAt good` for a call of the
function definition `fundef`, internal or external, with parameter types `parameterTypes`;
`ClightCallRunAt.fundefCallRunAt` is its instance at an internal definition, and
`ExternalCallRunAt.fundefCallRunAt` (Call/External.lean) its instance at an external one.
`FundefCallRunWith pre post` is the same run from the worlds, source states and memories that
satisfy `pre` to ones that satisfy `post`; `FundefCallRunAt good` is its instance at
`pre = post = good`.
`LetCallOutcome.nonempty_of_fundefRun_of_avoids` turns one `FundefCallRunWith pre post` of the
callee, from a world, source state and memory that satisfy `pre`, into the target outcome
`LetCallOutcome` of the generated statement `{ ; t = g(arguments); } x = t;` of
`let x := g arguments`, together with the Clight steps of the call from the calling state to the
caller's frame and `post` at the outcome's world, the source state after the call and the memory
after the call, and keeps every block of a set that the caller's world avoids;
`LetCallOutcome.nonempty_of_callRun_of_avoids` is its instance at an internal callee.
-/

namespace CertiLean.Runtime

open Lean.Compiler.LCNF

/-- The primitives of `primitives` with the calls answered by the closed call relation of the
module `P` and the partial applications by the closure allocation at the arities of `P`: a
declaration of `P` runs its body in the frame `Source.Model.enter` and returns by
`Source.Model.leave`, any other call is a step of `primitives.call`, and `pap g args` allocates
the closure of `g` at the arity of the declaration of `P` named `g`
(`closurePartialApply (GlobalInfo.ofDecls P)`). -/
def Primitives.closeCalls (P : List (Decl .impure)) (primitives : Primitives) : Primitives :=
  { primitives.withPartialApply (GlobalInfo.ofDecls P) with
    call :=
      Source.closedCall (rt := model (primitives.withPartialApply (GlobalInfo.ofDecls P))) P
        primitives.call Source.Model.enter Source.Model.leave }

/-- `closeCalls P primitives` with the arities of the partial applications read from `globals`:
a declaration of `P` runs its body in the frame `Source.Model.enter` and returns by
`Source.Model.leave`, any other call is a step of `primitives.call`, and `pap g args` allocates
the closure of `g` at the arity that `globals` gives `g` (`closurePartialApply globals`), so that
the bodies of `P` may partially apply functions that are not declarations of `P`.
`closeCalls P primitives` is `closeCallsAt (GlobalInfo.ofDecls P) P primitives` by definition. -/
def Primitives.closeCallsAt (globals : GlobalInfo) (P : List (Decl .impure))
    (primitives : Primitives) : Primitives :=
  { primitives.withPartialApply globals with
    call :=
      Source.closedCall (rt := model (primitives.withPartialApply globals)) P primitives.call
        Source.Model.enter Source.Model.leave }

end CertiLean.Runtime

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- The source values `sources` and the target values `targets` are pairwise related in
`allocation`. -/
inductive BlockAllocation.ArgumentsRelation (allocation : BlockAllocation) :
    List Runtime.Value → List Value → Prop
  | nil : allocation.ArgumentsRelation [] []
  | cons {source : Runtime.Value} {target : Value} {sources : List Runtime.Value}
      {targets : List Value} :
      allocation.ValueRelation source target → allocation.ArgumentsRelation sources targets →
        allocation.ArgumentsRelation (source :: sources) (target :: targets)

/-- The values `values` are fixed by the casts to the types `types` at the same positions in
`memory`: casting each value from its type to its type returns it. -/
inductive ArgumentsCasted (program : CheckedProgram) (runtime : Runtime.Interface)
    (memory : Memory.State) : List Clight.CType → List Value → Prop
  | nil : ArgumentsCasted program runtime memory [] []
  | cons {type : Clight.CType} {value : Value} {types : List Clight.CType}
      {values : List Value} :
      (clightModel program runtime).cast value type type memory = some value →
        ArgumentsCasted program runtime memory types values →
        ArgumentsCasted program runtime memory (type :: types) (value :: values)

/-- Back in the caller: the block-world relation at the callee's final state `bodyState` holds at
`Source.Model.leave state bodyState`, which has the caller's locals and the callee's heap. -/
theorem AllocationStateRelation.leave
    {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop} {allocation : BlockAllocation}
    {bodyState : Runtime.State} {memory : Memory.State}
    (relation : AllocationStateRelation ids reserved allocation bodyState memory)
    (state : Runtime.State) :
    AllocationStateRelation ids reserved allocation (Source.Model.leave state bodyState) memory :=
  relation.ofSameHeap rfl rfl

/--
**A call into a temporary returns (the conclusion of `ClightCallRun`).** `ClightCallReturns program
runtime projectionIds kept reserved function argumentValues caller callerLocals callerTemps
continuation temporary memory allocation resultTyped finalState result`: the call of `function` on
`argumentValues` from the caller frame (function `caller`, locals `callerLocals`, temporaries
`callerTemps`, continuation `continuation`, result temporary `temporary`) in `memory` steps to the
caller's frame with a result value in the temporary, in a memory `finalMemory` that keeps the
contents and permissions of every `kept` block of `memory`, related to `finalState` in a world
extending `allocation` that avoids `reserved`, with the result value related to `result` in that
world, and `result` satisfies `resultTyped`. It is an abbreviation, so its statements unfold to this
text.
-/
abbrev ClightCallReturns (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (kept reserved : Block → Prop)
    (function : Clight.Function) (argumentValues : List Value) (caller : Clight.Function)
    (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (continuation : ClightSemantics.Continuation (clightModel program runtime))
    (temporary : Clight.Ident) (memory : Memory.State) (allocation : BlockAllocation)
    (resultTyped : Runtime.Value → Prop) (finalState : Runtime.State) (result : Runtime.Value) :
    Prop :=
  ∃ resultValue finalMemory finalAllocation traces,
    ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
      (.calling (.internal function) argumentValues
        (.call (some temporary) caller callerLocals callerTemps continuation) memory)
      traces
      (.executing caller .skip continuation callerLocals
        (callerTemps.set temporary resultValue) finalMemory) ∧
    allocation.Extends finalAllocation ∧
    memory.PreservesReservedBlocks kept finalMemory ∧
    AllocationStateRelation projectionIds reserved finalAllocation finalState finalMemory ∧
    finalAllocation.ValueRelation result resultValue ∧
    resultTyped result

/--
The Clight function `function` refines one source call from `state` with arguments `arguments`
that returned `result` in `finalState`: for every set `reserved` of caller blocks, world `allocation`
and memory `memory` with `AllocationStateRelation` between `state` and `memory` in `allocation` avoiding
`reserved`, every `reserved` block valid in `memory`, argument values related to `arguments` in
`allocation` and fixed by the cast to the parameter type of `function` at their position (in
`memory`), and every caller frame (function, locals, temporaries, continuation and result
temporary), the call of `function` steps from the calling state to the caller's frame with the
result in the temporary, in a memory `finalMemory` with a frontier at least that of `memory` and
the contents and permissions of every `reserved` block of `memory`, related to `finalState`
(heap included) in a world extending `allocation` and still avoiding `reserved`, with the result value
related to `result` in that world, and `result` satisfies `resultTyped`.
-/
def ClightCallRun
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (function : Clight.Function)
    (resultTyped : Runtime.Value → Prop)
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
    (∀ block, reserved block → memory.validBlock block) →
    allocation.ArgumentsRelation arguments argumentValues →
    ArgumentsCasted program runtime memory (function.parameters.map Prod.snd) argumentValues →
    ClightCallReturns program runtime projectionIds reserved reserved function argumentValues caller
        callerLocals callerTemps continuation temporary memory allocation resultTyped finalState
        result

/-- A `ClightCallRun` with the result predicate `resultTyped` is one with every weaker
predicate. -/
theorem ClightCallRun.mono
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped weaker : Runtime.Value → Prop}
    {arguments : List Runtime.Value} {state finalState : Runtime.State} {result : Runtime.Value}
    (weaken : resultTyped result → weaker result)
    (run :
      ClightCallRun program runtime projectionIds function resultTyped arguments state finalState
        result) :
    ClightCallRun program runtime projectionIds function weaker arguments state finalState
      result := by
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary relation valid related casted
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final,
      valueRelated, typed⟩ :=
    run reserved allocation memory argumentValues caller callerLocals callerTemps continuation
      temporary relation valid related casted
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final,
    valueRelated, weaken typed⟩

/--
`ClightCallRun` between the premise `pre` and the fact `post` on the world, the source state and the
memory: the call of `function` runs from every state related to a memory where `pre` holds as
`ClightCallRun` states, and the final world, source state and memory satisfy `post`.
-/
def ClightCallRunBetween
    (pre post : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (function : Clight.Function)
    (resultTyped : CertiLean.Runtime.Value → Prop)
    (arguments : List CertiLean.Runtime.Value)
    (state finalState : CertiLean.Runtime.State)
    (result : CertiLean.Runtime.Value) : Prop :=
  ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State)
    (argumentValues : List Value) (caller : Clight.Function)
    (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (continuation : ClightSemantics.Continuation (clightModel program runtime))
    (temporary : Clight.Ident),
    AllocationStateRelation projectionIds reserved allocation state memory →
    pre allocation state memory →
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
      post finalAllocation finalState finalMemory ∧
      finalAllocation.ValueRelation result resultValue ∧
      resultTyped result

/-- A `ClightCallRunBetween pre post` is one with every weaker result predicate, every stronger
premise and every weaker fact after the return. -/
theorem ClightCallRunBetween.mono
    {pre post stronger weakerPost :
      BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped weaker : CertiLean.Runtime.Value → Prop}
    {arguments : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (weaken : resultTyped result → weaker result)
    (entry : ∀ {allocation state memory}, stronger allocation state memory →
      pre allocation state memory)
    (final : ∀ {allocation state memory}, post allocation state memory →
      weakerPost allocation state memory)
    (run :
      ClightCallRunBetween pre post program runtime projectionIds function resultTyped arguments
        state finalState result) :
    ClightCallRunBetween stronger weakerPost program runtime projectionIds function weaker
      arguments state finalState result := by
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary relation holds valid related casted
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, finalRelation,
      finalHolds, valueRelated, typed⟩ :=
    run reserved allocation memory argumentValues caller callerLocals callerTemps continuation
      temporary relation (entry holds) valid related casted
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, finalRelation,
    final finalHolds, valueRelated, weaken typed⟩

/--
`ClightCallRun` restricted to the worlds `allocation`, source states `state` and memories `memory`
that satisfy `good`: the call of `function` runs from every such state related to `memory` as
`ClightCallRun` states, and the final world, source state and memory satisfy `good` again
(`ClightCallRunBetween good good`).
-/
def ClightCallRunAt
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (function : Clight.Function)
    (resultTyped : CertiLean.Runtime.Value → Prop)
    (arguments : List CertiLean.Runtime.Value)
    (state finalState : CertiLean.Runtime.State)
    (result : CertiLean.Runtime.Value) : Prop :=
  ClightCallRunBetween good good program runtime projectionIds function resultTyped arguments
    state finalState result

/-- `ClightCallRunAt` at an invariant `good` of the world and the source state that does not read
the memory. -/
def ClightCallRunWhen
    (good : BlockAllocation → CertiLean.Runtime.State → Prop)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (function : Clight.Function)
    (resultTyped : CertiLean.Runtime.Value → Prop)
    (arguments : List CertiLean.Runtime.Value)
    (state finalState : CertiLean.Runtime.State)
    (result : CertiLean.Runtime.Value) : Prop :=
  ClightCallRunAt (fun allocation state _ => good allocation state) program runtime projectionIds
    function resultTyped arguments state finalState result

/--
A call run is a call run under every invariant `good` that the call keeps: `good` at a world and
the source state of the call that `AllocationStateRelation` relates to a memory gives `good` at
every world that extends that world and the final source state.
-/
theorem ClightCallRun.when {good : BlockAllocation → CertiLean.Runtime.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped : CertiLean.Runtime.Value → Prop}
    {arguments : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (run :
      ClightCallRun program runtime projectionIds function resultTyped arguments state finalState
        result)
    (keeps : ∀ ⦃reserved : Block → Prop⦄ ⦃allocation finalAllocation : BlockAllocation⦄
      ⦃memory : Memory.State⦄,
      AllocationStateRelation projectionIds reserved allocation state memory →
        good allocation state → allocation.Extends finalAllocation →
          good finalAllocation finalState) :
    ClightCallRunWhen good program runtime projectionIds function resultTyped arguments state
      finalState result := by
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary relation holds valid related casted
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final,
      valueRelated, typed⟩ :=
    run reserved allocation memory argumentValues caller callerLocals callerTemps continuation
      temporary relation valid related casted
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final,
    keeps relation holds extension, valueRelated, typed⟩

/--
`ParametersTyped parameters arguments`: the argument values `arguments` have the generated types
(`GeneratedValueType`) of the LCNF parameters `parameters`, position by position: a scalar
argument is a scalar of its parameter's type, and an object argument (a tagged scalar or a heap
address) is passed to a parameter whose type is emitted as `lean_object*`.
-/
inductive ParametersTyped : List (Param .impure) → List Runtime.Value → Prop where
  | nil : ParametersTyped [] []
  | cons {parameter : Param .impure} {parameters : List (Param .impure)}
      {argument : Runtime.Value} {arguments : List Runtime.Value}
      (head : GeneratedValueType argument parameter.type)
      (tail : ParametersTyped parameters arguments) :
      ParametersTyped (parameter :: parameters) (argument :: arguments)

/-- Arguments of the generated types of the parameters bind the parameters (`bindParams`) from
every state, over every primitive set. -/
theorem ParametersTyped.bindParams_exists {primitives : Runtime.Primitives} :
    ∀ {parameters : List (Param .impure)} {arguments : List Runtime.Value},
      ParametersTyped parameters arguments → ∀ state : Runtime.State,
        ∃ boundState,
          bindParams (Runtime.model primitives) parameters arguments state = some boundState
  | _, _, .nil, state => ⟨state, rfl⟩
  | _, _, .cons _ tail, _ => by
      simp only [bindParams]
      exact tail.bindParams_exists _

/--
The argument values `arguments` of a call of `name` have the generated types of the parameters
(`ParametersTyped`) of every declaration of the module `P` named `name`. A name that no
declaration of `P` has imposes nothing.
-/
def ModuleArgumentsTyped (P : List (Decl .impure)) (name : Name)
    (arguments : List Runtime.Value) : Prop :=
  ∀ d ∈ P, d.name = name → ParametersTyped d.params.toList arguments

/--
The typed calls of the call relation `calls` for the module `P`: the calls of `calls` whose
argument values have the parameter types of every declaration of `P` named by the call
(`ModuleArgumentsTyped`). A call `let` of a body accepted by the call-let readiness checker makes
only such calls from a typed source state (`CallParameterTypes.typedCalls`).
-/
def typedCalls (P : List (Decl .impure))
    (calls : Name → List Runtime.Value → Runtime.State → Runtime.State → Runtime.Value → Prop) :
    Name → List Runtime.Value → Runtime.State → Runtime.State → Runtime.Value → Prop :=
  fun name arguments state finalState result =>
    ModuleArgumentsTyped P name arguments ∧ calls name arguments state finalState result

/--
`ModuleResultTyped P name result`: if the module `P` has a declaration named `name`, the value
`result` has the generated type (`GeneratedValueType`) of the result type of one of them. A name
that no declaration of `P` has imposes nothing.
-/
def ModuleResultTyped (P : List (Decl .impure)) (name : Name) (result : Runtime.Value) : Prop :=
  (∃ d ∈ P, d.name = name) → ∃ d ∈ P, d.name = name ∧ GeneratedValueType result d.type

/--
A source call of `name` that `functions` maps to a Clight function, at the run predicate `run`:
the call keeps every local read of the caller, and the mapped function satisfies `run` for it
with the result predicate `ModuleResultTyped P name` (the result has the type of a declaration of
the module `P` named `name`). Names that `functions` does not map impose nothing.
-/
def ModuleCallRunWith
    (run :
      Name → Clight.Function → (Runtime.Value → Prop) → List Runtime.Value → Runtime.State →
        Runtime.State → Runtime.Value → Prop)
    (P : List (Decl .impure))
    (functions : Name → Option Clight.Function)
    (name : Name)
    (arguments : List Runtime.Value)
    (state finalState : Runtime.State)
    (result : Runtime.Value) : Prop :=
  ∀ function, functions name = some function →
    (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
      run name function (ModuleResultTyped P name) arguments state finalState result

/-- Every typed call of the call relation `calls` for the module `P` (`typedCalls P calls`) is a
`ModuleCallRunWith run` for `functions`. -/
def CallsRefineWith
    (run :
      Name → Clight.Function → (Runtime.Value → Prop) → List Runtime.Value → Runtime.State →
        Runtime.State → Runtime.Value → Prop)
    (P : List (Decl .impure))
    (functions : Name → Option Clight.Function)
    (calls : Name → List Runtime.Value → Runtime.State → Runtime.State → Runtime.Value → Prop) :
    Prop :=
  ∀ name arguments state finalState result,
    typedCalls P calls name arguments state finalState result →
      ModuleCallRunWith run P functions name arguments state finalState result

/-- Typed calls that refine at the run predicate `run` refine at every run predicate `run'` that
`run` implies at each name. -/
theorem CallsRefineWith.imp
    {run run' :
      Name → Clight.Function → (Runtime.Value → Prop) → List Runtime.Value → Runtime.State →
        Runtime.State → Runtime.Value → Prop}
    {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    {calls : Name → List Runtime.Value → Runtime.State → Runtime.State → Runtime.Value → Prop}
    (refined : CallsRefineWith run P functions calls)
    (implies : ∀ name function resultTyped arguments state finalState result,
      run name function resultTyped arguments state finalState result →
        run' name function resultTyped arguments state finalState result) :
    CallsRefineWith run' P functions calls :=
  fun name arguments state finalState result typed function mapped =>
    (refined name arguments state finalState result typed function mapped).imp id
      (implies _ _ _ _ _ _ _)

/--
The body simulations of the declarations of `P` over the primitives `primitives` at the run
predicate `run`: for every call relation `R` contained in `Source.closedCall P primitives.call
enter leave` whose typed calls refine at `run` (`CallsRefineWith run P functions R`), every
declaration `d` of `P` with body `body` that `functions` maps to `function`, and every terminating
run of `body` under `R` from the caller state `state` with the parameters bound to arguments of
their types (`ParametersTyped`) in the frame `enter state`, `function` satisfies `run` from
`state` to `leave state bodyState` with the returned result, at the result predicate of the
generated type of `d`'s result type.
-/
def BodiesRefineWith
    (run :
      Name → Clight.Function → (Runtime.Value → Prop) → List Runtime.Value → Runtime.State →
        Runtime.State → Runtime.Value → Prop)
    (P : List (Decl .impure))
    (primitives : Runtime.Primitives)
    (functions : Name → Option Clight.Function) : Prop :=
  ∀ R : Source.CallRel (Runtime.model primitives),
    (∀ name arguments state finalState result, R name arguments state finalState result →
      Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave name arguments state finalState result) →
    CallsRefineWith run P functions R →
    ∀ d ∈ P, ∀ body, d.value = .code body → ∀ function, functions d.name = some function →
      ∀ arguments state entryState result bodyState,
        ParametersTyped d.params.toList arguments →
        bindParams (Runtime.model primitives) d.params.toList arguments
            (Source.Model.enter state) = some entryState →
        Exec (Source.withCall (Runtime.model primitives) R) .empty entryState body
            (.returned result bodyState) →
        run d.name function (GeneratedValueType · d.type) arguments state
          (Source.Model.leave state bodyState) result

/--
A source call of `name` that `functions` maps to a Clight function: the call keeps every local
read of the caller, and the mapped function has a `ClightCallRun` for it whose result has the
type of a declaration of the module `P` named `name` (`ModuleResultTyped`). Names that
`functions` does not map impose nothing. It is `ModuleCallRunWith` at `ClightCallRun`.
-/
def ModuleCallRun
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure))
    (functions : Name → Option Clight.Function)
    (name : Name)
    (arguments : List Runtime.Value)
    (state finalState : Runtime.State)
    (result : Runtime.Value) : Prop :=
  ModuleCallRunWith (fun _ => ClightCallRun program runtime projectionIds) P functions name
    arguments state
    finalState result

/-- Every typed call of the call relation `calls` for the module `P` (`typedCalls P calls`) is a
`ModuleCallRun` for `functions`: `CallsRefineWith` at `ClightCallRun`. -/
def CallsRefine
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure))
    (functions : Name → Option Clight.Function)
    (calls : Name → List Runtime.Value → Runtime.State → Runtime.State → Runtime.Value → Prop) :
    Prop :=
  CallsRefineWith (fun _ => ClightCallRun program runtime projectionIds) P functions calls

/--
`ModuleCallRun` restricted to the worlds, source states and memories that satisfy `good`, at the
map `present` from a call's arguments to the arguments its C function takes: a source call of
`name` that `functions` maps to a Clight function keeps every local read of the caller, and the
mapped function has a `ClightCallRunAt good` from `present name arguments` whose result has the
type of a declaration of the module `P` named `name` (`ModuleResultTyped`). Names that `functions`
does not map impose nothing. It is `ModuleCallRunWith` at `ClightCallRunAt good` from
`present name arguments`.
-/
def ModuleCallRunAtBy
    (present : Lean.Name → List CertiLean.Runtime.Value → List CertiLean.Runtime.Value)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Lean.Compiler.LCNF.Decl .impure))
    (functions : Lean.Name → Option Clight.Function)
    (name : Lean.Name)
    (arguments : List CertiLean.Runtime.Value)
    (state finalState : CertiLean.Runtime.State)
    (result : CertiLean.Runtime.Value) : Prop :=
  ModuleCallRunWith
    (fun name function resultTyped arguments =>
      ClightCallRunAt good program runtime projectionIds function resultTyped
        (present name arguments))
    P functions name arguments state finalState result

/-- `ModuleCallRunAtBy` at the identity map: the C function takes every argument. -/
def ModuleCallRunAt
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Lean.Compiler.LCNF.Decl .impure))
    (functions : Lean.Name → Option Clight.Function)
    (name : Lean.Name)
    (arguments : List CertiLean.Runtime.Value)
    (state finalState : CertiLean.Runtime.State)
    (result : CertiLean.Runtime.Value) : Prop :=
  ModuleCallRunAtBy (fun _ arguments => arguments) good program runtime projectionIds P functions
    name arguments state finalState result

/-- `ModuleCallRunAt` at an invariant `good` of the world and the source state that does not read
the memory. -/
def ModuleCallRunWhen
    (good : BlockAllocation → CertiLean.Runtime.State → Prop)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Lean.Compiler.LCNF.Decl .impure))
    (functions : Lean.Name → Option Clight.Function)
    (name : Lean.Name)
    (arguments : List CertiLean.Runtime.Value)
    (state finalState : CertiLean.Runtime.State)
    (result : CertiLean.Runtime.Value) : Prop :=
  ModuleCallRunAt (fun allocation state _ => good allocation state) program runtime projectionIds
    P functions name arguments state finalState result

/-- `CallsRefine` restricted to the worlds, source states and memories that satisfy `good`, at the
map `present`: every typed call of the call relation `calls` for the module `P` (`typedCalls P
calls`) is a `ModuleCallRunAtBy present good` for `functions`. -/
def CallsRefineAtBy
    (present : Lean.Name → List CertiLean.Runtime.Value → List CertiLean.Runtime.Value)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Lean.Compiler.LCNF.Decl .impure))
    (functions : Lean.Name → Option Clight.Function)
    (calls :
      Lean.Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) : Prop :=
  ∀ name arguments state finalState result,
    typedCalls P calls name arguments state finalState result →
      ModuleCallRunAtBy present good program runtime projectionIds P functions name arguments
        state finalState result

/-- `CallsRefineAtBy` at the identity map: every typed call of `calls` for `P` is a
`ModuleCallRunAt good` for `functions`. -/
def CallsRefineAt
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Lean.Compiler.LCNF.Decl .impure))
    (functions : Lean.Name → Option Clight.Function)
    (calls :
      Lean.Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) : Prop :=
  CallsRefineAtBy (fun _ arguments => arguments) good program runtime projectionIds P functions
    calls

/-- `CallsRefineAt` at an invariant `good` of the world and the source state that does not read
the memory. -/
def CallsRefineWhen
    (good : BlockAllocation → CertiLean.Runtime.State → Prop)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Lean.Compiler.LCNF.Decl .impure))
    (functions : Lean.Name → Option Clight.Function)
    (calls :
      Lean.Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) : Prop :=
  CallsRefineAt (fun allocation state _ => good allocation state) program runtime projectionIds P
    functions calls

/--
The body simulations of the declarations of `P` over the primitives `primitives`: for every call
relation `R` contained in `Source.closedCall P primitives.call enter leave` whose typed calls
refine (`CallsRefine P functions R`), every declaration `d` of `P` with body `body` that
`functions` maps to `function`, and every terminating run of `body` under `R` from the caller
state `state` with the parameters bound to arguments of their types (`ParametersTyped`) in the
frame `enter state`, `function` has a `ClightCallRun` from `state` to `leave state bodyState` with
the returned result, of the generated type of `d`'s result type. It is `BodiesRefineWith` at
`ClightCallRun`.
-/
def BodiesRefine
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure))
    (primitives : Runtime.Primitives)
    (functions : Name → Option Clight.Function) : Prop :=
  BodiesRefineWith (fun _ => ClightCallRun program runtime projectionIds) P primitives functions

/-- A call relation whose calls answer only names that `functions` does not map refines over
`functions`: `ModuleCallRun` imposes nothing on such a name. -/
theorem CallsRefine.of_eq_none
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    {calls : Name → List Runtime.Value → Runtime.State → Runtime.State → Runtime.Value → Prop}
    (unmapped : ∀ name arguments state finalState result,
      calls name arguments state finalState result → functions name = none) :
    CallsRefine program runtime projectionIds P functions calls := by
  intro name arguments state finalState result call function mapped
  rw [unmapped name arguments state finalState result call.2] at mapped
  cases mapped

/-- A call relation contained in one whose typed calls refine over `functions` refines over
`functions`. -/
theorem CallsRefine.mono
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    {calls smaller :
      Name → List Runtime.Value → Runtime.State → Runtime.State → Runtime.Value → Prop}
    (refines : CallsRefine program runtime projectionIds P functions calls)
    (contained : ∀ name arguments state finalState result,
      smaller name arguments state finalState result → calls name arguments state finalState result) :
    CallsRefine program runtime projectionIds P functions smaller :=
  fun name arguments state finalState result call =>
    refines name arguments state finalState result ⟨call.1, contained _ _ _ _ _ call.2⟩

/-- The typed calls of `calls` refine over the map that takes the function of `functions` at
every name `functions` maps and the function of `others` at every other name, when they refine
over `functions` and over `others`. With `CallsRefine.of_eq_none` for `functions`, the calls refine
over a module's functions linked with the functions `others` of the callees it does not define,
such as header functions (`Header.callsRefine_linkFunctions`). -/
theorem CallsRefine.or
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)}
    {functions others : Name → Option Clight.Function}
    {calls : Name → List Runtime.Value → Runtime.State → Runtime.State → Runtime.Value → Prop}
    (left : CallsRefine program runtime projectionIds P functions calls)
    (right : CallsRefine program runtime projectionIds P others calls) :
    CallsRefine program runtime projectionIds P (fun name => (functions name).or (others name))
      calls := by
  intro name arguments state finalState result call function mapped
  change (functions name).or (others name) = some function at mapped
  cases lookup : functions name with
  | none =>
      rw [lookup, Option.none_or] at mapped
      exact right name arguments state finalState result call function mapped
  | some found =>
      rw [lookup, Option.some_or] at mapped
      exact left name arguments state finalState result call function (mapped ▸ lookup)

/-- Calls that refine (`CallsRefine`) refine under every invariant `good` that each typed call
keeps (as in `ClightCallRun.when`). At `good := fun _ _ => True` every call keeps it: the call
route of every runtime is that instance of `CallsRefineWhen`. -/
theorem CallsRefine.when {good : BlockAllocation → CertiLean.Runtime.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Lean.Compiler.LCNF.Decl .impure)} {functions : Lean.Name → Option Clight.Function}
    {calls :
      Lean.Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (refines : CallsRefine program runtime projectionIds P functions calls)
    (keeps : ∀ name arguments state finalState result,
      typedCalls P calls name arguments state finalState result →
        ∀ ⦃reserved : Block → Prop⦄ ⦃allocation finalAllocation : BlockAllocation⦄
          ⦃memory : Memory.State⦄,
          AllocationStateRelation projectionIds reserved allocation state memory →
            good allocation state → allocation.Extends finalAllocation →
              good finalAllocation finalState) :
    CallsRefineWhen good program runtime projectionIds P functions calls := by
  intro name arguments state finalState result typed function found
  obtain ⟨reads, run⟩ := refines name arguments state finalState result typed function found
  exact ⟨reads, run.when (keeps name arguments state finalState result typed)⟩

/-- The typed calls of `calls` refine under `good` over the map that takes the function of
`functions` at every name `functions` maps and the function of `others` at every other name, when
they refine under `good` over `functions` and over `others`, for every invariant `good` of the
world, the source state and the memory. -/
theorem CallsRefineAt.or
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    {functions others : Lean.Name → Option Clight.Function}
    {calls :
      Lean.Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (left : CallsRefineAt good program runtime projectionIds P functions calls)
    (right : CallsRefineAt good program runtime projectionIds P others calls) :
    CallsRefineAt good program runtime projectionIds P
      (fun name => (functions name).or (others name)) calls := by
  intro name arguments state finalState result call function mapped
  rcases Option.or_eq_some_iff.1 mapped with found | ⟨-, found⟩
  · exact left name arguments state finalState result call function found
  · exact right name arguments state finalState result call function found

/--
**The call knot, at every run predicate.** Let `run` be a predicate of a Clight function, a result
predicate, arguments, source states and a result that holds at every weaker result predicate when
it holds at one (`mono`). If the typed primitive calls refine at `run` (`CallsRefineWith run P
functions primitives.call`) and the bodies of the declarations of `P` refine at `run`
(`BodiesRefineWith`), every typed closed call of `P` over `primitives.call` (a closed call whose
arguments have the parameter types of the called declarations, `typedCalls`) is a
`ModuleCallRunWith run`: it keeps the caller's local reads, and the function that `functions`
maps the called name to satisfies `run` with a result of the generated type of the called
declaration's result type. `moduleCallRun_of_closedCall` is the instance at `ClightCallRun`.
-/
theorem moduleCallRunWith_of_closedCall
    {P : List (Decl .impure)}
    {primitives : Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    {run :
      Name → Clight.Function → (Runtime.Value → Prop) → List Runtime.Value → Runtime.State →
        Runtime.State → Runtime.Value → Prop}
    (mono :
      ∀ ⦃name function resultTyped weaker arguments state finalState result⦄,
        (resultTyped result → weaker result) →
          run name function resultTyped arguments state finalState result →
            run name function weaker arguments state finalState result)
    (primitiveRuns : CallsRefineWith run P functions primitives.call)
    (bodies : BodiesRefineWith run P primitives functions)
    {name : Name} {arguments : List Runtime.Value} {state finalState : Runtime.State}
    {result : Runtime.Value}
    (call :
      typedCalls P
        (Source.closedCall (rt := Runtime.model primitives) P primitives.call
          Source.Model.enter Source.Model.leave)
        name arguments state finalState result) :
    ModuleCallRunWith run P functions name arguments state finalState result := by
  refine Source.closedCall_induction
    (T := fun name arguments state finalState result =>
      ModuleArgumentsTyped P name arguments →
        ModuleCallRunWith run P functions name arguments state finalState result)
    ?_ ?_ call.2 call.1
  · intro name arguments state finalState result primitive typed
    exact primitiveRuns name arguments state finalState result ⟨typed, primitive⟩
  · intro R closed refined d member body value arguments state entryState result bodyState
      bound execution typed function mapped
    exact ⟨fun _ => rfl,
      mono (fun resultTyped _ => ⟨d, member, rfl, resultTyped⟩)
        (bodies R closed (fun _ _ _ _ _ call => refined _ _ _ _ _ call.2 call.1) d member body
          value function mapped arguments state entryState result bodyState (typed d member rfl)
          bound execution)⟩

/--
**The call knot.** If the typed primitive calls refine (`CallsRefine P functions
primitives.call`: for instance none answers a name that `functions` maps, `CallsRefine.of_eq_none`,
or the header-table externs over their header functions, `Header.callsRefine_prim`) and the bodies
of the declarations of `P` refine (`BodiesRefine`), every typed closed call of `P` over
`primitives.call` (a closed call whose arguments have the parameter types of the called
declarations, `typedCalls`) is a `ModuleCallRun`: it keeps the caller's local reads, and the
function that `functions` maps the called name to runs on Clight from the caller's memory back to
the caller's frame with related result and memory, and the result has the generated type of the
called declaration's result type. It is `moduleCallRunWith_of_closedCall` at `ClightCallRun`
(`ClightCallRun.mono`).
-/
theorem moduleCallRun_of_closedCall
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)}
    {primitives : Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    (primitiveRuns : CallsRefine program runtime projectionIds P functions primitives.call)
    (bodies : BodiesRefine program runtime projectionIds P primitives functions)
    {name : Name} {arguments : List Runtime.Value} {state finalState : Runtime.State}
    {result : Runtime.Value}
    (call :
      typedCalls P
        (Source.closedCall (rt := Runtime.model primitives) P primitives.call
          Source.Model.enter Source.Model.leave)
        name arguments state finalState result) :
    ModuleCallRun program runtime projectionIds P functions name arguments state finalState
      result :=
  moduleCallRunWith_of_closedCall (fun _ _ _ _ _ _ _ _ weaken run => run.mono weaken)
    primitiveRuns bodies call

/-- Under the hypotheses of `moduleCallRunWith_of_closedCall` for the primitives with the partial
applications at the arities of `P`, the typed calls of the model of `closeCalls P primitives`
refine at the run predicate `run`. -/
theorem callsRefineWith_closeCalls
    {P : List (Decl .impure)}
    {primitives : Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    {run :
      Name → Clight.Function → (Runtime.Value → Prop) → List Runtime.Value → Runtime.State →
        Runtime.State → Runtime.Value → Prop}
    (mono :
      ∀ ⦃name function resultTyped weaker arguments state finalState result⦄,
        (resultTyped result → weaker result) →
          run name function resultTyped arguments state finalState result →
            run name function weaker arguments state finalState result)
    (primitiveRuns : CallsRefineWith run P functions primitives.call)
    (bodies :
      BodiesRefineWith run P (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions) :
    CallsRefineWith run P functions (primitives.closeCalls P).call :=
  fun _ _ _ _ _ call =>
    moduleCallRunWith_of_closedCall
      (primitives := primitives.withPartialApply (GlobalInfo.ofDecls P)) mono primitiveRuns bodies
      call

/-- Under the hypotheses of `moduleCallRun_of_closedCall` for the primitives with the partial
applications at the arities of `P`, the typed calls of the model of `closeCalls P primitives`
refine: `callsRefineWith_closeCalls` at `ClightCallRun`. -/
theorem callsRefine_closeCalls
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)}
    {primitives : Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    (primitiveRuns : CallsRefine program runtime projectionIds P functions primitives.call)
    (bodies :
      BodiesRefine program runtime projectionIds P
        (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions) :
    CallsRefine program runtime projectionIds P functions (primitives.closeCalls P).call :=
  callsRefineWith_closeCalls (fun _ _ _ _ _ _ _ _ weaken run => run.mono weaken) primitiveRuns
    bodies

/--
The call of the function definition `fundef`, internal or external, with the parameter types
`parameterTypes`, refines one source call from `state` with arguments `arguments` that returned
`result` in `finalState`, from the worlds, source states and memories that satisfy `pre`: as
`ClightCallRunAt good` states it for an internal function, the calling state of `fundef` steps to
the caller's frame with the result in the temporary, in a memory related to `finalState` that
keeps the `reserved` blocks, in a world extending the caller's, where `post` holds, with the
result related to `result`, and `result` satisfies `resultTyped`. `FundefCallRunAt good` is its
instance at `pre = post = good`.
-/
def FundefCallRunWith
    (pre post : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (fundef : Clight.Fundef)
    (parameterTypes : List Clight.CType)
    (resultTyped : CertiLean.Runtime.Value → Prop)
    (arguments : List CertiLean.Runtime.Value)
    (state finalState : CertiLean.Runtime.State)
    (result : CertiLean.Runtime.Value) : Prop :=
  ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State)
    (argumentValues : List Value) (caller : Clight.Function)
    (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (continuation : ClightSemantics.Continuation (clightModel program runtime))
    (temporary : Clight.Ident),
    AllocationStateRelation projectionIds reserved allocation state memory →
    pre allocation state memory →
    (∀ block, reserved block → memory.validBlock block) →
    allocation.ArgumentsRelation arguments argumentValues →
    ArgumentsCasted program runtime memory parameterTypes argumentValues →
    ∃ resultValue finalMemory finalAllocation traces,
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.calling fundef argumentValues
          (.call (some temporary) caller callerLocals callerTemps continuation) memory)
        traces
        (.executing caller .skip continuation callerLocals
          (callerTemps.set temporary resultValue) finalMemory) ∧
      allocation.Extends finalAllocation ∧
      memory.PreservesReservedBlocks reserved finalMemory ∧
      AllocationStateRelation projectionIds reserved finalAllocation finalState finalMemory ∧
      post finalAllocation finalState finalMemory ∧
      finalAllocation.ValueRelation result resultValue ∧
      resultTyped result

/-- `FundefCallRunWith good good`: the call of `fundef` refines the source call from the worlds,
source states and memories that satisfy `good` and keeps `good`. -/
def FundefCallRunAt
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (fundef : Clight.Fundef)
    (parameterTypes : List Clight.CType) (resultTyped : CertiLean.Runtime.Value → Prop)
    (arguments : List CertiLean.Runtime.Value) (state finalState : CertiLean.Runtime.State)
    (result : CertiLean.Runtime.Value) : Prop :=
  FundefCallRunWith good good program runtime projectionIds fundef parameterTypes resultTyped
    arguments state finalState result

/-- A `ClightCallRunAt good` of the internal function `function` is a `FundefCallRunAt good` of
its internal definition with its parameter types. -/
theorem ClightCallRunAt.fundefCallRunAt
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped : CertiLean.Runtime.Value → Prop}
    {arguments : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (run :
      ClightCallRunAt good program runtime projectionIds function resultTyped arguments state
        finalState result) :
    FundefCallRunAt good program runtime projectionIds (.internal function)
      (function.parameters.map Prod.snd) resultTyped arguments state finalState result :=
  run

/-- The result predicate `resultTyped` of a `ClightCallRunAt good` holds of its result as soon as
one caller state that satisfies `good` is related: a memory related to the caller's source state in
`allocation` (`GeneratedFunctionStateRelation`), at which `allocation` and the source state satisfy
`good`, and argument values related to the arguments and fixed by the casts to the parameter types
of `function`. -/
theorem ClightCallRunAt.resultTyped_of_relation
    {good : BlockAllocation → Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped : Runtime.Value → Prop}
    {arguments : List Runtime.Value} {state finalState : Runtime.State} {result : Runtime.Value}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation} {memory : Memory.State} {argumentValues : List Value}
    (run :
      ClightCallRunAt good program runtime projectionIds function resultTyped arguments state
        finalState result)
    (relation :
      GeneratedFunctionStateRelation projectionIds program.composites targetLocals allocation
        state memory)
    (goodNow : good allocation state memory)
    (argumentsRelated : allocation.ArgumentsRelation arguments argumentValues)
    (argumentsCasted :
      ArgumentsCasted program runtime memory (function.parameters.map Prod.snd) argumentValues)
    (caller : Clight.Function)
    (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (temporary : Clight.Ident) :
    resultTyped result := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, typed⟩ :=
    run (LocalBlock targetLocals) allocation memory argumentValues caller targetLocals callerTemps
      .stop temporary relation.runtime goodNow
      (fun _ member => by
        obtain ⟨_, _, lookup⟩ := member
        exact relation.callerLocals.blockValid lookup)
      argumentsRelated argumentsCasted
  exact typed

/-- The result predicate `resultTyped` of a `ClightCallRunWhen good` holds of its result as soon as
one caller state that satisfies `good` is related (`ClightCallRunAt.resultTyped_of_relation` at the
invariant `fun allocation state _ => good allocation state`): a memory related to the caller's
source state in `allocation` (`GeneratedFunctionStateRelation`) and argument values related to the
arguments and fixed by the casts to the parameter types of `function`. -/
theorem ClightCallRunWhen.resultTyped_of_relation
    {good : BlockAllocation → Runtime.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped : Runtime.Value → Prop}
    {arguments : List Runtime.Value} {state finalState : Runtime.State} {result : Runtime.Value}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation} {memory : Memory.State} {argumentValues : List Value}
    (run :
      ClightCallRunWhen good program runtime projectionIds function resultTyped arguments state
        finalState result)
    (relation :
      GeneratedFunctionStateRelation projectionIds program.composites targetLocals allocation
        state memory)
    (goodNow : good allocation state)
    (argumentsRelated : allocation.ArgumentsRelation arguments argumentValues)
    (argumentsCasted :
      ArgumentsCasted program runtime memory (function.parameters.map Prod.snd) argumentValues)
    (caller : Clight.Function)
    (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (temporary : Clight.Ident) :
    resultTyped result :=
  ClightCallRunAt.resultTyped_of_relation run relation goodNow argumentsRelated argumentsCasted
    caller callerTemps temporary

/-- The result predicate `resultTyped` of a `ClightCallRun` holds of its result as soon as one
caller state is related (`ClightCallRunWhen.resultTyped_of_relation` at `good := fun _ _ => True`): a memory related to the caller's source state in `allocation`
(`GeneratedFunctionStateRelation`) and argument values related to the arguments and fixed by
the casts to the parameter types of `function`. -/
theorem ClightCallRun.resultTyped_of_relation
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped : Runtime.Value → Prop}
    {arguments : List Runtime.Value} {state finalState : Runtime.State} {result : Runtime.Value}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation} {memory : Memory.State} {argumentValues : List Value}
    (run :
      ClightCallRun program runtime projectionIds function resultTyped arguments state finalState
        result)
    (relation :
      GeneratedFunctionStateRelation projectionIds program.composites targetLocals allocation
        state memory)
    (argumentsRelated : allocation.ArgumentsRelation arguments argumentValues)
    (argumentsCasted :
      ArgumentsCasted program runtime memory (function.parameters.map Prod.snd) argumentValues)
    (caller : Clight.Function)
    (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (temporary : Clight.Ident) :
    resultTyped result :=
  (run.when (good := fun _ _ => True) (by intros; trivial)).resultTyped_of_relation relation trivial
    argumentsRelated argumentsCasted caller callerTemps temporary

namespace LetCallOutcome

/--
One `FundefCallRunWith pre post` of the function definition `fundef` for the source call from
`sourceState` to `evaluatedState` with result `sourceResult`, from the caller's block-world
relation at `allocation`, `sourceState` and `initialMemory`, which satisfy `pre`, with argument
values related to the source arguments and fixed by the casts to `parameterTypes`, gives the
target outcome of the generated statement `{ ; t = g(arguments); } x = t;` of
`let x := g arguments` (`t` is `temporary`), when the call keeps the caller's local reads, the
destination local of `x` is by value, and every target value related to `sourceResult` is cast to
its type; and the call of `fundef` from the calling state steps to the caller's frame with the
outcome's result value in `t` and the outcome's call memory. The call memory also keeps every
block of a set `reserved` that the caller's world avoids and whose blocks are valid in
`initialMemory`, and `post` holds at the outcome's world, `evaluatedState` and the call memory.
-/
theorem nonempty_of_fundefRun_of_avoids
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {sourceState evaluatedState : CertiLean.Runtime.State}
    {initialMemory : Memory.State}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {destination :
      LetLocal directContext LP64ClightContext.context loweringState declaration}
    {sourceResult : CertiLean.Runtime.Value}
    {fundef : Clight.Fundef}
    {parameterTypes : List Clight.CType}
    {resultTyped : CertiLean.Runtime.Value → Prop}
    {arguments : List CertiLean.Runtime.Value}
    {argumentValues : List Value}
    {block : Block}
    {reserved : Block → Prop}
    {pre post : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (initialRelation :
      GeneratedFunctionStateRelation projectionIds program.composites targetLocals allocation
        sourceState initialMemory)
    (run :
      FundefCallRunWith pre post program runtime projectionIds fundef parameterTypes resultTyped
        arguments sourceState evaluatedState sourceResult)
    (goodNow : pre allocation sourceState initialMemory)
    (argumentsRelated : allocation.ArgumentsRelation arguments argumentValues)
    (argumentsCasted :
      ArgumentsCasted program runtime initialMemory parameterTypes argumentValues)
    (reads : ∀ fvarId, evaluatedState.read fvarId = sourceState.read fvarId)
    (destinationLookup :
      targetLocals destination.generatedLocal.binding.identifier =
        some (block, destination.generatedLocal.binding.type))
    (byValue : ClightSemantics.ByValueType destination.generatedLocal.binding.type)
    (resultCasted : ∀ (laterAllocation : BlockAllocation) (value : Value),
      laterAllocation.ValueRelation sourceResult value →
        ClightSemantics.CastedValue (clightModel program runtime)
          destination.generatedLocal.binding.type value)
    (caller : Clight.Function)
    (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (continuation : ClightSemantics.Continuation (clightModel program runtime))
    (temporary : Clight.Ident)
    (avoids : allocation.embedding.Avoids reserved)
    (reservedValid : ∀ block, reserved block → initialMemory.validBlock block) :
    ∃ outcome : LetCallOutcome program runtime projectionIds targetLocals allocation sourceState
        evaluatedState initialMemory destination sourceResult,
      initialMemory.PreservesReservedBlocks reserved outcome.callMemory ∧
      post outcome.laterAllocation evaluatedState outcome.callMemory ∧
      ∃ traces,
        ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.calling fundef argumentValues
            (.call (some temporary) caller targetLocals callerTemps continuation) initialMemory)
          traces
          (.executing caller .skip continuation targetLocals
            (callerTemps.set temporary outcome.resultValue) outcome.callMemory) := by
  obtain ⟨resultValue, callMemory, laterAllocation, traces, steps, extension, frame,
      relation, finalGood, valueRelated, -⟩ :=
    run (fun block => LocalBlock targetLocals block ∨ reserved block) allocation initialMemory
      argumentValues caller targetLocals callerTemps continuation temporary
      { initialRelation.runtime with
        avoidsReserved := fun address below member =>
          member.elim (initialRelation.runtime.avoidsReserved address below)
            (avoids address below) }
      goodNow
      (fun block member =>
        member.elim (fun ⟨_, _, lookup⟩ => initialRelation.callerLocals.blockValid lookup)
          (reservedValid block))
      argumentsRelated argumentsCasted
  have callRelation :
      GeneratedFunctionStateRelation projectionIds program.composites targetLocals
        laterAllocation evaluatedState callMemory :=
    ⟨{ relation with
        avoidsReserved := fun address below member =>
          relation.avoidsReserved address below (Or.inl member) },
      initialRelation.callerLocals.ofPreservesReservedBlocks frame
        (fun lookup => Or.inl ⟨_, _, lookup⟩)⟩
  obtain ⟨finalMemory, assignResult⟩ :=
    callRelation.callerLocals.toStoresAvailable.scalar (value := resultValue) byValue
      destinationLookup
  have assignment :
      Memory.assign program.composites destination.generatedLocal.binding.type callMemory block
        (clightModel program runtime).zeroOffset (clightModel program runtime).fullBitfield
        resultValue finalMemory := by
    simpa [clightModel] using assignResult
  exact ⟨{
    resultValue
    laterAllocation
    callMemory
    finalMemory
    block
    initialRelation
    allocationExtension := extension
    frame :=
      { frontierMonotone := frame.frontierMonotone
        agrees := fun block member => frame.agrees block (Or.inl member) }
    destinationLookup
    assignment
    valueRelated
    byValue
    casted := resultCasted laterAllocation resultValue valueRelated
    evaluatedRead_eq := reads
    finalRelation :=
      callRelation.writeAssignLocal destinationLookup declaration.fvarId sourceResult assignment
  },
    { frontierMonotone := frame.frontierMonotone
      agrees := fun block member => frame.agrees block (Or.inr member) },
    finalGood, traces, steps⟩

/--
One `ClightCallRunAt good` of the callee `function` for the source call from `sourceState` to
`evaluatedState` with result `sourceResult`, from the caller's block-world relation at `allocation`,
`sourceState` and `initialMemory`, where `allocation`, `sourceState` and `initialMemory` satisfy
`good`, with argument values related to the source arguments, gives
the target outcome of the generated statement `{ ; t = g(arguments); } x = t;` of `let x := g
arguments` (`t` is `temporary`), when the call keeps the caller's local reads, the destination
local of `x` is by value, and every target value related to `sourceResult` is cast to its type;
and the call of `function` from the calling state steps to the caller's frame with the outcome's
result value in `t` and the outcome's call memory. The call memory also keeps every block of a
set `reserved` that the caller's world avoids and whose blocks are valid in `initialMemory`, and
`good` holds at the outcome's world, `evaluatedState` and the call memory.
-/
theorem nonempty_of_callRun_of_avoids
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {sourceState evaluatedState : Runtime.State}
    {initialMemory : Memory.State}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {destination :
      LetLocal directContext LP64ClightContext.context loweringState declaration}
    {sourceResult : Runtime.Value}
    {function : Clight.Function}
    {resultTyped : Runtime.Value → Prop}
    {arguments : List Runtime.Value}
    {argumentValues : List Value}
    {block : Block}
    {reserved : Block → Prop}
    {good : BlockAllocation → Runtime.State → Memory.State → Prop}
    (initialRelation :
      GeneratedFunctionStateRelation projectionIds program.composites targetLocals allocation
        sourceState initialMemory)
    (run :
      ClightCallRunAt good program runtime projectionIds function resultTyped arguments
        sourceState evaluatedState sourceResult)
    (goodNow : good allocation sourceState initialMemory)
    (argumentsRelated : allocation.ArgumentsRelation arguments argumentValues)
    (argumentsCasted :
      ArgumentsCasted program runtime initialMemory (function.parameters.map Prod.snd)
        argumentValues)
    (reads : ∀ fvarId, evaluatedState.read fvarId = sourceState.read fvarId)
    (destinationLookup :
      targetLocals destination.generatedLocal.binding.identifier =
        some (block, destination.generatedLocal.binding.type))
    (byValue : ClightSemantics.ByValueType destination.generatedLocal.binding.type)
    (resultCasted : ∀ (laterAllocation : BlockAllocation) (value : Value),
      laterAllocation.ValueRelation sourceResult value →
        ClightSemantics.CastedValue (clightModel program runtime)
          destination.generatedLocal.binding.type value)
    (caller : Clight.Function)
    (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (continuation : ClightSemantics.Continuation (clightModel program runtime))
    (temporary : Clight.Ident)
    (avoids : allocation.embedding.Avoids reserved)
    (reservedValid : ∀ block, reserved block → initialMemory.validBlock block) :
    ∃ outcome : LetCallOutcome program runtime projectionIds targetLocals allocation sourceState
        evaluatedState initialMemory destination sourceResult,
      initialMemory.PreservesReservedBlocks reserved outcome.callMemory ∧
      good outcome.laterAllocation evaluatedState outcome.callMemory ∧
      ∃ traces,
        ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.calling (.internal function) argumentValues
            (.call (some temporary) caller targetLocals callerTemps continuation) initialMemory)
          traces
          (.executing caller .skip continuation targetLocals
            (callerTemps.set temporary outcome.resultValue) outcome.callMemory) :=
  nonempty_of_fundefRun_of_avoids initialRelation run.fundefCallRunAt goodNow argumentsRelated
    argumentsCasted reads destinationLookup byValue resultCasted caller callerTemps continuation
    temporary avoids reservedValid

end LetCallOutcome

end CertiLean.CompCert.V318.Concrete.Runtime
