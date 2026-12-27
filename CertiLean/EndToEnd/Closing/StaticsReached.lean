/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Closure.StaticReached
public import CertiLean.Simulation.Concrete.Body.StaticsRunCases

/-!
# The counted statics claims at memories reached from an initial world with statics

`StaticsCountedRefines` and `TaggedStaticsCountedRefines`
(`Simulation/Concrete/Body/StaticsRun.lean`, `StaticsRunCases.lean`) run a function from every
caller memory at reserved blocks `reserved` that is related to the source state, has its counts
with room for increments by the entry headroom (`CountsReady headroom`), holds the reserved blocks
as valid blocks and places the statics and the warm once cells (`CountedClightCallReturnAt`). This
module states the same run from every memory reached from an initial world with statics by emitted
closure placements, constructor objects and stores into the reserved blocks
(`ClosureStaticReached`), where these caller conditions hold at every headroom with
`1 + headroom < 2 ^ 31`; only the placement of the statics and the warm cells stays a premise on
that memory:

* `ClosureStaticReached.countsFit` and `ClosureStaticReached.countsReady`: every count of a
  reached source state has room for increments by such a headroom (each allocation by
  `CountsFit.allocate`), so the reached memory is `CountsReady` at it;
* `CountedClightCallReturnReached`, `CountedClightCallReturnAt.staticReachedOf` and
  `CountedClightCallReturnAt.staticReached`: the counted call from every reached memory that meets
  the caller premise;
* `StaticsCountedStaticReachedAt`, `TaggedStaticsCountedStaticReachedAt` and the corollaries
  `StaticsCountedRefines.staticReached`, `TaggedStaticsCountedRefines.staticReached`, for every
  program, runtime, projection identifiers, primitives, tables, function and body;
* `CountedClightCallReturn.staticReached`, `ArgumentsCountedStaticReachedAt`,
  `TaggedArgumentsCountedStaticReachedAt` and the corollaries
  `ArgumentsCountedRefines.staticReached`, `TaggedArgumentsCountedRefines.staticReached`: the same
  for the counted claims without statics, for every program, runtime, projection identifiers,
  primitives, function and body.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- **Reached counts have room when those of every start have.** At every world, source state and
memory reached from one of `initial` (`ReachedFrom`), every count has room for increments by
`headroom` in total (`CountsFit headroom`) when this holds at each of `initial` (`started`) and
`1 + headroom < 2 ^ 31`: each placed closure and constructor object has the count 1
(`CountsFit.allocate`), an object whose scalar field is set keeps its count, and a store into the
reserved blocks keeps the source state. For every start, code map and reserved set. -/
theorem ReachedFrom.countsFit
    {initial : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {code : Name → Value} {reserved : Block → Prop} {allocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory : Memory.State}
    (reached : ReachedFrom initial code reserved allocation state memory)
    {headroom : Nat} (fits : 1 + headroom < 2 ^ 31)
    (started : ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
      {memory : Memory.State}, initial allocation state memory → CountsFit headroom state) :
    CountsFit headroom state := by
  induction reached with
  | start start => exact started start
  | place _ _ _ _ _ _ _ _ _ counts => exact counts.allocate fits
  | construct _ _ _ _ _ _ _ counts => exact counts.allocate fits
  | setScalar _ step counts =>
      intro address object lookup
      rcases step.object_cases lookup with old | ⟨_, _, _, _, _, _, old, header, _, _⟩
      · exact counts address object old
      · exact header ▸ counts address _ old
  | store _ _ _ counts => exact counts

/-- **Reached source states have room for the increments of a claim.** In every source state
reached from an initial world with statics (`ClosureStaticReached`), every count has room for
increments by `headroom` in total (`CountsFit headroom`) when `1 + headroom < 2 ^ 31`:
`ReachedFrom.countsFit`, where the objects of the initial world have room for every headroom
(`GroundValueInitialWorld.countsReady`). For every program, code map and reserved set. -/
theorem ClosureStaticReached.countsFit {program : CheckedProgram} {code : Name → Value}
    {reserved : Block → Prop} {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory : Memory.State}
    (reached : ClosureStaticReached program code reserved allocation state memory)
    {headroom : Nat} (fits : 1 + headroom < 2 ^ 31) : CountsFit headroom state :=
  ReachedFrom.countsFit reached fits fun ⟨_, _, _, _, _, _, world, _, same⟩ =>
    same ▸ CountsFit.of_countsReady (world.countsReady headroom)

/-- **Reached memories have the counts of a claim.** Every memory reached from an initial world
with statics (`ClosureStaticReached`) is `CountsReady headroom` at its world and source state when
`1 + headroom < 2 ^ 31`: `ClosureStaticReached.ready` gives the count words and their writability
(`CountsReady 0`), `ClosureStaticReached.countsFit` the room. For every program, code map, reserved
set and projection identifiers. -/
theorem ClosureStaticReached.countsReady {program : CheckedProgram} {code : Name → Value}
    {reserved : Block → Prop} {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory : Memory.State}
    (reached : ClosureStaticReached program code reserved allocation state memory)
    (projectionIds : ProjectionHeaderClight.Identifiers) {headroom : Nat}
    (fits : 1 + headroom < 2 ^ 31) : CountsReady headroom allocation state memory :=
  fun address object lookup =>
    let ⟨count, _, writable⟩ := (reached.ready projectionIds).1.2.1 address object lookup
    ⟨count, reached.countsFit fits address object lookup, writable⟩

end CertiLean.EndToEnd

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/--
`CountedClightCallReturnReached premise program runtime projectionIds function resultTyped
finalHeadroom arguments state finalState result`: the conclusion of `CountedClightCallReturnAt`
from every code map, reserved set `reserved`, world `allocation` and memory `memory` reached from an
initial world with statics at `reserved` with the source state `state`
(`EndToEnd.ClosureStaticReached`) that satisfy `premise`. The call of `function` on argument values
related to `arguments` and fixed by the cast to its parameter types returns to `stop` in a memory
that keeps the `reserved` blocks, in a world extending `allocation` that relates `finalState` to it
with `CountsReady finalHeadroom`, with a returned value related to `result`, which satisfies
`resultTyped`. It has no premise on the counts, the relation or the validity of the caller's memory.
-/
def CountedClightCallReturnReached
    (premise : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (function : Clight.Function)
    (resultTyped : Runtime.Value → Prop)
    (finalHeadroom : Nat)
    (arguments : List Runtime.Value)
    (state finalState : Runtime.State)
    (result : Runtime.Value) : Prop :=
  ∀ (code : Name → Value) (reserved : Block → Prop) (allocation : BlockAllocation)
    (memory : Memory.State) (argumentValues : List Value),
    CertiLean.EndToEnd.ClosureStaticReached program code reserved allocation state memory →
    premise reserved allocation memory →
    allocation.ArgumentsRelation arguments argumentValues →
    ArgumentsCasted program runtime memory (function.parameters.map Prod.snd) argumentValues →
    ∃ resultValue finalMemory finalAllocation traces,
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.calling (.internal function) argumentValues .stop memory)
        traces (.returning resultValue .stop finalMemory) ∧
      allocation.Extends finalAllocation ∧
      memory.PreservesReservedBlocks reserved finalMemory ∧
      AllocationStateRelation projectionIds reserved finalAllocation finalState finalMemory ∧
      CountsReady finalHeadroom finalAllocation finalState finalMemory ∧
      finalAllocation.ValueRelation result resultValue ∧
      resultTyped result

/-- **The counted call at memories reached from a world with statics, at a weaker caller
premise.** Every `CountedClightCallReturnAt premise` from `headroom` with `1 + headroom < 2 ^ 31`
gives `CountedClightCallReturnReached premise'` when `premise'` and the validity of the reserved
blocks give `premise` (`weaker`): at a reached memory, `ClosureStaticReached.ready` gives
`AllocationStateRelation` at the reserved blocks and their validity, and
`ClosureStaticReached.countsReady` gives `CountsReady headroom`, the caller conditions of
`CountedClightCallReturnAt`. For every pair of caller premises, program, runtime, projection
identifiers, function, headrooms, arguments, states and result. -/
theorem CountedClightCallReturnAt.staticReachedOf
    {premise premise' : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped : Runtime.Value → Prop} {headroom finalHeadroom : Nat}
    {arguments : List Runtime.Value} {state finalState : Runtime.State} {result : Runtime.Value}
    (run :
      CountedClightCallReturnAt premise program runtime projectionIds function resultTyped headroom
        finalHeadroom arguments state finalState result)
    (fits : 1 + headroom < 2 ^ 31)
    (weaker : ∀ reserved allocation memory, premise' reserved allocation memory →
      (∀ block, reserved block → memory.validBlock block) → premise reserved allocation memory) :
    CountedClightCallReturnReached premise' program runtime projectionIds function resultTyped
      finalHeadroom arguments state finalState result := by
  intro code reserved allocation memory argumentValues reached holds related casted
  obtain ⟨⟨relation, -, -⟩, valid⟩ := reached.ready projectionIds
  exact run reserved allocation memory argumentValues relation
    (reached.countsReady projectionIds fits) valid (weaker _ _ _ holds valid) related casted

/-- **The counted call at memories reached from a world with statics.** Every
`CountedClightCallReturnAt` from `headroom` with `1 + headroom < 2 ^ 31` gives
`CountedClightCallReturnReached` at the same caller premise (`staticReachedOf`). For every caller
premise, program, runtime, projection identifiers, function, headrooms, arguments, states and
result. -/
theorem CountedClightCallReturnAt.staticReached
    {premise : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped : Runtime.Value → Prop} {headroom finalHeadroom : Nat}
    {arguments : List Runtime.Value} {state finalState : Runtime.State} {result : Runtime.Value}
    (run :
      CountedClightCallReturnAt premise program runtime projectionIds function resultTyped headroom
        finalHeadroom arguments state finalState result)
    (fits : 1 + headroom < 2 ^ 31) :
    CountedClightCallReturnReached premise program runtime projectionIds function resultTyped
      finalHeadroom arguments state finalState result :=
  run.staticReachedOf fits fun _ _ _ holds _ => holds

/--
`StaticsCountedStaticReachedAt program runtime projectionIds primitives context statics cells
function declaration code finalHeadroom`: `StaticsCountedRefines` from the memories reached from an
initial world with statics. In the model of the primitives `primitives` whose calls of the names of
both tables return their values (`Primitives.withWarmCells (statics.storedWithCells cells)`), every
terminating run of `code` entered with arguments of the parameter types of `declaration`, bound in
the frame `Source.Model.enter state`, to `result` in `bodyState` is a
`CountedClightCallReturnReached` of `function` to `finalHeadroom`, from `state` to
`Source.Model.leave state bodyState` with `result`, which has the generated type of the result type
of `declaration`, from every reached memory that places the statics at the signatures of `context`
(`StaticValues.PlacedAt`) and in which the cells are warm (`OnceStatics.Warm`), when the arguments
are `Runtime.CountedArgumentsReady` in `state` and the value of every entry of both tables is
persistent in `state`.
-/
def StaticsCountedStaticReachedAt (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (primitives : Runtime.Primitives)
    (context : Direct.Context) (statics : StaticValues) (cells : OnceStatics)
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure)
    (finalHeadroom : Nat) : Prop :=
  ∀ (arguments : List CertiLean.Runtime.Value) (state entryState : CertiLean.Runtime.State)
    (result : CertiLean.Runtime.Value) (bodyState : CertiLean.Runtime.State),
    CertiLean.Runtime.CountedArgumentsReady arguments state →
    (∀ entry ∈ statics.pointers, state.Persistent (statics.value entry.1)) →
    (∀ entry ∈ cells.cells, state.Persistent (cells.value entry.1)) →
    ParametersTyped declaration.params.toList arguments →
    bindParams
        (CertiLean.Runtime.model (primitives.withWarmCells (statics.storedWithCells cells)))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec (CertiLean.Runtime.model (primitives.withWarmCells (statics.storedWithCells cells)))
        JoinEnv.empty entryState code (.returned result bodyState) →
    CountedClightCallReturnReached
      (fun reserved allocation memory =>
        statics.PlacedAt context program.input reserved allocation memory ∧
          cells.Warm program.input reserved allocation memory)
      program runtime projectionIds function (GeneratedValueType · declaration.type) finalHeadroom
      arguments state (Source.Model.leave state bodyState) result

/-- **The counted statics claim at memories reached from a world with statics.** Every
`StaticsCountedRefines` from `headroom` with `1 + headroom < 2 ^ 31` gives
`StaticsCountedStaticReachedAt` (`CountedClightCallReturnAt.staticReached`). For every program,
runtime, projection identifiers, primitives, context, tables, function and body. -/
theorem StaticsCountedRefines.staticReached {program : CheckedProgram}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : Runtime.Primitives} {context : Direct.Context} {statics : StaticValues}
    {cells : OnceStatics} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure} {headroom finalHeadroom : Nat}
    (refines : StaticsCountedRefines program runtime projectionIds primitives context statics cells
      function declaration code headroom finalHeadroom)
    (fits : 1 + headroom < 2 ^ 31) :
    StaticsCountedStaticReachedAt program runtime projectionIds primitives context statics cells
      function declaration code finalHeadroom :=
  fun arguments state entryState result bodyState ready persistentStatics persistentCells typed
      bound exec =>
    (refines arguments state entryState result bodyState ready persistentStatics persistentCells
      typed bound exec).staticReached fits

/--
`TaggedStaticsCountedStaticReachedAt program runtime projectionIds primitives context statics
cells function declaration code finalHeadroom`: `TaggedStaticsCountedRefines` from the memories
reached from an initial world with statics, that is `StaticsCountedStaticReachedAt` from the caller
states whose entry frame `Source.Model.enter state` is `ConstructorsTagged` and in which every
argument is a constructor value (`ObjectTagDiscriminant`).
-/
def TaggedStaticsCountedStaticReachedAt (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (primitives : Runtime.Primitives)
    (context : Direct.Context) (statics : StaticValues) (cells : OnceStatics)
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure)
    (finalHeadroom : Nat) : Prop :=
  ∀ (arguments : List CertiLean.Runtime.Value) (state entryState : CertiLean.Runtime.State)
    (result : CertiLean.Runtime.Value) (bodyState : CertiLean.Runtime.State),
    CertiLean.Runtime.CountedArgumentsReady arguments state →
    ConstructorsTagged (Source.Model.enter state) →
    (∀ argument ∈ arguments, ObjectTagDiscriminant (Source.Model.enter state) argument) →
    (∀ entry ∈ statics.pointers, state.Persistent (statics.value entry.1)) →
    (∀ entry ∈ cells.cells, state.Persistent (cells.value entry.1)) →
    ParametersTyped declaration.params.toList arguments →
    bindParams
        (CertiLean.Runtime.model (primitives.withWarmCells (statics.storedWithCells cells)))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec (CertiLean.Runtime.model (primitives.withWarmCells (statics.storedWithCells cells)))
        JoinEnv.empty entryState code (.returned result bodyState) →
    CountedClightCallReturnReached
      (fun reserved allocation memory =>
        statics.PlacedAt context program.input reserved allocation memory ∧
          cells.Warm program.input reserved allocation memory)
      program runtime projectionIds function (GeneratedValueType · declaration.type) finalHeadroom
      arguments state (Source.Model.leave state bodyState) result

/-- **The tagged counted statics claim at memories reached from a world with statics.** Every
`TaggedStaticsCountedRefines` from `headroom` with `1 + headroom < 2 ^ 31` gives
`TaggedStaticsCountedStaticReachedAt` (`CountedClightCallReturnAt.staticReached`). For every
program, runtime, projection identifiers, primitives, context, tables, function and body. -/
theorem TaggedStaticsCountedRefines.staticReached {program : CheckedProgram}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : Runtime.Primitives} {context : Direct.Context} {statics : StaticValues}
    {cells : OnceStatics} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure} {headroom finalHeadroom : Nat}
    (refines : TaggedStaticsCountedRefines program runtime projectionIds primitives context statics
      cells function declaration code headroom finalHeadroom)
    (fits : 1 + headroom < 2 ^ 31) :
    TaggedStaticsCountedStaticReachedAt program runtime projectionIds primitives context statics
      cells function declaration code finalHeadroom :=
  fun arguments state entryState result bodyState ready tagged discriminants persistentStatics
      persistentCells typed bound exec =>
    (refines arguments state entryState result bodyState ready tagged discriminants
      persistentStatics persistentCells typed bound exec).staticReached fits


/-- **The counted call without a caller premise at memories reached from a world with
statics.** Every `CountedClightCallReturn` from `headroom` with `1 + headroom < 2 ^ 31` gives
`CountedClightCallReturnReached` at the caller premise `True`: it is a
`CountedClightCallReturnAt` at that premise (`staticReachedOf`). For every program, runtime,
projection identifiers, function, headrooms, arguments, states and result. -/
theorem CountedClightCallReturn.staticReached {program : CheckedProgram}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {function : Clight.Function} {resultTyped : Runtime.Value → Prop} {headroom finalHeadroom : Nat}
    {arguments : List Runtime.Value} {state finalState : Runtime.State} {result : Runtime.Value}
    (run :
      CountedClightCallReturn program runtime projectionIds function resultTyped headroom
        finalHeadroom arguments state finalState result)
    (fits : 1 + headroom < 2 ^ 31) :
    CountedClightCallReturnReached (fun _ _ _ => True) program runtime projectionIds function
      resultTyped finalHeadroom arguments state finalState result :=
  CountedClightCallReturnAt.staticReachedOf (premise := fun _ _ _ => True)
    (fun reserved allocation memory argumentValues relation counts valid _ =>
      run reserved allocation memory argumentValues relation counts valid)
    fits fun _ _ _ _ _ => trivial

/--
`ArgumentsCountedStaticReachedAt program runtime projectionIds primitives function declaration
code finalHeadroom`: `ArgumentsCountedRefines` from the memories reached from an initial world with
statics: on every run of `code` from `ArgumentsReady` arguments of the parameter types of
`declaration`, the call of `function` from every such memory, with no premise on its counts, its
relation to the caller state or the validity of its reserved blocks, returns to `finalHeadroom`
(`CountedClightCallReturnReached` at the caller premise `True`).
-/
def ArgumentsCountedStaticReachedAt (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (primitives : Runtime.Primitives)
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure)
    (finalHeadroom : Nat) : Prop :=
  ∀ (arguments : List CertiLean.Runtime.Value) (state entryState : CertiLean.Runtime.State)
    (result : CertiLean.Runtime.Value) (bodyState : CertiLean.Runtime.State),
    CertiLean.Runtime.ArgumentsReady arguments state →
    ParametersTyped declaration.params.toList arguments →
    bindParams (CertiLean.Runtime.model primitives) declaration.params.toList arguments
        (Source.Model.enter state) = some entryState →
    Exec (CertiLean.Runtime.model primitives) JoinEnv.empty entryState code
        (.returned result bodyState) →
    CountedClightCallReturnReached (fun _ _ _ => True) program runtime projectionIds function
      (GeneratedValueType · declaration.type) finalHeadroom arguments state
      (Source.Model.leave state bodyState) result

/-- **The counted claim at memories reached from a world with statics.** Every
`ArgumentsCountedRefines` from `headroom` with `1 + headroom < 2 ^ 31` gives
`ArgumentsCountedStaticReachedAt` (`CountedClightCallReturn.staticReached`). For every program,
runtime, projection identifiers, primitives, function and body. -/
theorem ArgumentsCountedRefines.staticReached {program : CheckedProgram}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : Runtime.Primitives} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure} {headroom finalHeadroom : Nat}
    (refines : ArgumentsCountedRefines program runtime projectionIds primitives function declaration
      code headroom finalHeadroom)
    (fits : 1 + headroom < 2 ^ 31) :
    ArgumentsCountedStaticReachedAt program runtime projectionIds primitives function declaration
      code finalHeadroom :=
  fun arguments state entryState result bodyState ready typed bound exec =>
    (refines arguments state entryState result bodyState ready typed bound exec).staticReached fits

/--
`TaggedArgumentsCountedStaticReachedAt program runtime projectionIds primitives function
declaration code finalHeadroom`: `TaggedArgumentsCountedRefines` from the memories reached from an
initial world with statics, that is `ArgumentsCountedStaticReachedAt` from the caller states whose
entry frame `Source.Model.enter state` is `ConstructorsTagged` and in which every argument is a
constructor value (`ObjectTagDiscriminant`).
-/
def TaggedArgumentsCountedStaticReachedAt (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (primitives : Runtime.Primitives)
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure)
    (finalHeadroom : Nat) : Prop :=
  ∀ (arguments : List CertiLean.Runtime.Value) (state entryState : CertiLean.Runtime.State)
    (result : CertiLean.Runtime.Value) (bodyState : CertiLean.Runtime.State),
    CertiLean.Runtime.ArgumentsReady arguments state →
    ConstructorsTagged (Source.Model.enter state) →
    (∀ argument ∈ arguments, ObjectTagDiscriminant (Source.Model.enter state) argument) →
    ParametersTyped declaration.params.toList arguments →
    bindParams (CertiLean.Runtime.model primitives) declaration.params.toList arguments
        (Source.Model.enter state) = some entryState →
    Exec (CertiLean.Runtime.model primitives) JoinEnv.empty entryState code
        (.returned result bodyState) →
    CountedClightCallReturnReached (fun _ _ _ => True) program runtime projectionIds function
      (GeneratedValueType · declaration.type) finalHeadroom arguments state
      (Source.Model.leave state bodyState) result

/-- **The tagged counted claim at memories reached from a world with statics.** Every
`TaggedArgumentsCountedRefines` from `headroom` with `1 + headroom < 2 ^ 31` gives
`TaggedArgumentsCountedStaticReachedAt` (`CountedClightCallReturn.staticReached`). For every
program, runtime, projection identifiers, primitives, function and body. -/
theorem TaggedArgumentsCountedRefines.staticReached {program : CheckedProgram}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : Runtime.Primitives} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure} {headroom finalHeadroom : Nat}
    (refines : TaggedArgumentsCountedRefines program runtime projectionIds primitives function
      declaration code headroom finalHeadroom)
    (fits : 1 + headroom < 2 ^ 31) :
    TaggedArgumentsCountedStaticReachedAt program runtime projectionIds primitives function
      declaration code finalHeadroom :=
  fun arguments state entryState result bodyState ready tagged discriminants typed bound exec =>
    (refines arguments state entryState result bodyState ready tagged discriminants typed bound
      exec).staticReached fits

end CertiLean.CompCert.V318.Concrete.Runtime
