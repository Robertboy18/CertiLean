/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.ClosureStaticReached
import CertiLean.EndToEnd.Closing.CountedContractReached
import CertiLean.Runtime.Contract.DropsOnceModule
import CertiLean.Runtime.Contract.OnceShapedModule

/-!
# The counted drops claims with table reads at memories reached from a world with statics

The claims of the modules with checked drops whose callers meet a premise `warm` at their reserved
blocks (`CountedDropsWarmModuleCallRefinesOn pre`, the form of the modules that read a table of
ground statics or once cells: `CountedDropsTablesModuleCallRefines`, its arithmetic and marked
forms) conclude a `ClightCallRunAtWarm` under `WithCounts 0 (MpzTied ghost entry)`, for every
entry world and entry heap. A memory reached from an initial world with statics by emitted closure
placements, constructor objects and stores into the reserved blocks (`ClosureStaticReached`) has a
source heap of ground strings,
constructor objects and closures only, so with the entry world the caller's world and the entry
heap the caller's heap every caller condition but `warm` holds there:

* `ClosureStaticReached.payload_ne`: no object of a reached source heap has a payload that differs
  from every ground string, constructor and closure payload;
* `ClosureStaticReached.mpzTied`: every ghost ties a reached source state (no MPZ object);
* `CountedRunFrom`: the run from every memory reached from given worlds that meets `warm` at its
  reserved blocks, with no other premise on that memory; `CountedRunsFrom`: this at every typed
  terminating source run of a body and every code map; `CountedRunsFromAt`: this at one code map;
  `CountedStaticReachedRuns`, `CountedStaticReachedRunsAt`: these from the initial worlds with
  statics;
* `CountedStaticReachedRuns.of_warmTied`: every claim whose runs are `ClightCallRunAtWarm` under
  `WithCounts 0` of the MPZ tie of a ghost of the entry world and entry heap gives it, under the
  premise of the claim on its arguments;
* `CountedStaticReachedRuns.of_belowNext`: a premise that the source state is below its heap
  frontier is dropped, since every reached source state is;
* `CountedStaticReachedRuns.of_reps`: a premise that values of their source types meet below the
  heap frontier becomes the premise `SourceReps types` (`countedBigArguments P` by
  `countedBigArguments_of_sourceReps`, at a marking `countedBigArgumentsAt P marks` by
  `countedBigArgumentsAt_of_sourceReps`), and with no source type no premise (`of_repsNil`);
* `ContractOnceShapedModuleCallRefinesOver.staticReachedRuns`: the claims of the contract module
  route with once reads at shaped members give it at the caller premise `OnceStatics.Warm`, under
  the shapes of the arguments only;
* `CountedStaticReachedRuns.of_drops`: every `CountedDropsWarmModuleCallRefinesOn pre` gives it,
  under the premise `pre` of the claim on its arguments; `CountedStaticReachedRuns.of_dropsAt`:
  the same at `CountedDropsWarmModuleCallRefinesAtPrims` (`pre = countedBigArguments P`).
-/

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- **Reached source heaps hold ground strings, constructor objects and closures only.** In every
source state reached from an initial world with statics by emitted closure placements, constructor
objects and stores into the reserved blocks (`ClosureStaticReached`), no object of the heap has the
payload `payload` when no ground string object (`HeapObject.groundString`), no constructor object of
a constructor static (`constructorStaticObject`), no closure and no constructor object has it: the
objects of the initial world are ground strings and constructor statics
(`GroundValueInitialWorld.payload_ne`), each placement allocates one closure or one constructor
object, and a store keeps the heap. For every program, code map, reserved set and payload. -/
theorem ClosureStaticReached.payload_ne {program : CheckedProgram} {code : Name → Value}
    {reserved : Block → Prop} {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory : Memory.State}
    (reached : ClosureStaticReached program code reserved allocation state memory)
    {payload : CertiLean.Runtime.Payload}
    (string : ∀ text, (CertiLean.Runtime.HeapObject.groundString text).payload ≠ payload)
    (constructorStatic : ∀ address tag fields,
      (constructorStaticObject address tag fields).payload ≠ payload)
    (closure : ∀ function arity fixedArgs,
      CertiLean.Runtime.Payload.closure function arity fixedArgs ≠ payload)
    (constructor : ∀ objectFields usizeFields scalarBytes,
      CertiLean.Runtime.Payload.constructor objectFields usizeFields scalarBytes ≠ payload) :
    ∀ address object, state.heap address = some object → object.payload ≠ payload := by
  induction reached with
  | start started =>
      obtain ⟨_, _, _, _, _, _, world, _, rfl⟩ := started
      intro source object lookup
      simp only [GroundStatics.initialSourceOf] at lookup
      split at lookup
      · next below =>
          cases lookup
          exact world.payload_ne string (constructorStatic _) source below
      · cases lookup
  | @place allocation state _ _ _ function arity fixedArgs _ _ _ _ _ _ _ _ _ _ _ _ heap =>
      intro address object lookup
      by_cases fresh : address = state.next
      · subst fresh
        simp only [CertiLean.Runtime.State.allocateClosure, CertiLean.Runtime.State.allocate,
          CertiLean.Runtime.Heap.insert_self, Option.some.injEq] at lookup
        subst lookup
        exact closure _ _ _
      · simp only [CertiLean.Runtime.State.allocateClosure, CertiLean.Runtime.State.allocate,
          CertiLean.Runtime.Heap.insert_other _ _ _ _ fresh] at lookup
        exact heap address object lookup
  | @construct allocation state _ _ info fields _ _ _ _ _ _ _ _ heap =>
      intro address object lookup
      by_cases fresh : address = state.next
      · subst fresh
        simp only [CertiLean.Runtime.State.allocateConstructor,
          CertiLean.Runtime.State.allocate, CertiLean.Runtime.Heap.insert_self,
          Option.some.injEq] at lookup
        subst lookup
        exact constructor _ _ _
      · simp only [CertiLean.Runtime.State.allocateConstructor,
          CertiLean.Runtime.State.allocate, CertiLean.Runtime.Heap.insert_other _ _ _ _ fresh]
          at lookup
        exact heap address object lookup
  | setScalar _ step heap =>
      intro address object lookup
      rcases step.object_cases lookup with old | ⟨_, _, _, _, _, _, _, _, _, after⟩
      · exact heap address object old
      · exact after ▸ constructor _ _ _
  | store _ _ _ heap => exact heap

/-- **Every ghost ties a source state reached from a world with statics.** At every world, source
state and memory reached from an initial world with statics (`ClosureStaticReached`), every ghost
meets `MpzTied` with the world as the entry world: the source heap holds no MPZ object
(`ClosureStaticReached.payload_ne`). For every program, code map, reserved set and ghost. -/
theorem ClosureStaticReached.mpzTied {program : CheckedProgram} {code : Name → Value}
    {reserved : Block → Prop} {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory : Memory.State}
    (reached : ClosureStaticReached program code reserved allocation state memory)
    (ghost : MpzGhost) :
    MpzTied ghost allocation allocation state memory :=
  ⟨BlockAllocation.Extends.refl allocation, fun address object _ _ lookup payload =>
    (reached.payload_ne (fun _ same => by cases same) (fun _ _ _ same => by cases same)
      (fun _ _ _ same => by cases same) (fun _ _ _ same => by cases same) address object lookup
      payload).elim⟩

/--
`CountedRunFrom start program codeMap runtime projectionIds warm function resultTyped arguments state
finalState result`: the Clight call of `function` in the model of the runtime
`runtime allocation state.heap`, from every reserved set `reserved`, world and memory reached at the
code map `codeMap` with the source state `state` (`ReachedFrom`) from one of `start reserved` that meet
`warm` at `reserved`, with argument values related to `arguments` and cast to the parameter types, at
every caller frame: it steps back to the caller with the result in the temporary, in a world extending
the caller's whose final memory keeps the `reserved` blocks and is related to `finalState` at
`reserved` (`AllocationStateRelation` at `projectionIds`), with the result value related to `result`,
and `resultTyped result` holds. Its premise on the caller's memory is that the memory is reached: the
counts, the tie and the relation of the caller's memory are derived for those construction histories,
not assumed.
-/
def CountedRunFrom
    (start : (Block → Prop) → BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (program : CheckedProgram) (codeMap : Name → Value)
    (runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (warm : (Block → Prop) → BlockAllocation → Memory.State → Prop) (function : Clight.Function)
    (resultTyped : CertiLean.Runtime.Value → Prop) (arguments : List CertiLean.Runtime.Value)
    (state finalState : CertiLean.Runtime.State) (result : CertiLean.Runtime.Value) : Prop :=
  ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State)
    (argumentValues : List Value),
    ReachedFrom (start reserved) codeMap reserved allocation state memory →
    warm reserved allocation memory →
    allocation.ArgumentsRelation arguments argumentValues →
    ArgumentsCasted program (runtime allocation state.heap) memory
      (function.parameters.map Prod.snd) argumentValues →
    ∀ (caller : Clight.Function)
      (callerLocals : ClightSemantics.LocalEnvironment
        (clightModel program (runtime allocation state.heap)))
      (callerTemps : ClightSemantics.TempEnvironment
        (clightModel program (runtime allocation state.heap)))
      (continuation : ClightSemantics.Continuation
        (clightModel program (runtime allocation state.heap)))
      (temporary : Clight.Ident),
      ClightCallReturns program (runtime allocation state.heap) projectionIds reserved reserved
          function argumentValues caller callerLocals callerTemps continuation temporary memory
          allocation resultTyped finalState result

/--
`CountedRunsFrom start program runtime projectionIds primitives entries warm function declaration
code pre`: every terminating run of `code` in the model of `primitives`, entered with arguments
`arguments` of the parameter types of `declaration` that meet `pre arguments state`, bound in the
frame `Source.Model.enter state`, to `result` in `bodyState` gives `CountedRunFrom` of `function` at
every code map `codeMap` and its starts `start codeMap`: the Clight call from the Clight arguments
`entries arguments`, from every memory reached from a start that meets `warm`, back to
`Source.Model.leave state bodyState` with `result`, which has the generated type of the result type of
`declaration`.
-/
def CountedRunsFrom
    (start : (Name → Value) → (Block → Prop) → BlockAllocation → CertiLean.Runtime.State →
      Memory.State → Prop)
    (program : CheckedProgram)
    (runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : CertiLean.Runtime.Primitives)
    (entries : List CertiLean.Runtime.Value → List CertiLean.Runtime.Value)
    (warm : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure)
    (pre : List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop) : Prop :=
  ∀ arguments state entryState result bodyState,
    ParametersTyped declaration.params.toList arguments →
    pre arguments state →
    bindParams (CertiLean.Runtime.model primitives) declaration.params.toList arguments
        (Source.Model.enter state) = some entryState →
    Exec (CertiLean.Runtime.model primitives) .empty entryState code
        (.returned result bodyState) →
    ∀ codeMap : Name → Value,
      CountedRunFrom (start codeMap) program codeMap runtime projectionIds warm function
        (GeneratedValueType · declaration.type) (entries arguments) state
        (Source.Model.leave state bodyState) result

/-- **The run from every memory reached from given worlds, at one code map.** `CountedRunsFromAt start
codeMap program runtime projectionIds primitives entries warm function declaration code`: every
terminating run of `code`, as in `CountedRunsFrom` with no premise on the arguments, gives
`CountedRunFrom` at the code map `codeMap` and the starts `start`, from the reached memories that meet
the caller premise `warm state` of the source state `state` of the call. It is the claim of a body
that builds or applies closures, which holds at the code pointers of its program only, and of a body
that reads scalar fields, whose caller premise is about the source state too (`ScalarHeapReady`). -/
def CountedRunsFromAt
    (start : (Block → Prop) → BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (codeMap : Name → Value) (program : CheckedProgram)
    (runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : CertiLean.Runtime.Primitives)
    (entries : List CertiLean.Runtime.Value → List CertiLean.Runtime.Value)
    (warm : CertiLean.Runtime.State → (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ arguments state entryState result bodyState,
    ParametersTyped declaration.params.toList arguments →
    bindParams (CertiLean.Runtime.model primitives) declaration.params.toList arguments
        (Source.Model.enter state) = some entryState →
    Exec (CertiLean.Runtime.model primitives) .empty entryState code
        (.returned result bodyState) →
    CountedRunFrom start program codeMap runtime projectionIds (warm state) function
      (GeneratedValueType · declaration.type) (entries arguments) state
      (Source.Model.leave state bodyState) result

/-- **The run from every reached memory, at one code map**: `CountedRunsFromAt` from the initial
worlds with statics (`StaticStart`). -/
def CountedStaticReachedRunsAt (codeMap : Name → Value) (program : CheckedProgram)
    (runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : CertiLean.Runtime.Primitives)
    (entries : List CertiLean.Runtime.Value → List CertiLean.Runtime.Value)
    (warm : CertiLean.Runtime.State → (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  CountedRunsFromAt (StaticStart program) codeMap program runtime projectionIds primitives entries
    warm function declaration code

/-- **A warm run under a tie runs from every memory reached from given worlds.** Let a Clight call run
from every memory that meets `warm`, under the counts and the tie `tie entry` of the entry world
`entry`, for every entry world (`run`), let every start meet the caller conditions (`ready`), and let
every reached memory that meets the caller premise `held` meet `warm` (`warmed`) and the tie with
the entry world its world (`tied`): then the call runs from every reached memory that meets `held`.
`ReachedFrom.ready` gives the relation at the reserved blocks, `CountsReady 0` and the validity of
the reserved blocks. For every start, tie, code map, runtime map, program, projection identifiers,
caller premises and function. -/
theorem CountedRunFrom.of_warm
    {start : (Block → Prop) → BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {codeMap : Name → Value}
    {tie : BlockAllocation → BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {warm held : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {function : Clight.Function} {resultTyped : CertiLean.Runtime.Value → Prop}
    {arguments : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (ready : ∀ {reserved allocation state memory}, start reserved allocation state memory →
      ClosureCallerReady projectionIds codeMap allocation state memory reserved ∧
        ∀ block, reserved block → memory.validBlock block)
    (warmed : ∀ {reserved allocation memory}, held reserved allocation memory →
      warm reserved allocation memory)
    (tied : ∀ {reserved allocation memory},
      ReachedFrom (start reserved) codeMap reserved allocation state memory →
        held reserved allocation memory → tie allocation allocation state memory)
    (run : ∀ entry : BlockAllocation,
      ClightCallRunAtWarm (WithCounts 0 (tie entry)) warm program (runtime entry state.heap)
        projectionIds function resultTyped arguments state finalState result) :
    CountedRunFrom start program codeMap runtime projectionIds held function resultTyped arguments
      state finalState result := by
  intro reserved allocation memory argumentValues reached premise related casted caller callerLocals
    callerTemps continuation temporary
  obtain ⟨⟨relation, counts, -⟩, valid⟩ := reached.ready ready
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final, -,
      value, typed⟩ :=
    run allocation reserved allocation memory argumentValues caller callerLocals callerTemps
      continuation temporary relation ⟨counts, tied reached premise⟩ valid (warmed premise) related
      casted
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final, value,
    typed⟩

/--
`CountedStaticReachedRuns program runtime projectionIds primitives entries warm function
declaration code pre`: `CountedRunsFrom` from the initial worlds of `program` with statics
(`StaticStart`), so from every code map, reserved set `reserved`, world and memory reached from an
initial world with statics at the reserved blocks `reserved` (`ClosureStaticReached`) that meet
`warm` at `reserved`.
-/
def CountedStaticReachedRuns (program : CheckedProgram)
    (runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : CertiLean.Runtime.Primitives)
    (entries : List CertiLean.Runtime.Value → List CertiLean.Runtime.Value)
    (warm : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure)
    (pre : List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop) : Prop :=
  CountedRunsFrom (fun _ reserved => StaticStart program reserved) program runtime projectionIds
    primitives entries warm function declaration code pre

/-- **The warm claims under a tie at memories reached from given worlds.** A claim whose runs are
`ClightCallRunAtWarm (WithCounts 0 (tie codeMap entry entryHeap)) warm` at the runtime
`runtime entry entryHeap`, for every code map, entry world and entry heap, from the Clight arguments
`entries arguments` under the premise `pre` on the arguments, gives `CountedRunsFrom` at the starts
`start`, the runtime map `runtime`, the caller premise `warm` and the premise `pre`, when every
start meets the caller conditions (`ready`) and the tie holds at every reached memory whose source
state meets `pre`, with the code map of its closures, the entry world its world and the entry heap
its source heap (`tied`): `ReachedFrom.ready` gives the relation at the reserved blocks,
`CountsReady 0` and the validity of the reserved blocks. For every start, tie, runtime map, program,
projection identifiers, source primitives, argument map, caller premise, premise, function and
body. -/
theorem CountedRunsFrom.of_warm
    {start : (Name → Value) → (Block → Prop) → BlockAllocation → CertiLean.Runtime.State →
      Memory.State → Prop}
    {tie : (Name → Value) → BlockAllocation → CertiLean.Runtime.Heap → BlockAllocation →
      CertiLean.Runtime.State → Memory.State → Prop}
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface}
    {program : CheckedProgram} {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives}
    {entries : List CertiLean.Runtime.Value → List CertiLean.Runtime.Value}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {pre : List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    (ready : ∀ {codeMap reserved allocation state memory},
      start codeMap reserved allocation state memory →
        ClosureCallerReady projectionIds codeMap allocation state memory reserved ∧
          ∀ block, reserved block → memory.validBlock block)
    (tied : ∀ {codeMap reserved allocation arguments state memory}, pre arguments state →
      ReachedFrom (start codeMap reserved) codeMap reserved allocation state memory →
        tie codeMap allocation state.heap allocation state memory)
    (refines :
      ∀ (codeMap : Name → Value) (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap)
        arguments state entryState result bodyState,
        ParametersTyped declaration.params.toList arguments → pre arguments state →
        bindParams (CertiLean.Runtime.model primitives) declaration.params.toList arguments
            (Source.Model.enter state) = some entryState →
        Exec (CertiLean.Runtime.model primitives) .empty entryState code
            (.returned result bodyState) →
        ClightCallRunAtWarm (WithCounts 0 (tie codeMap entry entryHeap)) warm
          program (runtime entry entryHeap) projectionIds function
          (GeneratedValueType · declaration.type) (entries arguments) state
          (Source.Model.leave state bodyState) result) :
    CountedRunsFrom start program runtime projectionIds primitives entries warm function
      declaration code pre :=
  fun arguments state entryState result bodyState typed premise bound execution codeMap =>
    .of_warm (tie := fun entry => tie codeMap entry state.heap) ready id
      (fun reached _ => tied premise reached) fun entry =>
      refines codeMap entry state.heap arguments state entryState result bodyState typed premise
        bound execution

/-- **The warm claims under a tie at memories reached from a world with statics.**
`CountedRunsFrom.of_warm` from the initial worlds with statics, which meet the caller conditions
(`ClosureStaticReached.ready`): the claims give `CountedStaticReachedRuns` when the tie holds at
every memory reached from an initial world with statics whose source state meets `pre` (`tied`). For
every tie, runtime map, program, projection identifiers, source primitives, argument map, caller
premise, premise, function and body. -/
theorem CountedStaticReachedRuns.of_warm
    {tie : (Name → Value) → BlockAllocation → CertiLean.Runtime.Heap → BlockAllocation →
      CertiLean.Runtime.State → Memory.State → Prop}
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface}
    {program : CheckedProgram} {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives}
    {entries : List CertiLean.Runtime.Value → List CertiLean.Runtime.Value}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {pre : List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    (tied : ∀ {codeMap reserved allocation arguments state memory}, pre arguments state →
      ClosureStaticReached program codeMap reserved allocation state memory →
        tie codeMap allocation state.heap allocation state memory)
    (refines :
      ∀ (codeMap : Name → Value) (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap)
        arguments state entryState result bodyState,
        ParametersTyped declaration.params.toList arguments → pre arguments state →
        bindParams (CertiLean.Runtime.model primitives) declaration.params.toList arguments
            (Source.Model.enter state) = some entryState →
        Exec (CertiLean.Runtime.model primitives) .empty entryState code
            (.returned result bodyState) →
        ClightCallRunAtWarm (WithCounts 0 (tie codeMap entry entryHeap)) warm
          program (runtime entry entryHeap) projectionIds function
          (GeneratedValueType · declaration.type) (entries arguments) state
          (Source.Model.leave state bodyState) result) :
    CountedStaticReachedRuns program runtime projectionIds primitives entries warm function
      declaration code pre :=
  CountedRunsFrom.of_warm (fun start => ClosureStaticReached.ready (.start start) projectionIds)
    tied refines

/-- **The warm claims under the big numbers of a ghost at memories reached from a world with
statics**: `CountedStaticReachedRuns.of_warm` at the tie `MpzTied (ghostOf entry entryHeap) entry`,
which holds at every reached memory (`ClosureStaticReached.mpzTied`). For every ghost map, runtime
map, program, projection identifiers, source primitives, argument map, caller premise, premise,
function and body. -/
theorem CountedStaticReachedRuns.of_warmTied
    {ghostOf : BlockAllocation → CertiLean.Runtime.Heap → MpzGhost}
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface}
    {program : CheckedProgram} {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives}
    {entries : List CertiLean.Runtime.Value → List CertiLean.Runtime.Value}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {pre : List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    (refines :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) arguments state
        entryState result bodyState,
        ParametersTyped declaration.params.toList arguments → pre arguments state →
        bindParams (CertiLean.Runtime.model primitives) declaration.params.toList arguments
            (Source.Model.enter state) = some entryState →
        Exec (CertiLean.Runtime.model primitives) .empty entryState code
            (.returned result bodyState) →
        ClightCallRunAtWarm (WithCounts 0 (MpzTied (ghostOf entry entryHeap) entry)) warm
          program (runtime entry entryHeap) projectionIds function
          (GeneratedValueType · declaration.type) (entries arguments) state
          (Source.Model.leave state bodyState) result) :
    CountedStaticReachedRuns program runtime projectionIds primitives entries warm function
      declaration code pre :=
  CountedStaticReachedRuns.of_warm
    (tie := fun _ entry entryHeap => MpzTied (ghostOf entry entryHeap) entry)
    (fun _ reached => reached.mpzTied _) fun _ => refines

/-- **The counted drops claims with a caller premise at memories reached from a world with
statics.** `CountedDropsWarmModuleCallRefinesOn pre primitives base ghostOf` at the caller premise
`warm` gives `CountedStaticReachedRuns` at the runtime map of the layer of the headed ghost
(`ContractLayer.extend (base g) g` at `g = (ghostOf entry entryHeap).headed`), in the model
`primitives.closeCalls P`, from the arguments of the parameters that are not void, at the caller
premise `warm` and under the premise of the claim on its arguments (`pre declaration.name`): at a
reached memory, with the entry world the caller's world and the entry heap the caller's heap,
`ClosureStaticReached.ready` gives the relation at the reserved blocks, `CountsReady 0` and the
validity of the reserved blocks, and `ClosureStaticReached.mpzTied` the tie
(`CountedStaticReachedRuns.of_warmTied` at the headed ghost). For every premise, source
primitives, runtime, ghost map, program, projection identifiers, caller premise, module, function
and body. -/
theorem CountedStaticReachedRuns.of_drops
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    {primitives : CertiLean.Runtime.Primitives} {base : MpzGhost → Runtime.Interface}
    {ghostOf : BlockAllocation → CertiLean.Runtime.Heap → MpzGhost}
    {program : CheckedProgram} {projectionIds : ProjectionHeaderClight.Identifiers}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {P : List (Decl .impure)} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure}
    (refines : CountedDropsWarmModuleCallRefinesOn pre primitives base ghostOf program
      projectionIds warm P function declaration code) :
    CountedStaticReachedRuns program
      (fun entry entryHeap =>
        ContractLayer.extend (base (ghostOf entry entryHeap).headed)
          (ghostOf entry entryHeap).headed)
      projectionIds (primitives.closeCalls P) (nonvoidEntries declaration.params.toList) warm
      function declaration code (pre declaration.name) :=
  CountedStaticReachedRuns.of_warmTied
    (ghostOf := fun entry entryHeap => (ghostOf entry entryHeap).headed) refines

/-- **The counted drops claims at the big-number premise at memories reached from a world with
statics.** `CountedDropsWarmModuleCallRefinesAtPrims` (the claim of `CountedDropsTablesModuleCall
Refines` and its arithmetic forms) gives `CountedStaticReachedRuns` under the premise
`countedBigArguments P declaration.name` (`CountedStaticReachedRuns.of_drops`). For every source
primitives, runtime, ghost map, program, projection identifiers, caller premise, module, function
and body. -/
theorem CountedStaticReachedRuns.of_dropsAt {primitives : CertiLean.Runtime.Primitives}
    {base : MpzGhost → Runtime.Interface}
    {ghostOf : BlockAllocation → CertiLean.Runtime.Heap → MpzGhost}
    {program : CheckedProgram} {projectionIds : ProjectionHeaderClight.Identifiers}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {P : List (Decl .impure)} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure}
    (refines : CountedDropsWarmModuleCallRefinesAtPrims primitives base ghostOf program
      projectionIds warm P function declaration code) :
    CountedStaticReachedRuns program
      (fun entry entryHeap =>
        ContractLayer.extend (base (ghostOf entry entryHeap).headed)
          (ghostOf entry entryHeap).headed)
      projectionIds (primitives.closeCalls P) (nonvoidEntries declaration.params.toList) warm
      function declaration code (countedBigArguments P declaration.name) :=
  CountedStaticReachedRuns.of_drops (pre := countedBigArguments P) refines

/-- **A static reached claim needs no premise that the source state is below its frontier.**
`CountedStaticReachedRuns` at the premise `pre arguments state ∧ state.HeapBelowNext` gives
`CountedStaticReachedRuns` at the premise `pre`: a memory reached from a world with statics is
related to its source state (`ClosureStaticReached.ready`), which is then below its heap frontier.
For every program, runtime map, projection identifiers, model, argument map, caller premise,
premise, function and body. -/
theorem CountedStaticReachedRuns.of_belowNext {program : CheckedProgram}
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives}
    {entries : List CertiLean.Runtime.Value → List CertiLean.Runtime.Value}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop} {function : Clight.Function}
    {declaration : Decl .impure} {code : Code .impure}
    {pre : List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    (runs : CountedStaticReachedRuns program runtime projectionIds primitives entries warm function
      declaration code fun arguments state => pre arguments state ∧ state.HeapBelowNext) :
    CountedStaticReachedRuns program runtime projectionIds primitives entries warm function
      declaration code pre :=
  fun arguments state entryState result bodyState typed premise bound execution codeMap reserved
      allocation memory argumentValues reached =>
    runs arguments state entryState result bodyState typed
      ⟨premise, (ClosureStaticReached.ready reached projectionIds).1.1.sourceWellFormed.heapBelowNext⟩
      bound execution codeMap reserved allocation memory argumentValues reached

/-- **A static reached claim from values of the source types.** `CountedStaticReachedRuns` at a
premise `pre` that values of `SourceReps types` meet in every state below its heap frontier gives
`CountedStaticReachedRuns` at the premise `SourceReps types`: a memory reached from a world with
statics is related to its source state (`ClosureStaticReached.ready`), which is then below its heap
frontier (`CountedStaticReachedRuns.of_belowNext`). For every program, runtime map, projection
identifiers, model, argument map, caller premise, function, body, premise and source types. -/
theorem CountedStaticReachedRuns.of_reps {program : CheckedProgram}
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives}
    {entries : List CertiLean.Runtime.Value → List CertiLean.Runtime.Value}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop} {function : Clight.Function}
    {declaration : Decl .impure} {code : Code .impure}
    {pre : List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    {types : List CertiLean.Runtime.SourceType}
    (runs : CountedStaticReachedRuns program runtime projectionIds primitives entries warm function
      declaration code pre)
    (implies : ∀ values state, CertiLean.Runtime.SourceReps types values state →
      state.HeapBelowNext → pre values state) :
    CountedStaticReachedRuns program runtime projectionIds primitives entries warm function
      declaration code (CertiLean.Runtime.SourceReps types) :=
  CountedStaticReachedRuns.of_belowNext fun arguments state entryState result bodyState
      typedArguments premise =>
    runs arguments state entryState result bodyState typedArguments
      (implies _ _ premise.1 premise.2)

/-- **A static reached claim at no source type has no premise on its arguments.**
`CountedStaticReachedRuns` at the premise `SourceReps []`, which every list of values meets, gives
`CountedStaticReachedRuns` at the premise `True`. -/
theorem CountedStaticReachedRuns.of_repsNil {program : CheckedProgram}
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives}
    {entries : List CertiLean.Runtime.Value → List CertiLean.Runtime.Value}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop} {function : Clight.Function}
    {declaration : Decl .impure} {code : Code .impure}
    (runs : CountedStaticReachedRuns program runtime projectionIds primitives entries warm function
      declaration code (CertiLean.Runtime.SourceReps [])) :
    CountedStaticReachedRuns program runtime projectionIds primitives entries warm function
      declaration code fun _ _ => True :=
  fun arguments state entryState result bodyState typedArguments _ =>
    runs arguments state entryState result bodyState typedArguments fun _ member => nomatch member

/-- `CountedStaticReachedRuns.of_reps` at the premise `countedBigArguments P name` when
`bigArgumentsTyped P name types` holds (`countedBigArguments_of_sourceReps`). -/
theorem CountedStaticReachedRuns.of_sourceReps {program : CheckedProgram}
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives}
    {entries : List CertiLean.Runtime.Value → List CertiLean.Runtime.Value}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop} {function : Clight.Function}
    {declaration : Decl .impure} {code : Code .impure} {P : List (Decl .impure)} {name : Name}
    {types : List CertiLean.Runtime.SourceType}
    (runs : CountedStaticReachedRuns program runtime projectionIds primitives entries warm function
      declaration code (countedBigArguments P name))
    (typed : bigArgumentsTyped P name types = true) :
    CountedStaticReachedRuns program runtime projectionIds primitives entries warm function
      declaration code (CertiLean.Runtime.SourceReps types) :=
  CountedStaticReachedRuns.of_reps runs fun _ _ => countedBigArguments_of_sourceReps typed

/-- **A static reached claim of a body that drops and passes no parameter has no premise on its
arguments.** `CountedStaticReachedRuns` at the premise `countedBigArguments P name` gives
`CountedStaticReachedRuns` at the premise `True` when `bigArgumentsFree P name` holds
(`CountedStaticReachedRuns.of_sourceReps` at no source type,
`CountedStaticReachedRuns.of_repsNil`). -/
theorem CountedStaticReachedRuns.of_free {program : CheckedProgram}
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives}
    {entries : List CertiLean.Runtime.Value → List CertiLean.Runtime.Value}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop} {function : Clight.Function}
    {declaration : Decl .impure} {code : Code .impure} {P : List (Decl .impure)} {name : Name}
    (runs : CountedStaticReachedRuns program runtime projectionIds primitives entries warm function
      declaration code (countedBigArguments P name))
    (free : bigArgumentsFree P name = true) :
    CountedStaticReachedRuns program runtime projectionIds primitives entries warm function
      declaration code fun _ _ => True :=
  CountedStaticReachedRuns.of_repsNil (CountedStaticReachedRuns.of_sourceReps runs free)

/-- `CountedStaticReachedRuns.of_reps` at the premise `countedBigArgumentsAt P marks name` of a
marking when `bigArgumentsTypedAt P marks name types` holds
(`countedBigArgumentsAt_of_sourceReps`). -/
theorem CountedStaticReachedRuns.of_sourceRepsAt {program : CheckedProgram}
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives}
    {entries : List CertiLean.Runtime.Value → List CertiLean.Runtime.Value}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop} {function : Clight.Function}
    {declaration : Decl .impure} {code : Code .impure} {P : List (Decl .impure)}
    {marks : Name → Option (List Nat)} {name : Name} {types : List CertiLean.Runtime.SourceType}
    (runs : CountedStaticReachedRuns program runtime projectionIds primitives entries warm function
      declaration code (countedBigArgumentsAt P marks name))
    (typed : bigArgumentsTypedAt P marks name types = true) :
    CountedStaticReachedRuns program runtime projectionIds primitives entries warm function
      declaration code (CertiLean.Runtime.SourceReps types) :=
  CountedStaticReachedRuns.of_reps runs fun _ _ => countedBigArgumentsAt_of_sourceReps typed

/-- `CountedStaticReachedRuns.of_free` at a marking: no premise on the arguments when
`bigArgumentsTypedAt P marks name []` holds (`CountedStaticReachedRuns.of_sourceRepsAt` at no
source type, `CountedStaticReachedRuns.of_repsNil`). -/
theorem CountedStaticReachedRuns.of_freeAt {program : CheckedProgram}
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives}
    {entries : List CertiLean.Runtime.Value → List CertiLean.Runtime.Value}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop} {function : Clight.Function}
    {declaration : Decl .impure} {code : Code .impure} {P : List (Decl .impure)}
    {marks : Name → Option (List Nat)} {name : Name}
    (runs : CountedStaticReachedRuns program runtime projectionIds primitives entries warm function
      declaration code (countedBigArgumentsAt P marks name))
    (free : bigArgumentsTypedAt P marks name [] = true) :
    CountedStaticReachedRuns program runtime projectionIds primitives entries warm function
      declaration code fun _ _ => True :=
  CountedStaticReachedRuns.of_repsNil (CountedStaticReachedRuns.of_sourceRepsAt runs free)

/-- **The contract module claims with once reads at shaped members at memories reached from a
world with statics.** `ContractOnceShapedModuleCallRefinesOver base` (the claim of
`HeaderContractOnceShapedModuleCallRefines` at the inline-closure header) gives
`CountedStaticReachedRuns` at the runtime map of the layer of the ghost
`MpzGhost.withWord entry entryHeap`, in the model of the primitives that read the stored values of
the cells under the closed calls of the module, from the source arguments themselves, at the
caller premise that the cells are warm (`OnceStatics.Warm`), under the shapes of the arguments
only: the counts and the tie are derived (`CountedStaticReachedRuns.of_warmTied`), and so is the
frontier of the source state (`CountedStaticReachedRuns.of_belowNext`). For every base runtime,
program, projection identifiers, table of once cells, shape context, module, function and body. -/
theorem ContractOnceShapedModuleCallRefinesOver.staticReachedRuns
    {base : MpzGhost → Runtime.Interface} {program : CheckedProgram}
    {projectionIds : ProjectionHeaderClight.Identifiers} {statics : OnceStatics}
    {shapes : Simulation.Concrete.Heap.ShapeContext} {P : List (Decl .impure)}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    (refines : ContractOnceShapedModuleCallRefinesOver base program projectionIds statics shapes P
      function declaration code) :
    CountedStaticReachedRuns program
      (fun entry entryHeap =>
        ContractLayer.extend (base (MpzGhost.withWord entry entryHeap))
          (MpzGhost.withWord entry entryHeap))
      projectionIds ((Source.Model.prims.withWarmCells statics.stored).closeCalls P) id
      (statics.Warm program.input) function declaration code
      fun arguments state =>
        Simulation.Concrete.Heap.ParametersShaped shapes state.heap declaration.params.toList
          arguments :=
  CountedStaticReachedRuns.of_belowNext <| CountedStaticReachedRuns.of_warmTied
    (ghostOf := MpzGhost.withWord)
    fun entry entryHeap arguments state entryState result bodyState typed premise =>
      refines entry entryHeap arguments state entryState result bodyState typed premise.1 premise.2

end CertiLean.EndToEnd
