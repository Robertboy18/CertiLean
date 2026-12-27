/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Semantics.DeterministicCalls
public import CertiLean.CompCert.V318.Semantics.Unrebase
public import CertiLean.EndToEnd.Closing.Closure.OneResult
public import CertiLean.EndToEnd.Runtime.Completed
public import CertiLean.Simulation.Concrete.Layers.ClosureSelf

/-!
# The claims in any runtime

A claim of the counted route is about base runtimes that have an outcome of each contract at every
call from every memory (`RouteRuntime`), at one table of digits. No real runtime has that: an allocator
refuses large sizes, and it does not know the number whose digits it places, so from one memory it
gives one place to two different numbers. The theorems here remove the demand. Let `runtime` be any
runtime.

* `RouteRuntime.completed`: the runtime with the missing outcomes (`Interface.completed`) meets the
  premise of the claims, at every table.
* `ClightCallRunAtWarm.of_completed`: a claim at this runtime gives a run of the C function in `runtime`
  itself that ends as the claim says, or `runtime` itself reaches, by its own calls, a call at which it
  does not do what the claim asks of it (`Interface.Unmet`): it does not return, or it returns something
  that the contract does not admit at this table.
* `ClightCallRunAtWarm.the_run_of_completed`: when `runtime` has one result for each call, this run is
  the run of the C function: every run from the call goes on to this return.
* `RouteWarmCallRefines.runs`: this for one call of a claim of the counted route (`RouteCallRuns`), and
  `RouteFunction.RefinesOverWorlds.runs` for a certified function over every closed world.
  `RouteFunction.RefinesIn.runs` is the form with a premise on the closures of other functions.

Where a contract has several parts with an outcome for one call, such as the answers of a call of the
system, a runtime with one result per call has none in the parts that it does not give. The claim is
then of use with the answers of this runtime (`Source.Model.Externs.gives`).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.ClightSemantics

open CertiLean.CompCert.V318

/-! ## Runs at functional external calls

These belong beside `Step.unique` and `Steps`. -/

variable {model : Model} {functionEntry : FunctionEntry model}

/-- **A step is unique when the external calls are functional**, also at a builtin statement and at the
call of an external function. -/
theorem Step.unique_of_functional (hmodel : StepFunctional model functionEntry)
    (functional : ExternalsFunctional model fun _ => True) {state target target' : State model}
    {trace trace' : model.Trace} (first : Step model functionEntry state trace target)
    (second : Step model functionEntry state trace' target') :
    trace = trace' ∧ target = target' := by
  by_cases internal : state.CallsExternal
  · cases first with
    | builtin arguments external =>
      cases second with
      | builtin arguments' external' =>
        cases EvalExprList.unique hmodel.toEvalFunctional arguments arguments'
        obtain ⟨rfl, rfl, rfl⟩ := functional trivial external external'
        exact ⟨rfl, rfl⟩
    | externalFunction external =>
      cases second with
      | externalFunction external' =>
        obtain ⟨rfl, rfl, rfl⟩ := functional trivial external external'
        exact ⟨rfl, rfl⟩
    | _ => exact absurd internal id
  · exact first.unique hmodel internal second

/-- **Of two runs from one state, one is the start of the other**, when the external calls are
functional. -/
theorem Steps.continues (hmodel : StepFunctional model functionEntry)
    (functional : ExternalsFunctional model fun _ => True) {source first second : State model}
    {traces traces' : List model.Trace} (run : Steps model functionEntry source traces first)
    (other : Steps model functionEntry source traces' second) :
    (∃ rest, Steps model functionEntry first rest second) ∨
      ∃ rest, Steps model functionEntry second rest first := by
  induction run generalizing traces' with
  | refl => exact .inl ⟨_, other⟩
  | cons step rest ih =>
    cases other with
    | refl => exact .inr ⟨_, .cons step rest⟩
    | cons step' rest' =>
      obtain ⟨_, rfl⟩ := step.unique_of_functional hmodel functional step'
      exact ih rest'

/-- **Every run goes on to the return**: when a state has a run to a return to `stop` and the external
calls are functional, each run from this state goes on to this return. -/
theorem Steps.goes_on (hmodel : StepFunctional model functionEntry)
    (functional : ExternalsFunctional model fun _ => True) {source reached : State model}
    {value : model.Value} {memory : model.Memory} {traces traces' : List model.Trace}
    (run : Steps model functionEntry source traces (.returning value .stop memory))
    (other : Steps model functionEntry source traces' reached) :
    ∃ rest, Steps model functionEntry reached rest (.returning value .stop memory) := by
  rcases other.continues hmodel functional run with goes | ⟨_, after⟩
  · exact goes
  · cases after with
    | refl => exact ⟨_, .refl _⟩
    | cons step _ => exact absurd step Step.not_returning_stop

end CertiLean.CompCert.V318.ClightSemantics

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Tactic.Header

/-- The projection identifiers of the inline-closure header. -/
local notation "headerIds" => Program.GeneratedMainInlineHeader.identifiers.projection

/-! ## The premise of the claims -/

/-- The contracts that `RouteRuntime` asks for: `asked`, and with calls of the tables of standard externs
those of the tables and of the functions that their calls use. -/
def runtimeEntries (externs : Source.Model.Externs) (asked : List Contract.Entry) :
    List Contract.Entry :=
  asked ++ if externs.on then
    routeTableEntries externs.gives ++ (tableRunEntries ++ Contract.objectUnboxEntries) else []

/-- **What the claims ask of a runtime** at the ghost `ghost`, as sets of outcomes. -/
abbrev askedOutcomes (program : CheckedProgram) (externs : Source.Model.Externs)
    (asked : List Contract.Entry) (ghost : MpzGhost) : Interface.Outcomes → Prop :=
  AskedOutcomes program headerIds (runtimeEntries externs asked) ghost

/-- **Every runtime with the missing outcomes meets the premise of the claims**, at every table. -/
theorem RouteRuntime.completed (program : CheckedProgram) (runtime : Runtime.Interface)
    (externs : Source.Model.Externs) (asked : List Contract.Entry) :
    RouteRuntime program (fun ghost => runtime.completed (askedOutcomes program externs asked ghost))
      externs asked where
  layers ghost :=
    { data := dataRuntimeIncludes_completed runtime
      closures := closuresIncludes_completed runtime
      unboxes := fun on => (includesOf_completed runtime).mono fun _ member => by
        rw [runtimeEntries, ite_eq_left on]
        exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ member)) }
  tables on ghost := (includesOf_completed runtime).mono fun _ member => by
    rw [runtimeEntries, ite_eq_left on]
    exact List.mem_append_right _ (List.mem_append_left _ member)
  arrays on ghost := (includesOf_completed runtime).mono fun _ member => by
    rw [runtimeEntries, ite_eq_left on]
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ member))
  contracts ghost := (includesOf_completed runtime).mono fun _ member => List.mem_append_left _ member
  silent _ _ := rfl

/-- The base runtimes of the nested applications, at one ghost. -/
theorem nestedRouteBase_eq_closureRuntime (program : CheckedProgram)
    (base : MpzGhost → Runtime.Interface) (ghost : MpzGhost) :
    ∀ depth, nestedRouteBase program base depth ghost = closureRuntime program (base ghost) depth
  | 0 => rfl
  | depth + 1 => congrArg (ClosureApplicationRuntimeLayer.extend program)
      (nestedRouteBase_eq_closureRuntime program base ghost depth)

/-- Nesting the route adds no calls to a runtime already closed under the application rule.
The equality holds separately at each choice of the table of digits. -/
theorem nestedRouteBase_eq_self {program : CheckedProgram} {base : MpzGhost → Runtime.Interface}
    {ghost : MpzGhost}
    (applies : ∀ {external arguments memory trace result finalMemory},
      ClosureApplicationRuntimeLayer.Call program (base ghost) external arguments memory trace
          result finalMemory →
        (base ghost).externalCall external arguments memory trace result finalMemory)
    (depth : Nat) : nestedRouteBase program base depth ghost = base ghost :=
  (nestedRouteBase_eq_closureRuntime program base ghost depth).trans
    (closureRuntime_eq_self applies depth)

/-! ## One call -/

/-- **A call returned as a claim says**: with the value `resultValue`, which represents the result
`result` of the source run, in the memory `finalMemory`, which represents its final state in a later
world where `good` holds. These are the facts of `ClightCallRunAtWarm`. -/
def ReturnsAs (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (projectionIds : ProjectionHeaderClight.Identifiers) (resultTyped : CertiLean.Runtime.Value → Prop)
    (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State)
    (finalState : CertiLean.Runtime.State) (result : CertiLean.Runtime.Value) (resultValue : Value)
    (finalMemory : Memory.State) : Prop :=
  ∃ finalAllocation, allocation.Extends finalAllocation ∧
    memory.PreservesReservedBlocks reserved finalMemory ∧
      AllocationStateRelation projectionIds reserved finalAllocation finalState finalMemory ∧
        good finalAllocation finalState finalMemory ∧
          finalAllocation.ValueRelation result resultValue ∧ resultTyped result

/-- **A call in any runtime.** Let `runtime` be any runtime, and let the claim of a call hold at the
runtime with the missing outcomes (`Interface.completed`). Then from every caller world the C function
runs in `runtime`, without events, to a return as the claim says, or `runtime` itself reaches inside
this call, by its own calls, a call at which it does not do what is asked of it (`Interface.Unmet`). -/
theorem ClightCallRunAtWarm.of_completed
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop} {program : CheckedProgram}
    (runtime : Runtime.Interface) {asked : Interface.Outcomes → Prop} {depth : Nat}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped : CertiLean.Runtime.Value → Prop} {arguments : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (claim : ClightCallRunAtWarm good warm program
      (closureRuntime program (runtime.completed asked) depth) projectionIds function resultTyped
      arguments state finalState result)
    {reserved : Block → Prop} {allocation : BlockAllocation} {memory : Memory.State}
    {argumentValues : List Value}
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (holds : good allocation state memory) (valid : ∀ block, reserved block → memory.validBlock block)
    (warmHere : warm reserved allocation memory)
    (related : allocation.ArgumentsRelation arguments argumentValues)
    (casted : ArgumentsCasted program runtime memory (function.parameters.map Prod.snd)
      argumentValues) :
    (∃ resultValue finalMemory,
      SilentSteps (clightModel program (closureRuntime program runtime depth))
          (Clight1FunctionEntry program (closureRuntime program runtime depth))
          (.calling (.internal function) argumentValues .stop memory)
          (.returning resultValue .stop finalMemory) ∧
        ReturnsAs good projectionIds resultTyped reserved allocation memory finalState result
          resultValue finalMemory) ∨
      ReachesStop program runtime (runtime.Unmet asked) depth
        (.calling (.internal function) argumentValues .stop memory) := by
  obtain ⟨resultValue, finalMemory, finalAllocation, _, steps, extension, preserved, finalRelation,
      finalHolds, valueRelated, typed⟩ :=
    claim reserved allocation memory argumentValues function (emptyLocalEnvironment _) (fun _ => none) .stop .one
      relation holds valid warmHere related casted.transfer
  obtain ⟨_, steps⟩ := Steps.returning_of_callReturn steps
  exact (SilentSteps.of_completed runtime asked depth steps).imp
    (fun run => ⟨resultValue, finalMemory, run, finalAllocation, extension, preserved, finalRelation,
      finalHolds, valueRelated, typed⟩) id

/-- **The run of a runtime with one result for each call.** Let `runtime` have at most one outcome for
each call, at the nesting depth of the claim (`one`). Then its run of the C function is the one of the
claim: there is a return that is as the claim says, and every run from the call goes on to this return.
Or `runtime` itself reaches inside this call a call at which it does not do what is asked of it. -/
theorem ClightCallRunAtWarm.the_run_of_completed
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop} {program : CheckedProgram}
    (runtime : Runtime.Interface) {asked : Interface.Outcomes → Prop} {depth : Nat}
    (one : ExternalsFunctional (clightModel program (closureRuntime program runtime depth))
      fun _ => True)
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped : CertiLean.Runtime.Value → Prop} {arguments : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (claim : ClightCallRunAtWarm good warm program
      (closureRuntime program (runtime.completed asked) depth) projectionIds function resultTyped
      arguments state finalState result)
    {reserved : Block → Prop} {allocation : BlockAllocation} {memory : Memory.State}
    {argumentValues : List Value}
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (holds : good allocation state memory) (valid : ∀ block, reserved block → memory.validBlock block)
    (warmHere : warm reserved allocation memory)
    (related : allocation.ArgumentsRelation arguments argumentValues)
    (casted : ArgumentsCasted program runtime memory (function.parameters.map Prod.snd)
      argumentValues) :
    (∃ resultValue finalMemory,
      ReturnsAs good projectionIds resultTyped reserved allocation memory finalState result
          resultValue finalMemory ∧
        ∀ traces reached,
          Steps (clightModel program (closureRuntime program runtime depth))
              (Clight1FunctionEntry program (closureRuntime program runtime depth))
              (.calling (.internal function) argumentValues .stop memory) traces reached →
            ∃ rest, Steps (clightModel program (closureRuntime program runtime depth))
              (Clight1FunctionEntry program (closureRuntime program runtime depth)) reached rest
              (.returning resultValue .stop finalMemory)) ∨
      ReachesStop program runtime (runtime.Unmet asked) depth
        (.calling (.internal function) argumentValues .stop memory) := by
  refine (ClightCallRunAtWarm.of_completed runtime claim relation holds valid warmHere related casted).imp ?_ id
  rintro ⟨resultValue, finalMemory, ⟨_, _, run⟩, returned⟩
  exact ⟨resultValue, finalMemory, returned, fun _ _ other =>
    run.goes_on (stepFunctional program _) one other⟩

/-! ## The claims of the counted route -/

/-- The base runtimes of the claims from `runtime`: at every ghost `runtime` with the outcomes that it
does not have (`RouteRuntime.completed`). -/
abbrev completedBase (program : CheckedProgram) (runtime : Runtime.Interface)
    (externs : Source.Model.Externs) (asked : List Contract.Entry) (ghost : MpzGhost) :
    Runtime.Interface :=
  runtime.completed (askedOutcomes program externs asked ghost)

/-- **One call of a certified function in the runtime `runtime`**, of which nothing is asked. From every
caller world of the claim (`RouteWarmCallRefines`) the C function runs in `runtime`, without events, to a
return that is as the claim says, or `runtime` itself reaches inside this call, by its own calls, a call
at which it does not do what the claim asks of it (`Interface.Unmet`), at the table of digits of the entry
world `entry`: it does not return, or it returns something that the contract does not admit. -/
def RouteCallRuns (codes : Name → Value) (need : RouteConfig) (runtime : Runtime.Interface)
    (externs : Source.Model.Externs) (asked : List Contract.Entry) (depth : Nat)
    (warm : (Block → Prop) → BlockAllocation → Memory.State → Prop) (program : CheckedProgram)
    (projectionIds : ProjectionHeaderClight.Identifiers) (function : Clight.Function)
    (declaration : Decl .impure) (strings : Prop) (entry : BlockAllocation)
    (entryHeap : CertiLean.Runtime.Heap) (arguments : List SourceValue)
    (state : CertiLean.Runtime.State) (result : SourceValue) (bodyState : CertiLean.Runtime.State) :
    Prop :=
  let ghost := (MpzGhost.withMalloc entry entryHeap).headed
  let good := WithCounts 0 (RouteTie need codes strings ghost entry)
  let nested := closureRuntime program runtime depth
  ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State)
    (argumentValues : List Value),
    AllocationStateRelation projectionIds reserved allocation state memory →
    good allocation state memory →
    (∀ block, reserved block → memory.validBlock block) →
    warm reserved allocation memory →
    allocation.ArgumentsRelation (nonvoidEntries declaration.params.toList arguments) argumentValues →
    ArgumentsCasted program runtime memory (function.parameters.map Prod.snd) argumentValues →
    (∃ resultValue finalMemory,
      SilentSteps (clightModel program nested) (Clight1FunctionEntry program nested)
          (.calling (.internal function) argumentValues .stop memory)
          (.returning resultValue .stop finalMemory) ∧
        ReturnsAs good projectionIds (GeneratedValueType · declaration.type) reserved allocation memory
          (Source.Model.leave state bodyState) result resultValue finalMemory) ∨
      ReachesStop program runtime (runtime.Unmet (askedOutcomes program externs asked ghost)) depth
        (.calling (.internal function) argumentValues .stop memory)

/-- **The run of a certified function in a runtime with one result for each call.** Let `runtime` have at
most one outcome for each call, at the nesting depth of the claim (`one`). Then from every caller world of
the claim there is a return as the claim says, and every run of the C function in `runtime` goes on to this
return. Or `runtime` itself reaches inside this call, by its own calls, a call at which it does not do what
the claim asks of it (`unmet_askedOutcomes_iff`), at the table of digits of the entry world. -/
theorem RouteCallRuns.the_run {codes : Name → Value} {need : RouteConfig} {runtime : Runtime.Interface}
    {externs : Source.Model.Externs} {asked : List Contract.Entry} {depth : Nat}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop} {program : CheckedProgram}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {declaration : Decl .impure} {strings : Prop} {entry : BlockAllocation}
    {entryHeap : CertiLean.Runtime.Heap} {arguments : List SourceValue}
    {state : CertiLean.Runtime.State} {result : SourceValue} {bodyState : CertiLean.Runtime.State}
    (runs : RouteCallRuns codes need runtime externs asked depth warm program projectionIds function
      declaration strings entry entryHeap arguments state result bodyState)
    (one : ExternalsFunctional (clightModel program (closureRuntime program runtime depth))
      fun _ => True)
    {reserved : Block → Prop} {allocation : BlockAllocation} {memory : Memory.State}
    {argumentValues : List Value}
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (holds : WithCounts 0 (RouteTie need codes strings (MpzGhost.withMalloc entry entryHeap).headed
      entry) allocation state memory)
    (valid : ∀ block, reserved block → memory.validBlock block)
    (warmHere : warm reserved allocation memory)
    (related : allocation.ArgumentsRelation (nonvoidEntries declaration.params.toList arguments)
      argumentValues)
    (casted : ArgumentsCasted program runtime memory (function.parameters.map Prod.snd)
      argumentValues) :
    (∃ resultValue finalMemory,
      ReturnsAs (WithCounts 0 (RouteTie need codes strings
            (MpzGhost.withMalloc entry entryHeap).headed entry)) projectionIds
          (GeneratedValueType · declaration.type) reserved allocation memory
          (Source.Model.leave state bodyState) result resultValue finalMemory ∧
        ∀ traces reached,
          Steps (clightModel program (closureRuntime program runtime depth))
              (Clight1FunctionEntry program (closureRuntime program runtime depth))
              (.calling (.internal function) argumentValues .stop memory) traces reached →
            ∃ rest, Steps (clightModel program (closureRuntime program runtime depth))
              (Clight1FunctionEntry program (closureRuntime program runtime depth)) reached rest
              (.returning resultValue .stop finalMemory)) ∨
      ReachesStop program runtime (runtime.Unmet (askedOutcomes program externs asked
          (MpzGhost.withMalloc entry entryHeap).headed)) depth
        (.calling (.internal function) argumentValues .stop memory) := by
  refine (runs reserved allocation memory argumentValues relation holds valid warmHere related
    casted).imp ?_ id
  rintro ⟨resultValue, finalMemory, ⟨_, _, run⟩, returned⟩
  exact ⟨resultValue, finalMemory, returned, fun _ _ other =>
    run.goes_on (stepFunctional program _) one other⟩

/-- **The claim of one call gives it in any runtime.** The claim is taken at the runtimes
`completedBase`, which meet the premise of the claims for every `runtime`. -/
theorem RouteWarmCallRefines.runs {codes : Name → Value} {globals : GlobalInfo} {need : RouteConfig}
    {runtime : Runtime.Interface} {externs : Source.Model.Externs} {asked : List Contract.Entry}
    {depth : Nat} {primitives : CertiLean.Runtime.Primitives}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop} {program : CheckedProgram}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure} {strings : Prop}
    {entry : BlockAllocation} {entryHeap : CertiLean.Runtime.Heap} {arguments : List SourceValue}
    {state entryState : CertiLean.Runtime.State} {result : SourceValue}
    {bodyState : CertiLean.Runtime.State}
    (claim : RouteWarmCallRefines codes globals need
      (nestedRouteBase program (completedBase program runtime externs asked) depth) primitives warm
      program projectionIds P function declaration code strings entry entryHeap arguments state
      entryState result bodyState)
    (typed : ParametersTyped declaration.params.toList arguments)
    (bound : bindParams (CertiLean.Runtime.model (primitives.closeCallsAt globals P))
      declaration.params.toList arguments (Source.Model.enter state) = some entryState)
    (execution : Exec (CertiLean.Runtime.model (primitives.closeCallsAt globals P)) .empty
      entryState code (.returned result bodyState)) :
    RouteCallRuns codes need runtime externs asked depth warm program projectionIds function
      declaration strings entry entryHeap arguments state result bodyState := by
  intro reserved allocation memory argumentValues relation holds valid warmHere related casted
  have run := claim typed bound execution
  rw [nestedRouteBase_eq_closureRuntime] at run
  exact ClightCallRunAtWarm.of_completed runtime run relation holds valid warmHere related casted

/-- **A certified function in any runtime.** Let `f` have its claim over all worlds
(`RouteFunction.RefinesOverWorlds`), and let `runtime` be any runtime. Take a closed world of certified
functions of the program at the runtimes `completedBase` (`World.ofFiles` gives it for any certified C
files, by `RouteRuntime.completed`), at the answers `externs` of the calls of the system and with the
contracts `asked`, among them those of `f`. Then every run of the source that the claim covers is one of
the C function in `runtime` (`RouteCallRuns`), or `runtime` itself reaches a call at which it does not
return or does not keep its contract. -/
theorem RouteFunction.RefinesOverWorlds.runs {f : RouteFunction} {file : Clight.ProgramInput}
    {need : RouteConfig} (refines : f.RefinesOverWorlds file need) {program : CheckedProgram}
    (contains : program.input.ContainsUpToLocals file)
    (starts : ∃ memory, Global.initialMemory program.input = some memory)
    (runtime : Runtime.Interface) {externs : Source.Model.Externs} {asked : List Contract.Entry}
    (same : f.externs.on = true → externs = f.externs)
    (sub : ∀ ⦃entry⦄, entry ∈ f.contracts → entry ∈ asked) {more : RouteConfig}
    (le : more.Extends need)
    (w : World more (completedBase program runtime externs asked) program headerIds)
    (closed : w.Closed) (applied : ∀ name ∈ modulePaps f.P, w.Names name) {codes : Name → Value}
    (named : w.Named codes) (pointers : CodePointers program f.context codes)
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop} (transport : WarmTransport warm)
    (mono : WarmMono warm)
    (own : ∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
      f.Tables program reserved allocation memory)
    (tables : ∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
      w.Tables reserved allocation memory)
    {foreign : Nat → SourceCalls}
    (apart : ∀ depth ⦃name arguments state later result⦄,
      foreign depth name arguments state later result → ¬ w.Names name) (depth : Nat)
    {entry : BlockAllocation} {entryHeap : CertiLean.Runtime.Heap} {arguments : List SourceValue}
    {state entryState : CertiLean.Runtime.State} {result : SourceValue}
    {bodyState : CertiLean.Runtime.State}
    (closures : state.ClosuresOf (w.Roots f arguments) w.Names)
    (typed : ParametersTyped f.declaration.params.toList arguments)
    (bound : bindParams (CertiLean.Runtime.model ((f.primitives.withApplyClosure
        (MatchedApplyClosure (gradedCalls f.primitives f.globals f.P f.built (w.callsWith foreign)
          depth))).closeCallsAt f.globals f.P))
      f.declaration.params.toList arguments (Source.Model.enter state) = some entryState)
    (execution : Exec (CertiLean.Runtime.model ((f.primitives.withApplyClosure
        (MatchedApplyClosure (gradedCalls f.primitives f.globals f.P f.built (w.callsWith foreign)
          depth))).closeCallsAt f.globals f.P)) .empty
      entryState f.code (.returned result bodyState)) :
    RouteCallRuns codes more runtime externs asked (depth + 1) warm program headerIds f.function
      f.declaration (RouteStrings program) entry entryHeap arguments state result bodyState :=
  (refines.refines contains starts
      ((RouteRuntime.completed program runtime externs asked).any same sub) le
    w closed applied codes named pointers warm transport mono own tables foreign apart depth entry entryHeap
    arguments state entryState result bodyState closures).runs typed bound execution

/-- **A certified function in any runtime, with a premise on the closures of other functions**
(`closures`), as in its claim in every program that contains its C file (`RouteFunction.RefinesIn`). The
premise is about the runtimes `completedBase`. It holds for modules that apply no closures of others
(`RouteForeignClosuresAt.none`); over a closed world of certified functions
`RouteFunction.RefinesOverWorlds.runs` has none. -/
theorem RouteFunction.RefinesIn.runs {f : RouteFunction} {file : Clight.ProgramInput}
    {need : RouteConfig} (refines : f.RefinesIn file need) {program : CheckedProgram}
    (contains : program.input.ContainsUpToLocals file)
    (starts : ∃ memory, Global.initialMemory program.input = some memory)
    (runtime : Runtime.Interface) {externs : Source.Model.Externs} {asked : List Contract.Entry}
    (same : f.externs.on = true → externs = f.externs)
    (sub : ∀ ⦃entry⦄, entry ∈ f.contracts → entry ∈ asked) {more : RouteConfig}
    (le : more.Extends need) (tied : (more.drops || more.closures) = true) {codes : Name → Value}
    (pointers : CodePointers program f.context codes)
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop} (transport : WarmTransport warm)
    (mono : WarmMono warm)
    (tables : ∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
      f.Tables program reserved allocation memory)
    (calls : Nat → SourceCalls) (depth : Nat)
    (closures : ∀ below ≤ depth,
      RouteForeignClosuresAt more (completedBase program runtime externs asked) program headerIds codes
        f.built warm (calls below) below)
    {entry : BlockAllocation} {entryHeap : CertiLean.Runtime.Heap} {arguments : List SourceValue}
    {state entryState : CertiLean.Runtime.State} {result : SourceValue}
    {bodyState : CertiLean.Runtime.State}
    (typed : ParametersTyped f.declaration.params.toList arguments)
    (bound : bindParams (CertiLean.Runtime.model ((f.primitives.withApplyClosure
        (MatchedApplyClosure (gradedCalls f.primitives f.globals f.P f.built calls
          depth))).closeCallsAt f.globals f.P))
      f.declaration.params.toList arguments (Source.Model.enter state) = some entryState)
    (execution : Exec (CertiLean.Runtime.model ((f.primitives.withApplyClosure
        (MatchedApplyClosure (gradedCalls f.primitives f.globals f.P f.built calls
          depth))).closeCallsAt f.globals f.P)) .empty
      entryState f.code (.returned result bodyState)) :
    RouteCallRuns codes more runtime externs asked (depth + 1) warm program headerIds f.function
      f.declaration (RouteStrings program) entry entryHeap arguments state result bodyState :=
  (refines.refines contains starts
    ((RouteRuntime.completed program runtime externs asked).any same sub) le tied codes pointers warm
    transport mono tables calls depth closures entry entryHeap arguments state entryState result
    bodyState).runs typed bound execution

end CertiLean.EndToEnd
