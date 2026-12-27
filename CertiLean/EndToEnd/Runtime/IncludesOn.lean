/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Main.RuntimeExtension
public import CertiLean.Simulation.Runtime.Includes

/-!
# The helper contracts at the external functions that a run calls

The helper contracts of the generated runtime are the rules of the closure layer and of the five
data layers. A run calls only some of them. `GeneratedRuntime.IncludesOn E runtime program ids`
asks for the external calls of `GeneratedRuntime runtime program ids` at the external functions of
`E` only: each of them is an external call of `runtime`. Nothing is said about the other external
functions, where the two runtimes may differ; at `E = fun _ => True` it asks for every rule at
every external function (the premise of certify's `f.certified.returnsAtCalls` at a generated base).

* `ClightSemantics.State.ExternalIn E state`: the step from `state` calls no external function
  outside `E` (a `builtin` statement or the call of an external function, of `E`; every other
  state).
* `ClightSemantics.Step.withGlobalsOn`, `Steps.withGlobalsOn`: `Step.withGlobals` and
  `Steps.withGlobals` when the external calls of `globals` contain those of `model` at the
  external functions of `E` only, for a step from a state of `ExternalIn E` and a run whose every
  reachable state is of `ExternalIn E`.
* `ClightSemantics.ExternalCallsState.steps_externalIn`: every state that a run reaches from a
  state of `ExternalCallsState functionEntry S E callee .stop` is of `ExternalIn E`
  (`ExternalCallsState.step`); certify's closure facts (`Source.Claim.externalCallsClosed_of_names`)
  give such runs.
* `Concrete.Steps.ofRuntimeExtensionOn`: `Steps.ofRuntimeExtension` with the inclusion at the
  external functions of `E` only.
* `Concrete.Runtime.Interface.IncludedOn E`, between two runtimes with the same traces, and
  `IncludedOn.steps`: a call that calls only external functions of `E` runs at the second too.
* `GeneratedRuntime.IncludesOn`, `GeneratedRuntime.IncludesOn.generatedRuntime` (the generated
  runtime over every `base` meets them at every `E`) and `GeneratedRuntime.Steps.of_includesOn`:
  a run of `GeneratedRuntime runtime program ids` whose reachable states are of `ExternalIn E` is a
  run of `runtime` when `IncludesOn E runtime program ids`; `Steps.of_includesOn_returning` is it
  for a run from a call with the continuation `stop` to its return.
* `ClosureRuntimeLayer.Call.withCalls` and the same lemma of each data layer: a rule of the layer
  over `base` is one over `base` with other external calls (the rules read only the empty trace of
  the base); `GeneratedRuntime.externalCall_withCalls`: an external call of the generated runtime
  over `base` with its external calls replaced by `calls` is a call of `calls` or one of the
  generated runtime over `base`.
* `GeneratedRuntime.restrict E base program ids`, the generated runtime over `base` cut down to the
  external functions of `E` (no external call at the others), and
  `GeneratedRuntime.includesOn_restrict`: it meets `IncludesOn E`, for every `E`.

`EndToEnd.ReturnsAtCalls.of_includesOn` (EndToEnd/Refinement.lean) is the transport of a return;
`EndToEnd.WrapOf.wrapOfReturns_some_of_includesFor` (CertiLeanExamples/WrapOf/IncludesFor.lean) is the one
of `wrapOf`, whose run calls `lean_box_uint32`, `lean_alloc_ctor` and `lean_ctor_set`, and
`EndToEnd.WrapOf.wrapOfReturns_some_restrict` is it at the generated runtime cut down to these
three.

Proof scope: facts of the Clight semantics and the runtime model, no claim about a source
function.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.ClightSemantics

open CertiLean.CompCert.V318

variable {model : Model}

/-- The step from the state calls no external function outside `E`: a `builtin` statement or the
call of an external function is one of `E`; every other state. -/
def State.ExternalIn (E : Clight.ExternalFunction → Prop) : State model → Prop
  | .executing _ (.builtin _ external _ _) .. => E external
  | .calling (.external external ..) .. => E external
  | _ => True

/-- Every state calls no external function outside the set of all external functions. -/
theorem State.externalIn_true (state : State model) : state.ExternalIn fun _ => True := by
  cases state with
  | executing _ statement => cases statement <;> trivial
  | calling function => cases function <;> trivial
  | returning => trivial

/-- A state that calls no external function (`State.CallsExternal`) calls none outside `E`. -/
theorem State.externalIn_of_not_callsExternal {E : Clight.ExternalFunction → Prop}
    {state : State model} (internal : ¬ state.CallsExternal) : state.ExternalIn E := by
  cases state with
  | executing _ statement =>
      cases statement <;> first | trivial | exact absurd trivial internal
  | calling function => cases function <;> first | trivial | exact absurd trivial internal
  | returning => trivial

variable {functionEntry : FunctionEntry model} {S : Clight.Function → Prop}
  {E : Clight.ExternalFunction → Prop} {callee : Clight.Expr → Bool}

/-- A state of `ExternalCallsState` calls no external function outside `E`. -/
theorem ExternalCallsState.externalIn {bottom : Continuation model} {state : State model}
    (h : ExternalCallsState functionEntry S E callee bottom state) : state.ExternalIn E := by
  cases h with
  | internal h => exact State.externalIn_of_not_callsExternal h.not_callsExternal
  | external hexternal => exact hexternal

/-- **Every state that a run from a state of `ExternalCallsState … .stop` reaches calls no
external function outside `E`** when `S` and `E` are closed under calls
(`ExternalCallsState.step`; no step leaves a return to `stop`, `Step.not_returning_stop`). -/
theorem ExternalCallsState.steps_externalIn
    (closed : ExternalCallsClosed model functionEntry S E callee) {source target : State model}
    {traces : List model.Trace} (h : ExternalCallsState functionEntry S E callee .stop source)
    (steps : Steps model functionEntry source traces target) : target.ExternalIn E := by
  revert h
  induction steps with
  | refl => exact fun h => h.externalIn
  | cons hstep _ ih =>
      exact fun h => ih (h.step closed (by exact trivial)
        (fun _ _ equal => by subst equal; exact Step.not_returning_stop hstep) hstep)

variable {globals : model.Globals}

/-- Taking the call continuation commutes with `Continuation.withGlobals`. -/
theorem Continuation.callContinuation_withGlobals (continuation : Continuation model) :
    (continuation.withGlobals globals).callContinuation =
      continuation.callContinuation.withGlobals globals := by
  induction continuation with
  | stop => rfl
  | sequence _ _ ih => exact ih
  | loopBody _ _ _ ih => exact ih
  | loopIncrement _ _ _ ih => exact ih
  | switch _ ih => exact ih
  | call => rfl

/-- `Continuation.withGlobals` keeps a call continuation. -/
theorem Continuation.IsCall.withGlobals {continuation : Continuation model}
    (call : continuation.IsCall) : (continuation.withGlobals globals).IsCall := by
  cases continuation <;> first | exact trivial | exact call.elim

/-- A label search under a continuation moved by `Continuation.withGlobals` finds the statement
under the moved continuation (`findLabel_rename` for the identity renaming). -/
theorem findLabel_withGlobals (label : Clight.Ident) (statement : Clight.Statement)
    {continuation : Continuation model} {found : Clight.Statement}
    {foundContinuation : Continuation model}
    (search : findLabel label statement continuation = some (found, foundContinuation)) :
    findLabel label statement (continuation.withGlobals globals) =
      some (found, foundContinuation.withGlobals globals) := by
  have moved := findLabel_rename (globals := globals) id label statement continuation
  rw [Clight.Statement.rename_id, Continuation.rename_id, search] at moved
  rw [moved]
  simp only [foundRename, Option.map_some, Clight.Statement.rename_id, Continuation.rename_id]

/--
`Step.withGlobals` with the inclusion of the external calls at the external functions of `E`
only: a Clight step of `model` from a state that calls no external function outside `E`
(`State.ExternalIn E`) is a step of `model.withGlobals globals` when the symbols and the functions
of `globals` contain those of `model`, the external calls of `globals` at the external functions of
`E` contain those of `model`, and the function entry of the second model contains that of the
first.
-/
theorem Step.withGlobalsOn {functionEntry : FunctionEntry model}
    {functionEntry' : FunctionEntry (model.withGlobals globals)}
    (symbols :
      ∀ {identifier block}, model.findSymbol identifier = some block →
        globals.findSymbol identifier = some block)
    (functions :
      ∀ {value function}, model.findFunction value = some function →
        globals.findFunction value = some function)
    (includes :
      ∀ {external arguments memory trace result memory'}, E external →
        model.externalCall external arguments memory trace result memory' →
          globals.externalCall external arguments memory trace result memory')
    (entry :
      ∀ {function arguments memory locals temps memory'},
        functionEntry function arguments memory locals temps memory' →
          functionEntry' function arguments memory locals temps memory')
    {source target : State model} {trace : model.Trace} (within : source.ExternalIn E)
    (step : Step model functionEntry source trace target) :
    Step (model.withGlobals globals) functionEntry'
      (source.withGlobals globals) trace (target.withGlobals globals) := by
  cases step with
  | assign hlvalue hrvalue hcast hassign =>
      exact .assign (hlvalue.withGlobals symbols) (hrvalue.withGlobals symbols) hcast hassign
  | setTemp heval => exact .setTemp (heval.withGlobals symbols)
  | call hclassify hfunction harguments hfind htype =>
      exact .call hclassify (hfunction.withGlobals symbols) (harguments.withGlobals symbols)
        (functions hfind) htype
  | builtin harguments hexternal =>
      exact .builtin (harguments.withGlobals symbols) (includes within hexternal)
  | sequence => exact .sequence
  | skipSequence => exact .skipSequence
  | continueSequence => exact .continueSequence
  | breakSequence => exact .breakSequence
  | ifThenElse heval hbool => exact .ifThenElse (heval.withGlobals symbols) hbool
  | loop => exact .loop
  | skipLoopBody => exact .skipLoopBody
  | continueLoopBody => exact .continueLoopBody
  | breakLoopBody => exact .breakLoopBody
  | skipLoopIncrement => exact .skipLoopIncrement
  | breakLoopIncrement => exact .breakLoopIncrement
  | returnNone hfree =>
      simp only [State.withGlobals]
      rw [← Continuation.callContinuation_withGlobals]
      exact .returnNone hfree
  | returnSome heval hcast hfree =>
      simp only [State.withGlobals]
      rw [← Continuation.callContinuation_withGlobals]
      exact .returnSome (heval.withGlobals symbols) hcast hfree
  | skipCall hcall hfree => exact .skipCall hcall.withGlobals hfree
  | switch heval hargument => exact .switch (heval.withGlobals symbols) hargument
  | skipSwitch => exact .skipSwitch
  | breakSwitch => exact .breakSwitch
  | continueSwitch => exact .continueSwitch
  | label => exact .label
  | goto hfind =>
      refine .goto ?_
      rw [Continuation.callContinuation_withGlobals]
      exact findLabel_withGlobals _ _ hfind
  | internalFunction hentry => exact .internalFunction (entry hentry)
  | externalFunction hexternal => exact .externalFunction (includes within hexternal)
  | returnState => exact .returnState

/-- `Step.withGlobalsOn` for finite executions whose every reachable state calls no external
function outside `E`. -/
theorem Steps.withGlobalsOn {functionEntry : FunctionEntry model}
    {functionEntry' : FunctionEntry (model.withGlobals globals)}
    (symbols :
      ∀ {identifier block}, model.findSymbol identifier = some block →
        globals.findSymbol identifier = some block)
    (functions :
      ∀ {value function}, model.findFunction value = some function →
        globals.findFunction value = some function)
    (includes :
      ∀ {external arguments memory trace result memory'}, E external →
        model.externalCall external arguments memory trace result memory' →
          globals.externalCall external arguments memory trace result memory')
    (entry :
      ∀ {function arguments memory locals temps memory'},
        functionEntry function arguments memory locals temps memory' →
          functionEntry' function arguments memory locals temps memory')
    {source target : State model} {traces : List model.Trace}
    (within :
      ∀ {traces' : List model.Trace} {state : State model},
        Steps model functionEntry source traces' state → state.ExternalIn E)
    (steps : Steps model functionEntry source traces target) :
    Steps (model.withGlobals globals) functionEntry'
      (source.withGlobals globals) traces (target.withGlobals globals) := by
  revert within
  induction steps with
  | refl => exact fun _ => .refl _
  | cons hstep _ ih =>
      exact fun within =>
        .cons (hstep.withGlobalsOn symbols functions includes entry (within (.refl _)))
          (ih fun run => within (.cons hstep run))

end CertiLean.CompCert.V318.ClightSemantics

namespace CertiLean.CompCert.V318.Concrete

open CertiLean.CompCert.V318

/--
`Steps.ofRuntimeExtension` with the inclusion at the external functions of `E` only: a finite
Clight execution of `program` over `base` whose every reachable state calls no external function
outside `E` is an execution over every runtime with the traces of `base` whose external calls at
the external functions of `E` contain those of `base`.
-/
theorem Steps.ofRuntimeExtensionOn {program : CheckedProgram} {base : Runtime.Interface}
    {E : Clight.ExternalFunction → Prop}
    {externalCall :
      Clight.ExternalFunction → List Value → Memory.State → base.Trace → Value →
        Memory.State → Prop}
    (includes :
      ∀ {external arguments memory trace result memory'}, E external →
        base.externalCall external arguments memory trace result memory' →
          externalCall external arguments memory trace result memory')
    {source target : ClightSemantics.State (clightModel program base)}
    {traces : List base.Trace}
    (within :
      ∀ {traces' : List base.Trace} {state : ClightSemantics.State (clightModel program base)},
        ClightSemantics.Steps (clightModel program base) (Laws.Clight1FunctionEntry program base)
          source traces' state → state.ExternalIn E)
    (steps :
      ClightSemantics.Steps (clightModel program base) (Laws.Clight1FunctionEntry program base)
        source traces target) :
    ClightSemantics.Steps (clightModel program (base.withExternalCall externalCall))
      (Laws.Clight1FunctionEntry program (base.withExternalCall externalCall))
      (source.withGlobals (clightGlobals program base program.input externalCall)) traces
      (target.withGlobals (clightGlobals program base program.input externalCall)) :=
  let globals := clightGlobals program base program.input externalCall
  ClightSemantics.Steps.withGlobalsOn (globals := globals) (fun found => found)
    (fun found => found) includes
    (fun entry => ClightSemantics.FunctionEntry1.withGlobals (globals := globals) entry) within
    steps

/-- `base.IncludedOn E runtime`: `runtime` is `base` with other external calls, and it has every external call of
`base` at the external functions of `E`. -/
def Runtime.Interface.IncludedOn (E : Clight.ExternalFunction → Prop)
    (base runtime : Runtime.Interface) : Prop :=
  ∃ externalCall, runtime = base.withExternalCall externalCall ∧
    ∀ {external : Clight.ExternalFunction} {arguments : List Value} {memory : Memory.State}
      {trace : base.Trace} {result : Value} {finalMemory : Memory.State}, E external →
      base.externalCall external arguments memory trace result finalMemory →
        externalCall external arguments memory trace result finalMemory

/-- A runtime includes its own calls at every set of external functions. -/
theorem Runtime.Interface.IncludedOn.refl (E : Clight.ExternalFunction → Prop)
    (runtime : Runtime.Interface) : runtime.IncludedOn E runtime :=
  ⟨runtime.externalCall, rfl, fun _ call => call⟩

/-- `IncludedOn` for fewer external functions. -/
theorem Runtime.Interface.IncludedOn.mono {E E' : Clight.ExternalFunction → Prop}
    {base runtime : Runtime.Interface} (included : base.IncludedOn E runtime)
    (fewer : ∀ external, E' external → E external) : base.IncludedOn E' runtime :=
  let ⟨externalCall, same, includes⟩ := included
  ⟨externalCall, same, fun member => includes (fewer _ member)⟩

/-- **A call that calls only external functions of `E` runs at every runtime that has their calls.** A run over
`base` of a call of a function of `S`, from `stop` to its return, is one over `runtime` when the functions of `S`
call only each other and the external functions of `E` (`ClightSemantics.ExternalCallsClosed`). -/
theorem Runtime.Interface.IncludedOn.steps {program : CheckedProgram} {base runtime : Runtime.Interface}
    {S : Clight.Function → Prop} {E : Clight.ExternalFunction → Prop} {callee : Clight.Expr → Bool}
    (included : base.IncludedOn E runtime)
    (closed : ClightSemantics.ExternalCallsClosed (clightModel program base)
      (Laws.Clight1FunctionEntry program base) S E callee)
    {function : Clight.Function} (member : S function) {arguments : List Value}
    {memory final : Memory.State} {value : Value} {traces : List base.Trace}
    (steps : ClightSemantics.Steps (clightModel program base) (Laws.Clight1FunctionEntry program base)
      (.calling (.internal function) arguments .stop memory) traces (.returning value .stop final)) :
    ∃ traces', ClightSemantics.Steps (clightModel program runtime)
      (Laws.Clight1FunctionEntry program runtime)
      (.calling (.internal function) arguments .stop memory) traces' (.returning value .stop final) := by
  obtain ⟨externalCall, rfl, includes⟩ := included
  exact ⟨traces, Steps.ofRuntimeExtensionOn includes
    (fun steps => ClightSemantics.ExternalCallsState.steps_externalIn closed
      (.internal (.calling (continuation := .stop) member
        (ClightSemantics.Continuation.IsCall.callsWithinTo_self trivial))) steps) steps⟩

end CertiLean.CompCert.V318.Concrete

namespace CertiLean.CompCert.V318.Concrete.Runtime.GeneratedRuntime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement

/--
`runtime` meets the helper contracts of `GeneratedRuntime _ program ids` at the external functions
of `E`: every external call of `GeneratedRuntime runtime program ids` (a call of `runtime` or a
rule of the closure layer or of a data layer) to an external function of `E` is an external call
of `runtime`, at the trace type of `runtime`. Nothing is said about the other external functions.
-/
def IncludesOn (E : Clight.ExternalFunction → Prop) (runtime : Runtime.Interface)
    (program : CheckedProgram) (ids : ProjectionHeaderClight.Identifiers) : Prop :=
  ∀ {external : Clight.ExternalFunction} {arguments : List Value} {memory : Memory.State}
    {trace : runtime.Trace} {result : Value} {finalMemory : Memory.State}, E external →
    (GeneratedRuntime runtime program ids).externalCall external arguments memory trace result
        finalMemory →
      runtime.externalCall external arguments memory trace result finalMemory

/-- **The generated runtime over every `base` meets the helper contracts at the external functions
of every `E`**: the generated runtime over it is itself (`eq_of_includes`). The
concrete instance of `IncludesOn`, for every set `E`, base, program and identifier set. -/
theorem IncludesOn.generatedRuntime {E : Clight.ExternalFunction → Prop} (base : Runtime.Interface)
    (program : CheckedProgram) (ids : ProjectionHeaderClight.Identifiers) :
    IncludesOn E (GeneratedRuntime base program ids) program ids := by
  have moved : ∀ {other : Runtime.Interface}, other = GeneratedRuntime base program ids →
      HEq other.externalCall (GeneratedRuntime base program ids).externalCall := fun equal => by
    subst equal; exact .rfl
  have same := eq_of_heq (moved (other := GeneratedRuntime (GeneratedRuntime base program ids)
    program ids) (eq_of_includes (ClosureRuntimeLayer.includes_generatedRuntime base program ids)
      (DataRuntimeIncludes.dataRuntime _ _ _)))
  intro _ _ _ _ _ _ _ call
  exact Eq.mp (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun same _) _) _) _) _) _)
    call

/--
**A run of the generated runtime is a run of `runtime` when `runtime` meets the helper contracts
at the external functions that the run calls.** A finite Clight execution of `program` over
`GeneratedRuntime runtime program' ids` whose every reachable state calls no external function
outside `E` (`State.ExternalIn E`) is an execution over `runtime` when
`IncludesOn E runtime program' ids` (`Steps.ofRuntimeExtensionOn`): for every program, runtime and
set `E`.
-/
theorem Steps.of_includesOn {program program' : CheckedProgram} {runtime : Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {E : Clight.ExternalFunction → Prop}
    (includes : IncludesOn E runtime program' ids)
    {source target :
      ClightSemantics.State (clightModel program (GeneratedRuntime runtime program' ids))}
    {traces : List runtime.Trace}
    (within :
      ∀ {traces' : List runtime.Trace}
        {state :
          ClightSemantics.State (clightModel program (GeneratedRuntime runtime program' ids))},
        ClightSemantics.Steps (clightModel program (GeneratedRuntime runtime program' ids))
          (Laws.Clight1FunctionEntry program (GeneratedRuntime runtime program' ids)) source
          traces' state → state.ExternalIn E)
    (steps :
      ClightSemantics.Steps (clightModel program (GeneratedRuntime runtime program' ids))
        (Laws.Clight1FunctionEntry program (GeneratedRuntime runtime program' ids)) source traces
        target) :
    ClightSemantics.Steps (clightModel program runtime) (Laws.Clight1FunctionEntry program runtime)
      (source.withGlobals (clightGlobals program (GeneratedRuntime runtime program' ids)
        program.input runtime.externalCall)) traces
      (target.withGlobals (clightGlobals program (GeneratedRuntime runtime program' ids)
        program.input runtime.externalCall)) :=
  Concrete.Steps.ofRuntimeExtensionOn (base := GeneratedRuntime runtime program' ids)
    (externalCall := runtime.externalCall) includes within steps

/-- `Steps.of_includesOn` for a run from a call with the continuation `stop` to its return to
`stop`, whose source and target `withGlobals` leaves as they are: the same run at `runtime`. For
every program, runtime, set `E`, function definition, arguments and memories. -/
theorem Steps.of_includesOn_returning {program program' : CheckedProgram}
    {runtime : Runtime.Interface} {ids : ProjectionHeaderClight.Identifiers}
    {E : Clight.ExternalFunction → Prop} (includes : IncludesOn E runtime program' ids)
    {fundef : Clight.Fundef} {arguments : List Value} {initialMemory : Memory.State}
    {traces : List runtime.Trace} {value : Value} {finalMemory : Memory.State}
    (within :
      ∀ {traces' : List runtime.Trace}
        {state :
          ClightSemantics.State (clightModel program (GeneratedRuntime runtime program' ids))},
        ClightSemantics.Steps (clightModel program (GeneratedRuntime runtime program' ids))
          (Laws.Clight1FunctionEntry program (GeneratedRuntime runtime program' ids))
          (.calling fundef arguments .stop initialMemory) traces' state → state.ExternalIn E)
    (steps :
      ClightSemantics.Steps (clightModel program (GeneratedRuntime runtime program' ids))
        (Laws.Clight1FunctionEntry program (GeneratedRuntime runtime program' ids))
        (.calling fundef arguments .stop initialMemory) traces
        (.returning value .stop finalMemory)) :
    ClightSemantics.Steps (clightModel program runtime) (Laws.Clight1FunctionEntry program runtime)
      (.calling fundef arguments .stop initialMemory) traces
      (.returning value .stop finalMemory) :=
  of_includesOn includes within steps

end CertiLean.CompCert.V318.Concrete.Runtime.GeneratedRuntime

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-- A closure rule is one at every base with the same trace type: the rule reads only the
empty trace of the base. -/
theorem ClosureRuntimeLayer.Call.withCalls {base : Runtime.Interface}
    {calls : Clight.ExternalFunction → List Value → Memory.State → base.Trace → Value →
      Memory.State → Prop}
    {external : Clight.ExternalFunction} {arguments : List Value}
    {memory finalMemory : Memory.State} {trace : base.Trace} {result : Value}
    (call : ClosureRuntimeLayer.Call base external arguments memory trace result finalMemory) :
    ClosureRuntimeLayer.Call { base with externalCall := calls } external arguments memory
      trace result finalMemory := by
  cases call with
  | allocation h0 h1 h2 h3 h4 h5 h6 h7 => exact .allocation h0 h1 h2 h3 h4 h5 h6 h7
  | setter h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact .setter h0 h1 h2 h3 h4 h5 h6 h7 h8 h9

/-- A constructor rule is one at every base with the same trace type: the rule reads only the
empty trace of the base. -/
theorem ConstructorRuntimeLayer.Call.withCalls {base : Runtime.Interface} {program : CheckedProgram}
    {ids : ProjectionHeaderClight.Identifiers}
    {calls : Clight.ExternalFunction → List Value → Memory.State → base.Trace → Value →
      Memory.State → Prop}
    {external : Clight.ExternalFunction} {arguments : List Value}
    {memory finalMemory : Memory.State} {trace : base.Trace} {result : Value}
    (call :
      ConstructorRuntimeLayer.Call base program ids external arguments memory trace result
        finalMemory) :
    ConstructorRuntimeLayer.Call { base with externalCall := calls } program ids external arguments
      memory trace result finalMemory := by
  cases call with
  | allocation h0 h1 h2 h3 h4 h5 h6 h7 => exact .allocation h0 h1 h2 h3 h4 h5 h6 h7
  | setter h0 h1 h2 h3 h4 h5 => exact .setter h0 h1 h2 h3 h4 h5

/-- A scalar-boxing rule is one at every base with the same trace type: the rule reads only the
empty trace of the base. -/
theorem ScalarBoxingRuntimeLayer.Call.withCalls {base : Runtime.Interface}
    {calls : Clight.ExternalFunction → List Value → Memory.State → base.Trace → Value →
      Memory.State → Prop}
    {external : Clight.ExternalFunction} {arguments : List Value}
    {memory finalMemory : Memory.State} {trace : base.Trace} {result : Value}
    (call : ScalarBoxingRuntimeLayer.Call base external arguments memory trace result finalMemory) :
    ScalarBoxingRuntimeLayer.Call { base with externalCall := calls } external arguments memory
      trace result finalMemory := by
  cases call with
  | uint32 h0 h1 h2 h3 h4 => exact .uint32 h0 h1 h2 h3 h4
  | allocating h0 h1 h2 h3 h4 => exact .allocating h0 h1 h2 h3 h4

/-- A `lean_is_scalar` rule is one at every base with the same trace type: the rule reads only the
empty trace of the base. -/
theorem IsScalarRuntimeLayer.Call.withCalls {base : Runtime.Interface}
    {calls : Clight.ExternalFunction → List Value → Memory.State → base.Trace → Value →
      Memory.State → Prop}
    {external : Clight.ExternalFunction} {arguments : List Value}
    {memory finalMemory : Memory.State} {trace : base.Trace} {result : Value}
    (call : IsScalarRuntimeLayer.Call base external arguments memory trace result finalMemory) :
    IsScalarRuntimeLayer.Call { base with externalCall := calls } external arguments memory
      trace result finalMemory := by
  cases call with
  | tagged h0 => exact .tagged h0
  | heap h0 => exact .heap h0

/-- A scalar-setter rule is one at every base with the same trace type: the rule reads only the
empty trace of the base. -/
theorem ScalarSetRuntimeLayer.Call.withCalls {base : Runtime.Interface} {program : CheckedProgram}
    {calls : Clight.ExternalFunction → List Value → Memory.State → base.Trace → Value →
      Memory.State → Prop}
    {external : Clight.ExternalFunction} {arguments : List Value}
    {memory finalMemory : Memory.State} {trace : base.Trace} {result : Value}
    (call :
      ScalarSetRuntimeLayer.Call base program external arguments memory trace result finalMemory) :
    ScalarSetRuntimeLayer.Call { base with externalCall := calls } program external arguments
      memory trace result finalMemory := by
  cases call with
  | scalar h0 h1 h2 h3 h4 h5 h6 => exact .scalar h0 h1 h2 h3 h4 h5 h6
  | usize h0 h1 h2 h3 h4 h5 => exact .usize h0 h1 h2 h3 h4 h5
  | setTag h0 h1 h2 h3 h4 h5 => exact .setTag h0 h1 h2 h3 h4 h5

/-- A reference-count rule is one at every base with the same trace type: the rule reads only the
empty trace of the base. -/
theorem RefCountRuntimeLayer.Call.withCalls {base : Runtime.Interface}
    {calls : Clight.ExternalFunction → List Value → Memory.State → base.Trace → Value →
      Memory.State → Prop}
    {external : Clight.ExternalFunction} {arguments : List Value}
    {memory finalMemory : Memory.State} {trace : base.Trace} {result : Value}
    (call : RefCountRuntimeLayer.Call base external arguments memory trace result finalMemory) :
    RefCountRuntimeLayer.Call { base with externalCall := calls } external arguments memory
      trace result finalMemory := by
  cases call with
  | taggedInc h0 => exact .taggedInc h0
  | taggedIncN h0 => exact .taggedIncN h0
  | heapInc h0 h1 => exact .heapInc h0 h1
  | heapIncN h0 h1 => exact .heapIncN h0 h1
  | decRefCold h0 => exact .decRefCold h0
  | taggedDel h0 => exact .taggedDel h0
  | heapDel h0 => exact .heapDel h0
  | taggedDec h0 => exact .taggedDec h0
  | heapDec h0 h1 => exact .heapDec h0 h1
  | heapDecKnownShared h0 h1 h2 => exact .heapDecKnownShared h0 h1 h2
  | heapDecKnownExclusive h0 h1 h2 => exact .heapDecKnownExclusive h0 h1 h2

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.CompCert.V318.Concrete.Runtime.GeneratedRuntime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement

/-- **The rules of the generated runtime do not depend on the external calls of its base.** An
external call of the generated runtime over `base` with its external calls replaced by `calls` is a
call of `calls` or an external call of `GeneratedRuntime base program ids`: for every base,
replacement, program and identifier set. -/
theorem externalCall_withCalls {base : Runtime.Interface} {program : CheckedProgram}
    {ids : ProjectionHeaderClight.Identifiers}
    {calls : Clight.ExternalFunction → List Value → Memory.State → base.Trace → Value →
      Memory.State → Prop}
    {external : Clight.ExternalFunction} {arguments : List Value}
    {memory finalMemory : Memory.State} {trace : base.Trace} {result : Value}
    (call :
      (GeneratedRuntime { base with externalCall := calls } program ids).externalCall external
        arguments memory trace result finalMemory) :
    calls external arguments memory trace result finalMemory ∨
      (GeneratedRuntime base program ids).externalCall external arguments memory trace result
        finalMemory := by
  rcases call with ((((((inner | inner) | inner) | inner) | inner) | inner) | inner)
  · exact .inl inner
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr inner.withCalls))))))
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr inner.withCalls)))))
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr inner.withCalls))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr inner.withCalls)))
  · exact Or.inr (Or.inl (Or.inr inner.withCalls))
  · exact Or.inr (Or.inr inner.withCalls)

/-- `GeneratedRuntime base program ids` cut down to the external functions of `E`: its external
calls are those of the generated runtime at the external functions of `E`, and it has none at the
other external functions. -/
def restrict (E : Clight.ExternalFunction → Prop) (base : Runtime.Interface)
    (program : CheckedProgram) (ids : ProjectionHeaderClight.Identifiers) : Runtime.Interface :=
  { GeneratedRuntime base program ids with
    externalCall := fun external arguments memory trace result finalMemory =>
      E external ∧
        (GeneratedRuntime base program ids).externalCall external arguments memory trace result
          finalMemory }

/-- **The generated runtime cut down to the external functions of `E` meets the helper contracts at
those of `E`** (`externalCall_withCalls`; the generated runtime meets them at every external
function, `IncludesOn.generatedRuntime`): for every set `E`, base, program and identifier set. -/
theorem includesOn_restrict (E : Clight.ExternalFunction → Prop) (base : Runtime.Interface)
    (program : CheckedProgram) (ids : ProjectionHeaderClight.Identifiers) :
    IncludesOn E (restrict E base program ids) program ids := by
  intro _ _ _ _ _ _ member call
  exact (externalCall_withCalls (base := GeneratedRuntime base program ids) call).elim id
    fun inner => ⟨member, IncludesOn.generatedRuntime base program ids member inner⟩

end CertiLean.CompCert.V318.Concrete.Runtime.GeneratedRuntime
