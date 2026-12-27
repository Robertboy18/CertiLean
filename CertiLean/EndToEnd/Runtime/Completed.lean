/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Chosen
public import CertiLean.EndToEnd.Runtime.IncludesOn
public import CertiLean.Simulation.Concrete.Layers.ClosureDepth

import all CertiLean.CompCert.V318.Semantics.Model

/-!
# From a runtime with all outcomes to any runtime

The premises of the claims ask a runtime for an outcome of each contract at every call from every
memory. No real runtime has that: an allocator refuses large sizes. The theorems here are about any
runtime `runtime` and sets `asked` of outcomes that are asked for.

* `Interface.completed`: `runtime` without its events, with the outcomes of a set of `asked` at each
  call for which `runtime` has none of this set. It has what is asked for (`completed_has`), and with
  `AskedOutcomes` it has the layers of the generated runtime and meets the contracts
  (`dataRuntimeIncludes_completed`, `closuresIncludes_completed`, `includesOf_completed`).
* `Interface.Unmet`: the calls at which `runtime` does not do what is asked of it: it does not return,
  or it returns something else. `unmet_askedOutcomes_iff` spells it out for the contracts and their parts.
* `SilentSteps.of_completed`: a run in the completed runtime is a run in `runtime` without events, or
  `runtime` itself, by its own calls, reaches a call of `runtime.Unmet asked`. This holds at every
  nesting depth of `lean_apply_n` (`closureRuntime`), whose callee runs one depth below
  (`StopsAt`, `ReachesStop`).

`Model.withCalls` is a model with other traces and other external calls, and
`SilentSteps.withCalls_or` the general form for runs of any Clight program.

Proof scope: facts of the runtime model, no claim about a source function.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.ClightSemantics

open CertiLean.CompCert.V318

/-! ## Other external calls and another type of traces -/

/-- The traces and the external calls of a Clight model, the fields that `Model.withCalls`
replaces. -/
structure Model.Calls (model : Model) where
  /-- The traces. -/
  Trace : Type
  /-- The trace without events. -/
  emptyTrace : Trace
  /-- The external calls. -/
  externalCall :
    Clight.ExternalFunction → List model.Value → model.Memory →
      Trace → model.Value → model.Memory → Prop

/-- `model` with the traces and the external calls of `calls`. -/
def Model.withCalls (model : Model) (calls : model.Calls) : Model :=
  { model with
    Trace := calls.Trace
    emptyTrace := calls.emptyTrace
    externalCall := calls.externalCall }

variable {model : Model} {calls : model.Calls}

/-- A continuation of `model` as one of `model.withCalls calls`. -/
def Continuation.withCalls (calls : model.Calls) :
    Continuation model → Continuation (model.withCalls calls)
  | .stop => .stop
  | .sequence next rest => .sequence next (rest.withCalls calls)
  | .loopBody body increment rest => .loopBody body increment (rest.withCalls calls)
  | .loopIncrement body increment rest => .loopIncrement body increment (rest.withCalls calls)
  | .switch rest => .switch (rest.withCalls calls)
  | .call result function locals temps rest =>
      .call result function locals temps (rest.withCalls calls)

/-- A state of `model` as one of `model.withCalls calls`. -/
def State.withCalls (calls : model.Calls) : State model → State (model.withCalls calls)
  | .executing function statement rest locals temps memory =>
      .executing function statement (rest.withCalls calls) locals temps memory
  | .calling function arguments rest memory =>
      .calling function arguments (rest.withCalls calls) memory
  | .returning value rest memory => .returning value (rest.withCalls calls) memory

theorem Continuation.callContinuation_withCalls (rest : Continuation model) :
    (rest.withCalls calls).callContinuation = rest.callContinuation.withCalls calls := by
  induction rest with
  | stop | call => rfl
  | sequence _ _ ih | loopBody _ _ _ ih | loopIncrement _ _ _ ih | switch _ ih => exact ih

theorem Continuation.IsCall.withCalls {rest : Continuation model} (call : rest.IsCall) :
    (rest.withCalls calls).IsCall := by
  cases rest <;> first | exact trivial | exact call.elim

mutual

/-- A label search does not use the external calls. -/
theorem findLabel_withCalls (label : Clight.Ident) :
    (statement : Clight.Statement) → (rest : Continuation model) →
      findLabel label statement (rest.withCalls calls) =
        (findLabel label statement rest).map fun found => (found.1, found.2.withCalls calls)
  | .sequence first second, rest => by
      rw [findLabel, findLabel, findLabel_withCalls label second rest,
        show Continuation.sequence second (rest.withCalls calls) =
          (Continuation.sequence second rest).withCalls calls from rfl,
        findLabel_withCalls label first]
      cases findLabel label first (.sequence second rest) <;> rfl
  | .ifThenElse _ first second, rest => by
      rw [findLabel, findLabel, findLabel_withCalls label first, findLabel_withCalls label second]
      cases findLabel label first rest <;> rfl
  | .loop body increment, rest => by
      rw [findLabel, findLabel,
        show Continuation.loopBody body increment (rest.withCalls calls) =
          (Continuation.loopBody body increment rest).withCalls calls from rfl,
        show Continuation.loopIncrement body increment (rest.withCalls calls) =
          (Continuation.loopIncrement body increment rest).withCalls calls from rfl,
        findLabel_withCalls label body, findLabel_withCalls label increment]
      cases findLabel label body (.loopBody body increment rest) <;> rfl
  | .switch _ statements, rest => findLabelInLabeled_withCalls label statements (.switch rest)
  | .label candidate body, rest => by
      rw [findLabel, findLabel, findLabel_withCalls label body rest]
      split <;> rfl
  | .skip, _ | .assign .., _ | .setTemp .., _ | .call .., _ | .builtin .., _ | .break, _
  | .continue, _ | .return _, _ | .goto _, _ => rfl

/-- `findLabel_withCalls` for the alternatives of a `switch`. -/
theorem findLabelInLabeled_withCalls (label : Clight.Ident) :
    (statements : Clight.LabeledStatements) → (rest : Continuation model) →
      findLabelInLabeled label statements (rest.withCalls calls) =
        (findLabelInLabeled label statements rest).map fun found =>
          (found.1, found.2.withCalls calls)
  | .nil, _ => rfl
  | .cons _ statement tail, rest => by
      rw [findLabelInLabeled, findLabelInLabeled, findLabelInLabeled_withCalls label tail rest,
        show Continuation.sequence (sequenceOfLabeledStatements tail) (rest.withCalls calls) =
          (Continuation.sequence (sequenceOfLabeledStatements tail) rest).withCalls calls from rfl,
        findLabel_withCalls label statement]
      cases findLabel label statement (.sequence (sequenceOfLabeledStatements tail) rest) <;> rfl

end

section Evaluation

variable {locals : LocalEnvironment model} {temps : TempEnvironment model} {memory : model.Memory}

mutual

/-- The evaluation of an expression does not use the external calls. -/
theorem EvalExpr.withCalls (calls : model.Calls) {expression : Clight.Expr} {value : model.Value} :
    EvalExpr model locals temps memory expression value →
      EvalExpr (model.withCalls calls) locals temps memory expression value
  | .constInt => .constInt
  | .constFloat => .constFloat
  | .constSingle => .constSingle
  | .constLong => .constLong
  | .temp lookup => .temp lookup
  | .addressOf place => .addressOf (place.withCalls calls)
  | .unary operand operation => .unary (operand.withCalls calls) operation
  | .binary left right operation =>
      .binary (left.withCalls calls) (right.withCalls calls) operation
  | .cast operand cast => .cast (operand.withCalls calls) cast
  | .sizeOf => .sizeOf
  | .alignOf => .alignOf
  | .lvalue place read => .lvalue (place.withCalls calls) read

/-- The evaluation of an l-value does not use the external calls. -/
theorem EvalLValue.withCalls (calls : model.Calls) {expression : Clight.Expr} {block : model.Block}
    {offset : model.Offset} {bitfield : model.Bitfield} :
    EvalLValue model locals temps memory expression block offset bitfield →
      EvalLValue (model.withCalls calls) locals temps memory expression block offset bitfield
  | .local lookup => .local lookup
  | .global absent symbol => .global absent symbol
  | .dereference pointer => .dereference (pointer.withCalls calls)
  | .structField pointer type field => .structField (pointer.withCalls calls) type field
  | .unionField pointer type field => .unionField (pointer.withCalls calls) type field

end

theorem EvalExprList.withCalls (calls : model.Calls) {expressions : List Clight.Expr}
    {types : List Clight.CType} {values : List model.Value}
    (evaluation : EvalExprList model locals temps memory expressions types values) :
    EvalExprList (model.withCalls calls) locals temps memory expressions types values := by
  induction evaluation with
  | nil => exact .nil
  | cons head cast _ ih => exact .cons (head.withCalls calls) cast ih

end Evaluation

/-- The allocation of local variables does not use the external calls. -/
theorem AllocateVariables.withCalls (calls : model.Calls) {allocator : LocalAllocator model}
    {locals finalLocals : LocalEnvironment model} {memory finalMemory : model.Memory}
    {variables : List (Clight.Ident × Clight.CType)}
    (allocation :
      AllocateVariables model allocator locals memory variables finalLocals finalMemory) :
    AllocateVariables (model.withCalls calls) allocator locals memory variables finalLocals
      finalMemory := by
  induction allocation with
  | nil locals memory => exact .nil (model := model.withCalls calls) locals memory
  | cons locals memory name type variables middle final block finalLocals allocate _ ih =>
      exact .cons (model := model.withCalls calls) locals memory name type variables middle final
        block finalLocals allocate ih

/-- The stores of the parameters do not use the external calls. -/
theorem BindParameters.withCalls (calls : model.Calls) {locals : LocalEnvironment model}
    {memory finalMemory : model.Memory} {parameters : List (Clight.Ident × Clight.CType)}
    {values : List model.Value}
    (binding : BindParameters model locals memory parameters values finalMemory) :
    BindParameters (model.withCalls calls) locals memory parameters values finalMemory := by
  induction binding with
  | nil memory => exact .nil (model := model.withCalls calls) memory
  | cons memory name type parameters value values block middle final lookup assign _ ih =>
      exact .cons (model := model.withCalls calls) memory name type parameters value values block
        middle final lookup assign ih

/-- The entry of a function does not use the external calls. -/
theorem FunctionEntry1.withCalls (calls : model.Calls) {allocator : LocalAllocator model}
    {function : Clight.Function} {arguments : List model.Value} {memory finalMemory : model.Memory}
    {locals : LocalEnvironment model} {temps : TempEnvironment model}
    (entry : FunctionEntry1 model allocator function arguments memory locals temps finalMemory) :
    FunctionEntry1 (model.withCalls calls) allocator function arguments memory locals temps
      finalMemory := by
  obtain ⟨allocated, nodup, allocation, parameters, rfl⟩ := entry
  refine .intro allocated nodup (allocation.withCalls calls) (parameters.withCalls calls) ?_
  clear allocation parameters nodup
  induction function.temporaries with
  | nil => rfl
  | cons _ _ ih => simp only [createUndefinedTemps, ih]; rfl

/-- **The state makes a call of `stops`**: it executes a builtin on arguments with values, or calls an
external function, such that `stops` holds of the function, the values and the memory. -/
def State.CallsAt (stops : Clight.ExternalFunction → List model.Value → model.Memory → Prop) :
    State model → Prop
  | .executing _ (.builtin _ external types arguments) _ locals temps memory =>
      ∃ values, EvalExprList model locals temps memory arguments types values ∧
        stops external values memory
  | .calling (.external external ..) arguments _ memory => stops external arguments memory
  | _ => False

section Runs

variable {functionEntry : FunctionEntry model}
  {functionEntry' : FunctionEntry (model.withCalls calls)}
  {stops : Clight.ExternalFunction → List model.Value → model.Memory → Prop}

/-- **A step without events is one of the model with the other calls, or it is a call of `stops`**,
when every external call without events is one of the other model or a call of `stops`. -/
theorem Step.withCalls_or
    (external : ∀ {external arguments memory result memory'},
      model.externalCall external arguments memory model.emptyTrace result memory' →
        calls.externalCall external arguments memory calls.emptyTrace result memory' ∨
          stops external arguments memory)
    (entry : ∀ {function arguments memory locals temps memory'},
      functionEntry function arguments memory locals temps memory' →
        functionEntry' function arguments memory locals temps memory')
    {source target : State model} {trace : model.Trace} (silent : trace = model.emptyTrace)
    (step : Step model functionEntry source trace target) :
    Step (model.withCalls calls) functionEntry' (source.withCalls calls) calls.emptyTrace
        (target.withCalls calls) ∨
      State.CallsAt (model := model.withCalls calls) stops (source.withCalls calls) := by
  cases step with
  | assign place value cast store =>
      exact .inl (.assign (place.withCalls calls) (value.withCalls calls) cast store)
  | setTemp value => exact .inl (.setTemp (value.withCalls calls))
  | call classify callee arguments find type =>
      exact .inl (.call classify (callee.withCalls calls) (arguments.withCalls calls) find type)
  | builtin arguments call =>
      subst silent
      exact (external call).imp (.builtin (arguments.withCalls calls)) fun stop =>
        ⟨_, arguments.withCalls calls, stop⟩
  | sequence => exact .inl .sequence
  | skipSequence => exact .inl .skipSequence
  | continueSequence => exact .inl .continueSequence
  | breakSequence => exact .inl .breakSequence
  | ifThenElse value decide => exact .inl (.ifThenElse (value.withCalls calls) decide)
  | loop => exact .inl .loop
  | skipLoopBody => exact .inl .skipLoopBody
  | continueLoopBody => exact .inl .continueLoopBody
  | breakLoopBody => exact .inl .breakLoopBody
  | skipLoopIncrement => exact .inl .skipLoopIncrement
  | breakLoopIncrement => exact .inl .breakLoopIncrement
  | returnNone free =>
      rw [State.withCalls, State.withCalls, ← Continuation.callContinuation_withCalls]
      exact .inl (.returnNone free)
  | returnSome value cast free =>
      rw [State.withCalls, State.withCalls, ← Continuation.callContinuation_withCalls]
      exact .inl (.returnSome (value.withCalls calls) cast free)
  | skipCall call free => exact .inl (.skipCall call.withCalls free)
  | switch value argument => exact .inl (.switch (value.withCalls calls) argument)
  | skipSwitch => exact .inl .skipSwitch
  | breakSwitch => exact .inl .breakSwitch
  | continueSwitch => exact .inl .continueSwitch
  | label => exact .inl .label
  | goto find =>
      refine .inl (.goto ?_)
      rw [Continuation.callContinuation_withCalls, findLabel_withCalls, find]
      rfl
  | internalFunction entered => exact .inl (.internalFunction (entry entered))
  | externalFunction call =>
      subst silent
      exact (external call).imp .externalFunction id
  | returnState => exact .inl .returnState

variable (model functionEntry) in
/-- A finite execution without events: every trace is the empty one. -/
def SilentSteps (source target : State model) : Prop :=
  ∃ traces, (∀ trace ∈ traces, trace = model.emptyTrace) ∧
    Steps model functionEntry source traces target

theorem SilentSteps.refl (state : State model) : SilentSteps model functionEntry state state :=
  ⟨[], nofun, .refl _⟩

theorem SilentSteps.cons {source middle target : State model}
    (step : Step model functionEntry source model.emptyTrace middle) :
    SilentSteps model functionEntry middle target → SilentSteps model functionEntry source target :=
  fun ⟨_, silent, steps⟩ => ⟨_, List.forall_mem_cons.mpr ⟨rfl, silent⟩, .cons step steps⟩

/-- **A run without events is one of the model with the other calls, or that model reaches a call of
`stops`**, with its own calls only. -/
theorem SilentSteps.withCalls_or
    (external : ∀ {external arguments memory result memory'},
      model.externalCall external arguments memory model.emptyTrace result memory' →
        calls.externalCall external arguments memory calls.emptyTrace result memory' ∨
          stops external arguments memory)
    (entry : ∀ {function arguments memory locals temps memory'},
      functionEntry function arguments memory locals temps memory' →
        functionEntry' function arguments memory locals temps memory')
    {source target : State model} (run : SilentSteps model functionEntry source target) :
    SilentSteps (model.withCalls calls) functionEntry' (source.withCalls calls)
        (target.withCalls calls) ∨
      ∃ state, SilentSteps (model.withCalls calls) functionEntry' (source.withCalls calls) state ∧
        State.CallsAt (model := model.withCalls calls) stops state := by
  obtain ⟨traces, silent, steps⟩ := run
  induction steps with
  | refl => exact .inl (.refl _)
  | cons step _ ih =>
      rcases step.withCalls_or external entry (silent _ List.mem_cons_self) with step | stop
      · exact (ih fun trace member => silent trace (List.mem_cons_of_mem _ member)).imp
          (.cons step) fun ⟨state, run, stop⟩ => ⟨state, .cons step run, stop⟩
      · exact .inr ⟨_, .refl _, stop⟩

end Runs

end CertiLean.CompCert.V318.ClightSemantics

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC

/-! ## The callee of `lean_apply_n` -/

namespace ClosureApplicationRuntimeLayer

/-- **What a saturating call of `lean_apply_n` runs**: the call of `external` on `arguments` in
`memory` is one of `lean_apply_n`, and it runs `function` on `calleeArguments` in `callMemory`. The
premises are those of the two rules of `Call` before the run of the callee: a closure with one
reference is freed (`exclusive`), and otherwise its fixed arguments get one more reference and the
closure has one less (`shared`). -/
inductive Applies (program : CheckedProgram) :
    Clight.ExternalFunction → List Value → Memory.State →
      Clight.Function → List Value → Memory.State → Prop
  | exclusive
      {memory callMemory : Memory.State} {closure callee : Value}
      {arity : ClosureApplicationHeaderClight.FixedArity} {applied calleeArguments : List Value}
      {fixedCount : Nat} {function : Clight.Function}
      (length_eq : applied.length = arity.value)
      (call : ApplyExclusiveCall memory closure applied callee calleeArguments fixedCount)
      (release : ApplyOneExclusiveRelease closure memory callMemory)
      (found : (Global.ofProgram program.input).findFunction callee = some (.internal function))
      (type : functionType function = calleeFunctionType (fixedCount + arity.value)) :
      Applies program (applyExternal LP64ClightContext.context arity) (closure :: applied) memory
        function calleeArguments callMemory
  | shared
      {memory incrementedMemory callMemory : Memory.State} {callee : Value}
      {arity : ClosureApplicationHeaderClight.FixedArity} {applied : List Value} {block : Block}
      {count : UInt32} {fixed : List Value} {fixedCount : Nat} {function : Clight.Function}
      (length_eq : applied.length = arity.value)
      (direct : fixedCount + arity.value ≤ RuntimeHeaderClight.closureMaxArgs)
      (countRead : memory.load .int32 block 0 = some (.int count))
      (notExclusive : count ≠ 1)
      (tagRead : ClosureTagRead memory block)
      (arityRead :
        memory.load .int16Unsigned block 16 = some (halfwordValue (fixedCount + arity.value)))
      (fixedCountRead : memory.load .int16Unsigned block 18 = some (halfwordValue fixedCount))
      (calleeRead : memory.load .int64 block 8 = some callee)
      (loads : closureArgumentLoads memory block 0 fixedCount = some fixed)
      (increments : FixedIncrements memory fixed incrementedMemory)
      (release : DecRefRuntimeLayer.Release incrementedMemory block callMemory)
      (found : (Global.ofProgram program.input).findFunction callee = some (.internal function))
      (type : functionType function = calleeFunctionType (fixedCount + arity.value)) :
      Applies program (applyExternal LP64ClightContext.context arity)
        (.pointer block Offset.zero :: applied) memory function (fixed ++ applied) callMemory

/-- A call of `lean_apply_n` over `base` is a run of its callee over `base` without events. -/
theorem call_iff {program : CheckedProgram} {base : Interface}
    {external : Clight.ExternalFunction} {arguments : List Value}
    {memory finalMemory : Memory.State} {result : Value} :
    Call program base external arguments memory base.emptyTrace result finalMemory ↔
      ∃ function calleeArguments callMemory,
        Applies program external arguments memory function calleeArguments callMemory ∧
          SilentSteps (clightModel program base) (Clight1FunctionEntry program base)
            (.calling (.internal function) calleeArguments .stop callMemory)
            (.returning result .stop finalMemory) := by
  constructor
  · intro call
    cases call with
    | exclusive external_eq arguments_eq length_eq call release found type run silent =>
        subst external_eq arguments_eq
        exact ⟨_, _, _, .exclusive length_eq call release found type, _, silent, run⟩
    | shared external_eq arguments_eq length_eq direct countRead notExclusive tagRead arityRead
        fixedCountRead calleeRead loads increments release found type run silent =>
        subst external_eq arguments_eq
        exact ⟨_, _, _, .shared length_eq direct countRead notExclusive tagRead arityRead
          fixedCountRead calleeRead loads increments release found type, _, silent, run⟩
  · rintro ⟨_, _, _, applies, _, silent, run⟩
    cases applies with
    | exclusive length_eq call release found type =>
        exact .exclusive rfl rfl length_eq call release found type run silent rfl
    | shared length_eq direct countRead notExclusive tagRead arityRead fixedCountRead calleeRead
        loads increments release found type =>
        exact .shared rfl rfl length_eq direct countRead notExclusive tagRead arityRead
          fixedCountRead calleeRead loads increments release found type run silent rfl

end ClosureApplicationRuntimeLayer

/-! ## Runs at a nesting depth of the applications -/

/-- A property of calls: of the external function, the arguments and the memory. -/
abbrev Interface.CallSet : Type := Clight.ExternalFunction → List Value → Memory.State → Prop

/-- The traces and the external calls of `runtime`, for the model over `base`. -/
def Interface.calls (runtime : Interface) (program : CheckedProgram) (base : Interface) :
    (clightModel program base).Calls :=
  ⟨runtime.Trace, runtime.emptyTrace, runtime.externalCall⟩

/-- A continuation of the model over `base` as one of the model over `runtime`. -/
def continuationOver {program : CheckedProgram} {base : Interface} (runtime : Interface)
    (rest : Continuation (clightModel program base)) : Continuation (clightModel program runtime) :=
  rest.withCalls (runtime.calls program base)

/-- A state of the model over `base` as one of the model over `runtime`. -/
def stateOver {program : CheckedProgram} {base : Interface} (runtime : Interface)
    (state : State (clightModel program base)) : State (clightModel program runtime) :=
  state.withCalls (runtime.calls program base)

theorem continuationOver_continuationOver {program : CheckedProgram} {base runtime : Interface}
    (rest : Continuation (clightModel program base)) :
    continuationOver base (continuationOver runtime rest) = rest := by
  induction rest with
  | stop => rfl
  | sequence next _ ih => exact congrArg (Continuation.sequence next) ih
  | loopBody body increment _ ih => exact congrArg (Continuation.loopBody body increment) ih
  | loopIncrement body increment _ ih =>
      exact congrArg (Continuation.loopIncrement body increment) ih
  | switch _ ih => exact congrArg Continuation.switch ih
  | call result function locals temps _ ih =>
      exact congrArg (Continuation.call result function locals temps) ih

/-- **The calls at which `runtime` stops, at each nesting depth of the applications**: `stops` at
depth 0. At `depth + 1` they are those of `depth`, and the calls of `lean_apply_n` whose callee, run by
`runtime` at `depth`, reaches one of `depth`. -/
def StopsAt (program : CheckedProgram) (runtime : Interface) (stops : Interface.CallSet) :
    Nat → Interface.CallSet
  | 0 => stops
  | depth + 1 => fun external arguments memory =>
      StopsAt program runtime stops depth external arguments memory ∨
        ∃ function calleeArguments callMemory state,
          ClosureApplicationRuntimeLayer.Applies program external arguments memory function
              calleeArguments callMemory ∧
            SilentSteps (clightModel program (closureRuntime program runtime depth))
                (Clight1FunctionEntry program (closureRuntime program runtime depth))
                (.calling (.internal function) calleeArguments .stop callMemory) state ∧
              state.CallsAt (StopsAt program runtime stops depth)

/-- **`runtime`, at the nesting depth `depth`, reaches from `source` a call of `stops`** (`StopsAt`).
`runtime` itself reaches it: each call before it is a call of `runtime` with an outcome of `runtime`. -/
def ReachesStop (program : CheckedProgram) (runtime : Interface) (stops : Interface.CallSet)
    (depth : Nat) (source : State (clightModel program (closureRuntime program runtime depth))) :
    Prop :=
  ∃ state, SilentSteps (clightModel program (closureRuntime program runtime depth))
      (Clight1FunctionEntry program (closureRuntime program runtime depth)) source state ∧
    state.CallsAt (StopsAt program runtime stops depth)

section Depth

variable {program : CheckedProgram} {first second : Interface} {stops : Interface.CallSet}

/-- The runs over `first` at a depth go over to `second` when its calls at this depth do. -/
private theorem silentSteps_or {depth : Nat}
    (calls : ∀ {external arguments memory result finalMemory},
      (closureRuntime program first depth).externalCall external arguments memory
          (closureRuntime program first depth).emptyTrace result finalMemory →
        (closureRuntime program second depth).externalCall external arguments memory
            (closureRuntime program second depth).emptyTrace result finalMemory ∨
          StopsAt program second stops depth external arguments memory)
    {source target : State (clightModel program (closureRuntime program first depth))}
    (run : SilentSteps (clightModel program (closureRuntime program first depth))
      (Clight1FunctionEntry program (closureRuntime program first depth)) source target) :
    SilentSteps (clightModel program (closureRuntime program second depth))
        (Clight1FunctionEntry program (closureRuntime program second depth)) (stateOver _ source)
        (stateOver _ target) ∨
      ReachesStop program second stops depth (stateOver _ source) :=
  SilentSteps.withCalls_or
    (calls := (closureRuntime program second depth).calls program (closureRuntime program first depth))
    (functionEntry' := Clight1FunctionEntry program (closureRuntime program second depth))
    calls (fun entry => FunctionEntry1.withCalls
      (model := clightModel program (closureRuntime program first depth))
      (allocator := allocator program (closureRuntime program first depth))
      ((closureRuntime program second depth).calls program (closureRuntime program first depth))
      entry) run

/-- **A call over `first` at a nesting depth is one over `second` at this depth, or one at which
`second` stops**, when this holds at depth 0 for the calls without events. -/
theorem closureRuntime_call_or
    (calls : ∀ {external arguments memory result finalMemory},
      first.externalCall external arguments memory first.emptyTrace result finalMemory →
        second.externalCall external arguments memory second.emptyTrace result finalMemory ∨
          stops external arguments memory) (depth : Nat) :
    ∀ {external arguments memory result finalMemory},
      (closureRuntime program first depth).externalCall external arguments memory
          (closureRuntime program first depth).emptyTrace result finalMemory →
        (closureRuntime program second depth).externalCall external arguments memory
            (closureRuntime program second depth).emptyTrace result finalMemory ∨
          StopsAt program second stops depth external arguments memory := by
  induction depth with
  | zero => exact calls
  | succ depth ih =>
    intro external arguments memory result finalMemory call
    rcases call with call | call
    · exact (ih call).imp .inl .inl
    · obtain ⟨function, calleeArguments, callMemory, applies, run⟩ :=
        ClosureApplicationRuntimeLayer.call_iff.mp call
      rcases silentSteps_or ih run with run | ⟨state, run, stop⟩
      · exact .inl (.inr (ClosureApplicationRuntimeLayer.call_iff.mpr
          ⟨function, calleeArguments, callMemory, applies, run⟩))
      · exact .inr (.inr ⟨function, calleeArguments, callMemory, state, applies, run, stop⟩)

/-- **A run without events over `first` at a nesting depth is a run over `second` at this depth, or
`second` reaches a call of `stops`**, when every call of `first` without events is one of `second` or a
call of `stops`. -/
theorem SilentSteps.closureRuntime_or
    (calls : ∀ {external arguments memory result finalMemory},
      first.externalCall external arguments memory first.emptyTrace result finalMemory →
        second.externalCall external arguments memory second.emptyTrace result finalMemory ∨
          stops external arguments memory) (depth : Nat)
    {source target : State (clightModel program (closureRuntime program first depth))}
    (run : SilentSteps (clightModel program (closureRuntime program first depth))
      (Clight1FunctionEntry program (closureRuntime program first depth)) source target) :
    SilentSteps (clightModel program (closureRuntime program second depth))
        (Clight1FunctionEntry program (closureRuntime program second depth)) (stateOver _ source)
        (stateOver _ target) ∨
      ReachesStop program second stops depth (stateOver _ source) :=
  silentSteps_or (closureRuntime_call_or calls depth) run

end Depth

/-! ## The completed runtime -/

/-- Calls with their outcomes: the external function, the arguments, the memory, the result and the
memory after the call. -/
abbrev Interface.Outcomes : Type :=
  Clight.ExternalFunction → List Value → Memory.State → Value → Memory.State → Prop

/-- `runtime` has an outcome of `outcomes` for the call, without events. -/
def Interface.Has (runtime : Interface) (outcomes : Interface.Outcomes) : Interface.CallSet :=
  fun external arguments memory => ∃ result finalMemory,
    outcomes external arguments memory result finalMemory ∧
      runtime.externalCall external arguments memory runtime.emptyTrace result finalMemory

/-- **The calls at which the runtime does not do what is asked of it.** `asked` are sets of outcomes,
such as those that a contract admits. The runtime has to have one outcome of each set at each call for
which the set has one. At a call of `runtime.Unmet asked` it has none of some set: it does not return
from the call, or it returns something else. -/
def Interface.Unmet (runtime : Interface) (asked : Interface.Outcomes → Prop) : Interface.CallSet :=
  fun external arguments memory => ∃ outcomes, asked outcomes ∧
    (∃ result finalMemory, outcomes external arguments memory result finalMemory) ∧
      ¬ runtime.Has outcomes external arguments memory

/-- **The runtime with the missing outcomes, and with one trace**: the calls of `runtime` without
events, and at each call for which `runtime` has no outcome of a set of `asked` the outcomes of this
set. So it has what is asked for at every call (`completed_has`), whatever `runtime` does. -/
def Interface.completed (runtime : Interface) (asked : Interface.Outcomes → Prop) : Interface where
  Trace := Unit
  emptyTrace := ()
  externalCall external arguments memory _ result finalMemory :=
    runtime.externalCall external arguments memory runtime.emptyTrace result finalMemory ∨
      ∃ outcomes, asked outcomes ∧ outcomes external arguments memory result finalMemory ∧
        ¬ runtime.Has outcomes external arguments memory

/-- The completed runtime has an outcome of each set of `asked` at every call for which the set has
one. -/
theorem Interface.completed_has (runtime : Interface) {asked : Interface.Outcomes → Prop}
    {outcomes : Interface.Outcomes} (is : asked outcomes) {external : Clight.ExternalFunction}
    {arguments : List Value} {memory finalMemory : Memory.State} {result : Value}
    (outcome : outcomes external arguments memory result finalMemory) :
    (runtime.completed asked).Has outcomes external arguments memory := by
  by_cases has : runtime.Has outcomes external arguments memory
  · obtain ⟨value, later, inside, call⟩ := has
    exact ⟨value, later, inside, .inl call⟩
  · exact ⟨result, finalMemory, outcome, .inr ⟨outcomes, is, outcome, has⟩⟩

/-- **A run over the completed runtime is a run without events over the runtime itself, or the
runtime itself reaches a call at which it does not do what is asked of it** (`Interface.Unmet`), at
every nesting depth of `lean_apply_n`. Nothing is asked of `runtime`: it can have any traces, and at
any call it can have no outcome, or outcomes that nothing asks for. -/
theorem SilentSteps.of_completed {program : CheckedProgram} (runtime : Interface)
    (asked : Interface.Outcomes → Prop) (depth : Nat)
    {source target :
      State (clightModel program (closureRuntime program (runtime.completed asked) depth))}
    {traces : List (closureRuntime program (runtime.completed asked) depth).Trace}
    (steps : Steps (clightModel program (closureRuntime program (runtime.completed asked) depth))
      (Clight1FunctionEntry program (closureRuntime program (runtime.completed asked) depth)) source
      traces target) :
    SilentSteps (clightModel program (closureRuntime program runtime depth))
        (Clight1FunctionEntry program (closureRuntime program runtime depth)) (stateOver _ source)
        (stateOver _ target) ∨
      ReachesStop program runtime (runtime.Unmet asked) depth (stateOver _ source) :=
  SilentSteps.closureRuntime_or
    (fun {_ _ _ _ _} call => Or.imp id
      (fun ⟨outcomes, is, outcome, missing⟩ => ⟨outcomes, is, ⟨_, _, outcome⟩, missing⟩) call) depth
    ⟨traces, fun trace _ => closureRuntime_silent (fun _ => rfl) depth trace, steps⟩

/-! ## What the claims ask of a runtime -/

/-- **What the claims ask of a runtime at the ghost `ghost`**: the calls of the layers of the generated
runtime (`GeneratedRuntime`), and for each part of each contract of `entries` one of the outcomes that
its rule admits in this part (`ContractLayer.IncludesOf`). -/
inductive AskedOutcomes (program : CheckedProgram) (ids : ProjectionHeaderClight.Identifiers)
    (entries : List Contract.Entry) (ghost : MpzGhost) : Interface.Outcomes → Prop
  | layers : AskedOutcomes program ids entries ghost
      fun external arguments memory result finalMemory =>
        (GeneratedRuntime .empty program ids).externalCall external arguments memory () result
          finalMemory
  | contract {entry : Contract.Entry} {part : Contract.Outcomes} (member : entry ∈ entries)
      (is : entry.parts part) : AskedOutcomes program ids entries ghost
      fun external arguments memory result finalMemory =>
        external = entry.external ∧ entry.rule ghost arguments memory result finalMemory ∧
          part ghost arguments memory result finalMemory

section Asked

variable {program : CheckedProgram} {ids : ProjectionHeaderClight.Identifiers}
  {entries : List Contract.Entry} {ghost : MpzGhost} (runtime : Interface)

/-- The completed runtime meets the contracts. -/
theorem includesOf_completed : ContractLayer.IncludesOf entries
    (runtime.completed (AskedOutcomes program ids entries ghost)) ghost where
  call := by
    intro entry member part is arguments memory finalMemory result rule inside
    obtain ⟨value, later, ⟨_, other, found⟩, call⟩ :=
      runtime.completed_has (AskedOutcomes.contract (program := program) (ids := ids)
        (ghost := ghost) member is) (external := entry.external) (arguments := arguments)
        (memory := memory) (result := result) (finalMemory := finalMemory) ⟨rfl, rule, inside⟩
    exact ⟨value, later, other, found, call⟩

/-- The completed runtime has every call of the layers: these calls have one outcome each. -/
theorem layers_completed {external : Clight.ExternalFunction} {arguments : List Value}
    {memory finalMemory : Memory.State} {result : Value}
    (call : (GeneratedRuntime .empty program ids).externalCall external arguments memory () result
      finalMemory) :
    (runtime.completed (AskedOutcomes program ids entries ghost)).externalCall external arguments
      memory () result finalMemory := by
  obtain ⟨value, later, other, has⟩ :=
    runtime.completed_has (AskedOutcomes.layers (program := program) (ids := ids)
      (entries := entries) (ghost := ghost)) call
  obtain ⟨_, rfl, rfl⟩ := (GeneratedRuntime.oneResult program ids).one call other
  exact has

/-- The completed runtime has the data layers. -/
theorem dataRuntimeIncludes_completed : DataRuntimeIncludes
    (runtime.completed (AskedOutcomes program ids entries ghost)) program ids where
  constructor := ⟨fun call => layers_completed runtime
    ((DataRuntimeIncludes.dataRuntime _ program ids).constructor.call call.withCalls)⟩
  scalarBoxing := ⟨fun call => layers_completed runtime
    ((DataRuntimeIncludes.dataRuntime _ program ids).scalarBoxing.call call.withCalls)⟩
  isScalar := ⟨fun call => layers_completed runtime
    ((DataRuntimeIncludes.dataRuntime _ program ids).isScalar.call call.withCalls)⟩
  scalarSet := ⟨fun call => layers_completed runtime
    ((DataRuntimeIncludes.dataRuntime _ program ids).scalarSet.call call.withCalls)⟩
  refCount := ⟨fun call => layers_completed runtime
    ((DataRuntimeIncludes.dataRuntime _ program ids).refCount.call call.withCalls)⟩

/-- The completed runtime has the layer of `lean_alloc_closure` and `lean_closure_set`. -/
theorem closuresIncludes_completed : ClosureRuntimeLayer.Includes
    (runtime.completed (AskedOutcomes program ids entries ghost)) :=
  ⟨fun call => layers_completed runtime
    ((ClosureRuntimeLayer.includes_generatedRuntime Interface.empty program ids).call
      call.withCalls)⟩

/-- **Which outcomes a runtime has to have, and what is wrong at a call of `Unmet`.** The call is one of
the layers, and `runtime` does not have its outcome. Or it is a call of a contract `entry` of `entries`,
and there is a part of the contract in which its rule admits an outcome of this call, while `runtime` has
none that the rule admits in this part. A contract with one part asks for one of all outcomes of its rule.
A contract about answers of the system has one part for each answer: there `runtime` has to have an outcome
for every answer that the rule admits, and one that gives a single answer misses the others. -/
theorem unmet_askedOutcomes_iff {external : Clight.ExternalFunction} {arguments : List Value}
    {memory : Memory.State} :
    runtime.Unmet (AskedOutcomes program ids entries ghost) external arguments memory ↔
      (∃ result finalMemory,
        (GeneratedRuntime .empty program ids).externalCall external arguments memory () result
            finalMemory ∧
          ¬ runtime.externalCall external arguments memory runtime.emptyTrace result finalMemory) ∨
        ∃ entry ∈ entries, external = entry.external ∧ ∃ part, entry.parts part ∧
          (∃ result finalMemory, entry.rule ghost arguments memory result finalMemory ∧
            part ghost arguments memory result finalMemory) ∧
              ∀ result finalMemory, entry.rule ghost arguments memory result finalMemory →
                part ghost arguments memory result finalMemory →
                  ¬ runtime.externalCall external arguments memory runtime.emptyTrace result
                    finalMemory := by
  constructor
  · rintro ⟨_, is, ⟨result, finalMemory, outcome⟩, none⟩
    cases is with
    | layers => exact .inl ⟨result, finalMemory, outcome, fun call => none ⟨_, _, outcome, call⟩⟩
    | contract member parts =>
      obtain ⟨same, rule, inside⟩ := outcome
      exact .inr ⟨_, member, same, _, parts, ⟨_, _, rule, inside⟩,
        fun _ _ rule inside call => none ⟨_, _, ⟨same, rule, inside⟩, call⟩⟩
  · rintro (⟨result, finalMemory, outcome, none⟩ |
      ⟨entry, member, same, part, parts, ⟨result, finalMemory, rule, inside⟩, none⟩)
    · refine ⟨_, .layers, ⟨_, _, outcome⟩, ?_⟩
      rintro ⟨value, later, other, call⟩
      obtain ⟨_, rfl, rfl⟩ := (GeneratedRuntime.oneResult program ids).one outcome other
      exact none call
    · exact ⟨_, .contract member parts, ⟨_, _, same, rule, inside⟩,
        fun ⟨_, _, ⟨_, rule, inside⟩, call⟩ => none _ _ rule inside call⟩

end Asked

end CertiLean.CompCert.V318.Concrete.Runtime
