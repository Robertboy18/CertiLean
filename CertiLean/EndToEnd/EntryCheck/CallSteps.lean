/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.EntryCheck.Calls

import all CertiLean.EndToEnd.EntryCheck.Calls

/-!
# Progress at bodies with calls: the call segments of a Clight run (every program)

The `isSome` premise of `Calls.check_of_entryCheck_of_closedCheck` (a value of `callRun` at a body
with calls) is discharged by a progress theorem at bodies with calls, by induction on the length of
the Clight run. This module has its call segments, each a theorem
with no premise about a source function:
* `steps_call_split`: a run from a call that returns to `stop` is the call step, a run of the
  callee with the continuation `stop` to a return, the return step and a shorter run of the caller
  (`Steps.unrebase`);
* `steps_internal_split`: a run of an internal function from `stop` that returns to `stop` is its
  entry and a shorter run of its body;
* `calledFunction_eq_of_callTarget`, `steps_callTarget_split`: in the concrete model the function
  called at a call target is its internal callee (`EvalExpr.unique`);
* `entryFrame_of_entered`, `callRun_of_steps`: the frame of an `entered` function on values that
  are no pointer, from any memory, and progress at a call-free callee from a run that returns;
* `eq_of_steps_of_closedCheck`: a returning call of a function of the closure returns the value
  that its `Computes` gives, in a memory that keeps the blocks of the caller (step (d));
* `evalArgsAt_of_evalExprList`, `castedCheck_of_evalArgsAt`, `entered_of_evalArgsAt`: the values
  of the call step are those of `evalArgsAt`, no pointer, and the callee is `entered` on them
  (`Scalar.cast_idempotent`, step (f));
* `nonPointer_of_evalAt`, `nonPointer_of_evalArgsAt`, `nonPointer_of_runStmt`: from variables and
  temporaries that hold no pointer, the values of `evalAt`, `evalArgsAt` and `runStmt` are no
  pointer (the value a callee returns extends `known`).
The theorem itself, from these segments:
* `flowCheckCalls`, `flowCheckCalls_nil`: the flow check of `EntryCheck.Calls` with a call arm, at
  the internal functions of the closure (with no callee it is `flowCheck`, step (e));
* `FlowState`, `runStmt_of_step`: the frame invariant, and one step of a run from a statement that
  `flowCheckCalls` accepts and that is no call, as a step of `runStmt`;
* `bodiesCheck`, `runStmt_of_steps_calls`: when the bodies of the closure pass `flowCheckCalls`, a
  run that returns gives a value of `runStmt`, by induction on the length of the run (step (c));
* `callRun_of_steps_calls`, `progressCheckCalls`, `callRun_of_returnsAt_calls`: so `callRun` gives a
  value at some fuel where the call returns;
* `check_of_entryCheck_of_progressCheckCalls`, `check_sound_of_progressCheckCalls`: with
  `EntryCheck.check` this discharges the `isSome` premise of
  `check_of_entryCheck_of_closedCheck`.

The run, its check and its progress at call-free bodies are in `EntryCheck.Calls`; the names here
are in its namespace.
-/

@[expose] public section

namespace CertiLean.EndToEnd.EntryCheck.Calls

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.EntryPointClight

attribute [local instance high] Clight.decEqCType

section CallSplit

/-- **A call that returns to `stop`, split at the call.** A Clight run from the call
`result = callee(arguments)` in a frame of `function` that returns `value` to `stop` begins with
the call step (the classified type of `callee`, its value `functionValue`, the values of
`arguments`, and the function `calledFunction` found at `functionValue`), runs `calledFunction`
on those values with the continuation `stop` to a return of some `returned` (`Steps.unrebase`:
the run cannot reach the return to `stop` inside the callee, whose continuation ends in the caller
frame), takes the return step into the caller frame, and runs on from its `skip` with `returned`
in `result`, by shorter runs. -/
theorem steps_call_split {model : Model} {functionEntry : FunctionEntry model}
    {function : Clight.Function} {result : Option Clight.Ident} {callee : Clight.Expr}
    {arguments : List Clight.Expr} {continuation : Continuation model}
    {locals : LocalEnvironment model} {temps : TempEnvironment model} {memory : model.Memory}
    {traces : List model.Trace} {value : model.Value} {finalMemory : model.Memory}
    (steps : Steps model functionEntry
      (.executing function (.call result callee arguments) continuation locals temps memory)
      traces (.returning value .stop finalMemory)) :
    ∃ argumentTypes resultType convention functionValue calledFunction argumentValues returned
      returnedMemory before after,
      model.classifyFunction callee.typeOf = some (argumentTypes, resultType, convention) ∧
      EvalExpr model locals temps memory callee functionValue ∧
      EvalExprList model locals temps memory arguments argumentTypes argumentValues ∧
      model.findFunction functionValue = some calledFunction ∧
      fundefType calledFunction = .function argumentTypes resultType convention ∧
      Steps model functionEntry (.calling calledFunction argumentValues .stop memory) before
        (.returning returned .stop returnedMemory) ∧
      Steps model functionEntry
        (.executing function .skip continuation locals (setOptionalTemp result returned temps)
          returnedMemory) after (.returning value .stop finalMemory) ∧
      before.length < traces.length ∧ after.length < traces.length := by
  cases steps with
  | cons hstep rest =>
    cases hstep with
    | call hclassify hfunction harguments hfind htype =>
      rcases Steps.unrebase (base := .call result function locals temps continuation) trivial
          (source := .calling _ _ .stop memory) rest with
        ⟨target', -, htarget⟩ | ⟨returned, returnedMemory, before, after, htraces, first, second⟩
      · cases target' with
        | executing => simp [State.rebase] at htarget
        | calling => simp [State.rebase] at htarget
        | returning _ k _ =>
          cases k <;> simp [State.rebase, Continuation.rebase] at htarget
      · cases second with
        | cons hstep' rest' =>
          cases hstep' with
          | returnState =>
            refine ⟨_, _, _, _, _, _, returned, returnedMemory, before, _, hclassify, hfunction,
              harguments, hfind, htype, first, rest', ?_, ?_⟩ <;>
            · subst htraces
              simp only [List.length_cons, List.length_append]
              omega

/-- **A called internal function that returns to `stop`, split at its entry.** A run of the
internal function `function` on `arguments` with the continuation `stop` that returns `value` to
`stop` enters `function` (`functionEntry`) and runs its body with the continuation `stop` by a
shorter run. -/
theorem steps_internal_split {model : Model} {functionEntry : FunctionEntry model}
    {function : Clight.Function} {arguments : List model.Value} {memory : model.Memory}
    {traces : List model.Trace} {value : model.Value} {finalMemory : model.Memory}
    (steps : Steps model functionEntry (.calling (.internal function) arguments .stop memory)
      traces (.returning value .stop finalMemory)) :
    ∃ locals temps bodyMemory rest,
      functionEntry function arguments memory locals temps bodyMemory ∧
      Steps model functionEntry (.executing function function.body .stop locals temps bodyMemory)
        rest (.returning value .stop finalMemory) ∧
      rest.length < traces.length := by
  cases steps with
  | cons hstep rest =>
    cases hstep with
    | internalFunction hentry =>
      exact ⟨_, _, _, _, hentry, rest, by simp only [List.length_cons]; omega⟩

/-- **The function called at an internal callee.** In the concrete model of `program`, the
function found at the value of the callee `identifier` of a call target (an internal definition
`callee` of the program with distinct definition names, and no local of the frame) is `callee`:
`identifier` evaluates to the pointer of its block (`EvalExpr.unique` against the evaluation of
`CallsReturn.steps`), at which `findFunction` gives `callee`. -/
theorem calledFunction_eq_of_callTarget {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {function : Clight.Function}
    {identifier : Clight.Ident} {callee : Clight.Function}
    {locals : LocalEnvironment (clightModel program runtime)}
    {temps : TempEnvironment (clightModel program runtime)} {memory : Memory.State}
    {functionValue : Value} {calledFunction : Clight.Fundef}
    (target : CallTarget program function identifier callee)
    (absent : locals identifier = none)
    (hfunction : EvalExpr (clightModel program runtime) locals temps memory
      (.variable identifier (ClightSemantics.functionType callee)) functionValue)
    (hfind : (clightModel program runtime).findFunction functionValue = some calledFunction) :
    calledFunction = .internal callee := by
  have laws := (Laws.globalEnvironmentAtEveryMemory program runtime).atMemory memory
  have resolution := laws.functionDefinitionResolution target.namesNodup identifier
    (.internal callee) target.member
  have forward : EvalExpr (clightModel program runtime) locals temps memory
      (.variable identifier (ClightSemantics.functionType callee))
      ((clightModel program runtime).pointerValue resolution.block
        (clightModel program runtime).zeroOffset) :=
    .lvalue (.global absent resolution.symbol)
      (laws.fundefDereference (.internal callee) resolution.block)
  cases EvalExpr.unique (Laws.stepFunctional program runtime).toEvalFunctional hfunction forward
  rw [(laws.findFunctionAtZero _).trans resolution.functionPointer] at hfind
  exact (Option.some.inj hfind).symm

/-- **A call of a call target that returns to `stop`.** In the concrete model of `program`, a run
from the call `result = identifier(args)` of a call target `callee` (`CallTarget`) in a frame
without a local `identifier` that returns `value` to `stop` runs `callee` on the values of `args`
(`calledFunction_eq_of_callTarget`) with the continuation `stop` to a return of some `returned`,
takes the return step, and runs on from the `skip` of the caller with `returned` in `result`, both
by shorter runs (`steps_call_split`). -/
theorem steps_callTarget_split {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {function callee : Clight.Function} {result identifier : Clight.Ident}
    {args : List Clight.Expr} {continuation : Continuation (clightModel program runtime)}
    {locals : LocalEnvironment (clightModel program runtime)}
    {temps : TempEnvironment (clightModel program runtime)} {memory finalMemory : Memory.State}
    {traces : List (clightModel program runtime).Trace} {value : Value}
    (target : CallTarget program function identifier callee)
    (absent : locals identifier = none)
    (steps : Steps (clightModel program runtime) (Laws.Clight1FunctionEntry program runtime)
      (.executing function
        (.call (some result) (.variable identifier (ClightSemantics.functionType callee)) args)
        continuation locals temps memory)
      traces (.returning value .stop finalMemory)) :
    ∃ argumentTypes resultType convention argumentValues returned returnedMemory before after,
      fundefType (.internal callee) = .function argumentTypes resultType convention ∧
      EvalExprList (clightModel program runtime) locals temps memory args argumentTypes
        argumentValues ∧
      Steps (clightModel program runtime) (Laws.Clight1FunctionEntry program runtime)
        (.calling (.internal callee) argumentValues .stop memory) before
        (.returning returned .stop returnedMemory) ∧
      Steps (clightModel program runtime) (Laws.Clight1FunctionEntry program runtime)
        (.executing function .skip continuation locals
          (setOptionalTemp (some result) returned temps) returnedMemory)
        after (.returning value .stop finalMemory) ∧
      before.length < traces.length ∧ after.length < traces.length := by
  obtain ⟨argumentTypes, resultType, convention, _, calledFunction, argumentValues, returned,
    returnedMemory, before, after, _, hfunction, harguments, hfind, htype, first, second,
    shorter, shorter'⟩ := steps_call_split steps
  cases calledFunction_eq_of_callTarget target absent hfunction hfind
  exact ⟨argumentTypes, resultType, convention, argumentValues, returned, returnedMemory, before,
    after, htype, harguments, first, second, shorter, shorter'⟩

end CallSplit

section CallFrame

open CertiLean.CompCert.V318.Concrete.Laws

/-- **The frame of an entered function.** At the Clight1 entry of `function` on `values` from
`memory`, when `function` is `entered` on `values` and no value of `values` is a pointer, the
parameter reader `parameterValue? function.parameters values` reads the frame memory
(`FrameMemory`), holds a value at each parameter, and holds no pointer (as in
`callRun_of_returnsAt`, at every memory and at values that are no pointer). -/
theorem entryFrame_of_entered {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {function : Clight.Function} {values : List Value} {memory bodyMemory : Memory.State}
    {locals : LocalEnvironment (clightModel program runtime)}
    {temps : TempEnvironment (clightModel program runtime)}
    (entry : ClightSemantics.FunctionEntry1 (clightModel program runtime)
      (allocator program runtime) function values memory locals temps bodyMemory)
    (hentered : entered program.composites function values = true)
    (valuesNonPointer : ∀ u ∈ values, Scalar.nonPointer u = true) :
    FrameMemory program runtime locals memory bodyMemory
        (parameterValue? function.parameters values) ∧
      (∀ p ∈ function.parameters,
        (parameterValue? function.parameters values p.1 p.2).isSome = true) ∧
      (∀ x t u, parameterValue? function.parameters values x t = some u →
        Scalar.nonPointer u = true) := by
  have parts := hentered
  simp only [entered, Bool.and_eq_true] at parts
  obtain ⟨⟨⟨nodup, scalar⟩, length⟩, castedChecked⟩ := parts
  have nodup := of_decide_eq_true nodup
  have length := of_decide_eq_true length
  have casted := casted_of_castedCheck (runtime := runtime) castedChecked
  have parametersNodup : (function.parameters.map Prod.fst).Nodup := by
    rw [List.map_append] at nodup
    exact (List.nodup_append.1 nodup).1
  refine ⟨{
    allocated := Memory.functionEntry_localAllocationInvariant program runtime entry
    preserves := Memory.functionEntry_preservesExistingBlocks program runtime entry
    reads := by
      intro x t u h
      obtain ⟨member, byValueT⟩ :=
        member_of_parameterValue? (model := clightModel program runtime) h
      obtain ⟨block, found, dereference⟩ :=
        entry.parameterDereference (assignmentSeparation program runtime)
          ((functionEntryLocalBlocksInjective program runtime) entry) member
          ((byValueAssignment program runtime).byValueReadback byValueT
            (castedValue_of_parameterValue? casted h))
      exact ⟨block, found, dereference⟩ },
    parameterValue?_isSome parametersNodup scalar length,
    fun x t u hu => valuesNonPointer u (mem_of_parameterValue? hu)⟩

/-- **`callRun` gives a value at a run of a call-free body that returns (progress, at every
memory and every values that are no pointer).** When `function` is `entered` on `values`, no value
of `values` is a pointer, `flowCheck` holds at its body from its parameters, and a run of the call
of `function` on `values` from `memory` with the continuation `stop` returns to `stop`, `callRun`
gives a value at some fuel: the run enters the body by the Clight1 entry
(`steps_internal_split`), whose frame `parameterValue?` reads (`entryFrame_of_entered`), and
`runStmt_of_steps` follows it to its `return`. `callRun_of_returnsAt` is the case of the values of
scalars from `Memory.empty`. -/
theorem callRun_of_steps {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {lookup : Clight.Ident → Option Clight.Function} {function : Clight.Function}
    {values : List Value} {memory finalMemory : Memory.State} {fuel : Nat}
    {traces : List (clightModel program runtime).Trace} {value : Value}
    (hentered : entered program.composites function values = true)
    (valuesNonPointer : ∀ u ∈ values, Scalar.nonPointer u = true)
    (flowed : flowCheck function fuel [] function.parameters function.body [] = true)
    (steps : Steps (clightModel program runtime) (Laws.Clight1FunctionEntry program runtime)
      (.calling (.internal function) values .stop memory) traces
      (.returning value .stop finalMemory)) :
    ∃ n w, callRun lookup program.composites n function values = some w := by
  obtain ⟨_, _, _, _, entry, body, -⟩ := steps_internal_split steps
  replace entry : ClightSemantics.FunctionEntry1 (clightModel program runtime)
      (allocator program runtime) function values memory _ _ _ := entry
  obtain ⟨frame, variablesSome, varNonPointer⟩ :=
    entryFrame_of_entered entry hentered valuesNonPointer
  obtain ⟨n, w, h⟩ := runStmt_of_steps (lookup := lookup) entry body
    (fun h => by cases h) (fuel := fuel) (statement := function.body) (pending := [])
    (base := .stop) (known := []) (assigned := []) rfl flowed frame variablesSome varNonPointer
    (fun _ member => by cases member) (fun _ member => by cases member)
  exact ⟨n, w, by unfold callRun; rw [ite_eq_left hentered]; exact h⟩

end CallFrame

section CallReturned

open CertiLean.Source.Claim (calleesOf callsClosedCheck calledCallee CalledExternals
  DefinedFunctions externalCallsClosed_of_callsClosedCheck)

/-- **The value and memory of a returning call in the closure.** When `closedCheck` holds at a
pipeline input and the call of a function `callee` of the closure (`DefinedFunctions`) on
`arguments` `Computes` `w`, every run of that call from `memory` with the continuation `stop` that
returns `returned` to `stop` in `returnedMemory` has `w = returned`, and `returnedMemory` keeps the
blocks of `memory`: the run of `Computes` from `memory` and the given run both return to `stop`
(`ClightSemantics.ExternalCallsState.steps_returning_unique` with `Laws.stepFunctional`). -/
theorem eq_of_steps_of_closedCheck {input : Closing.Input} {runtime : Concrete.Runtime.Interface}
    (closed : closedCheck input = true) {callee : Clight.Function}
    (member : DefinedFunctions input.program (callClosure input.program input.identifier) callee)
    {arguments : List Value} {w returned : Value} {memory returnedMemory : Memory.State}
    {traces : List (clightModel input.program runtime).Trace}
    (computes : Computes input.program runtime callee arguments w)
    (steps : Steps (clightModel input.program runtime)
      (Laws.Clight1FunctionEntry input.program runtime)
      (.calling (.internal callee) arguments .stop memory) traces
      (.returning returned .stop returnedMemory)) :
    w = returned ∧ memory.PreservesExistingBlocks returnedMemory := by
  obtain ⟨finalMemory, preserves, run⟩ := computes memory
  obtain ⟨_, steps'⟩ := run .stop
  obtain ⟨-, rfl, rfl⟩ := ClightSemantics.ExternalCallsState.steps_returning_unique
    (Laws.stepFunctional input.program runtime) (externalCallsClosed_of_closedCheck closed)
    (fun h => absurd h (not_calledExternals_of_closedCheck closed))
    (.internal (.calling member (ClightSemantics.Continuation.IsCall.callsWithinTo_self trivial)))
    steps' steps
  exact ⟨rfl, preserves⟩

end CallReturned

section CallArguments

/-- **`evalArgsAt` gives the values of the call step.** Under the hypotheses of
`evalAt_of_evalExpr`, the values `values` of arguments that each `readsAssigned` in
`EvalExprList`, cast to `types`, are their values in `evalArgsAt`, and no pointer: each is
`evalAt_of_evalExpr` and the cast of a value that is no pointer
(`Scalar.cast_eq_noValidPointer`, `Scalar.nonPointer_of_cast`). -/
theorem evalArgsAt_of_evalExprList {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface}
    {var : Clight.Ident → Clight.CType → Option Value} {known : List (Clight.Ident × Value)}
    {locals : LocalEnvironment (clightModel program runtime)}
    {temps : TempEnvironment (clightModel program runtime)} {memory : Memory.State}
    {assigned : List Clight.Ident} {variables : List (Clight.Ident × Clight.CType)}
    (hvar : ∀ x t u, var x t = some u →
      EvalExpr (clightModel program runtime) locals temps memory (.variable x t) u)
    (variablesSome : ∀ p ∈ variables, (var p.1 p.2).isSome = true)
    (varNonPointer : ∀ x t u, var x t = some u → Scalar.nonPointer u = true)
    (assignedKnown : ∀ x ∈ assigned, ∃ v, known.lookup x = some v ∧ temps x = some v)
    (knownNonPointer : ∀ p ∈ known, Scalar.nonPointer p.2 = true)
    {args : List Clight.Expr} {types : List Clight.CType}
    {values : List (clightModel program runtime).Value}
    (hreads : args.all (readsAssigned assigned variables) = true)
    (h : EvalExprList (clightModel program runtime) locals temps memory args types values) :
    evalArgsAt program.composites var known args types = some values ∧
      ∀ u ∈ values, Scalar.nonPointer u = true := by
  induction h with
  | nil => exact ⟨rfl, fun _ member => by cases member⟩
  | cons heval hcast _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hreads
    obtain ⟨he, hnp⟩ := evalAt_of_evalExpr hvar variablesSome varNonPointer assignedKnown
      knownNonPointer hreads.1 heval
    have hop : Scalar.cast (Scalar.noValidPointer program.composites) _ _ _ () = _ :=
      (Scalar.cast_eq_noValidPointer (Memory.scalarContext program.composites) memory hnp _
        _).symm.trans hcast
    obtain ⟨hrest, hrestNonPointer⟩ := ih hreads.2
    refine ⟨?_, ?_⟩
    · simp only [evalArgsAt, he, hrest]
      exact Option.bind_eq_some_iff.2 ⟨_, rfl, Option.bind_eq_some_iff.2 ⟨_, hop, rfl⟩⟩
    · intro u member
      rcases List.mem_cons.1 member with rfl | member
      · exact Scalar.nonPointer_of_cast _ _ hnp hcast
      · exact hrestNonPointer u member

/-- **The values of `evalArgsAt` are casted.** A list of values that `evalArgsAt` gives at the
types of `parameters` has a value for each parameter, each fixed by the cast to its type
(`castedCheck`): a successful cast is fixed by a repeated cast to its target type
(`Scalar.cast_idempotent`). -/
theorem castedCheck_of_evalArgsAt {composites : CompositeEnvironment}
    {var : Clight.Ident → Clight.CType → Option Value} {known : List (Clight.Ident × Value)} :
    ∀ {args : List Clight.Expr} {parameters : List (Clight.Ident × Clight.CType)}
      {values : List Value},
      evalArgsAt composites var known args (parameters.map Prod.snd) = some values →
      castedCheck composites parameters values = true ∧ parameters.length = values.length
  | [], [], _, h => by
    simp only [List.map_nil, evalArgsAt, Option.some.injEq] at h
    subst h
    exact ⟨rfl, rfl⟩
  | e :: es, p :: ps, values, h => by
    simp only [List.map_cons, evalArgsAt] at h
    obtain ⟨v, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨rest, length⟩ := castedCheck_of_evalArgsAt hcs
    simp only [castedCheck, Bool.and_eq_true, decide_eq_true_eq, List.length_cons]
    exact ⟨⟨Scalar.cast_idempotent _ hc, rest⟩, by rw [length]⟩
  | [], _ :: _, _, h => by simp [evalArgsAt] at h
  | _ :: _, [], _, h => by simp [evalArgsAt] at h

/-- **A callee is `entered` on the values of a call.** A function whose parameter and variable
names are distinct and whose parameter types are scalar is `entered` on every list of values that
`evalArgsAt` gives at the types of its parameters (`castedCheck_of_evalArgsAt`). -/
theorem entered_of_evalArgsAt {composites : CompositeEnvironment} {callee : Clight.Function}
    {var : Clight.Ident → Clight.CType → Option Value} {known : List (Clight.Ident × Value)}
    {args : List Clight.Expr} {values : List Value}
    (nodup : ((callee.parameters ++ callee.variables).map Prod.fst).Nodup)
    (scalar : callee.parameters.all (fun parameter => scalarTypeBEq parameter.2 parameter.2) =
      true)
    (h : evalArgsAt composites var known args (callee.parameters.map Prod.snd) = some values) :
    entered composites callee values = true := by
  obtain ⟨casted, length⟩ := castedCheck_of_evalArgsAt h
  simp only [entered, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨nodup, scalar⟩, length⟩, casted⟩

end CallArguments

section CallValues

private theorem mem_of_nestedFrame? {composites function arguments reader x t value}
    (frame : nestedFrame? composites function arguments = some reader)
    (read : reader x t = some value) : value ∈ arguments := by
  unfold nestedFrame? at frame
  split at frame
  · cases frame; exact mem_of_parameterValue? read
  · split at frame
    · cases frame
      unfold declaredParameterValue? at read
      obtain ⟨entry, found, rfl⟩ := Option.map_eq_some_iff.mp read
      exact (List.of_mem_zip (List.mem_of_find?_eq_some found)).2
    · cases frame

/-- A value of `evalAt` from variables and temporaries that hold no pointer is no pointer
(`Scalar.nonPointer_of_unary`, `Scalar.nonPointer_of_binary`, `Scalar.nonPointer_of_cast`). -/
theorem nonPointer_of_evalAt {composites : CompositeEnvironment}
    {var : Clight.Ident → Clight.CType → Option Value} {known : List (Clight.Ident × Value)}
    (varNonPointer : ∀ x t u, var x t = some u → Scalar.nonPointer u = true)
    (knownNonPointer : ∀ p ∈ known, Scalar.nonPointer p.2 = true) :
    ∀ {e : Clight.Expr} {v : Value}, evalAt composites var known e = some v →
      Scalar.nonPointer v = true := by
  intro e
  induction e with
  | constInt | constFloat | constSingle | constLong =>
    intro v h; simp only [evalAt, Option.some.injEq] at h; subst h; rfl
  | «variable» x type => intro v h; exact varNonPointer x type v h
  | tempVariable x _ => intro v h; exact knownNonPointer _ (mem_of_lookup h)
  | unary operation value type ih =>
    intro v h
    simp only [evalAt, Option.bind_eq_some_iff] at h
    obtain ⟨u, -, h⟩ := h
    exact Scalar.nonPointer_of_unary _ _ h
  | binary operation left right type ihl ihr =>
    intro v h
    simp only [evalAt] at h
    split at h
    · next a b hl hr => exact Scalar.nonPointer_of_binary _ _ (ihl hl) (ihr hr) h
    · cases h
  | cast value type ih =>
    intro v h
    simp only [evalAt, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, h⟩ := h
    exact Scalar.nonPointer_of_cast _ _ (ih hu) h
  | dereference | addressOf | field | sizeOf | alignOf => intro v h; cases h

/-- The values of `evalArgsAt` from variables and temporaries that hold no pointer are no
pointer (`nonPointer_of_evalAt`, `Scalar.nonPointer_of_cast`). -/
theorem nonPointer_of_evalArgsAt {composites : CompositeEnvironment}
    {var : Clight.Ident → Clight.CType → Option Value} {known : List (Clight.Ident × Value)}
    (varNonPointer : ∀ x t u, var x t = some u → Scalar.nonPointer u = true)
    (knownNonPointer : ∀ p ∈ known, Scalar.nonPointer p.2 = true) :
    ∀ {args : List Clight.Expr} {types : List Clight.CType} {values : List Value},
      evalArgsAt composites var known args types = some values →
      ∀ u ∈ values, Scalar.nonPointer u = true
  | [], [], _, h => by
    simp only [evalArgsAt, Option.some.injEq] at h
    subst h
    intro _ member
    cases member
  | e :: es, t :: ts, values, h => by
    simp only [evalArgsAt] at h
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.1 h
    intro u member
    rcases List.mem_cons.1 member with rfl | member
    · exact Scalar.nonPointer_of_cast _ _ (nonPointer_of_evalAt varNonPointer knownNonPointer hv)
        hc
    · exact nonPointer_of_evalArgsAt varNonPointer knownNonPointer hcs u member
  | [], _ :: _, _, h => by simp [evalArgsAt] at h
  | _ :: _, [], _, h => by simp [evalArgsAt] at h

/-- **A value of `runStmt` is no pointer.** From variables and temporaries that hold no pointer,
a value of `runStmt` is no pointer: each value it reads or sets is one of `evalAt` or a cast of
one (`nonPointer_of_evalAt`), the parameter reader of a callee reads the values of `evalArgsAt`
(`nonPointer_of_evalArgsAt`), and a callee gives a value that is no pointer, by induction on the
fuel. -/
theorem nonPointer_of_runStmt {lookup : Clight.Ident → Option Clight.Function}
    {composites : CompositeEnvironment} :
    ∀ {fuel : Nat} {function : Clight.Function}
      {var : Clight.Ident → Clight.CType → Option Value} {known : List (Clight.Ident × Value)}
      {statement : Clight.Statement} {pending : List Clight.Statement} {w : Value},
      (∀ x t u, var x t = some u → Scalar.nonPointer u = true) →
      (∀ p ∈ known, Scalar.nonPointer p.2 = true) →
      runStmt lookup composites fuel function var known statement pending = some w →
      Scalar.nonPointer w = true := by
  intro fuel
  induction fuel with
  | zero => intro function var known statement pending w _ _ h; simp [runStmt] at h
  | succ fuel ih =>
    intro function var known statement pending w varNonPointer knownNonPointer h
    have evaluated := fun {e : Clight.Expr} {v : Value} =>
      @nonPointer_of_evalAt composites var known varNonPointer knownNonPointer e v
    simp only [runStmt] at h
    split at h
    · exact ih varNonPointer knownNonPointer h
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, h⟩ := h
      refine ih varNonPointer ?_ h
      intro p member
      rcases List.mem_cons.1 member with rfl | member
      · exact evaluated hu
      · exact knownNonPointer p member
    · split at h
      · next callee hl =>
        split at h
        · next hcheck =>
          simp only [Option.bind_eq_some_iff] at h
          obtain ⟨values, hargs, h⟩ := h
          split at h
          · next reader frame =>
            simp only [Option.bind_eq_some_iff] at h
            obtain ⟨v, hv, h⟩ := h
            have valuesNonPointer := nonPointer_of_evalArgsAt varNonPointer knownNonPointer hargs
            have calleeNonPointer := ih (fun x t u hu =>
                valuesNonPointer u (mem_of_nestedFrame? frame hu))
              (fun _ member => by cases member) hv
            refine ih varNonPointer ?_ h
            intro p member
            rcases List.mem_cons.1 member with rfl | member
            · exact calleeNonPointer
            · exact knownNonPointer p member
          · cases h
        · cases h
      · cases h
    · exact ih varNonPointer knownNonPointer h
    · exact ih varNonPointer knownNonPointer h
    · split at h
      · simp only [Option.bind_eq_some_iff] at h
        obtain ⟨u, hu, v, hv, h⟩ := h
        refine ih ?_ knownNonPointer h
        intro y s r hr
        simp only [setVariable] at hr
        split at hr
        · split at hr
          · cases hr; exact Scalar.nonPointer_of_cast _ _ (evaluated hu) hv
          · cases hr
        · exact varNonPointer y s r hr
      · cases h
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, decision, hdecision, h⟩ := h
      exact ih varNonPointer knownNonPointer h
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, argument, hargument, h⟩ := h
      exact ih varNonPointer knownNonPointer h
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, h⟩ := h
      exact Scalar.nonPointer_of_cast _ _ (evaluated hu) h
    · cases h

end CallValues

section CallProgress

open CertiLean.CompCert.V318.Concrete.Laws

/-- **The flow check with calls.** `flowCheck` with a call arm: at `result = identifier(args)`,
where `identifier` is a global (`.variable identifier type`) that `lookup` finds as an internal
function `callee`, it asks that `identifier` is one of `callees`, that `type` is the function type
of `callee`, that `identifier` names no parameter or variable of `function` (so the call reads the
global), that every argument `readsAssigned`, and that the statements after the call pass with
`result` assigned (the call returns to a `skip`, as a `setTemp` does). A call takes one more unit of
fuel than `statementSize` counts (`progressCheckCalls` gives the fuel `2 * statementSize`). With
no callee it is `flowCheck` (`flowCheckCalls_nil`). -/
def flowCheckCalls (lookup : Clight.Ident → Option Clight.Function)
    (callees : List Clight.Ident) (function : Clight.Function) :
    Nat → List Clight.Ident → List (Clight.Ident × Clight.CType) → Clight.Statement →
      List Clight.Statement → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, assigned, variables, statement, pending =>
    match statement, pending with
    | .skip, next :: rest =>
      flowCheckCalls lookup callees function fuel assigned variables next rest
    | .setTemp x value, _ =>
      readsAssigned assigned variables value &&
        flowCheckCalls lookup callees function fuel (x :: assigned) variables .skip pending
    | .call (some result) (.variable identifier type) args, _ =>
      match lookup identifier with
      | some callee =>
        decide (identifier ∈ callees) && decide (type = ClightSemantics.functionType callee) &&
          decide (identifier ∉ (function.parameters ++ function.variables).map Prod.fst) &&
          args.all (readsAssigned assigned variables) &&
          flowCheckCalls lookup callees function fuel (result :: assigned) variables .skip pending
      | none => false
    | .sequence first second, _ =>
      flowCheckCalls lookup callees function fuel assigned variables first (second :: pending)
    | .label _ body, _ =>
      flowCheckCalls lookup callees function fuel assigned variables body pending
    | .assign (.variable x t) value, _ =>
      decide ((x, t) ∈ function.parameters ++ function.variables) && scalarTypeBEq t t &&
        readsAssigned assigned variables value &&
        flowCheckCalls lookup callees function fuel assigned
          ((x, t) :: variables.filter fun p => decide (p.1 ≠ x)) .skip pending
    | .ifThenElse condition thenBranch elseBranch, _ =>
      readsAssigned assigned variables condition &&
        flowCheckCalls lookup callees function fuel assigned variables thenBranch pending &&
        flowCheckCalls lookup callees function fuel assigned variables elseBranch pending
    | .switch discriminant cases, _ =>
      readsAssigned assigned variables discriminant && hasDefault cases &&
        casesCheck (fun statement =>
          flowCheckCalls lookup callees function fuel assigned variables statement []) cases
    | .return (some value), _ => readsAssigned assigned variables value
    | _, _ => false

/-- With no callee, `flowCheckCalls` is `flowCheck`: its call arm fails, as every call of
`flowCheck` does. -/
theorem flowCheckCalls_nil {lookup : Clight.Ident → Option Clight.Function}
    {function : Clight.Function} :
    ∀ {fuel : Nat} {assigned : List Clight.Ident} {variables : List (Clight.Ident × Clight.CType)}
      {statement : Clight.Statement} {pending : List Clight.Statement},
      flowCheckCalls lookup [] function fuel assigned variables statement pending =
        flowCheck function fuel assigned variables statement pending
  | 0, _, _, _, _ => rfl
  | fuel + 1, assigned, variables, statement, pending => by
    have ih := @flowCheckCalls_nil lookup function fuel
    cases statement with
    | call result callee args =>
      cases result with
      | none => simp [flowCheckCalls, flowCheck]
      | some result =>
        cases callee
        case «variable» identifier type =>
          simp only [flowCheckCalls, flowCheck]
          split <;> simp
        all_goals simp [flowCheckCalls, flowCheck]
    | skip => cases pending <;> simp [flowCheckCalls, flowCheck, ih]
    | assign left value => cases left <;> simp [flowCheckCalls, flowCheck, ih]
    | «return» value => cases value <;> simp [flowCheckCalls, flowCheck]
    | _ => simp [flowCheckCalls, flowCheck, ih]

/-- The frame invariant along a run that `flowCheck` or `flowCheckCalls` follows (the premises of
`runStmt_of_steps`): `var` reads the frame memory (`FrameMemory`), holds a value at each variable
of `variables` and no pointer, and `known` holds no pointer and the values of `temps` at the
temporaries of `assigned`. -/
structure FlowState (program : CheckedProgram) 
    (runtime : Concrete.Runtime.Interface)
    (locals : LocalEnvironment (clightModel program runtime)) (initialMemory memory : Memory.State)
    (temps : TempEnvironment (clightModel program runtime))
    (var : Clight.Ident → Clight.CType → Option Value) (known : List (Clight.Ident × Value))
    (assigned : List Clight.Ident) (variables : List (Clight.Ident × Clight.CType)) : Prop where
  /-- `var` reads the frame memory. -/
  frame : FrameMemory program runtime locals initialMemory memory var
  /-- `var` holds a value at each variable of `variables`. -/
  variablesSome : ∀ p ∈ variables, (var p.1 p.2).isSome = true
  /-- `var` holds no pointer. -/
  varNonPointer : ∀ x t u, var x t = some u → Scalar.nonPointer u = true
  /-- `known` holds the values of `temps` at the temporaries of `assigned`. -/
  assignedKnown : ∀ x ∈ assigned, ∃ v, known.lookup x = some v ∧ temps x = some v
  /-- `known` holds no pointer. -/
  knownNonPointer : ∀ p ∈ known, Scalar.nonPointer p.2 = true

/-- **One step of the flow check.** In a frame of `function` entered by the Clight1 entry, let a
Clight step leave the state of `statement`, followed by `pending` and any continuation `base`,
where `flowCheckCalls` holds and `statement` is no call of a global, with `FlowState`. Either
`runStmt` gives a value at the fuel `1` (a `return e`), or the step reaches the state of a
statement `statement'` followed by `pending'` in the same frame, where `flowCheckCalls` holds at
one less fuel and `FlowState` holds, and a value of `runStmt` there at the fuel `n` is its value
from `statement` at `n + 1`: the arms of `runStmt_of_steps`, one step each, whose evaluations give
the values of the step (`evalAt_of_evalExpr`). -/
theorem runStmt_of_step {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {lookup : Clight.Ident → Option Clight.Function} {callees : List Clight.Ident}
    {function : Clight.Function}
    {arguments : List (clightModel program runtime).Value} {initialMemory bodyMemory : Memory.State}
    {locals : LocalEnvironment (clightModel program runtime)}
    {entryTemps : TempEnvironment (clightModel program runtime)}
    (entry : FunctionEntry1 (clightModel program runtime) (allocator program runtime) function
      arguments initialMemory locals entryTemps bodyMemory)
    {fuel : Nat} {statement : Clight.Statement} {pending : List Clight.Statement}
    {base : Continuation (clightModel program runtime)}
    {var : Clight.Ident → Clight.CType → Option Value} {known : List (Clight.Ident × Value)}
    {temps : TempEnvironment (clightModel program runtime)} {memory : Memory.State}
    {assigned : List Clight.Ident} {variables : List (Clight.Ident × Clight.CType)}
    {trace : (clightModel program runtime).Trace}
    {target : ClightSemantics.State (clightModel program runtime)}
    (hstep : Step (clightModel program runtime) (Clight1FunctionEntry program runtime)
      (.executing function statement (pendingContinuation pending base) locals temps memory)
      trace target)
    (hflow : flowCheckCalls lookup callees function (fuel + 1) assigned variables statement
      pending = true)
    (noCall : ∀ result identifier type args,
      statement ≠ .call (some result) (.variable identifier type) args)
    (state : FlowState program runtime locals initialMemory memory temps var known assigned
      variables) :
    (∃ w, runStmt lookup program.composites 1 function var known statement pending = some w) ∨
      ∃ statement' pending' base' var' known' temps' memory' assigned' variables',
        target = .executing function statement' (pendingContinuation pending' base') locals
          temps' memory' ∧
        flowCheckCalls lookup callees function fuel assigned' variables' statement' pending' =
          true ∧
        FlowState program runtime locals initialMemory memory' temps' var' known' assigned'
          variables' ∧
        ∀ {n w}, runStmt lookup program.composites n function var' known' statement' pending' =
            some w →
          runStmt lookup program.composites (n + 1) function var known statement pending =
            some w := by
  obtain ⟨frame, variablesSome, varNonPointer, assignedKnown, knownNonPointer⟩ := state
  have evaluated := fun {e : Clight.Expr} {v : (clightModel program runtime).Value} =>
    @evalAt_of_evalExpr program runtime var known locals temps memory assigned variables
      (frame.evalVar temps) variablesSome varNonPointer assignedKnown knownNonPointer e v
  cases statement with
  | skip =>
    cases pending with
    | nil => simp [flowCheckCalls] at hflow
    | cons next rest =>
      simp only [flowCheckCalls] at hflow
      simp only [pendingContinuation] at hstep
      cases hstep with
      | skipSequence =>
        exact .inr ⟨_, rest, base, var, known, temps, memory, assigned, variables, rfl, hflow,
          ⟨frame, variablesSome, varNonPointer, assignedKnown, knownNonPointer⟩,
          fun h => by simp only [runStmt]; exact h⟩
      | skipCall hcall => simp [Continuation.IsCall] at hcall
  | setTemp x value =>
    simp only [flowCheckCalls, Bool.and_eq_true] at hflow
    obtain ⟨hreads, hflow⟩ := hflow
    cases hstep with
    | setTemp heval =>
      obtain ⟨hv, hnp⟩ := evaluated hreads heval
      refine .inr ⟨.skip, pending, base, var, _, _, memory, x :: assigned, variables, rfl, hflow,
        ⟨frame, variablesSome, varNonPointer, assignedKnown_set assignedKnown x _, ?_⟩,
        fun h => by simp only [runStmt]; exact bind_eq_some_of hv h⟩
      intro p member
      rcases List.mem_cons.1 member with rfl | member
      · exact hnp
      · exact knownNonPointer p member
  | assign left value =>
    cases left
    case «variable» x t =>
      simp only [flowCheckCalls, Bool.and_eq_true, decide_eq_true_eq] at hflow
      obtain ⟨⟨⟨hmember, hscalar⟩, hreads⟩, hflow⟩ := hflow
      cases hstep with
      | assign hlvalue hrvalue hcast hassign =>
        obtain ⟨block, hlocal⟩ := FunctionEntry1.localLookup entry hmember
        cases hlvalue with
        | «local» hl =>
          rw [hlocal] at hl
          cases hl
          obtain ⟨hv, hnp⟩ := evaluated hreads hrvalue
          have hcast' := (Scalar.cast_eq_noValidPointer (Memory.scalarContext program.composites)
            memory hnp _ _).symm.trans hcast
          have byValueT := byValueType_of_scalarTypeBEq hscalar
          have casted := (byValueAssignment program runtime).castedAfterCast hcast
          refine .inr ⟨.skip, pending, base, _, known, temps, _, assigned, _, rfl, hflow,
            ⟨frame.assign entry hlocal byValueT casted hassign, ?_, ?_, assignedKnown,
              knownNonPointer⟩, fun h => ?_⟩
          · intro p member
            rcases List.mem_cons.1 member with rfl | member
            · simp [setVariable, hscalar]; rfl
            · obtain ⟨member, hne⟩ := List.mem_filter.1 member
              simp only [decide_eq_true_eq] at hne
              simp only [setVariable, hne, ↓reduceIte]
              exact variablesSome p member
          · intro y s u hu
            simp only [setVariable] at hu
            by_cases hyx : y = x
            · simp only [hyx, ↓reduceIte] at hu
              by_cases hts : scalarTypeBEq t s = true
              · simp only [hts, ↓reduceIte] at hu
                obtain rfl := Option.some.inj hu
                exact Scalar.nonPointer_of_cast (Memory.scalarContext program.composites)
                  memory hnp hcast
              · simp only [hts, ↓reduceIte, Bool.false_eq_true, reduceCtorEq] at hu
            · simp only [hyx, ↓reduceIte] at hu
              exact varNonPointer y s u hu
          · simp only [runStmt, hmember, hscalar, and_self, ↓reduceIte]
            exact bind_eq_some_of hv (bind_eq_some_of hcast' h)
        | «global» hl _ =>
          rw [hlocal] at hl
          cases hl
    all_goals simp [flowCheckCalls] at hflow
  | call result callee args =>
    cases result with
    | none => simp [flowCheckCalls] at hflow
    | some result =>
      cases callee
      case «variable» identifier type => exact absurd rfl (noCall result identifier type args)
      all_goals simp [flowCheckCalls] at hflow
  | builtin | loop | «break» | «continue» | goto => simp [flowCheckCalls] at hflow
  | «return» value =>
    cases value with
    | none => simp [flowCheckCalls] at hflow
    | some value =>
      simp only [flowCheckCalls] at hflow
      cases hstep with
      | returnSome heval hcast _ =>
        obtain ⟨hv, hnp⟩ := evaluated hflow heval
        have hcast' := (Scalar.cast_eq_noValidPointer (Memory.scalarContext program.composites)
          memory hnp _ _).symm.trans hcast
        exact .inl ⟨_, by simp only [runStmt]; exact bind_eq_some_of hv hcast'⟩
  | sequence first second =>
    simp only [flowCheckCalls] at hflow
    cases hstep with
    | sequence =>
      exact .inr ⟨first, second :: pending, base, var, known, temps, memory, assigned, variables,
        rfl, hflow, ⟨frame, variablesSome, varNonPointer, assignedKnown, knownNonPointer⟩,
        fun h => by simp only [runStmt]; exact h⟩
  | label name body =>
    simp only [flowCheckCalls] at hflow
    cases hstep with
    | label =>
      exact .inr ⟨body, pending, base, var, known, temps, memory, assigned, variables, rfl, hflow,
        ⟨frame, variablesSome, varNonPointer, assignedKnown, knownNonPointer⟩,
        fun h => by simp only [runStmt]; exact h⟩
  | ifThenElse condition thenBranch elseBranch =>
    simp only [flowCheckCalls, Bool.and_eq_true] at hflow
    obtain ⟨⟨hreads, hthen⟩, helse⟩ := hflow
    cases hstep with
    | ifThenElse heval hbool =>
      obtain ⟨hv, hnp⟩ := evaluated hreads heval
      have hbool' := (Scalar.boolValue_eq_noValidPointer
        (Memory.scalarContext program.composites) memory hnp _).symm.trans hbool
      exact .inr ⟨_, pending, base, var, known, temps, memory, assigned, variables, rfl,
        by split <;> assumption,
        ⟨frame, variablesSome, varNonPointer, assignedKnown, knownNonPointer⟩,
        fun h => by simp only [runStmt]; exact bind_eq_some_of hv (bind_eq_some_of hbool' h)⟩
  | switch discriminant cases =>
    simp only [flowCheckCalls, Bool.and_eq_true] at hflow
    obtain ⟨⟨hreads, hdefault⟩, hcases⟩ := hflow
    cases hstep with
    | switch heval hargument =>
      rename_i argument
      obtain ⟨hv, _⟩ := evaluated hreads heval
      exact .inr ⟨_, [], .switch (pendingContinuation pending base), var, known, temps, memory,
        assigned, variables, rfl, casesCheck_selectSwitch hcases hdefault argument,
        ⟨frame, variablesSome, varNonPointer, assignedKnown, knownNonPointer⟩,
        fun h => by simp only [runStmt]; exact bind_eq_some_of hv (bind_eq_some_of hargument h)⟩

/-- **The check of the bodies of the closure.** Every internal function of `callClosure` at the
identifier of `input` (found by `loweredFunction`) has distinct parameter and variable names,
scalar parameter types, and a body that passes `flowCheckCalls` over the closure from its
parameters at the fuel `2 * statementSize` of the body. A Boolean on the input; it runs no body. -/
noncomputable def bodiesCheck (input : Closing.Input) : Bool :=
  (callClosure input.program input.identifier).all fun identifier =>
    match loweredFunction input.evaluation.lowered.definitions identifier with
    | some callee =>
      decide (((callee.parameters ++ callee.variables).map Prod.fst).Nodup) &&
        callee.parameters.all (fun parameter => scalarTypeBEq parameter.2 parameter.2) &&
        flowCheckCalls (loweredFunction input.evaluation.lowered.definitions)
          (callClosure input.program input.identifier) callee (2 * statementSize callee.body) []
          callee.parameters callee.body []
    | none => true

/-- The checks of `bodiesCheck` at one function of the closure. -/
theorem calleeChecks_of_bodiesCheck {input : Closing.Input} (bodies : bodiesCheck input = true)
    {identifier : Clight.Ident} {callee : Clight.Function}
    (member : identifier ∈ callClosure input.program input.identifier)
    (found : loweredFunction input.evaluation.lowered.definitions identifier = some callee) :
    ((callee.parameters ++ callee.variables).map Prod.fst).Nodup ∧
      callee.parameters.all (fun parameter => scalarTypeBEq parameter.2 parameter.2) = true ∧
      flowCheckCalls (loweredFunction input.evaluation.lowered.definitions)
        (callClosure input.program input.identifier) callee (2 * statementSize callee.body) []
        callee.parameters callee.body [] = true := by
  have checked := List.all_eq_true.1 bodies identifier member
  simp only [found, Bool.and_eq_true, decide_eq_true_eq] at checked
  exact ⟨checked.1.1, checked.1.2, checked.2⟩

/-- **Progress at bodies with calls (every run that returns, step (c)).** Let `closedCheck` and
`bodiesCheck` hold at `input`. In a frame of a function entered by the Clight1 entry, let a Clight
run of at most `length` steps from the state of `statement`, followed by `pending` and any
continuation `base`, return `value` to `stop`. When `flowCheckCalls` over the closure holds there
and `FlowState` holds, `runStmt` gives a value at some fuel. By induction on `length`: a step at a
statement that is no call is one of `runStmt_of_step`; at a call `result = identifier(args)` the
run splits (`steps_callTarget_split`, `steps_internal_split`) into the entry of the callee on the
values of the arguments, which are those of `evalArgsAt` and no pointer, so the callee is
`entered` on them (`evalArgsAt_of_evalExprList`, `entered_of_evalArgsAt`), a shorter run of the
callee body, which passes `bodiesCheck`, from its frame (`entryFrame_of_entered`; the induction
hypothesis gives its value of `runStmt`), the return of the value that its `Computes` gives in a
memory that keeps the blocks of the frame (`callRun_sound`, `eq_of_steps_of_closedCheck`), and a
shorter run of the caller from its `skip` with `result` holding that value, no pointer
(`nonPointer_of_runStmt`; the induction hypothesis again). -/
theorem runStmt_of_steps_calls {input : Closing.Input} {runtime : Concrete.Runtime.Interface}
    (closed : closedCheck input = true) (bodies : bodiesCheck input = true) :
    ∀ (length : Nat) {function : Clight.Function} {arguments : List Value}
      {initialMemory bodyMemory : Memory.State}
      {locals : LocalEnvironment (clightModel input.program runtime)}
      {entryTemps : TempEnvironment (clightModel input.program runtime)},
      FunctionEntry1 (clightModel input.program runtime) (allocator input.program runtime)
        function arguments initialMemory locals entryTemps bodyMemory →
      ∀ {traces : List (clightModel input.program runtime).Trace} {value : Value}
        {finalMemory : Memory.State} {fuel : Nat} {statement : Clight.Statement}
        {pending : List Clight.Statement}
        {base : Continuation (clightModel input.program runtime)}
        {var : Clight.Ident → Clight.CType → Option Value} {known : List (Clight.Ident × Value)}
        {temps : TempEnvironment (clightModel input.program runtime)} {memory : Memory.State}
        {assigned : List Clight.Ident} {variables : List (Clight.Ident × Clight.CType)},
        traces.length ≤ length →
        Steps (clightModel input.program runtime) (Clight1FunctionEntry input.program runtime)
          (.executing function statement (pendingContinuation pending base) locals temps memory)
          traces (.returning value .stop finalMemory) →
        flowCheckCalls (loweredFunction input.evaluation.lowered.definitions)
          (callClosure input.program input.identifier) function fuel assigned variables statement
          pending = true →
        FlowState input.program runtime locals initialMemory memory temps var known assigned
          variables →
        ∃ n w, runStmt (loweredFunction input.evaluation.lowered.definitions)
          input.program.composites n function var known statement pending = some w := by
  have namesNodup := Program.Certificate.definitionNamesNodup input.programCertificate
  have lookup_mem : ∀ {identifier callee},
      loweredFunction input.evaluation.lowered.definitions identifier = some callee →
        (identifier, Clight.GlobDef.function (.internal callee)) ∈
          input.program.input.definitions := loweredFunction_mem
  intro length
  induction length with
  | zero =>
    intro _ _ _ _ _ _ _ traces _ _ _ _ _ _ _ _ _ _ _ _ hlength steps
    cases traces with
    | nil => cases steps
    | cons => simp at hlength
  | succ length ih =>
    intro function arguments initialMemory bodyMemory locals entryTemps entry traces value
      finalMemory fuel statement pending base var known temps memory assigned variables hlength
      steps hflow state
    cases fuel with
    | zero => simp [flowCheckCalls] at hflow
    | succ fuel =>
    by_cases hcall : ∃ result identifier type args,
        statement = .call (some result) (.variable identifier type) args
    · obtain ⟨result, identifier, type, args, rfl⟩ := hcall
      simp only [flowCheckCalls] at hflow
      split at hflow
      · next callee hl =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hflow
        obtain ⟨⟨⟨⟨hmember, rfl⟩, habsent⟩, hreads⟩, hflow⟩ := hflow
        have target : CallTarget input.program function identifier callee :=
          ⟨namesNodup, lookup_mem hl, habsent⟩
        obtain ⟨argumentTypes, resultType, convention, values, returned, returnedMemory, before,
          after, htype, hargs, hbefore, hafter, hlength₁, hlength₂⟩ :=
          steps_callTarget_split target (FunctionEntry1.localAbsent entry target.absent) steps
        have htypes : argumentTypes = callee.parameters.map Prod.snd := by
          simp only [fundefType, functionType, Clight.CType.function.injEq] at htype
          exact htype.1.symm
        subst htypes
        obtain ⟨hvalues, valuesNonPointer⟩ := evalArgsAt_of_evalExprList
          (state.frame.evalVar temps) state.variablesSome state.varNonPointer state.assignedKnown
          state.knownNonPointer hreads hargs
        obtain ⟨nodup, scalar, calleeFlow⟩ := calleeChecks_of_bodiesCheck bodies hmember hl
        have hentered := entered_of_evalArgsAt nodup scalar hvalues
        obtain ⟨_, _, _, rest, calleeEntry, calleeBody, hrest⟩ := steps_internal_split hbefore
        replace calleeEntry : FunctionEntry1 (clightModel input.program runtime)
            (allocator input.program runtime) callee values memory _ _ _ := calleeEntry
        obtain ⟨calleeFrame, calleeSome, calleeNonPointer⟩ :=
          entryFrame_of_entered calleeEntry hentered valuesNonPointer
        obtain ⟨n₁, v, hv⟩ := ih calleeEntry (pending := []) (base := .stop) (known := [])
          (assigned := []) (by omega) calleeBody calleeFlow
          ⟨calleeFrame, calleeSome, calleeNonPointer, (fun _ member => by cases member),
            (fun _ member => by cases member)⟩
        have computes : Computes input.program runtime callee values v :=
          callRun_sound lookup_mem namesNodup (fuel := n₁)
            (by unfold callRun; rw [ite_eq_left hentered]; exact hv)
        have found : input.program.input.definitions.lookup identifier =
            some (.function (.internal callee)) := by
          obtain ⟨front, back, split⟩ := List.append_of_mem (lookup_mem hl)
          refine List.lookup_eq_some_iff.2 ⟨front, back, split, fun p member => ?_⟩
          have distinct : (input.program.input.definitions.map Prod.fst).Nodup := namesNodup
          rw [split, List.map_append, List.map_cons, List.nodup_append] at distinct
          exact bne_iff_ne.2 fun same => distinct.2.2 _ (List.mem_map_of_mem member) _
            List.mem_cons_self same.symm
        obtain ⟨rfl, preserves⟩ :=
          eq_of_steps_of_closedCheck closed ⟨identifier, hmember, found⟩ computes hbefore
        obtain ⟨n₂, w, hw⟩ := ih entry (known := (result, v) :: known)
          (assigned := result :: assigned) (by omega) hafter hflow
          ⟨state.frame.preserved preserves, state.variablesSome, state.varNonPointer,
            assignedKnown_set state.assignedKnown result v, by
              intro p member
              rcases List.mem_cons.1 member with rfl | member
              · exact nonPointer_of_runStmt calleeNonPointer (fun _ member => by cases member) hv
              · exact state.knownNonPointer p member⟩
        refine ⟨max n₁ n₂ + 1, w, ?_⟩
        simp only [runStmt, hl]
        rw [ite_eq_left ⟨trivial, habsent⟩]
        refine bind_eq_some_of hvalues ?_
        rw [nestedFrame?_of_entered hentered]
        exact bind_eq_some_of (runStmt_mono (Nat.le_max_left _ _) hv)
          (runStmt_mono (Nat.le_max_right _ _) hw)
      · simp at hflow
    · cases steps with
      | cons hstep htail =>
        rcases runStmt_of_step entry hstep hflow (fun r g t a h => hcall ⟨r, g, t, a, h⟩)
            state with
          ⟨w, h⟩ | ⟨_, _, _, _, _, _, _, _, _, rfl, hflow, state, lift⟩
        · exact ⟨1, w, h⟩
        · obtain ⟨n, w, h⟩ := ih entry (by simpa using hlength) htail hflow state
          exact ⟨n + 1, w, lift h⟩

end CallProgress

section CallCorollaries

open CertiLean.CompCert.V318.Concrete.Laws

/-- **`callRun` gives a value at a run that returns, with calls.** When `closedCheck` and
`bodiesCheck` hold at `input`, `function` is `entered` on `values`, which hold no pointer,
`flowCheckCalls` over the closure holds at its body from its parameters, and the call of
`function` on `values` from `stop` returns, `callRun` gives a value at some fuel
(`runStmt_of_steps_calls` at the run of the body from the frame of `entryFrame_of_entered`). -/
theorem callRun_of_steps_calls {input : Closing.Input} {runtime : Concrete.Runtime.Interface}
    (closed : closedCheck input = true) (bodies : bodiesCheck input = true)
    {function : Clight.Function} {values : List Value} {memory finalMemory : Memory.State}
    {fuel : Nat} {traces : List (clightModel input.program runtime).Trace} {value : Value}
    (hentered : entered input.program.composites function values = true)
    (valuesNonPointer : ∀ u ∈ values, Scalar.nonPointer u = true)
    (flowed : flowCheckCalls (loweredFunction input.evaluation.lowered.definitions)
      (callClosure input.program input.identifier) function fuel [] function.parameters
      function.body [] = true)
    (steps : Steps (clightModel input.program runtime) (Clight1FunctionEntry input.program runtime)
      (.calling (.internal function) values .stop memory) traces
      (.returning value .stop finalMemory)) :
    ∃ n w, callRun (loweredFunction input.evaluation.lowered.definitions)
      input.program.composites n function values = some w := by
  obtain ⟨_, _, _, rest, entry, body, -⟩ := steps_internal_split steps
  replace entry : FunctionEntry1 (clightModel input.program runtime)
      (allocator input.program runtime) function values memory _ _ _ := entry
  obtain ⟨frame, variablesSome, varNonPointer⟩ :=
    entryFrame_of_entered entry hentered valuesNonPointer
  obtain ⟨n, w, h⟩ := runStmt_of_steps_calls closed bodies rest.length entry (pending := [])
    (base := .stop) (known := []) (assigned := []) (Nat.le_refl _) body flowed
    ⟨frame, variablesSome, varNonPointer, (fun _ member => by cases member),
      (fun _ member => by cases member)⟩
  exact ⟨n, w, by unfold callRun; rw [ite_eq_left hentered]; exact h⟩

/-- **The progress check with calls.** The function of `input` is `entered` on the Clight values
of `arguments`, its body passes `flowCheckCalls` over the closure from its parameters at the fuel
`2 * statementSize` of the body, and `bodiesCheck` holds at `input`. A Boolean on the input; it
runs no body. -/
noncomputable def progressCheckCalls (input : Closing.Input)
    (arguments : List CertiLean.Runtime.Scalar) : Bool :=
  entered input.program.composites input.function (arguments.map scalarValue) &&
    flowCheckCalls (loweredFunction input.evaluation.lowered.definitions)
      (callClosure input.program input.identifier) input.function
      (2 * statementSize input.function.body) [] input.function.parameters input.function.body [] &&
    bodiesCheck input

/-- **`callRun` gives a value where the call returns, with calls (progress).** When `closedCheck`
and `progressCheckCalls` hold at `input` and the call of its function on `arguments` returns
`result` at some runtime interface (`ReturnsAt`), `callRun` gives a value at some fuel
(`callRun_of_steps_calls` at the run from `stop`). -/
theorem callRun_of_returnsAt_calls {input : Closing.Input} {runtime : Concrete.Runtime.Interface}
    {arguments : List CertiLean.Runtime.Scalar} {result : CertiLean.Runtime.Scalar}
    (closed : closedCheck input = true) (progressed : progressCheckCalls input arguments = true)
    (returns : ReturnsAt input.program runtime input.function arguments result) :
    ∃ n w, callRun (loweredFunction input.evaluation.lowered.definitions)
      input.program.composites n input.function (arguments.map scalarValue) = some w := by
  simp only [progressCheckCalls, Bool.and_eq_true] at progressed
  obtain ⟨⟨hentered, flowed⟩, bodies⟩ := progressed
  obtain ⟨_, _, steps⟩ := returns Memory.empty .stop
  refine callRun_of_steps_calls closed bodies hentered (fun u member => ?_) flowed steps
  obtain ⟨scalar, _, rfl⟩ := List.mem_map.1 member
  exact nonPointer_scalarValue scalar

/-- **`EntryCheck.check`, the closure check and the progress check give `check` at some fuel.**
The `isSome` premise of `check_of_entryCheck_of_closedCheck` discharged: the call returns
`result` (`EntryCheck.of_check`, at either route of the certificate), so `callRun` gives a value
at some fuel
(`callRun_of_returnsAt_calls`), at which `check_of_entryCheck_of_closedCheck` applies. -/
theorem check_of_entryCheck_of_progressCheckCalls {input : Clight.ProgramInput}
    {callee entry : Clight.Ident} {function : Clight.Function}
    {arguments : List CertiLean.Runtime.Scalar} {result : CertiLean.Runtime.Scalar}
    {word : UInt32} {certificate : EntryCheck.Certificate} {closingInput : Closing.Input}
    (computed : certificate.input? = some closingInput)
    (checked : EntryCheck.check input callee entry function arguments result word certificate =
      true)
    (closed : closedCheck closingInput = true)
    (progressed : progressCheckCalls closingInput arguments = true) :
    ∃ fuel, check input callee entry function arguments result word (certificate.toCalls fuel) =
      true := by
  obtain ⟨fuel, _, ran⟩ := callRun_of_returnsAt_calls closed progressed
    (returns_iff_forall_returnsAt.1 (EntryCheck.of_check computed checked).1
      Runtime.Interface.empty)
  exact ⟨fuel, check_of_entryCheck_of_closedCheck computed checked closed (by rw [ran]; rfl)⟩

/-- **Soundness from `EntryCheck.check`, the closure check and the progress check.**
`check_sound` at the certificate `certificate.toCalls fuel` of
`check_of_entryCheck_of_progressCheckCalls`: no premise about a run of `callRun`. -/
theorem check_sound_of_progressCheckCalls {input : Clight.ProgramInput}
    {callee entry temp : Clight.Ident} {function : Clight.Function}
    {arguments : List CertiLean.Runtime.Scalar} {result : CertiLean.Runtime.Scalar}
    {word : UInt32} {certificate : EntryCheck.Certificate} {closingInput : Closing.Input}
    (computed : certificate.input? = some closingInput)
    (checked : EntryCheck.check input callee entry function arguments result word certificate =
      true)
    (closed : closedCheck closingInput = true)
    (progressed : progressCheckCalls closingInput arguments = true) :
    ∀ program : CheckedProgram,
      program.input = zeroParameterProgram input entry (callEntry callee temp function arguments) →
      ∀ (runtime : Concrete.Runtime.Interface)
        (state : ClightSemantics.State (clightModel program runtime)),
        ClightSemantics.InitialState (clightModel program runtime) program.input state →
        RunsToFinal program runtime state word := by
  obtain ⟨_, checked⟩ := check_of_entryCheck_of_progressCheckCalls computed checked closed
    progressed
  exact check_sound checked

end CallCorollaries

end CertiLean.EndToEnd.EntryCheck.Calls
