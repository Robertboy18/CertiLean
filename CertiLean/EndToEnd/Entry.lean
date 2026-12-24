/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Program.ZeroParameterMain
import CertiLean.CompCert.V318.Concrete.Link
import CertiLean.Source.ClaimExternal

/-!
# The `int (void)` entry that calls one function, run from every initial state

`entryProgram program entry function` is the checked program `program` with the internal
function `function` APPENDED under the identifier `entry` and made its `main`
(`EntryPointClight.zeroParameterProgram`), with the composite environment of `program`.

`entryProgram_runs`: let `callee` name the internal function `function` of `program` (the names
of `program` distinct), `entry` name no definition of `program`, and `arguments` be scalars of
the parameter types of `function`, whose return type is an integer type. If the call of
`function` on `arguments` returns the scalar `result` whose Clight value is the 32-bit integer
`word` (`EndToEnd.Returns`), then for every runtime interface, every initial state of
`entryProgram program entry (callEntry callee temp function arguments)` (the call of its `main`)
runs to the final state with result `word` (`RunsToFinal`). The entry evaluates the constants
of `arguments`, calls `callee`, and returns the result (`EntryPointClight.callEntry`).
`entryProgram_runs_atCalls_of_cast` is the run at one runtime interface from
`EndToEnd.ReturnsAtCalls` at it (the call returns to every call continuation, which a scalar
`f.certified.total` gives, `ReturnsAtCalls.of_totalCorrect`, and `EndToEnd.ReturnsAt` by
`ReturnsAt.atCalls`), at every return type at which the cast of the Clight value of `result` to
`int` is the 32-bit word `word`: the 32-bit value of `result` at an integer type, the low 32 bits
of the 64-bit value of `result` at a `long` type (its high 32 bits not stated).
`entryProgram_runs_atCalls` is it at an integer return type, and `entryProgram_runs` is that at
every runtime interface.

`entryProgram_runs_on` is the run of the entry `callEntryOn callee temp function arguments
result` that evaluates the argument EXPRESSIONS `arguments` (to the Clight values `values` at
the parameter types of `function`, in every state) and returns the expression `result`;
`entryProgram_runs_atCalls_of_cast` is it at the constants of scalars and the temporary `temp`
(`callEntry`), `entryProgram_runs_with` (Runtime/FieldEntry.lean) at the constants of scalars.

The entry is appended, so every definition of `program` keeps its block and the renumbering of
`Concrete/Relocate.lean` is the identity (`Concrete.StepRelocation.ofAppend`, here, at every
program and appended definition); the run of the call in `program` moves to the entry program
along it (`StepRelocation.finalState_of_steps`).
-/

namespace CertiLean.CompCert.V318.Concrete

open ClightSemantics

/-- **Appending a definition is the identity renumbering.** If `program'` is `program` with one
definition appended under a name no definition of `program` has (the same public names and the
same composite environment), every symbol and every function of `program` keeps its block in
`program'`, the appended definition taking the next block; so `id` is a step relocation between
the function entries of the two programs, at every runtime interface (an external call is
related to itself). -/
theorem StepRelocation.ofAppend {program program' : CheckedProgram} {runtime : Runtime.Interface}
    {definition : Clight.Ident × Clight.GlobDef}
    (composites : program'.composites = program.composites)
    (publicNames : program'.input.publicNames = program.input.publicNames)
    (definitions : program'.input.definitions = program.input.definitions ++ [definition])
    (fresh : definition.1 ∉ program.input.definitions.map Prod.fst) :
    StepRelocation id program program' runtime
      (functionEntry1 (clightModel program runtime) (allocator program runtime))
      (functionEntry1 (clightModel program' runtime) (allocator program' runtime)) := by
  have appended : Global.ofProgram program'.input = (Global.ofProgram program.input).add definition := by
    unfold Global.ofProgram Global.ofDefinitions
    rw [publicNames, definitions, List.foldl_append]
    rfl
  refine StepRelocation.ofFunctionEntry1 composites
    (fun identifier block found => ?_) (fun block function found => ?_)
    (fun external arguments _ trace result memory' _ calling relocates => ?_)
  · have named : identifier ∈ program.input.definitions.map Prod.fst :=
      Global.foldl_findSymbol_some_implies_name_mem _ _ identifier block rfl found
    have different : identifier ≠ definition.1 := fun same => fresh (same ▸ named)
    rw [appended, Global.add_findSymbol_of_ne _ _ _ different]
    exact found
  · have below : Global.DefinitionsBelowFrontier (Global.ofProgram program.input) :=
      (Global.DefinitionsBelowFrontier.empty _).foldl program.input.definitions
    cases defined : (Global.ofProgram program.input).findDefinition block with
    | none =>
        simp [Global.Environment.findFunctionPointer, defined] at found
    | some stored =>
        have different : block ≠ (Global.ofProgram program.input).nextBlock := fun same => by
          have lt := below block stored defined
          rw [same] at lt
          omega
        show (Global.ofProgram program'.input).findFunctionPointer block = some function
        unfold Global.Environment.findFunctionPointer
        rw [appended, Global.add_findDefinition_of_ne _ _ _ different]
        exact found
  · obtain rfl := relocates.eq_of_id
    refine ⟨memory', ?_, Memory.State.Relocates.refl memory'⟩
    rw [Value.relocate_id]
    exact (congrArg (fun values => runtime.externalCall external values _ trace result memory')
      (Value.map_relocate_id arguments)).mpr calling

/-- A run from the call of a function with no arguments and the empty continuation to the return
of an integer to the empty continuation moves along an identity step relocation to a run from the
same call that ends in a final state (`ClightSemantics.FinalState`) with that integer. -/
theorem StepRelocation.finalState_of_steps {program program' : CheckedProgram}
    {runtime : Runtime.Interface}
    {functionEntry : FunctionEntry (clightModel program runtime)}
    {functionEntry' : FunctionEntry (clightModel program' runtime)}
    (relocation : StepRelocation id program program' runtime functionEntry functionEntry')
    {function : Clight.Fundef} {memory finalMemory : Memory.State} {result : UInt32}
    {traces : List (clightModel program runtime).Trace}
    (run : Steps (clightModel program runtime) functionEntry
      (.calling function [] .stop memory) traces (.returning (.int result) .stop finalMemory)) :
    ∃ traces' final,
      Steps (clightModel program' runtime) functionEntry'
        (.calling function [] .stop memory) traces' final ∧
      FinalState (clightModel program' runtime) final result := by
  have related :
      StateRelocation id program program' runtime (.calling function [] .stop memory)
        (.calling function [] .stop memory) :=
    .calling function [] .stop (Memory.State.Relocates.refl memory)
  obtain ⟨target, steps, related⟩ := relocation.steps related run
  cases related with
  | returning value rest relocates =>
      cases rest
      obtain rfl := relocates.eq_of_id
      exact ⟨traces, _, steps, .main result _⟩

end CertiLean.CompCert.V318.Concrete

namespace CertiLean.EndToEnd

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.EntryPointClight

/-- The global environment of `zeroParameterProgram input identifier function` is that of
`input` with the entry added at its next block. -/
theorem ofProgram_zeroParameterProgram (input : Clight.ProgramInput) (identifier : Clight.Ident)
    (function : Clight.Function) :
    Global.ofProgram (zeroParameterProgram input identifier function) =
      (Global.ofProgram input).add (identifier, .function (.internal function)) :=
  List.foldl_append ..

/-- The checked program `program` with `function` appended at `identifier` as its `main`, with
the composite environment of `program`. -/
def entryProgram (program : CheckedProgram) (identifier : Clight.Ident)
    (function : Clight.Function) : CheckedProgram where
  input := zeroParameterProgram program.input identifier function
  composites := program.composites
  compositeCheck := program.compositeCheck

/-- An initial state calls the appended entry on no arguments in the extended program's initial
memory. No freshness assumption is needed to identify the entry itself. -/
theorem entryProgram_initial_iff {program : CheckedProgram} {entry : Clight.Ident}
    {function : Clight.Function} {runtime : Concrete.Runtime.Interface}
    {state : ClightSemantics.State (clightModel (entryProgram program entry function) runtime)} :
    ClightSemantics.InitialState (clightModel (entryProgram program entry function) runtime)
      (entryProgram program entry function).input state ↔
    ∃ memory, Global.initialMemory (entryProgram program entry function).input = some memory ∧
      ClightSemantics.functionType function = .function [] (.int .i32 .signed Clight.noAttr)
        Clight.defaultCallingConvention ∧ state = .calling (.internal function) [] .stop memory := by
  let model := clightModel (entryProgram program entry function) runtime
  let block := (Global.ofProgram program.input).nextBlock
  have appended := ofProgram_zeroParameterProgram program.input entry function
  have symbol : model.findSymbol (entryProgram program entry function).input.main = some block := by
    change (Global.ofProgram (zeroParameterProgram program.input entry function)).findSymbol entry = _
    rw [appended, Global.add_findSymbol_self]
  have found : model.findFunctionPointer block = some (.internal function) := by
    change (Global.ofProgram (zeroParameterProgram program.input entry function)).findFunctionPointer block = _
    unfold Global.Environment.findFunctionPointer
    rw [appended, Global.add_findDefinition_self]
  constructor
  · intro initial
    cases initial with
    | main initialized resolved called typed =>
      cases Option.some.inj (symbol.symm.trans resolved)
      cases Option.some.inj (found.symm.trans called)
      exact ⟨_, initialized, typed, rfl⟩
  · rintro ⟨memory, initialized, typed, rfl⟩
    exact .main initialized symbol found typed

/-- **A run to a final state.** From the state `state` of the concrete Clight model of `program`
at the runtime interface `runtime`, the Clight steps at `Clight1FunctionEntry` reach a final
state (`ClightSemantics.FinalState`) with result `word`. The traces of the run are not stated.
It is the conclusion of `EntryRuns` (the entry theorems) at every initial state of the entry
program. -/
def RunsToFinal (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (state : ClightSemantics.State (clightModel program runtime)) (word : UInt32) : Prop :=
  ∃ traces final,
    ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
      state traces final ∧
    ClightSemantics.FinalState (clightModel program runtime) final word

/-- **Every initial state of the entry program runs to `word`.** Every initial state of
`entryProgram program entry (callEntry callee temp function arguments)` at the runtime interface
`runtime` (`ClightSemantics.InitialState`: the call of its `main`, the entry, with no arguments
and the empty continuation, at the initial memory of the program) reaches, by the Clight steps
of the concrete model at `Clight1FunctionEntry`, a final state with result `word`
(`RunsToFinal`). It is the conclusion of `entryProgram_runs_atCalls_of_cast`,
`entryProgram_runs_atCalls` and `entryProgram_runs`. -/
def EntryRuns (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (callee entry temp : Clight.Ident) (function : Clight.Function)
    (arguments : List CertiLean.Runtime.Scalar) (word : UInt32) : Prop :=
  ∀ state : ClightSemantics.State
      (clightModel (entryProgram program entry (callEntry callee temp function arguments))
        runtime),
    ClightSemantics.InitialState
      (clightModel (entryProgram program entry (callEntry callee temp function arguments))
        runtime)
      (entryProgram program entry (callEntry callee temp function arguments)).input state →
    RunsToFinal (entryProgram program entry (callEntry callee temp function arguments)) runtime
      state word

/-- The Clight value of every scalar is canonical for its Clight type `scalarCType`. -/
theorem scalarValue_canonical (scalar : CertiLean.Runtime.Scalar) :
    Scalar.CanonicalFor (scalarCType scalar) (scalarValue scalar) := by
  cases scalar <;>
    simp [Scalar.CanonicalFor, Word32.cast, Word32.ofBits, FixedWidth.zeroExtend, scalarCType,
      scalarValue, ScalarClight.uint8Type, ScalarClight.uint16Type, ScalarClight.uint32Type,
      ScalarClight.uint64Type, ScalarClight.float64Type, ScalarClight.float32Type]

/-- The constants of a list of scalars evaluate, at their Clight types, to the Clight values of
the scalars, in every state of the concrete model. -/
theorem evalExprList_scalarConstant {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface}
    (locals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (temps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (memory : Memory.State) (arguments : List CertiLean.Runtime.Scalar) :
    ClightSemantics.EvalExprList (clightModel program runtime) locals temps memory
      (arguments.map scalarConstant) (arguments.map scalarCType) (arguments.map scalarValue) := by
  induction arguments with
  | nil => exact .nil
  | cons scalar rest inductionHypothesis =>
      have cast := Scalar.cast_canonical (memory := memory) (Memory.scalarContext program.composites)
        (scalarValue_canonical scalar)
      cases scalar
      · exact .cons .constInt cast inductionHypothesis
      · exact .cons .constInt cast inductionHypothesis
      · exact .cons .constInt cast inductionHypothesis
      · exact .cons .constLong cast inductionHypothesis
      · exact .cons .constLong cast inductionHypothesis
      · exact .cons .constFloat cast inductionHypothesis
      · exact .cons .constSingle cast inductionHypothesis

/-- The `int (void)` entry that evaluates the expressions `arguments` (at the parameter types of
`function`), calls `callee` (of the type of `function`) into the temporary `temp` and returns
`result`. `callEntry callee temp function arguments` is it at the constants `scalarConstant` of
the scalars `arguments` and the temporary `temp`, by definition. -/
def callEntryOn (callee temp : Clight.Ident) (function : Clight.Function)
    (arguments : List Clight.Expr) (result : Clight.Expr) : Clight.Function where
  returnType := .int .i32 .signed Clight.noAttr
  callingConvention := Clight.defaultCallingConvention
  parameters := []
  variables := []
  temporaries := [(temp, function.returnType)]
  body :=
    .sequence
      (.sequence .skip
        (.call (some temp) (.variable callee (ClightSemantics.functionType function)) arguments))
      (.sequence .skip (.return (some result)))

/-- The wrapper calls the named function after five silent steps. It does not allocate memory
or require the callee to return. The saved frame contains the wrapper's remaining `return`. -/
theorem callEntryOn_calls {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {callee temp : Clight.Ident} {function : Clight.Function} {arguments : List Clight.Expr}
    {values : List Concrete.Value} (result : Clight.Expr)
    (evaluated : ∀ locals temps memory,
      ClightSemantics.EvalExprList (clightModel program runtime) locals temps memory arguments
        (function.parameters.map Prod.snd) values)
    (member : (callee, .function (.internal function)) ∈ program.input.definitions)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (memory : Memory.State) (base : ClightSemantics.Continuation (clightModel program runtime)) :
    let model := clightModel program runtime
    let wrapper := callEntryOn callee temp function arguments result
    let locals := ClightSemantics.emptyLocalEnvironment model
    let temps := ClightSemantics.createUndefinedTemps model wrapper.temporaries
    ClightSemantics.Steps model (Clight1FunctionEntry program runtime)
      (.calling (.internal wrapper) [] base memory) (List.replicate 5 runtime.emptyTrace)
      (.calling (.internal function) values (.call (some temp) wrapper locals temps
        (.sequence (.sequence .skip (.return (some result))) base)) memory) := by
  obtain ⟨block, symbol, definition⟩ : ∃ block,
      (Global.ofProgram program.input).findSymbol callee = some block ∧
      (Global.ofProgram program.input).findDefinition block = some (.function (.internal function)) :=
    Global.ofDefinitions_member_resolution _ _ namesNodup _ _ member
  have found : (Global.ofProgram program.input).findFunction (.pointer block Offset.zero) =
      some (.internal function) := by
    simp [Global.Environment.findFunction, Global.Environment.findFunctionPointer, definition]
  let wrapper := callEntryOn callee temp function arguments result
  have entering : Clight1FunctionEntry program runtime wrapper [] memory
      (ClightSemantics.emptyLocalEnvironment _) (ClightSemantics.createUndefinedTemps _ wrapper.temporaries)
      memory := .intro memory (by simp [wrapper, callEntryOn]) (.nil _ _) (.nil _) rfl
  exact .cons (.internalFunction entering) (.cons .sequence (.cons .sequence (.cons .skipSequence
    (.cons (.call rfl (.lvalue (.global rfl symbol) rfl) (evaluated _ _ _) found rfl) (.refl _)))))

/-- **The entry that calls a function on argument expressions and returns an expression runs from
every initial state to its result.** Let `callee` name the internal function `function` in the
definitions of `program`, whose names are distinct, and `entry` name none of them. Let the
expressions `arguments` evaluate, at the parameter types of `function`, to the Clight values
`values` in every state (`evaluated`: constants, for example `evalExprList_scalarConstant`). If
the call of `function` on `values` at the runtime interface `runtime` returns, from every memory
and every call continuation, a value `value` at which `result` evaluates (in the entry's frame:
no locals, `temp` holding `value`, the final memory of the call) to a value whose conversion to
`int` is the word `word`, then every initial state of
`entryProgram program entry (callEntryOn callee temp function arguments result)` at `runtime`
runs by the Clight steps of the concrete model at `Clight1FunctionEntry` to a final state with
result `word` (`RunsToFinal`). The entry's own steps call no external function; the traces are
not stated. `entryProgram_runs_atCalls_of_cast` is it at the constants of scalars and the
temporary, `entryProgram_runs_with` (Runtime/FieldEntry.lean) at the constants of scalars. -/
theorem entryProgram_runs_on {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface}
    {callee entry temp : Clight.Ident}
    {function : Clight.Function} {arguments : List Clight.Expr} {values : List Concrete.Value}
    {result : Clight.Expr} {word : UInt32}
    (evaluated : ∀ locals temps memory,
      ClightSemantics.EvalExprList (clightModel program runtime) locals temps memory arguments
        (function.parameters.map Prod.snd) values)
    (returns : ∀ (initialMemory : Memory.State)
      (continuation : ClightSemantics.Continuation (clightModel program runtime)),
      continuation.IsCall →
        ∃ traces finalMemory value,
          ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
            (.calling (.internal function) values continuation initialMemory)
            traces (.returning value continuation.callContinuation finalMemory) ∧
          ∀ temps : ClightSemantics.TempEnvironment (clightModel program runtime),
            temps temp = some value →
            ∃ resultValue,
              ClightSemantics.EvalExpr (clightModel program runtime)
                (ClightSemantics.emptyLocalEnvironment (clightModel program runtime)) temps
                finalMemory result resultValue ∧
              (clightModel program runtime).cast resultValue result.typeOf
                (.int .i32 .signed Clight.noAttr) finalMemory = some (.int word))
    (member : (callee, .function (.internal function)) ∈ program.input.definitions)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (fresh : entry ∉ program.input.definitions.map Prod.fst)
    (state : ClightSemantics.State
      (clightModel (entryProgram program entry (callEntryOn callee temp function arguments
        result)) runtime))
    (initial : ClightSemantics.InitialState
      (clightModel (entryProgram program entry (callEntryOn callee temp function arguments
        result)) runtime)
      (entryProgram program entry (callEntryOn callee temp function arguments result)).input
      state) :
    RunsToFinal (entryProgram program entry (callEntryOn callee temp function arguments result))
      runtime state word := by
  let entryFunction := callEntryOn callee temp function arguments result
  obtain ⟨memory, _, _, rfl⟩ := entryProgram_initial_iff.mp initial
  let model := clightModel program runtime
  let locals : ClightSemantics.LocalEnvironment model := ClightSemantics.emptyLocalEnvironment model
  let temps : ClightSemantics.TempEnvironment model :=
    ClightSemantics.createUndefinedTemps model entryFunction.temporaries
  let rest : ClightSemantics.Continuation model :=
    .sequence (.sequence .skip (.return (some result))) .stop
  obtain ⟨traces, finalMemory, value, run, evaluates⟩ :=
    returns memory (.call (some temp) entryFunction locals temps rest) trivial
  have lookup : (temps.set temp value) temp = some value := by
    simp only [ClightSemantics.TempEnvironment.set, ite_true]
  obtain ⟨resultValue, evaluation, converted⟩ := evaluates (temps.set temp value) lookup
  have calleeRun : ClightSemantics.Steps model (Clight1FunctionEntry program runtime)
      (.calling (.internal function) values (.call (some temp) entryFunction locals temps rest) memory)
      (traces ++ [model.emptyTrace])
      (.executing entryFunction .skip rest locals (temps.set temp value) finalMemory) :=
    run.trans (.single .returnState)
  have body : ClightSemantics.Steps model (Clight1FunctionEntry program runtime)
      (.calling (.internal entryFunction) [] .stop memory) _
      (.returning (.int word) .stop finalMemory) :=
    (callEntryOn_calls result evaluated member namesNodup memory .stop).trans
      (calleeRun.trans (.cons .skipSequence
        (ClightSemantics.Steps.sequence_skip_return_some entryFunction result .stop locals
          (temps.set temp value) finalMemory finalMemory resultValue (.int word) evaluation converted rfl)))
  exact StepRelocation.finalState_of_steps
    (StepRelocation.ofAppend (program := program) (program' := entryProgram program entry entryFunction)
      (runtime := runtime) (definition := (entry, .function (.internal entryFunction))) rfl rfl rfl fresh) body

/-- **The entry that calls a function runs from every initial state to the 32-bit word that the
entry's `return` casts from the call's scalar `result` (the low 32 bits of a 64-bit `result`),
from a call that returns to call continuations at one
runtime interface.**

Let `callee` name the internal function `function` in the definitions of `program`, whose names
are distinct, and `entry` name none of them. Let `function` take parameters of the Clight types
`scalarCType` of `arguments`, and let its call on `arguments` return the scalar `result` from
every memory and every call continuation of the runtime interface `runtime`
(`ReturnsAtCalls program runtime function arguments result`, for example from a scalar
`f.certified.total` at `runtime` by `ReturnsAtCalls.of_totalCorrect`, with no `Returns` of the
row). Let the cast of the Clight value of `result` from the return type of `function` to `int`
(`Scalar.cast`, the cast of the entry's `return`) be the 32-bit integer `word` in every memory
(`converted`). Then every initial state of
`entryProgram program entry (callEntry callee temp function arguments)` at `runtime`
(`ClightSemantics.InitialState`: the call of its `main`, the entry, with no arguments and the
empty continuation, at the initial memory of the program) reaches, by the Clight steps of the
concrete model at `Clight1FunctionEntry`, a final state (`ClightSemantics.FinalState`) with
result `word` (`RunsToFinal`). The entry calls `function` with the continuation of its own
caller frame, a call continuation.

What `word` is. At an integer return type `.int size signedness attr`, `word` is the 32-bit Clight
value of `result` (`entryProgram_runs_atCalls`). At a 64-bit return type `.long signedness attr`
(the C type of a UInt64 or USize result), the cast is CompCert's long-to-int cast
(`CastCase.longToInt` of Concrete/Cop.lean), and `word` is `Word64.toInt .i32 .signed` of the 64-bit
Clight value of `result`: its low 32 bits (`Word64.lowWord`, CompCert's `Int64.loword`). The run
then states the low 32 bits of `result` as the exit word and nothing about its high 32 bits. At a
floating-point return type the cast to `int` is partial (none out of range), so `converted`
holds only at the values it converts.

`runtime` is a parameter: a caller whose `ReturnsAtCalls` holds at the runtime interfaces that
meet a contract states the run at those. No premise on `runtime` is used beyond `returns`: the
entry's own steps call no external function. The traces of the run are not stated. -/
theorem entryProgram_runs_atCalls_of_cast {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface}
    {callee entry temp : Clight.Ident}
    {function : Clight.Function} {arguments : List CertiLean.Runtime.Scalar}
    {result : CertiLean.Runtime.Scalar} {word : UInt32}
    (returns : ReturnsAtCalls program runtime function arguments result)
    (member : (callee, .function (.internal function)) ∈ program.input.definitions)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (fresh : entry ∉ program.input.definitions.map Prod.fst)
    (parameterTypes : function.parameters.map Prod.snd = arguments.map scalarCType)
    (converted : ∀ memory, Scalar.cast (Memory.scalarContext program.composites)
      (scalarValue result) function.returnType (.int .i32 .signed Clight.noAttr) memory =
        some (.int word)) :
    EntryRuns program runtime callee entry temp function arguments word := fun state initial =>
  -- `callEntry` is `callEntryOn` at the constants of `arguments` and the temporary `temp`, which
  -- evaluates to the call's value.
  entryProgram_runs_on (result := .tempVariable temp function.returnType)
    (fun locals temps memory => parameterTypes ▸ evalExprList_scalarConstant locals temps memory
      arguments)
    (fun initialMemory continuation call =>
      let ⟨traces, finalMemory, run⟩ := returns initialMemory continuation call
      ⟨traces, finalMemory, scalarValue result, run, fun _ lookup =>
        ⟨scalarValue result, .temp lookup, converted finalMemory⟩⟩)
    member namesNodup fresh state initial

/-- **The cast of the entry's `return` keeps a 32-bit integer at an integer return type.** If
`function` returns the integer type `.int size signedness attr` and the Clight value of `result`
is the 32-bit integer `word`, the cast of that value from the return type of `function` to `int`
(`Scalar.cast`, CompCert's `intToInt` cast to `.i32 .signed`) is `word`, at every composite
environment `composites` and in every memory: the premise `converted` of
`entryProgram_runs_atCalls_of_cast` at an integer return type. -/
theorem converted_of_int {composites} {function : Clight.Function}
    {result : CertiLean.Runtime.Scalar} {word : UInt32}
    {size : Clight.IntSize} {signedness : Clight.Signedness} {attr : Clight.Attr}
    (returnType : function.returnType = .int size signedness attr)
    (resultWord : scalarValue result = .int word) (memory : Memory.State) :
    Scalar.cast (Memory.scalarContext composites) (scalarValue result) function.returnType
      (.int .i32 .signed Clight.noAttr) memory = some (.int word) := by
  rw [resultWord, returnType]; rfl

/-- **The entry that calls a function with an integer result runs from every initial state to
the 32-bit value of its integer result, from a call that returns to call continuations at one
runtime interface.**
`entryProgram_runs_atCalls_of_cast` at an integer return type `.int size signedness attr` and a
result whose Clight value is the 32-bit integer `word`, which the cast to `int` keeps in every
memory (`converted_of_int`): every initial state of the entry program at `runtime` runs to a
final state with result `word`. -/
theorem entryProgram_runs_atCalls {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface}
    {callee entry temp : Clight.Ident}
    {function : Clight.Function} {arguments : List CertiLean.Runtime.Scalar}
    {result : CertiLean.Runtime.Scalar} {word : UInt32}
    {size : Clight.IntSize} {signedness : Clight.Signedness} {attr : Clight.Attr}
    (returns : ReturnsAtCalls program runtime function arguments result)
    (member : (callee, .function (.internal function)) ∈ program.input.definitions)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (fresh : entry ∉ program.input.definitions.map Prod.fst)
    (parameterTypes : function.parameters.map Prod.snd = arguments.map scalarCType)
    (returnType : function.returnType = .int size signedness attr)
    (resultWord : scalarValue result = .int word) :
    EntryRuns program runtime callee entry temp function arguments word :=
  entryProgram_runs_atCalls_of_cast returns member namesNodup fresh parameterTypes
    (converted_of_int returnType resultWord)

/-- **The entry that calls a function runs from every initial state to its result.**

Let `callee` name the internal function `function` in the definitions of `program`, whose names
are distinct, and `entry` name none of them. Let `function` take parameters of the Clight types
`scalarCType` of `arguments` and return an integer type, and let its call on `arguments` return
the scalar `result` from every memory and continuation of every runtime interface
(`Returns program function arguments result`), the Clight value of `result` being the 32-bit
integer `word`. Then for every runtime interface and every initial state of
`entryProgram program entry (callEntry callee temp function arguments)`
(`ClightSemantics.InitialState`: the call of its `main`, the entry, with no arguments and the
empty continuation, at the initial memory of the program), the Clight steps of the concrete model
at `Clight1FunctionEntry` reach a final state (`ClightSemantics.FinalState`) with result `word`
(`RunsToFinal`).

No premise on the runtime interface is used beyond `returns`: the entry's own steps call no
external function. The traces of the run are not stated. It is `entryProgram_runs_atCalls` at
every runtime interface. -/
theorem entryProgram_runs {program : CheckedProgram} {callee entry temp : Clight.Ident}
    {function : Clight.Function} {arguments : List CertiLean.Runtime.Scalar}
    {result : CertiLean.Runtime.Scalar} {word : UInt32}
    {size : Clight.IntSize} {signedness : Clight.Signedness} {attr : Clight.Attr}
    (returns : Returns program function arguments result)
    (member : (callee, .function (.internal function)) ∈ program.input.definitions)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (fresh : entry ∉ program.input.definitions.map Prod.fst)
    (parameterTypes : function.parameters.map Prod.snd = arguments.map scalarCType)
    (returnType : function.returnType = .int size signedness attr)
    (resultWord : scalarValue result = .int word)
    (runtime : Concrete.Runtime.Interface) :
    EntryRuns program runtime callee entry temp function arguments word :=
  entryProgram_runs_atCalls (returns_iff_forall_returnsAt.1 returns runtime).atCalls member
    namesNodup fresh parameterTypes returnType resultWord

end CertiLean.EndToEnd
