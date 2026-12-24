/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.EntryCheck.Calls
import CertiLean.EndToEnd.Evaluation

/-!
# Declarations appended to the program of a checked entry

A C file declares every function it calls, for example the initializers of the modules it imports,
which CertiLean's Clight program of a checked entry leaves out. `extend input extra` is `input`
with the definitions `extra` appended after its own; `freshCheck input entry extra` decides that the
names of `extra` are distinct, new to `input` and not `entry`. `initializers recording` are the
external declarations of the imported module initializers of a recording, lowered as CertiLean's
runtime headers lower them (`RuntimeHeaderClight.importedInitializationSpecs`, one argument of type
`uint8_t` and the result `lean_object *`).

What is proved, for all programs:
* `relocation`: appending definitions with names new to a program keeps every symbol and every
  function of the program at its block, so `id` is a step relocation from the program to the
  extended one at every runtime interface (`StepRelocation.ofAppend` is the case of one definition).
* `returnsAtCalls`: along every identity step relocation, a call that returns from every memory and
  call continuation (`ReturnsAtCalls`) returns in the target program too. A continuation of the
  target is related to its retyping (`retype`, `retype_related`), and the identity renumbering
  relates a frame and a continuation only to themselves (`frame_eq`, `continuation_eq`).
* `runs_of_returns`: if the call of the function of a pipeline input returns the result
  (`Returns`), the member, entry-name, parameter-type and word facts of the entry checks hold, and
  `freshCheck` holds at the program of the input, then every checked program of the entry program
  of that program extended by `extra` runs from every initial state at every runtime interface to
  the word (`RunsToFinal`).
* `runs`, `runsCalls`: the same run when `EntryCheck.check` (the fragment form) or
  `EntryCheck.Calls.check` (the form whose function calls internal functions) passes and
  `freshCheck input entry extra` holds, each `runs_of_returns` at the facts that its check decides;
  at `extra := []` (`extend_nil`) they are `EntryCheck.check_sound` and
  `EntryCheck.Calls.check_sound`.
-/

namespace CertiLean.Declarations

open CertiLean CertiLean.CompCert.V318 CertiLean.EmitC CertiLean.EndToEnd

/-- `input` with the definitions `extra` appended after its own (the same composite types, public
names and `main`). -/
def extend (input : Clight.ProgramInput) (extra : List (Clight.Ident × Clight.GlobDef)) :
    Clight.ProgramInput :=
  { input with definitions := input.definitions ++ extra }

/-- The names of `extra` are distinct, and none is the name of a definition of `input` or
`entry`. -/
def freshCheck (input : Clight.ProgramInput) (entry : Clight.Ident)
    (extra : List (Clight.Ident × Clight.GlobDef)) : Bool :=
  decide (extra.map Prod.fst).Nodup &&
    extra.all fun definition =>
      decide (definition.1 ∉ input.definitions.map Prod.fst) && decide (definition.1 ≠ entry)

/-- The external declarations of the initializers of the modules that the module of `recording`
imports (`Recording.importedInitializers?`), each once, lowered in the LP64 context as the runtime
headers lower them (`RuntimeHeaderClight.importedInitializationSpecs`,
`RuntimeHeaderClight.lowerExternal`): `none` when the build of the module or a lowering fails. -/
def initializers (recording : Recording) : Option (List (Clight.Ident × Clight.GlobDef)) :=
  recording.importedInitializers?.bind fun names =>
    match (RuntimeHeaderClight.importedInitializationSpecs Config.lp64.context names).mapM
        (RuntimeHeaderClight.lowerExternal Config.lp64.context) with
    | .ok declarations => some declarations
    | .error _ => none

open CertiLean.CompCert.V318.Concrete CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC.EntryPointClight

/-- What `freshCheck input entry extra` decides: the names of `extra` are distinct, and the name
of each definition of `extra` is the name of no definition of `input` and is not `entry`. -/
theorem of_freshCheck {input : Clight.ProgramInput} {entry : Clight.Ident}
    {extra : List (Clight.Ident × Clight.GlobDef)} (checked : freshCheck input entry extra = true) :
    (extra.map Prod.fst).Nodup ∧
      ∀ definition ∈ extra,
        definition.1 ∉ input.definitions.map Prod.fst ∧ definition.1 ≠ entry := by
  simp only [freshCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at checked
  exact checked

/-- Appending no definitions leaves every program input unchanged. -/
theorem extend_nil (input : Clight.ProgramInput) : extend input [] = input := by
  unfold extend
  rw [List.append_nil]

/-- **Appending fresh definitions is the identity renumbering (all programs, all lists).** If the
input of `program'` is that of `program` with the definitions `extra` appended, with the same
public names and composite environment, and no definition of `extra` has the name of a definition
of `program`, then every symbol and every function of `program` keeps its block in `program'`
(the appended definitions take the next blocks), so `id` is a step relocation between the function
entries of the two programs at every runtime interface (an external call is related to itself).
`StepRelocation.ofAppend` is the case of one definition. -/
theorem relocation {program program' : CheckedProgram} {runtime : Runtime.Interface}
    {extra : List (Clight.Ident × Clight.GlobDef)}
    (composites : program'.composites = program.composites)
    (publicNames : program'.input.publicNames = program.input.publicNames)
    (definitions : program'.input.definitions = program.input.definitions ++ extra)
    (fresh : ∀ definition ∈ extra, definition.1 ∉ program.input.definitions.map Prod.fst) :
    StepRelocation id program program' runtime
      (Clight1FunctionEntry program runtime) (Clight1FunctionEntry program' runtime) := by
  have appended : Global.ofProgram program'.input =
      extra.foldl Global.Environment.add (Global.ofProgram program.input) := by
    unfold Global.ofProgram Global.ofDefinitions
    rw [publicNames, definitions, List.foldl_append]
  refine StepRelocation.ofFunctionEntry1 composites (fun identifier block found => ?_)
    (fun block function found => ?_)
    (StepRelocation.refl program runtime (Clight1FunctionEntry program runtime)).externalCall
  · have named : identifier ∈ program.input.definitions.map Prod.fst :=
      Global.foldl_findSymbol_some_implies_name_mem _ _ identifier block rfl found
    rw [appended, Global.foldl_findSymbol_of_name_not_mem _ _ _ fun appendedName => by
      obtain ⟨definition, member, rfl⟩ := List.mem_map.mp appendedName
      exact fresh definition member named]
    exact found
  · have below : Global.DefinitionsBelowFrontier (Global.ofProgram program.input) :=
      (Global.DefinitionsBelowFrontier.empty _).foldl program.input.definitions
    cases defined : (Global.ofProgram program.input).findDefinition block with
    | none => simp [Global.Environment.findFunctionPointer, defined] at found
    | some stored =>
        show (Global.ofProgram program'.input).findFunctionPointer block = some function
        unfold Global.Environment.findFunctionPointer
        rw [appended, Global.foldl_findDefinition_of_below _ _ _ (below block stored defined)]
        exact found

/-- The identity renumbering relates a frame only to itself: its local variables and its
temporaries are those of the frame. -/
theorem frame_eq {locals relocatedLocals : ClightSemantics.LocalEnvironmentData Block}
    {temps relocatedTemps : Clight.Ident → Option Value}
    (frame : FrameRelocation id locals relocatedLocals temps relocatedTemps) :
    relocatedLocals = locals ∧ relocatedTemps = temps := by
  have lookup : relocatedLocals.lookup = locals.lookup := funext fun identifier => by
    show relocatedLocals identifier = locals identifier
    rw [frame.locals]
    cases locals identifier <;> rfl
  have elements : relocatedLocals.elements = locals.elements := by
    rw [frame.elements]
    simp
  refine ⟨?_, funext fun identifier => ?_⟩
  · cases relocatedLocals
    cases locals
    simp only at lookup elements
    subst lookup elements
    rfl
  · rw [frame.temps]
    cases temps identifier <;> simp [Value.relocate_id]

variable {program program' : CheckedProgram} {runtime : Runtime.Interface}

/-- The identity renumbering relates a continuation of `program` to at most one continuation of
`program'`. -/
theorem continuation_eq {continuation : ClightSemantics.Continuation (clightModel program runtime)}
    {left right : ClightSemantics.Continuation (clightModel program' runtime)}
    (relatedLeft : ContinuationRelocation id program program' runtime continuation left)
    (relatedRight : ContinuationRelocation id program program' runtime continuation right) :
    left = right := by
  induction relatedLeft generalizing right with
  | stop => cases relatedRight; rfl
  | sequence _ _ inductionHypothesis =>
      cases relatedRight with
      | sequence _ rest => rw [inductionHypothesis rest]
  | loopBody _ _ _ inductionHypothesis =>
      cases relatedRight with
      | loopBody _ _ rest => rw [inductionHypothesis rest]
  | loopIncrement _ _ _ inductionHypothesis =>
      cases relatedRight with
      | loopIncrement _ _ rest => rw [inductionHypothesis rest]
  | switch _ inductionHypothesis =>
      cases relatedRight with
      | switch rest => rw [inductionHypothesis rest]
  | call _ _ frame _ inductionHypothesis =>
      cases relatedRight with
      | call _ _ frame' rest =>
          obtain ⟨rfl, rfl⟩ := frame_eq frame
          obtain ⟨rfl, rfl⟩ := frame_eq frame'
          rw [inductionHypothesis rest]

/-- A continuation of the model of `program'` as a continuation of the model of `program` at the
same runtime interface: the same statements and frames, constructor by constructor. -/
def retype : ClightSemantics.Continuation (clightModel program' runtime) →
    ClightSemantics.Continuation (clightModel program runtime)
  | .stop => .stop
  | .sequence next rest => .sequence next (retype rest)
  | .loopBody body increment rest => .loopBody body increment (retype rest)
  | .loopIncrement body increment rest => .loopIncrement body increment (retype rest)
  | .switch rest => .switch (retype rest)
  | .call result function locals temps rest => .call result function locals temps (retype rest)

/-- The identity renumbering relates the retyping of every continuation of `program'` to it. -/
theorem retype_related
    (continuation : ClightSemantics.Continuation (clightModel program' runtime)) :
    ContinuationRelocation id program program' runtime (retype continuation) continuation := by
  induction continuation with
  | stop => exact .stop
  | sequence next _ inductionHypothesis => exact .sequence next inductionHypothesis
  | loopBody body increment _ inductionHypothesis =>
      exact .loopBody body increment inductionHypothesis
  | loopIncrement body increment _ inductionHypothesis =>
      exact .loopIncrement body increment inductionHypothesis
  | switch _ inductionHypothesis => exact .switch inductionHypothesis
  | call result function locals temps _ inductionHypothesis =>
      exact .call result function (FrameRelocation.refl locals temps) inductionHypothesis

/-- **A returning call moves along an identity step relocation (every pair of programs).** If `id`
is a step relocation from `program` to `program'` at the runtime interface `runtime` (for example
`relocation`, appended fresh definitions) and the call of `function` on the Clight values of
`arguments` returns the Clight value of `result` in `program` from every memory and every call
continuation (`ReturnsAtCalls`), then it does so in `program'`: from the call continuation
`continuation` of `program'`, the run in `program` from its retyping (`retype`) moves along the
relocation (`StepRelocation.steps`) to a run that returns to `continuation.callContinuation`, at
the same memories. -/
theorem returnsAtCalls {function : Clight.Function} {arguments : List CertiLean.Runtime.Scalar}
    {result : CertiLean.Runtime.Scalar}
    (relocation : StepRelocation id program program' runtime
      (Clight1FunctionEntry program runtime) (Clight1FunctionEntry program' runtime))
    (returns : ReturnsAtCalls program runtime function arguments result) :
    ReturnsAtCalls program' runtime function arguments result := by
  intro memory continuation call
  obtain ⟨traces, finalMemory, run⟩ := returns memory (retype continuation) (by
    cases continuation <;> first | exact trivial | exact call.elim)
  have related := StateRelocation.calling (.internal function) (arguments.map scalarValue)
    (retype_related (program := program) continuation) (Memory.State.Relocates.refl memory)
  erw [Value.map_relocate_id] at related
  obtain ⟨target, steps, targetRelated⟩ := relocation.steps related run
  cases targetRelated with
  | returning value rest relocates =>
      obtain rfl := relocates.eq_of_id
      obtain rfl := continuation_eq rest (retype_related continuation).callContinuation
      rw [Value.relocate_id] at steps
      exact ⟨traces, _, steps⟩

/-- The linked function used by a scalar entry. Both facts concern the same checked program
as the return theorem; neither a matching signature nor a separately assembled body suffices. -/
structure LinkedInput where
  program : CheckedProgram
  identifier : Clight.Ident
  function : Clight.Function
  distinct : (program.input.definitions.map Prod.fst).Nodup
  member : (identifier, .function (.internal function)) ∈ program.input.definitions

/-- The callee of a closing input whose lowered-definition lookup succeeds. -/
noncomputable def LinkedInput.ofClosing (input : Closing.Input)
    (member : EntryCheck.memberCheck input = true) : LinkedInput :=
  ⟨input.program, input.identifier, input.function,
    Program.Certificate.definitionNamesNodup input.programCertificate,
    input.function_mem (of_decide_eq_true member)⟩

/-- Run a linked call and evaluate a caller expression on its returned scalar. -/
theorem LinkedInput.runsWith {projection : Clight.Expr} {input : LinkedInput} {entry temp : Clight.Ident}
    {arguments : List CertiLean.Runtime.Scalar} {result : CertiLean.Runtime.Scalar}
    {expressions : List Clight.Expr} {word : UInt32} {extra : List (Clight.Ident × Clight.GlobDef)}
    (returns : Returns input.program input.function arguments result)
    (entryFresh : entry ∉ input.program.input.definitions.map Prod.fst)
    (evaluated : let extended : CheckedProgram :=
        ⟨extend input.program.input extra, input.program.composites, input.program.compositeCheck⟩
      ∀ runtime locals temps memory, ClightSemantics.EvalExprList (clightModel extended runtime)
        locals temps memory expressions (input.function.parameters.map Prod.snd)
          (arguments.map scalarValue))
    (observe : ∀ (p : CheckedProgram) (rt : Concrete.Runtime.Interface)
        (temps : ClightSemantics.TempEnvironment (clightModel p rt)) (memory : Memory.State),
      temps temp = some (scalarValue result) →
      ∃ value, ClightSemantics.EvalExpr (clightModel p rt)
          (ClightSemantics.emptyLocalEnvironment _) temps memory projection value ∧
        (clightModel p rt).cast value projection.typeOf (.int .i32 .signed Clight.noAttr)
          memory = some (.int word))
    (fresh : freshCheck input.program.input entry extra = true) :
    ∀ program : CheckedProgram,
      program.input = zeroParameterProgram (extend input.program.input extra) entry
        (callEntryOn input.identifier temp input.function expressions projection) →
      ∀ (runtime : Concrete.Runtime.Interface)
        (state : ClightSemantics.State (clightModel program runtime)),
        ClightSemantics.InitialState (clightModel program runtime) program.input state →
        RunsToFinal program runtime state word := by
  intro program programInput runtime
  obtain ⟨extraNodup, extraFresh⟩ := of_freshCheck fresh
  let extended : CheckedProgram :=
    ⟨extend input.program.input extra, input.program.composites, input.program.compositeCheck⟩
  have namesNodup : ((input.program.input.definitions ++ extra).map Prod.fst).Nodup := by
    rw [List.map_append]
    refine List.nodup_append.2 ⟨input.distinct,
      extraNodup, fun name named appendedName appendedMem => ?_⟩
    obtain ⟨definition, appended, rfl⟩ := List.mem_map.mp appendedMem
    exact fun same => (extraFresh definition appended).1 (same ▸ named)
  have entryNew : entry ∉ (input.program.input.definitions ++ extra).map Prod.fst := by
    rw [List.map_append, List.mem_append]
    rintro (named | appendedName)
    · exact entryFresh named
    · obtain ⟨definition, appended, same⟩ := List.mem_map.mp appendedName
      exact (extraFresh definition appended).2 same
  cases CheckedProgram.eq_of_input (right := entryProgram extended entry
    (callEntryOn input.identifier temp input.function expressions projection)) programInput
  have relocated := returnsAtCalls (program' := extended)
    (relocation (program := input.program) rfl rfl rfl
      fun definition appended => (extraFresh definition appended).1)
    (returns_iff_forall_returnsAt.1 returns runtime).atCalls
  exact entryProgram_runs_on (result := projection)
    (evaluated runtime)
    (fun memory continuation call =>
      let ⟨traces, finalMemory, run⟩ := relocated memory continuation call
      ⟨traces, finalMemory, scalarValue result, run, fun temps =>
        observe extended runtime temps finalMemory⟩)
    (List.mem_append_left _ input.member) namesNodup entryNew

/-- Appending fresh declarations preserves the call when the caller expressions evaluate to the
specified argument values at the callee's parameter types. The expressions need not have the
types of scalar literals: a caller can, for example, explicitly cast a word to a pointer. -/
theorem LinkedInput.runsOn {input : LinkedInput} {entry temp : Clight.Ident}
    {arguments : List CertiLean.Runtime.Scalar} {result : CertiLean.Runtime.Scalar}
    {expressions : List Clight.Expr} {word : UInt32} {extra : List (Clight.Ident × Clight.GlobDef)}
    (returns : Returns input.program input.function arguments result)
    (entryFresh : entry ∉ input.program.input.definitions.map Prod.fst)
    (evaluated : let extended : CheckedProgram :=
        ⟨extend input.program.input extra, input.program.composites, input.program.compositeCheck⟩
      ∀ runtime locals temps memory, ClightSemantics.EvalExprList (clightModel extended runtime)
        locals temps memory expressions (input.function.parameters.map Prod.snd)
          (arguments.map scalarValue))
    (wordChecked : EntryCheck.wordCheck input.function result word = true)
    (fresh : freshCheck input.program.input entry extra = true) :
    ∀ program : CheckedProgram,
      program.input = zeroParameterProgram (extend input.program.input extra) entry
        (callEntryOn input.identifier temp input.function expressions
          (.tempVariable temp input.function.returnType)) →
      ∀ (runtime : Concrete.Runtime.Interface)
        (state : ClightSemantics.State (clightModel program runtime)),
        ClightSemantics.InitialState (clightModel program runtime) program.input state →
        RunsToFinal program runtime state word :=
  LinkedInput.runsWith (input := input) returns entryFresh evaluated
    (fun _ _ _ memory found =>
      ⟨scalarValue result, .temp found, EntryCheck.of_wordCheck wordChecked _ memory⟩) fresh

/-- A scalar literal or an unsigned word passed at a pointer parameter of an LP64 entry.
The cast does not assert that the word denotes an allocated block. -/
inductive EntryArgument where
  | scalar (value : CertiLean.Runtime.Scalar)
  | pointerWord (bits : UInt64) (element : Clight.CType) (attributes : Clight.Attr)

def EntryArgument.asScalar : EntryArgument → CertiLean.Runtime.Scalar
  | .scalar value => value
  | .pointerWord bits _ _ => .uint64 bits

def EntryArgument.parameterType : EntryArgument → Clight.CType
  | .scalar value => scalarCType value
  | .pointerWord _ element attributes => .pointer element attributes

def EntryArgument.expression : EntryArgument → Clight.Expr
  | .scalar value => scalarConstant value
  | .pointerWord bits element attributes =>
      .cast (.constLong bits (.long .unsigned Clight.noAttr)) (.pointer element attributes)

section
open CertiLean.Runtime.Header.Inline EntryCheck.Calls

private theorem EntryArgument.byValue (argument : EntryArgument) :
    ClightSemantics.ByValueType argument.parameterType := by
  cases argument with
  | scalar value => cases value <;> constructor
  | pointerWord => constructor

attribute [local instance high] Clight.decEqCType in
/-- Run the linked function on typed entry arguments using the internal definitions of its program. -/
def LinkedInput.runArguments (input : LinkedInput) (fuel : Nat) (arguments : List EntryArgument) :
    Option Value :=
  let function := input.function
  let values := (arguments.map EntryArgument.asScalar).map scalarValue
  if decide ((function.parameters ++ function.variables).map Prod.fst).Nodup &&
      decide (function.parameters.map Prod.snd = arguments.map EntryArgument.parameterType) &&
      castedCheck input.program.composites function.parameters values then
    runStmt (loweredFunction input.program.input.definitions) input.program.composites fuel function
      (declaredParameterValue? function.parameters values) [] function.body []
  else none

/-- A successful selected run gives a return at every runtime interface. -/
theorem LinkedInput.returnsOfRunArguments {input : LinkedInput} {fuel : Nat}
    {arguments : List EntryArgument} {result : CertiLean.Runtime.Scalar}
    (checked : input.runArguments fuel arguments = some (scalarValue result)) :
    Returns input.program input.function (arguments.map EntryArgument.asScalar) result := by
  unfold runArguments at checked
  dsimp only at checked
  split at checked
  · next passed =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at passed
      obtain ⟨⟨distinct, types⟩, casted⟩ := passed
      apply Returns.of_computes
      intro runtime
      have byValue : ∀ parameter ∈ input.function.parameters, ClightSemantics.ByValueType parameter.2 := by
        intro parameter member
        have present := List.mem_map_of_mem (f := Prod.snd) member
        rw [types] at present
        obtain ⟨argument, _, equality⟩ := List.mem_map.mp present
        exact equality ▸ argument.byValue
      have length : input.function.parameters.length =
          ((arguments.map EntryArgument.asScalar).map scalarValue).length := by
        simpa only [List.length_map] using congrArg List.length types
      exact computes_of_callsReturn_reader distinct byValue length (casted_of_castedCheck casted)
        (fun found => member_of_declaredParameterValue? found)
        (fun temps => runStmt_sound (fun found => mem_of_lookup (lookup_of_loweredFunction found))
          input.distinct checked temps)
  · cases checked

end

/-- Mixed scalar literals and explicit pointer casts evaluate without inspecting the memory. -/
theorem EntryArgument.evaluated (locals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (temps : ClightSemantics.TempEnvironment (clightModel program runtime)) (memory : Memory.State)
    (arguments : List EntryArgument) :
    ClightSemantics.EvalExprList (clightModel program runtime) locals temps memory
      (arguments.map expression) (arguments.map parameterType) ((arguments.map asScalar).map scalarValue) := by
  induction arguments with
  | nil => exact .nil
  | cons head _ rest =>
      cases head with
      | scalar value =>
          have singleton := evalExprList_scalarConstant locals temps memory [value]
          cases singleton with
          | cons evaluated converted _ => exact .cons evaluated converted rest
      | pointerWord bits element attributes => exact .cons (.cast .constLong rfl) rfl rest

/-- A linked function returning on the specified argument words can be called with their
explicit expressions whenever their types match its parameters. -/
theorem LinkedInput.runsArguments {input : LinkedInput} {entry temp : Clight.Ident}
    {arguments : List EntryArgument} {result : CertiLean.Runtime.Scalar}
    {word : UInt32} {extra : List (Clight.Ident × Clight.GlobDef)}
    (returns : Returns input.program input.function (arguments.map EntryArgument.asScalar) result)
    (entryFresh : entry ∉ input.program.input.definitions.map Prod.fst)
    (parameterTypes : input.function.parameters.map Prod.snd = arguments.map EntryArgument.parameterType)
    (wordChecked : EntryCheck.wordCheck input.function result word = true)
    (fresh : freshCheck input.program.input entry extra = true) :
    ∀ program : CheckedProgram,
      program.input = zeroParameterProgram (extend input.program.input extra) entry
        (callEntryOn input.identifier temp input.function (arguments.map EntryArgument.expression)
          (.tempVariable temp input.function.returnType)) →
      ∀ (runtime : Concrete.Runtime.Interface) (state : ClightSemantics.State (clightModel program runtime)),
        ClightSemantics.InitialState (clightModel program runtime) program.input state →
        RunsToFinal program runtime state word :=
  LinkedInput.runsOn returns entryFresh (fun _ locals temps memory =>
    parameterTypes ▸ EntryArgument.evaluated locals temps memory arguments) wordChecked fresh

/-- An entry calling the linked function still returns its word after fresh declarations are appended. -/
theorem LinkedInput.runs {input : LinkedInput} {entry temp : Clight.Ident}
    {arguments : List CertiLean.Runtime.Scalar} {result : CertiLean.Runtime.Scalar}
    {word : UInt32} {extra : List (Clight.Ident × Clight.GlobDef)}
    (returns : Returns input.program input.function arguments result)
    (entryFresh : entry ∉ input.program.input.definitions.map Prod.fst)
    (parameterTypes : input.function.parameters.map Prod.snd = arguments.map scalarCType)
    (wordChecked : EntryCheck.wordCheck input.function result word = true)
    (fresh : freshCheck input.program.input entry extra = true) :
    ∀ program : CheckedProgram,
      program.input = zeroParameterProgram (extend input.program.input extra) entry
        (callEntry input.identifier temp input.function arguments) →
      ∀ (runtime : Concrete.Runtime.Interface)
        (state : ClightSemantics.State (clightModel program runtime)),
        ClightSemantics.InitialState (clightModel program runtime) program.input state →
        RunsToFinal program runtime state word :=
  LinkedInput.runsOn returns entryFresh (fun _ locals temps memory =>
    parameterTypes ▸ evalExprList_scalarConstant locals temps memory arguments) wordChecked fresh

/-- **The entry run from the return of the function, with fresh definitions appended (every
pipeline input, every list of fresh definitions).** If the call of the function of the pipeline
input `input` on the Clight values of `arguments` returns the Clight value of `result`
(`Returns`), the lowered definitions of `input` define its function (`EntryCheck.memberCheck`),
`entry` names no definition of its program, the Clight parameter types are those of `arguments`,
the cast of `result` from the return type to `int` is `word` (`EntryCheck.wordCheck`), and the
definitions `extra` have distinct names, none the name of a definition of the program of `input`
or `entry` (`freshCheck`), then every checked program whose input is `extend input.program.input
extra` with the entry `callEntry input.identifier temp input.function arguments` appended as `main`
(`zeroParameterProgram`) runs at every runtime interface from every initial state by the Clight
steps of `clightModel` at `Clight1FunctionEntry` to a final state with result `word`
(`RunsToFinal`). The call of the function returns in the extended program as in its own
(`returnsAtCalls` along `relocation`); at `extra := []` (`extend_nil`) it is
`EntryCheck.runs_of_returns`. Both entry checks give its premises: `runs` (`EntryCheck.check`) and
`runsCalls` (`EntryCheck.Calls.check`). -/
theorem runs_of_returns {input : Closing.Input} {entry temp : Clight.Ident}
    {arguments : List CertiLean.Runtime.Scalar} {result : CertiLean.Runtime.Scalar}
    {word : UInt32} {extra : List (Clight.Ident × Clight.GlobDef)}
    (returns : Returns input.program input.function arguments result)
    (member : EntryCheck.memberCheck input = true)
    (entryFresh : entry ∉ input.program.input.definitions.map Prod.fst)
    (parameterTypes : input.function.parameters.map Prod.snd = arguments.map scalarCType)
    (wordChecked : EntryCheck.wordCheck input.function result word = true)
    (fresh : freshCheck input.program.input entry extra = true) :
    ∀ program : CheckedProgram,
      program.input = zeroParameterProgram (extend input.program.input extra) entry
        (callEntry input.identifier temp input.function arguments) →
      ∀ (runtime : Concrete.Runtime.Interface)
        (state : ClightSemantics.State (clightModel program runtime)),
        ClightSemantics.InitialState (clightModel program runtime) program.input state →
        RunsToFinal program runtime state word :=
  LinkedInput.runs (input := .ofClosing input member) returns entryFresh parameterTypes wordChecked fresh

/-- **The entry run at a checked entry with fresh definitions appended (every certificate, every
list of fresh definitions).** If the check of an entry passes (`EntryCheck.check input callee entry
function arguments result word certificate = true`) and the definitions `extra` have distinct names,
none the name of a definition of `input` or `entry` (`freshCheck input entry extra = true`), then
every checked program whose input is `extend input extra` with the entry
`callEntry callee temp function arguments` appended as `main` (`zeroParameterProgram`) runs at every
runtime interface from every initial state by the Clight steps of `clightModel` at
`Clight1FunctionEntry` to a final state with result `word` (`RunsToFinal`). The definitions of
`extra` are any fresh definitions, for example the imported module initializers (`initializers`);
at `extra := []` it is `EntryCheck.check_sound` (`extend_nil`). It is `runs_of_returns` at the
facts that `EntryCheck.of_check` gives. -/
theorem runs {input : Clight.ProgramInput} {callee entry temp : Clight.Ident}
    {function : Clight.Function} {arguments : List CertiLean.Runtime.Scalar}
    {result : CertiLean.Runtime.Scalar} {word : UInt32} {certificate : EntryCheck.Certificate}
    {extra : List (Clight.Ident × Clight.GlobDef)}
    (checked : EntryCheck.check input callee entry function arguments result word certificate =
      true)
    (fresh : freshCheck input entry extra = true) :
    ∀ program : CheckedProgram,
      program.input = zeroParameterProgram (extend input extra) entry
        (callEntry callee temp function arguments) →
      ∀ (runtime : Concrete.Runtime.Interface)
        (state : ClightSemantics.State (clightModel program runtime)),
        ClightSemantics.InitialState (clightModel program runtime) program.input state →
        RunsToFinal program runtime state word := by
  cases computed : certificate.input? with
  | none =>
      unfold EntryCheck.check at checked
      rw [computed] at checked
      cases checked
  | some closingInput =>
      obtain ⟨returns, member, entryFresh, parameterTypes, wordChecked, rfl, rfl, rfl⟩ :=
        EntryCheck.of_check computed checked
      exact runs_of_returns returns member entryFresh parameterTypes wordChecked fresh

/-- **The entry run at an entry checked with calls, with fresh definitions appended (every
certificate, every list of fresh definitions).** If the check of an entry whose function calls
internal functions passes (`EntryCheck.Calls.check input callee entry function arguments result
word certificate = true`) and the definitions `extra` have distinct names, none the name of a
definition of `input` or `entry` (`freshCheck input entry extra = true`), then every checked
program whose input is `extend input extra` with the entry `callEntry callee temp function
arguments` appended as `main` (`zeroParameterProgram`) runs at every runtime interface from every
initial state by the Clight steps of `clightModel` at `Clight1FunctionEntry` to a final state with
result `word` (`RunsToFinal`); at `extra := []` it is `EntryCheck.Calls.check_sound`
(`extend_nil`). It is `runs_of_returns` at the facts that the check decides: the run of
`EntryCheck.Calls.callRun` is a call that computes the result at every runtime interface
(`EntryCheck.Calls.callRun_sound`), so the call returns it (`Returns.of_computes`). -/
theorem runsCalls {input : Clight.ProgramInput} {callee entry temp : Clight.Ident}
    {function : Clight.Function} {arguments : List CertiLean.Runtime.Scalar}
    {result : CertiLean.Runtime.Scalar} {word : UInt32}
    {certificate : EntryCheck.Calls.Certificate} {extra : List (Clight.Ident × Clight.GlobDef)}
    (checked : EntryCheck.Calls.check input callee entry function arguments result word
      certificate = true)
    (fresh : freshCheck input entry extra = true) :
    ∀ program : CheckedProgram,
      program.input = zeroParameterProgram (extend input extra) entry
        (callEntry callee temp function arguments) →
      ∀ (runtime : Concrete.Runtime.Interface)
        (state : ClightSemantics.State (clightModel program runtime)),
        ClightSemantics.InitialState (clightModel program runtime) program.input state →
        RunsToFinal program runtime state word := by
  unfold EntryCheck.Calls.check at checked
  split at checked
  next closingInput _ =>
    simp only [EntryCheck.Calls.inputCheckAt, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨⟨⟨⟨⟨member, entryFresh⟩, parameterTypes⟩, ran⟩, wordChecked⟩, rfl⟩, rfl⟩, rfl⟩ :=
      checked
    exact runs_of_returns (Returns.of_computes fun _ => EntryCheck.Calls.callRun_sound
        (fun found => closingInput.lowered_function_mem
          (EntryCheck.Calls.lookup_of_loweredFunction found))
        (Program.Certificate.definitionNamesNodup closingInput.programCertificate) ran)
      member entryFresh parameterTypes wordChecked fresh
  next => cases checked

end CertiLean.Declarations
