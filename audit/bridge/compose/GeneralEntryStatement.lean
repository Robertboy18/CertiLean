/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import LeanCodegen.EndToEnd.Entry
import LeanCodegen.EndToEnd.EntryCheck
import LeanCodegen.EndToEnd.RocqExport

/-!
# The run statements of an appended entry for the Rocq composition (every entry and runtime)

An `Entry` bundles the literals of one call from an appended entry: the input of a checked
program, the identifier `callee` of its internal function `fn`, a fresh identifier `entry`, a
temporary `temp`, the scalar arguments and result of the call, and the 32-bit word that the
entry's `return` casts from the result. `Entry.Runs e` is the run of the entry program of `e`
(`zeroParameterProgram e.input e.entry (callEntry e.callee e.temp e.fn e.arguments)`, the input
with the `int (void)` entry `callEntry` appended as its `main`) at every runtime interface: every
initial state (`ClightSemantics.InitialState`) runs by the Clight steps of `clightModel` at
`Clight1FunctionEntry` to a final state (`ClightSemantics.FinalState`) with result `e.word`
(`EndToEnd.RunsToFinal`). `Entry.RunsAt e runtime` is the same at the one runtime interface
`runtime`: `MainRunsAt`, the run of every zero-parameter `main` appended to an input, at the C0
wrapper `callEntry`.

This file is compiled outside the Lake build, as `ToneEntryStatement.lean` is, and the bridge
exports only the statements `Entry.Runs`, `Entry.RunsAt` and `MainRunsAt`
(`audit/bridge/compose/run.sh`); the
proofs `Entry.runs_at`, `Entry.runs_of_at` and `EndToEnd.entryProgram_runs_atCalls_of_cast` are
not exported.

* `Entry.Runs e`: the Rocq theorems `entry_runs_behaves`, `entry_runs_instance` and
  `entry_runs_arguments` (compose/ShortPath.v) take it for an exported `e`. Certify's generated
  files take it at every argument (`entry_runs_arguments`), and `lake exe certify --bridge` proves
  it from a scalar total (`LeanCodegenCertify.entry_runs_of_total`).
* `Entry.PremisesAt e runtime` and `Entry.RunsAt e runtime`: the six premises and the run at
  the one runtime interface `runtime`. `Entry.runs_at` proves the second from the first, at every
  `e` and `runtime`, and `Entry.runs_of_at` gives `Entry.Runs e` from `Entry.RunsAt e` at every
  runtime interface. The Rocq theorems `entry_runs_terminates` (compose/ShortPath.v) and
  `entry_runs_behaves_at` (compose/ContractEntry.v) take `Entry.RunsAt`.
* `MainRunsAt input entry main word runtime`: the run at `runtime` of every
  zero-parameter function `main` appended to `input`, at every `main`; `Entry.RunsAt e` is it at
  `callEntry`. The Rocq theorem `main_runs_terminates` (compose/ShortPath.v) takes it, and
  `entry_runs_terminates` is its corollary.
* `assembled_input`, `input_of_assembled` and `function_of_assembled`: the
  `assembled?` literal route at every certificate made by `codegen_certificate` under
  `Config.lp64` (every recording `r` and evaluation `e` with `evaluate Config.lp64 r = .ok e`):
  `RocqExport.assembled?` computes the input of the checked program, so the input and function
  literals of an entry equal the certificate's by one application each (`internalFunction` reads
  the function). `flipLoopEntry` (`ToneEntryStatement.lean`) is an instance. None is exported.
-/

namespace BridgeGeneralEntry

open LeanCodegen LeanCodegen.CompCert.V318 LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws LeanCodegen.EmitC.EntryPointClight

/-- The literals of one call from an appended entry: the input `input` of the checked program,
the identifier `callee` of its internal function `fn`, the identifier `entry` of the appended
entry and its temporary `temp`, the scalar `arguments` and `result` of the call, and the 32-bit
word `word` that the entry's `return` casts from the Clight value of the result (the
return type of `fn` is not a field; `Entry.PremisesAt` states the cast, so an `int`, a `long` and
a pointer return type are all entries). -/
structure Entry where
  input : Clight.ProgramInput
  callee : Clight.Ident
  entry : Clight.Ident
  temp : Clight.Ident
  fn : Clight.Function
  arguments : List LeanCodegen.Runtime.Scalar
  result : LeanCodegen.Runtime.Scalar
  word : UInt32

/-- The run of the entry program of `e`, at every checked program whose input is
`zeroParameterProgram e.input e.entry (callEntry e.callee e.temp e.fn e.arguments)` (the input of
`EndToEnd.entryProgram` at `e`): at every runtime interface every initial state runs by the Clight
steps of `clightModel` at `Clight1FunctionEntry` to a final state with result `e.word`
(`EndToEnd.RunsToFinal`). -/
def Entry.Runs (e : Entry) : Prop :=
  ∀ program : CheckedProgram,
    program.input =
      zeroParameterProgram e.input e.entry (callEntry e.callee e.temp e.fn e.arguments) →
    ∀ (runtime : Concrete.Runtime.Interface)
      (state : ClightSemantics.State (clightModel program runtime)),
      ClightSemantics.InitialState (clightModel program runtime) program.input state →
      EndToEnd.RunsToFinal program runtime state e.word

/-! ## At one runtime interface (every entry and runtime interface)

`Entry.RunsAt e runtime` is `Entry.Runs e` at the one runtime interface `runtime`, and
`Entry.PremisesAt e runtime` gives the call of `e.fn` with `EndToEnd.ReturnsAtCalls` at `runtime`
(the return of the call from every memory and every call continuation, the form that level 3
at Clight gives) and the five side conditions of the entry. `Entry.runs_at` proves the first from
the second by `EndToEnd.entryProgram_runs_atCalls_of_cast`, at every entry `e` and runtime interface
`runtime`. A premise with `EndToEnd.ReturnsAt` (every continuation) gives this one by
`EndToEnd.ReturnsAt.atCalls`. `Entry.runs_of_at` gives `Entry.Runs e` from `Entry.RunsAt e` at
every runtime interface. Of the three, only `Entry.RunsAt` is exported (with `MainRunsAt`): the
Rocq theorem `entry_runs_terminates` (compose/ShortPath.v) takes it at every runtime family, and
`entry_runs_behaves_at` (compose/ContractEntry.v) at the contract runtime of every table. -/

/-- The six premises of the entry `e` at the one runtime interface `runtime`, at every checked
program whose input is `e.input`, as one conjunction: the call of `e.fn` on `e.arguments` returns
`e.result` at `runtime` from every memory and every call continuation
(`EndToEnd.ReturnsAtCalls`); `e.callee` names `.internal e.fn` in the definitions; their names
are distinct; `e.entry` is none of them; the parameter types of the function are the Clight types
of the arguments; and in every memory the cast of the Clight value of `e.result` from the return
type of `e.fn` to `int` (`Scalar.cast`, the cast of the entry's `return`) is the word `e.word`
(the value itself at an integer return type, its low 32 bits at a `long` or pointer one). -/
def Entry.PremisesAt (e : Entry) (runtime : Concrete.Runtime.Interface) : Prop :=
  ∀ program : CheckedProgram, program.input = e.input →
    EndToEnd.ReturnsAtCalls program runtime e.fn e.arguments e.result ∧
    (e.callee, .function (.internal e.fn)) ∈ program.input.definitions ∧
    (program.input.definitions.map Prod.fst).Nodup ∧
    e.entry ∉ program.input.definitions.map Prod.fst ∧
    e.fn.parameters.map Prod.snd = e.arguments.map scalarCType ∧
    ∀ memory, Concrete.Scalar.cast (Concrete.Memory.scalarContext program.composites)
      (EndToEnd.scalarValue e.result) e.fn.returnType (.int .i32 .signed Clight.noAttr) memory =
        some (.int e.word)

/-- The run of the zero-parameter function `main` appended to `input` as the `main` of
identifier `entry`, at the one runtime interface `runtime`: at every checked program whose input
is `zeroParameterProgram input entry main`, every initial state at `runtime` runs by the Clight
steps of `clightModel` at `Clight1FunctionEntry` to a final state with result `word`
(`EndToEnd.RunsToFinal`). `Entry.RunsAt` is it at the C0 wrapper `callEntry`; an entry that
reads a field of the object that its call returns is it at its own `main`. The Rocq theorem
`main_runs_terminates` (compose/ShortPath.v) takes it at every `main`. -/
def MainRunsAt (input : Clight.ProgramInput) (entry : Clight.Ident) (main : Clight.Function)
    (word : UInt32) (runtime : Concrete.Runtime.Interface) : Prop :=
  ∀ program : CheckedProgram, program.input = zeroParameterProgram input entry main →
    ∀ (state : ClightSemantics.State (clightModel program runtime)),
      ClightSemantics.InitialState (clightModel program runtime) program.input state →
      EndToEnd.RunsToFinal program runtime state word

/-- `Entry.Runs e` at the one runtime interface `runtime`: `MainRunsAt` at the input, entry
identifier and word of `e` and the C0 wrapper `callEntry e.callee e.temp e.fn e.arguments`. -/
def Entry.RunsAt (e : Entry) (runtime : Concrete.Runtime.Interface) : Prop :=
  MainRunsAt e.input e.entry (callEntry e.callee e.temp e.fn e.arguments) e.word runtime

/-- `EndToEnd.entryProgram_runs_atCalls_of_cast` at `e`, at every entry `e` and runtime interface
`runtime`: from `Entry.PremisesAt e runtime`, `Entry.RunsAt e runtime`. -/
theorem Entry.runs_at {e : Entry} {runtime : Concrete.Runtime.Interface}
    (premises : e.PremisesAt runtime) : e.RunsAt runtime := by
  rintro ⟨_, composites, check⟩ rfl state initial
  obtain ⟨returns, member, namesNodup, fresh, parameterTypes, converted⟩ :=
    premises ⟨e.input, composites, check⟩ rfl
  exact EndToEnd.entryProgram_runs_atCalls_of_cast returns member namesNodup fresh parameterTypes
    converted state initial

/-- `Entry.Runs e` from `Entry.RunsAt e` at every runtime interface, at every entry `e`. -/
theorem Entry.runs_of_at {e : Entry} (runs : ∀ runtime, e.RunsAt runtime) : e.Runs :=
  fun program input runtime => runs runtime program input

/-! ## The `assembled?` literal route (every certificate under `Config.lp64`)

A certificate made by `codegen_certificate` (`kernel_eval evaluation`, `valid`, `checks`, as in
`EndToEnd.FlipLoop`) has a noncomputable checked program, so an entry takes its input and its
function as literals of `RocqExport.assembled?`. The three theorems below hold at every recording
`r` and evaluation `e` with `evaluate Config.lp64 r = .ok e` (all such certificates, not one
example); an instance's two literal equations are one application each.
-/

/-- The internal function that the definitions of `input` give the identifier `x`, if any. -/
def internalFunction (x : Clight.Ident) (input : Clight.ProgramInput) : Option Clight.Function :=
  match input.definitions.lookup x with
  | some (.function (.internal function)) => some function
  | _ => none

theorem internalFunction_of_lookup {x : Clight.Ident} {input : Clight.ProgramInput}
    {function : Clight.Function}
    (lookup : input.definitions.lookup x = some (.function (.internal function))) :
    internalFunction x input = some function := by
  simp only [internalFunction, lookup]

/-- `RocqExport.assembled?` computes the input of the checked program of every certificate. -/
theorem assembled_input {r : EndToEnd.Recording} {e : EndToEnd.Evaluation}
    (evaluation_eq : EndToEnd.evaluate EndToEnd.Config.lp64 r = .ok e)
    (valid : e.Valid EndToEnd.Config.lp64 r) (checks : e.Checks EndToEnd.Config.lp64Facts r) :
    EndToEnd.RocqExport.assembled? EndToEnd.Config.lp64 r =
      some (valid.program EndToEnd.Config.lp64Facts checks).input := by
  rw [EndToEnd.RocqExport.assembled?, EndToEnd.lp64Header_eq, EndToEnd.lp64Helpers_eq, evaluation_eq]
  exact ite_eq_left checks.resolved

/-- The input literal: a literal that `assembled?` computes is the input of the checked program. -/
theorem input_of_assembled {r : EndToEnd.Recording} {e : EndToEnd.Evaluation}
    (evaluation_eq : EndToEnd.evaluate EndToEnd.Config.lp64 r = .ok e)
    (valid : e.Valid EndToEnd.Config.lp64 r) (checks : e.Checks EndToEnd.Config.lp64Facts r)
    {input : Clight.ProgramInput}
    (literal : EndToEnd.RocqExport.assembled? EndToEnd.Config.lp64 r = some input) :
    (valid.program EndToEnd.Config.lp64Facts checks).input = input :=
  Option.some.inj ((assembled_input evaluation_eq valid checks).symm.trans literal)

/--
The function literal: if the checked program defines `x` as the internal function `function`, a
literal that `assembled?` and `internalFunction x` compute is `function`.
-/
theorem function_of_assembled {r : EndToEnd.Recording} {e : EndToEnd.Evaluation}
    (evaluation_eq : EndToEnd.evaluate EndToEnd.Config.lp64 r = .ok e)
    (valid : e.Valid EndToEnd.Config.lp64 r) (checks : e.Checks EndToEnd.Config.lp64Facts r)
    {x : Clight.Ident} {function literal : Clight.Function}
    (lookup : (valid.program EndToEnd.Config.lp64Facts checks).input.definitions.lookup x =
      some (.function (.internal function)))
    (found : (EndToEnd.RocqExport.assembled? EndToEnd.Config.lp64 r).bind (internalFunction x) =
      some literal) :
    function = literal := by
  rw [assembled_input evaluation_eq valid checks] at found
  exact Option.some.inj ((internalFunction_of_lookup lookup).symm.trans found)

end BridgeGeneralEntry

#print axioms BridgeGeneralEntry.Entry.runs_at
#print axioms BridgeGeneralEntry.Entry.runs_of_at
#print axioms BridgeGeneralEntry.function_of_assembled
#print axioms BridgeGeneralEntry.input_of_assembled

/-! ## The Boolean check of an entry (every entry and certificate)

`Entry.check e c` is `EndToEnd.EntryCheck.check` (`LeanCodegen/EndToEnd/EntryCheck.lean`) at the
literals of `e` and the certificate `c`, which is data (a recording, two flags, an index and a
route, a fragment or a module certificate, with no proof field). `Entry.check_sound` gives `Entry.Runs e` from `e.check c = true`,
with no other premise, at every entry `e` and certificate `c` (`EndToEnd.EntryCheck.check_sound`).
Neither is exported. -/

namespace BridgeGeneralEntry

open LeanCodegen

/-- The Boolean check of `e` at the certificate `c`: `EndToEnd.EntryCheck.check` at the literals
of `e` (its temporary is not an argument of the check). -/
noncomputable def Entry.check (e : Entry) (c : EndToEnd.EntryCheck.Certificate) : Bool :=
  EndToEnd.EntryCheck.check e.input e.callee e.entry e.fn e.arguments e.result e.word c

/-- **A passing check is the run of the entry (every entry and certificate).** If `e.check c`
holds, then `Entry.Runs e`: at every checked program whose input is the entry program of `e`,
every runtime interface and every initial state, the Clight steps reach a final state with result
`e.word`. -/
theorem Entry.check_sound {e : Entry} {c : EndToEnd.EntryCheck.Certificate}
    (checked : e.check c = true) : e.Runs :=
  EndToEnd.EntryCheck.check_sound (temp := e.temp) checked

end BridgeGeneralEntry

#print axioms BridgeGeneralEntry.Entry.check_sound
