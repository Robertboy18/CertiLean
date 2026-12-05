/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import LeanCodegen.EndToEnd.Entry
import LeanCodegen.EndToEnd.Closing.Object

/-!
# The run of the entry program at every argument, from a scalar total (every program)

`entry_runs_of_total` is the statement that `lake exe certify --bridge` (`Bridge.add`) applies
once per function: from `f.codegen.total` at every runtime interface, in the form certify states
for scalar arguments and a scalar result (`TotalCorrect` over `clightSystem program runtime
function`, from the call inputs `fun a => (enc a).map scalarValue` to the outputs
`fun b => scalarValue (res b)`), and the five premises of
`EndToEnd.entryProgram_runs_atCalls_of_cast` that do not depend on the call, it proves, for EVERY
argument `a` of `f` and every checked program whose input is the entry program's
(`zeroParameterProgram input entry (callEntry callee temp function (enc a))`, with `input` the
input of `program`), that at every runtime interface every initial state runs by the Clight steps
of `clightModel` at `Clight1FunctionEntry` to a final state with the word `word a`: the cast of
the Clight value of `res (f a)` from the return type of `function` to `int`, the cast of the
entry's `return`. At an integer return type that is the 32-bit Clight value of `res (f a)`; at a
64-bit return type (`long`: UInt64 and USize results) it is the low 32 bits of the 64-bit value
(`Word64.toInt .i32 .signed`, the case `.longToInt` of `Concrete.Scalar.cast`), and the high 32
bits are not stated. This
is the statement `Entry.Runs` (`audit/bridge/compose/GeneralEntryStatement.lean`) at the entry of
`a`; the call returns by `EndToEnd.ReturnsAtCalls.of_totalCorrect`, at each runtime interface,
and no `Returns` and no value computed by the interpreter is a premise. It holds at every
program, function, encoding and Lean function, not at one example.

`entry_runs_of_value_total` is the same run from a total whose outputs are the Clight values
that a relation `Rep` relates to the result (`clightValueOutputs`), when each such value is the
Clight value of a scalar `res b` (the premise `value`): the form of a `Nat` result below `2 ^ 63`
(`MemRep.nat.holds Memory.empty`, the tagged word `lean_box(n)` = `2 * n + 1`, whose C return type
is the pointer `lean_object *`, cast to `int` as a 64-bit value). `entry_runs_of_total` is its case
`Rep b v := v = scalarValue (res b)`.
-/

namespace LeanCodegenCertify

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.EmitC
open LeanCodegen.EmitC.EntryPointClight
open LeanCodegen.EndToEnd
open LeanCodegen.Source.Claim

/-- **The entry program runs to the word that its `return` casts from `f a`, from a total whose
outputs are a relation (every program).** Let `f.codegen.total` hold at every runtime interface
with scalar arguments `enc a` and outputs the Clight values that `Rep` relates to the result
(`clightValueOutputs`, `total`), and let every Clight value that `Rep` relates to a result `b` be
the Clight value of the scalar `res b` (`value`; for a tagged `Nat` result,
`MemRep.nat.holds Memory.empty`, the scalar `.uint64 (taggedWord n)` of `lean_box(n)`). With the
premises of `entry_runs_of_total` on `program`, `callee`, `entry`, `function` and `enc`, and the
cast of the Clight value of `res (f a)` from the return type of `function` to `int` the 32-bit
integer `word a` in every memory, at every `a` (`converted`), every checked program whose input is
`input` with the entry `callEntry callee temp function (enc a)` appended as `main` runs at every
runtime interface from every initial state to a final state with result `word a`: the call returns
`res (f a)` from every memory and call continuation (`EndToEnd.ReturnsAtCalls.of_totalCorrect` at
the one argument `a` and the one result `res (f a)`: an outcome of the call that `Rep` relates to
`f a` is `scalarValue (res (f a))` by `value`), and `EndToEnd.entryProgram_runs_atCalls_of_cast`
runs the entry. `entry_runs_of_total` is the case
`Rep b v := v = scalarValue (res b)`. -/
theorem entry_runs_of_value_total {A B : Type} {program : CheckedProgram}
    {function : Clight.Function} {enc : A → List LeanCodegen.Runtime.Scalar}
    {Rep : B → Concrete.Value → Prop} {distinguishes : ∀ b b' v, Rep b v → Rep b' v → b = b'}
    {f : A → B} {res : B → LeanCodegen.Runtime.Scalar} {input : Clight.ProgramInput}
    {callee entry temp : Clight.Ident} {word : A → UInt32}
    (total : ∀ runtime, TotalCorrect (clightSystem program runtime function)
      (clightCallInputs program runtime fun a => (enc a).map scalarValue)
      (clightValueOutputs program runtime Rep distinguishes) f)
    (value : ∀ b v, Rep b v → v = scalarValue (res b))
    (input_eq : program.input = input)
    (member : (callee, .function (.internal function)) ∈ program.input.definitions)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (fresh : entry ∉ program.input.definitions.map Prod.fst)
    (parameterTypes : ∀ a, function.parameters.map Prod.snd = (enc a).map scalarCType)
    (converted : ∀ a memory, Scalar.cast (Memory.scalarContext program.composites)
      (scalarValue (res (f a))) function.returnType (.int .i32 .signed Clight.noAttr) memory =
        some (.int (word a))) (a : A) :
    ∀ other : CheckedProgram,
      other.input = zeroParameterProgram input entry (callEntry callee temp function (enc a)) →
      ∀ (runtime : Concrete.Runtime.Interface)
        (state : ClightSemantics.State (clightModel other runtime)),
        ClightSemantics.InitialState (clightModel other runtime) other.input state →
        ∃ traces final,
          ClightSemantics.Steps (clightModel other runtime)
            (Clight1FunctionEntry other runtime) state traces final ∧
          ClightSemantics.FinalState (clightModel other runtime) final (word a) := by
  subst input_eq
  intro other other_input runtime state initial
  have same : other = entryProgram program entry (callEntry callee temp function (enc a)) :=
    CheckedProgram.eq_of_input other_input
  subst same
  -- `ReturnsAtCalls.of_totalCorrect` at the one argument `a` (the type `Unit`) and the one result
  -- `res (f a)`: the total's outcomes at `a`, which `Rep` relates to `f a`, are that result's
  -- Clight value by `value`. Its premise `inj` (two `Unit` values are equal) is proved by cases on
  -- both, not by `rfl`: `rfl` needs eta for `Unit`, which the Rocq import of this proof lacks
  -- (audit/bridge/box/run.sh imports it).
  have returns : ReturnsAtCalls program runtime function (enc a) (res (f a)) :=
    ReturnsAtCalls.of_totalCorrect (enc := fun _ : Unit => enc a) (res := fun _ : Unit => res (f a))
      (inj := fun b b' _ => by cases b; cases b'; rfl) (f := id)
      ⟨fun _ x rep v run => value (f a) v ((total runtime).1 a x rep v run),
        fun _ x rep => (total runtime).2 a x rep⟩ ()
  exact entryProgram_runs_atCalls_of_cast returns member namesNodup fresh (parameterTypes a)
    (converted a) state initial

/-- **The entry program runs to the word that its `return` casts from `f a`, at every argument
`a` (every program).** Let `f.codegen.total` hold at every runtime interface with scalar arguments
`enc a` and a scalar result `res b` (`total`), `program.input` be `input`, `callee` name the
internal function `function` in its definitions (their names distinct), `entry` name none of
them, the parameter types of `function` be the Clight types of `enc a` at every `a`, and the cast
of the Clight value of `res (f a)` from the return type of `function` to `int` be the 32-bit
integer `word a` in every memory, at every `a` (`converted`). Then at every `a`, every checked
program whose input is `input` with the entry `callEntry callee temp function (enc a)` appended
as `main` (`zeroParameterProgram`) runs at every runtime interface from every initial state to a
final state with result `word a` (`entry_runs_of_value_total` at
`Rep b v := v = scalarValue (res b)`, the outputs `clightOutputs`). At an integer return type
`word a` is the 32-bit Clight value of `res (f a)`; at a 64-bit (`long`) return type, the C type
of a UInt64 or USize result, it is the low 32 bits of the 64-bit Clight value
(`Word64.toInt .i32 .signed`), and the run states nothing about the high 32 bits. -/
theorem entry_runs_of_total {A B : Type} {program : CheckedProgram} {function : Clight.Function}
    {enc : A → List LeanCodegen.Runtime.Scalar} {res : B → LeanCodegen.Runtime.Scalar}
    {inj : ∀ b b', scalarValue (res b) = scalarValue (res b') → b = b'} {f : A → B}
    {input : Clight.ProgramInput} {callee entry temp : Clight.Ident} {word : A → UInt32}
    (total : ∀ runtime, TotalCorrect (clightSystem program runtime function)
      (clightCallInputs program runtime fun a => (enc a).map scalarValue)
      (clightOutputs program runtime (fun b => scalarValue (res b)) inj) f)
    (input_eq : program.input = input)
    (member : (callee, .function (.internal function)) ∈ program.input.definitions)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (fresh : entry ∉ program.input.definitions.map Prod.fst)
    (parameterTypes : ∀ a, function.parameters.map Prod.snd = (enc a).map scalarCType)
    (converted : ∀ a memory, Scalar.cast (Memory.scalarContext program.composites)
      (scalarValue (res (f a))) function.returnType (.int .i32 .signed Clight.noAttr) memory =
        some (.int (word a))) (a : A) :
    ∀ other : CheckedProgram,
      other.input = zeroParameterProgram input entry (callEntry callee temp function (enc a)) →
      ∀ (runtime : Concrete.Runtime.Interface)
        (state : ClightSemantics.State (clightModel other runtime)),
        ClightSemantics.InitialState (clightModel other runtime) other.input state →
        ∃ traces final,
          ClightSemantics.Steps (clightModel other runtime)
            (Clight1FunctionEntry other runtime) state traces final ∧
          ClightSemantics.FinalState (clightModel other runtime) final (word a) :=
  entry_runs_of_value_total (Rep := fun b v => v = scalarValue (res b))
    (distinguishes := fun b b' _ h h' => inj b b' (h.symm.trans h')) total (fun _ _ h => h)
    input_eq member namesNodup fresh parameterTypes converted a

end LeanCodegenCertify
