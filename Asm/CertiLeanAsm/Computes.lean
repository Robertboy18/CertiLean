/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanAsm.Headline

/-!
# CompCert's assembly of a certified entry computes the Lean definition

`behaves_of_returns`, for every pipeline input `input`: if the call of its function on the
scalars `arguments` returns the scalar `result` (`Returns`), the member, entry-name, parameter-type
and word facts of the entry checks hold, the definitions `extra` are fresh
(`Declarations.freshCheck`), and `program` is a checked program of the entry program of `input`
with `extra` appended whose initial-state check passes, whose Clight translates to `q` that
CompCert compiles to `tp`, then at every external-call model the behaviours of `tp` are exactly
`Terminates E0 (Translate.int32 word)`. It is `behaves_of_runs` at `Declarations.runs_of_returns`:
no run is evaluated, the call is given by its proof.

`computesAt` is the form at a Lean function `f : α → β` with an integer result row: from
`returns : ∀ a, Returns input.program input.function (enc a) (res (f a))` (the statement of
`f.certified.returnsValue`), for every argument `a`, the behaviours of `tp` are exactly
`Terminates E0 (Translate.int32 (word (f a)))`, where `word b` is the cast of the Clight value of
`res b` to the entry's `int` at every return type that passes the test `test` (`value`, a fact of
the row). Its per-input facts are one Boolean check, `Computes.checkAt test`
(`Computes.of_checkAt`), which includes that the return type passes `test`. The tests are
`Computes.isInt`, `Computes.isLong` and `Computes.isWide` (a `long` or a pointer), with their word
facts `Computes.wordCheck_of_isInt` (an `int` value keeps its 32 bits) and
`Computes.wordCheck_of_isWide` (a `long` value is truncated to its low 32 bits at a `long` or
pointer return type; `Computes.wordCheck_of_isLong` is its corollary at `isLong`).

The rows are corollaries of `computesAt`:
- `computes`: an integer result row of at most 32 bits (`value : ∀ b, scalarValue (res b) = .int
  (word b)`, for example `UInt8`, `UInt16`, `UInt32`, and `Bool` and enumerations as `UInt8`) at
  the check `Computes.check`, which is `Computes.checkAt Computes.isInt`;
- `computes_uint32`: a `UInt32` result (a `Char` result as its `UInt32` value), conclusion
  `Terminates E0 (Translate.int32 (f a))`, the Lean definition applied;
- `computes_uint64` and `computes_usize`: a `UInt64` or `USize` result, whose Clight value is the
  `long` of the word (of `(f a).toUInt64` for `USize`), at the check `Computes.checkAt
  Computes.isLong`; conclusion `Terminates E0 (Translate.int32 (f a).toUInt32)`, the low 32 bits
  of the Lean definition applied;
- `computes_nat`: a `Nat` result, whose Clight value is the `long` of its tagged word
  `taggedWord (f a)` (`2 * f a + 1`, returned as a `lean_object *`), at the check
  `Computes.checkAt Computes.isWide`; conclusion
  `Terminates E0 (Translate.int32 (taggedWord (f a)).toUInt32)`, which determines `f a % 2 ^ 31`
  and not `f a`.

All statements are for every pipeline input, every Lean function and every argument; the
premises that remain per program are the checks, the program identity (`entryProgram`), the
translation (`translated`) and the compilation (`compiled`). `Entry.computes_witness` proves them
at one argument of one certified function per use.

`initialCheck_entry`, for every program input: the initial-state check of the program with an
entry appended sees only the type of the entry, since the initial memory gives every function a
one-byte block (`Computes.allocateGlobals_function`) and the initial data read only the symbol
table (`Computes.allocateGlobals_congr`). `initialCheck_callEntry`: so the check of the entry
program of a call does not depend on the argument list, and one kernel check of it covers every
argument.
-/

namespace CertiLean

open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EndToEnd
open CertiLean.EmitC.EntryPointClight
open CompCert4Lean.Common.Events
open CompCert4Lean.Common.ExternalCalls
open CompCert4Lean.Common.Behaviors
open CompCert4Lean.Backend
open CompCert4Lean.X86
open CompCert4Lean.Driver.Compiler

attribute [local instance high] Clight.decEqCType

namespace Computes

/-- Whether a Clight type is an integer type `int` of some size, signedness and attributes. -/
def isInt : Clight.CType → Bool
  | .int _ _ _ => true
  | _ => false

/-- Whether a Clight type is a `long` type of some signedness and attributes. The C types of a
`UInt64` and a `USize` result are `uint64_t` and `size_t`; on the LP64 target of the translation
both are the Clight `unsigned long` (on a 32-bit target `size_t` is `unsigned int`, which passes
`isInt` instead). -/
def isLong : Clight.CType → Bool
  | .long _ _ => true
  | _ => false

/-- Whether a Clight type is a `long` or a pointer type, the 64-bit return types of the LP64
target: those of `isLong` and the `lean_object *` of a `Nat` result. -/
def isWide : Clight.CType → Bool
  | .long _ _ | .pointer _ _ => true
  | _ => false

/-- **The word fact at an integer return type (every function, every scalar).** If the return
type of `function` is an integer type and the Clight value of `result` is the 32-bit integer
`word`, the cast of the entry's `return` gives `word` (`EntryCheck.wordCheck`): a cast between
integer types to `int` keeps a 32-bit value. -/
theorem wordCheck_of_isInt {function : Clight.Function} {result : CertiLean.Runtime.Scalar}
    {word : UInt32} (int : isInt function.returnType = true)
    (value : scalarValue result = .int word) :
    EntryCheck.wordCheck function result word = true := by
  unfold EntryCheck.wordCheck
  rw [value]
  revert int
  cases function.returnType <;> intro int <;> (try cases int) <;> exact decide_eq_true rfl

/-- **The word fact at a `long` or pointer return type (every function, every scalar).** If the
return type of `function` is a `long` or a pointer type and the Clight value of `result` is the
64-bit integer `word`, the cast of the entry's `return` gives its low 32 bits `word.toUInt32`
(`EntryCheck.wordCheck`): CompCert's casts from `long` and from a pointer to `int` truncate. -/
theorem wordCheck_of_isWide {function : Clight.Function} {result : CertiLean.Runtime.Scalar}
    {word : UInt64} (wide : isWide function.returnType = true)
    (value : scalarValue result = .long word) :
    EntryCheck.wordCheck function result word.toUInt32 = true := by
  unfold EntryCheck.wordCheck
  rw [value]
  revert wide
  cases function.returnType <;> intro wide <;> (try cases wide) <;> exact decide_eq_true rfl

/-- **The word fact at a `long` return type (every function, every scalar).**
`wordCheck_of_isWide` at a `long` return type: the cast of the entry's `return` gives the low 32
bits `word.toUInt32` of the 64-bit integer `word`, the Clight value of `result`. -/
theorem wordCheck_of_isLong {function : Clight.Function} {result : CertiLean.Runtime.Scalar}
    {word : UInt64} (long : isLong function.returnType = true)
    (value : scalarValue result = .long word) :
    EntryCheck.wordCheck function result word.toUInt32 = true :=
  wordCheck_of_isWide (by
    revert long; cases function.returnType <;> intro long <;> (try cases long) <;> rfl) value

/-- Whether the lowered definitions of `input` define its function (`EntryCheck.memberCheck`),
`entry` names no definition of its program, the Clight parameter types of its function are those
of `arguments`, and its return type passes `test` (`isInt`, `isLong` or `isWide`). -/
noncomputable def checkAt (test : Clight.CType → Bool) (input : Closing.Input)
    (entry : Clight.Ident) (arguments : List CertiLean.Runtime.Scalar) : Bool :=
  EntryCheck.memberCheck input &&
    decide (entry ∉ input.program.input.definitions.map Prod.fst) &&
    decide (input.function.parameters.map Prod.snd = arguments.map scalarCType) &&
    test input.function.returnType

/-- `checkAt isInt`: whether the lowered definitions of `input` define its function
(`EntryCheck.memberCheck`), `entry` names no definition of its program, the Clight parameter
types of its function are those of `arguments`, and its return type is an integer type
(`isInt`). -/
noncomputable def check (input : Closing.Input) (entry : Clight.Ident)
    (arguments : List CertiLean.Runtime.Scalar) : Bool :=
  checkAt isInt input entry arguments

/-- What `checkAt test input entry arguments` decides (every pipeline input, every test). -/
theorem of_checkAt {test : Clight.CType → Bool} {input : Closing.Input} {entry : Clight.Ident}
    {arguments : List CertiLean.Runtime.Scalar}
    (checked : checkAt test input entry arguments = true) :
    EntryCheck.memberCheck input = true ∧
      entry ∉ input.program.input.definitions.map Prod.fst ∧
      input.function.parameters.map Prod.snd = arguments.map scalarCType ∧
      test input.function.returnType = true := by
  simp only [checkAt, Bool.and_eq_true, decide_eq_true_eq] at checked
  exact ⟨checked.1.1.1, checked.1.1.2, checked.1.2, checked.2⟩

/-- What `check input entry arguments` decides (every pipeline input): `of_checkAt` at
`isInt`. -/
theorem of_check {input : Closing.Input} {entry : Clight.Ident}
    {arguments : List CertiLean.Runtime.Scalar} (checked : check input entry arguments = true) :
    EntryCheck.memberCheck input = true ∧
      entry ∉ input.program.input.definitions.map Prod.fst ∧
      input.function.parameters.map Prod.snd = arguments.map scalarCType ∧
      isInt input.function.returnType = true :=
  of_checkAt checked

end Computes

variable {input : Closing.Input} {entry temp : Clight.Ident}
    {extra : List (Clight.Ident × Clight.GlobDef)} {program : CheckedProgram}
    {q : CompCert4Lean.Cfrontend.Clight.program}
    {cfg : CompCert4Lean.Config.CompilerConfig} {selectionOracle : Selection.SelectionOracle}
    {inlineCfg : Inlining.InliningConfig} {regallocOracle : Allocation.RegallocOracle}
    {enumerationService : Linearize.EnumerationService} {tp : Asm.program}

/-- **CompCert's assembly of the entry of a returning call returns its word (every pipeline
input).** If the call of the function of `input` on the Clight values of `arguments` returns the
Clight value of `result` (`Returns`), the lowered definitions of `input` define its function
(`EntryCheck.memberCheck`), `entry` names no definition of its program, the Clight parameter
types are those of `arguments`, the cast of `result` from the return type to `int` is `word`
(`EntryCheck.wordCheck`), the definitions `extra` are fresh (`Declarations.freshCheck`),
`program` is a checked program of the entry program of `input` with `extra` appended whose
initial-state check passes, the Clight of `program` translates to `q`, and CompCert's
`transf_clight_program` compiles `q` to the x86-64 assembly `tp`, then at every external-call
model `xi` the behaviours of `tp` are exactly `Terminates E0 (Translate.int32 word)`. It is
`behaves_of_runs` at `Declarations.runs_of_returns`. -/
theorem behaves_of_returns {arguments : List CertiLean.Runtime.Scalar}
    {result : CertiLean.Runtime.Scalar} {word : UInt32}
    (returns : Returns input.program input.function arguments result)
    (member : EntryCheck.memberCheck input = true)
    (entryFresh : entry ∉ input.program.input.definitions.map Prod.fst)
    (parameterTypes : input.function.parameters.map Prod.snd = arguments.map scalarCType)
    (wordChecked : EntryCheck.wordCheck input.function result word = true)
    (fresh : Declarations.freshCheck input.program.input entry extra = true)
    (entryProgram : program.input =
      zeroParameterProgram (Declarations.extend input.program.input extra) entry
        (callEntry input.identifier temp input.function arguments))
    (initial : initialCheck program = true)
    (translated : Translate.program program.input = .OK q)
    (compiled : transf_clight_program cfg selectionOracle inlineCfg regallocOracle
      enumerationService q = .OK tp)
    (xi : ExternalCalls) (b : program_behavior) :
    program_behaves (Asm.semantics cfg xi tp) b ↔ b = Terminates E0 (Translate.int32 word) :=
  behaves_of_runs initial translated compiled
    (Declarations.runs_of_returns returns member entryFresh parameterTypes wordChecked fresh
      program entryProgram _) xi b

/-- The remaining entry checks once definition-name uniqueness and callee membership are proved. -/
def Declarations.LinkedInput.checkAt (input : Declarations.LinkedInput) (test : Clight.CType → Bool)
    (entry : Clight.Ident) (arguments : List CertiLean.Runtime.Scalar) : Bool :=
  decide (entry ∉ input.program.input.definitions.map Prod.fst) &&
    decide (input.function.parameters.map Prod.snd = arguments.map scalarCType) &&
    test input.function.returnType

/-- The closing-input check supplies the same entry facts for its linked callee. -/
theorem Declarations.LinkedInput.checkAt_ofClosing {input : Closing.Input}
    {test : Clight.CType → Bool} {entry : Clight.Ident} {arguments : List CertiLean.Runtime.Scalar}
    (checked : Computes.checkAt test input entry arguments = true) :
    (ofClosing input (Computes.of_checkAt checked).1).checkAt test entry arguments = true := by
  obtain ⟨_, fresh, types, tested⟩ := Computes.of_checkAt checked
  simp only [checkAt, ofClosing, Bool.and_eq_true]
  exact ⟨⟨decide_eq_true fresh, decide_eq_true types⟩, tested⟩

/-- The assembly word of a returning call in its original linked program, at any result row. -/
theorem Declarations.LinkedInput.computesAt {input : Declarations.LinkedInput} {α : Sort _} {β : Sort _} {f : α → β}
    {enc : α → List CertiLean.Runtime.Scalar} {res : β → CertiLean.Runtime.Scalar}
    {test : Clight.CType → Bool} {word : β → UInt32}
    (value : ∀ b (function : Clight.Function), test function.returnType = true →
      EntryCheck.wordCheck function (res b) (word b) = true)
    (returns : ∀ a, Returns input.program input.function (enc a) (res (f a))) (a : α)
    (checked : input.checkAt test entry (enc a) = true)
    (fresh : Declarations.freshCheck input.program.input entry extra = true)
    (entryProgram : program.input =
      zeroParameterProgram (Declarations.extend input.program.input extra) entry
        (callEntry input.identifier temp input.function (enc a)))
    (initial : initialCheck program = true)
    (translated : Translate.program program.input = .OK q)
    (compiled : transf_clight_program cfg selectionOracle inlineCfg regallocOracle
      enumerationService q = .OK tp)
    (xi : ExternalCalls) (b : program_behavior) :
    program_behaves (Asm.semantics cfg xi tp) b ↔
      b = Terminates E0 (Translate.int32 (word (f a))) := by
  obtain ⟨⟨entryFresh, parameterTypes⟩, tested⟩ :=
    (show (_ ∧ _) ∧ _ from by simpa only [checkAt, Bool.and_eq_true, decide_eq_true_eq] using checked)
  exact behaves_of_runs initial translated compiled (input.runs (returns a) entryFresh parameterTypes
    (value (f a) _ tested) fresh program entryProgram _) xi b

/-- **CompCert's assembly computes the Lean definition (every pipeline input, every Lean function
with an integer result row, every return-type test, every argument).** If at every Clight
function whose return type passes `test` the cast of the Clight value of `res b` from the return
type to `int` is the 32-bit integer `word b` (`EntryCheck.wordCheck`) for every result `b`, the
call of the function of `input` on the scalars `enc a` returns `res (f a)` for every argument `a`
(the statement of `f.certified.returnsValue`), `Computes.checkAt test input entry (enc a)` passes,
the definitions `extra` are fresh (`Declarations.freshCheck`), `program` is a checked program of
the entry program of `input` at `enc a` with `extra` appended whose initial-state check passes,
the Clight of `program` translates to `q`, and CompCert compiles `q` to `tp`, then at every
external-call model `xi` the behaviours of `tp` are exactly
`Terminates E0 (Translate.int32 (word (f a)))`. It is `behaves_of_returns` at `returns a`. -/
theorem computesAt {α : Sort _} {β : Sort _} {f : α → β}
    {enc : α → List CertiLean.Runtime.Scalar} {res : β → CertiLean.Runtime.Scalar}
    {test : Clight.CType → Bool} {word : β → UInt32}
    (value : ∀ b (function : Clight.Function), test function.returnType = true →
      EntryCheck.wordCheck function (res b) (word b) = true)
    (returns : ∀ a, Returns input.program input.function (enc a) (res (f a))) (a : α)
    (checked : Computes.checkAt test input entry (enc a) = true)
    (fresh : Declarations.freshCheck input.program.input entry extra = true)
    (entryProgram : program.input =
      zeroParameterProgram (Declarations.extend input.program.input extra) entry
        (callEntry input.identifier temp input.function (enc a)))
    (initial : initialCheck program = true)
    (translated : Translate.program program.input = .OK q)
    (compiled : transf_clight_program cfg selectionOracle inlineCfg regallocOracle
      enumerationService q = .OK tp)
    (xi : ExternalCalls) (b : program_behavior) :
    program_behaves (Asm.semantics cfg xi tp) b ↔
      b = Terminates E0 (Translate.int32 (word (f a))) :=
  let ⟨member, entryFresh, parameterTypes, tested⟩ := Computes.of_checkAt checked
  behaves_of_returns (returns a) member entryFresh parameterTypes (value (f a) _ tested) fresh
    entryProgram initial translated compiled xi b

/-- **CompCert's assembly computes the Lean definition (every pipeline input, every Lean function
with an integer result row of at most 32 bits, every argument).** If the Clight value of the
scalar `res b` of every result `b` is the 32-bit integer `word b`, the call of the function of
`input` on the scalars `enc a` returns `res (f a)` for every argument `a` (the statement of
`f.certified.returnsValue`), `Computes.check input entry (enc a)` passes, the definitions `extra`
are fresh (`Declarations.freshCheck`), `program` is a checked program of the entry program of
`input` at `enc a` with `extra` appended whose initial-state check passes, the Clight of
`program` translates to `q`, and CompCert compiles `q` to `tp`, then at every external-call model
`xi` the behaviours of `tp` are exactly `Terminates E0 (Translate.int32 (word (f a)))`. It is
`computesAt` at `Computes.isInt`, with the word fact from `Computes.wordCheck_of_isInt`. -/
theorem computes {α : Sort _} {β : Sort _} {f : α → β}
    {enc : α → List CertiLean.Runtime.Scalar} {res : β → CertiLean.Runtime.Scalar}
    {word : β → UInt32} (value : ∀ b, scalarValue (res b) = .int (word b))
    (returns : ∀ a, Returns input.program input.function (enc a) (res (f a))) (a : α)
    (checked : Computes.check input entry (enc a) = true)
    (fresh : Declarations.freshCheck input.program.input entry extra = true)
    (entryProgram : program.input =
      zeroParameterProgram (Declarations.extend input.program.input extra) entry
        (callEntry input.identifier temp input.function (enc a)))
    (initial : initialCheck program = true)
    (translated : Translate.program program.input = .OK q)
    (compiled : transf_clight_program cfg selectionOracle inlineCfg regallocOracle
      enumerationService q = .OK tp)
    (xi : ExternalCalls) (b : program_behavior) :
    program_behaves (Asm.semantics cfg xi tp) b ↔
      b = Terminates E0 (Translate.int32 (word (f a))) :=
  computesAt (test := Computes.isInt) (fun b _ int => Computes.wordCheck_of_isInt int (value b))
    returns a checked fresh entryProgram initial translated compiled xi b

/-- **CompCert's assembly computes the Lean definition at a `UInt32` result (every pipeline input,
every Lean function to `UInt32`, every argument).** `computes` at the row `.uint32`: if the call
of the function of `input` on `enc a` returns `.uint32 (f a)` for every `a` (the statement of
`f.certified.returnsValue`) and the premises of `computes` hold at `a`, then at every external-call
model `xi` the behaviours of `tp` are exactly `Terminates E0 (Translate.int32 (f a))`. -/
theorem computes_uint32 {α : Sort _} {f : α → UInt32} {enc : α → List CertiLean.Runtime.Scalar}
    (returns : ∀ a, Returns input.program input.function (enc a) (.uint32 (f a))) (a : α)
    (checked : Computes.check input entry (enc a) = true)
    (fresh : Declarations.freshCheck input.program.input entry extra = true)
    (entryProgram : program.input =
      zeroParameterProgram (Declarations.extend input.program.input extra) entry
        (callEntry input.identifier temp input.function (enc a)))
    (initial : initialCheck program = true)
    (translated : Translate.program program.input = .OK q)
    (compiled : transf_clight_program cfg selectionOracle inlineCfg regallocOracle
      enumerationService q = .OK tp)
    (xi : ExternalCalls) (b : program_behavior) :
    program_behaves (Asm.semantics cfg xi tp) b ↔ b = Terminates E0 (Translate.int32 (f a)) :=
  computes (word := fun w => w) (fun _ => rfl) returns a checked fresh entryProgram initial
    translated compiled xi b

/-- **CompCert's assembly computes the low 32 bits of the Lean definition at a `UInt64` result
(every pipeline input, every Lean function to `UInt64`, every argument).** `computesAt` at the row
`.uint64` and `Computes.isLong`: if the call of the function of `input` on `enc a` returns
`.uint64 (f a)` for every `a` (the statement of `f.certified.returnsValue`),
`Computes.checkAt Computes.isLong input entry (enc a)` passes and the other premises of
`computesAt` hold at `a`, then at every external-call model `xi` the behaviours of `tp` are
exactly `Terminates E0 (Translate.int32 (f a).toUInt32)`: the entry's `int` return truncates the
`long` result. -/
theorem computes_uint64 {α : Sort _} {f : α → UInt64} {enc : α → List CertiLean.Runtime.Scalar}
    (returns : ∀ a, Returns input.program input.function (enc a) (.uint64 (f a))) (a : α)
    (checked : Computes.checkAt Computes.isLong input entry (enc a) = true)
    (fresh : Declarations.freshCheck input.program.input entry extra = true)
    (entryProgram : program.input =
      zeroParameterProgram (Declarations.extend input.program.input extra) entry
        (callEntry input.identifier temp input.function (enc a)))
    (initial : initialCheck program = true)
    (translated : Translate.program program.input = .OK q)
    (compiled : transf_clight_program cfg selectionOracle inlineCfg regallocOracle
      enumerationService q = .OK tp)
    (xi : ExternalCalls) (b : program_behavior) :
    program_behaves (Asm.semantics cfg xi tp) b ↔
      b = Terminates E0 (Translate.int32 (f a).toUInt32) :=
  computesAt (res := .uint64) (word := UInt64.toUInt32)
    (fun _ _ long => Computes.wordCheck_of_isLong long rfl) returns a checked fresh entryProgram
    initial translated compiled xi b

/-- **CompCert's assembly computes the low 32 bits of the Lean definition at a `USize` result
(every pipeline input, every Lean function to `USize`, every argument).** `computesAt` at the row
`.usize` of the 64-bit word `(f a).toUInt64` and `Computes.isLong`: if the call of the function of
`input` on `enc a` returns `.usize (f a).toUInt64` for every `a` (the statement of
`f.certified.returnsValue`), `Computes.checkAt Computes.isLong input entry (enc a)` passes and the
other premises of `computesAt` hold at `a`, then at every external-call model `xi` the behaviours
of `tp` are exactly `Terminates E0 (Translate.int32 (f a).toUInt32)`. -/
theorem computes_usize {α : Sort _} {f : α → USize} {enc : α → List CertiLean.Runtime.Scalar}
    (returns : ∀ a, Returns input.program input.function (enc a) (.usize (f a).toUInt64)) (a : α)
    (checked : Computes.checkAt Computes.isLong input entry (enc a) = true)
    (fresh : Declarations.freshCheck input.program.input entry extra = true)
    (entryProgram : program.input =
      zeroParameterProgram (Declarations.extend input.program.input extra) entry
        (callEntry input.identifier temp input.function (enc a)))
    (initial : initialCheck program = true)
    (translated : Translate.program program.input = .OK q)
    (compiled : transf_clight_program cfg selectionOracle inlineCfg regallocOracle
      enumerationService q = .OK tp)
    (xi : ExternalCalls) (b : program_behavior) :
    program_behaves (Asm.semantics cfg xi tp) b ↔
      b = Terminates E0 (Translate.int32 (f a).toUInt32) :=
  computesAt (res := fun w => .usize w.toUInt64) (word := USize.toUInt32)
    (fun w _ long => Computes.wordCheck_of_isLong (word := w.toUInt64) long rfl) returns a checked
    fresh entryProgram initial translated compiled xi b

/-- **CompCert's assembly computes the low 32 bits of the tagged word of the Lean definition at a
`Nat` result (every pipeline input, every Lean function to `Nat`, every argument).** `computesAt`
at the row `.uint64` of the tagged word `taggedWord (f a)` (`2 * f a + 1`, the `lean_object *`
that represents `f a`) and `Computes.isWide`: if the call of the function of `input` on `enc a`
returns `.uint64 (taggedWord (f a))` for every `a` (the statement of `f.certified.returnsValue`),
`Computes.checkAt Computes.isWide input entry (enc a)` passes and the other premises of
`computesAt` hold at `a`, then at every external-call model `xi` the behaviours of `tp` are
exactly `Terminates E0 (Translate.int32 (taggedWord (f a)).toUInt32)`. The word is
`(2 * f a + 1) % 2 ^ 32`, so it determines `f a % 2 ^ 31`, not `f a`. -/
theorem computes_nat {α : Sort _} {f : α → Nat} {enc : α → List CertiLean.Runtime.Scalar}
    (returns : ∀ a, Returns input.program input.function (enc a)
      (.uint64 (Concrete.Runtime.taggedWord (f a)))) (a : α)
    (checked : Computes.checkAt Computes.isWide input entry (enc a) = true)
    (fresh : Declarations.freshCheck input.program.input entry extra = true)
    (entryProgram : program.input =
      zeroParameterProgram (Declarations.extend input.program.input extra) entry
        (callEntry input.identifier temp input.function (enc a)))
    (initial : initialCheck program = true)
    (translated : Translate.program program.input = .OK q)
    (compiled : transf_clight_program cfg selectionOracle inlineCfg regallocOracle
      enumerationService q = .OK tp)
    (xi : ExternalCalls) (b : program_behavior) :
    program_behaves (Asm.semantics cfg xi tp) b ↔
      b = Terminates E0 (Translate.int32 (Concrete.Runtime.taggedWord (f a)).toUInt32) :=
  computesAt (res := fun n => .uint64 (Concrete.Runtime.taggedWord n))
    (word := fun n => (Concrete.Runtime.taggedWord n).toUInt32)
    (fun n _ wide => Computes.wordCheck_of_isWide (word := Concrete.Runtime.taggedWord n) wide rfl)
    returns a checked fresh entryProgram initial translated compiled xi b

/-! ## The initial-state check does not depend on the arguments of the entry -/

namespace Computes

variable {e₁ e₂ : Global.Environment}

/-- The initial data of a global store the same at two environments with the same symbol table
(every environment). -/
theorem storeInitDataList_congr (symbols : e₁.symbolTable = e₂.symbolTable) :
    Global.storeInitDataList e₁ = Global.storeInitDataList e₂ := by
  funext block memory offset data
  induction data generalizing memory offset with
  | nil => rfl
  | cons d rest ih =>
    have stored : Global.storeInitData e₁ memory block offset d =
        Global.storeInitData e₂ memory block offset d := by
      cases d <;> simp only [Global.storeInitData, Global.Environment.findSymbol, symbols]
    simp only [Global.storeInitDataList, stored, ih]

/-- The globals allocate the same at two environments with the same symbol table (every
environment). -/
theorem allocateGlobals_congr (symbols : e₁.symbolTable = e₂.symbolTable) :
    Global.allocateGlobals e₁ = Global.allocateGlobals e₂ := by
  have one : Global.allocateGlobal e₁ = Global.allocateGlobal e₂ := by
    funext memory x
    unfold Global.allocateGlobal
    rw [storeInitDataList_congr symbols]
  funext memory definitions
  induction definitions generalizing memory with
  | nil => rfl
  | cons x rest ih => simp only [Global.allocateGlobals, one, ih]

/-- The globals with a function appended allocate the same whatever the function (every
environment, every list of definitions): a function takes a one-byte block. -/
theorem allocateGlobals_function (environment : Global.Environment) (i : Clight.Ident)
    (g₁ g₂ : Clight.Fundef) : ∀ memory definitions,
    Global.allocateGlobals environment memory (definitions ++ [(i, .function g₁)]) =
      Global.allocateGlobals environment memory (definitions ++ [(i, .function g₂)])
  | _, [] => rfl
  | memory, x :: rest => by
    simp only [List.cons_append, Global.allocateGlobals,
      allocateGlobals_function environment i g₁ g₂ _ rest]

end Computes

/-- **The initial-state check sees only the type of the entry (every program).** For every program
input `input`, identifier `entry` and Clight functions `f₁`, `f₂` of the same type, checked
programs of `zeroParameterProgram input entry f₁` and of `zeroParameterProgram input entry f₂`
have the same initial-state check. -/
theorem initialCheck_entry {input : Clight.ProgramInput} {entry : Clight.Ident}
    {f₁ f₂ : Clight.Function}
    (type : ClightSemantics.functionType f₁ = ClightSemantics.functionType f₂)
    {p₁ p₂ : CheckedProgram} (h₁ : p₁.input = zeroParameterProgram input entry f₁)
    (h₂ : p₂.input = zeroParameterProgram input entry f₂) :
    initialCheck p₁ = initialCheck p₂ := by
  have env : ∀ f, Global.ofProgram (zeroParameterProgram input entry f) =
      (Global.ofProgram input).add (entry, .function (.internal f)) := fun f => by
    simp only [Global.ofProgram, Global.ofDefinitions, zeroParameterProgram, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
  have memory : Global.initialMemory (zeroParameterProgram input entry f₁) =
      Global.initialMemory (zeroParameterProgram input entry f₂) := by
    simp only [Global.initialMemory, env]
    rw [Computes.allocateGlobals_congr
      (e₁ := (Global.ofProgram input).add (entry, .function (.internal f₁)))
      (e₂ := (Global.ofProgram input).add (entry, .function (.internal f₂))) rfl]
    exact Computes.allocateGlobals_function _ entry (.internal f₁) (.internal f₂) _
      input.definitions
  have table : ∀ f b,
      ((Global.ofProgram input).add (entry, .function (.internal f))).definitionTable b =
      if b = (Global.ofProgram input).nextBlock then some (.function (.internal f))
      else (Global.ofProgram input).definitionTable b := fun _ _ => rfl
  unfold initialCheck
  rw [h₁, h₂, memory, env f₁, env f₂]
  have symbol : ((Global.ofProgram input).add (entry, .function (.internal f₁))).findSymbol
      (zeroParameterProgram input entry f₁).main =
      ((Global.ofProgram input).add (entry, .function (.internal f₂))).findSymbol
      (zeroParameterProgram input entry f₂).main := rfl
  rw [symbol]
  generalize Global.initialMemory (zeroParameterProgram input entry f₂) = m
  generalize ((Global.ofProgram input).add (entry, .function (.internal f₂))).findSymbol
      (zeroParameterProgram input entry f₂).main = s
  cases m <;> cases s <;> try rfl
  rename_i block
  simp only [Global.Environment.findFunctionPointer, Global.Environment.findDefinition, table]
  by_cases hb : block = (Global.ofProgram input).nextBlock
  · simp only [hb, ite_true, ClightSemantics.fundefType, type]
  · simp only [hb, ite_false]

/-- **The initial-state check of an entry program does not depend on the arguments (every
program).** Checked programs of the entry programs of `input` that call `callee` with the
function `function` at any two argument lists have the same initial-state check:
`callEntry` is of type `int (void)` at every argument list. -/
theorem initialCheck_callEntry {input : Clight.ProgramInput} {callee : Clight.Ident}
    {function : Clight.Function} {a₁ a₂ : List CertiLean.Runtime.Scalar} {p₁ p₂ : CheckedProgram}
    (h₁ : p₁.input = zeroParameterProgram input entry (callEntry callee temp function a₁))
    (h₂ : p₂.input = zeroParameterProgram input entry (callEntry callee temp function a₂)) :
    initialCheck p₁ = initialCheck p₂ :=
  initialCheck_entry (f₁ := callEntry callee temp function a₁)
    (f₂ := callEntry callee temp function a₂) rfl h₁ h₂

end CertiLean
