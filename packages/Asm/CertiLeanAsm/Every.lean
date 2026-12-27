/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanAsm.Computes

/-!
# CompCert's assembly computes the Lean definition at every argument

`computesEvery`, for every pipeline input `input`, every Lean function `f : α → β` with an integer
result row and every argument `a`: from `returns : ∀ a, Returns input.program input.function
(enc a) (res (f a))` (the statement of `f.certified.returnsValue`) and the per-program checks at ONE
argument `a₀` (`Computes.checkAt`, `Declarations.freshCheck`, `initialCheck` and the translation
of the entry program), the entry program that calls the function on `enc a` translates to some
CompCert4Lean Clight program `q`, and every x86-64 assembly `tp` that CompCert compiles from `q`
has, at every external-call model, exactly the behaviour `Terminates E0 (Translate.int32
(word (f a)))`. The only premise left at `a` is the compile equation of `q`, as in CompCert's own
correctness theorem; the one premise on the encoding is that the Clight types of `enc a` do not
depend on `a` (`rfl` at every encoding of fixed scalar rows).

It is `computesAt` at `a`, with the per-argument facts from those at `a₀`:
- `Computes.checkAt_congr`: `Computes.checkAt` sees the arguments only through their Clight types;
- `Computes.translates`: `Translate.program` succeeds at a program input when it succeeds at one
  with the same composite types, and the entry programs at `enc a` and `enc a₀` have the
  composite types of the program of `input`;
- `initialCheck_callEntry`: the initial-state check does not depend on the arguments of the entry;
- `Declarations.freshCheck` does not mention the arguments.
-/

namespace CertiLean

open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EndToEnd
open CertiLean.EmitC.EntryPointClight
open CompCert4Lean.Common.Events
open CompCert4Lean.Common.Behaviors
open CompCert4Lean.X86
open CompCert4Lean.Driver.Compiler

namespace Computes

/-- `checkAt` sees the arguments only through their Clight types (every test, every pipeline
input, every entry): at two argument lists with the same Clight types it is the same. -/
theorem checkAt_congr {test : Clight.CType → Bool} {input : Closing.Input} {entry : Clight.Ident}
    {a₁ a₂ : List CertiLean.Runtime.Scalar} (types : a₁.map scalarCType = a₂.map scalarCType) :
    checkAt test input entry a₁ = checkAt test input entry a₂ := by
  unfold checkAt
  rw [types]

/-- **The translation succeeds at equal composite types (every program input).** If
`Translate.program` translates `p₁` and `p₂` has the composite types of `p₁`, then it translates
`p₂`: it fails only when CompCert's `build_composite_env` of the translated composite types
fails. -/
theorem translates {p₁ p₂ : Clight.ProgramInput} (types : p₁.compositeTypes = p₂.compositeTypes)
    {q₁ : CompCert4Lean.Cfrontend.Clight.program} (ok : Translate.program p₁ = .OK q₁) :
    ∃ q₂, Translate.program p₂ = .OK q₂ := by
  unfold Translate.program at ok ⊢
  split
  next => exact ⟨_, rfl⟩
  next failed =>
    split at ok
    next built =>
      rw [types, failed] at built
      cases built
    next => cases ok

end Computes

/-- Changing arguments of the same Clight types preserves entry translation and the assembly conclusion,
with the compile equation a premise at each tuple. The callee is the member of the linked program. -/
theorem Declarations.LinkedInput.computesEvery {α : Sort _} {β : Sort _} {f : α → β}
    {enc : α → List CertiLean.Runtime.Scalar} {res : β → CertiLean.Runtime.Scalar}
    {test : Clight.CType → Bool} {word : β → UInt32} {input : Declarations.LinkedInput}
    {entry temp : Clight.Ident} {extra : List (Clight.Ident × Clight.GlobDef)}
    {program : CheckedProgram} {q₀ : CompCert4Lean.Cfrontend.Clight.program}
    (value : ∀ b (function : Clight.Function), test function.returnType = true →
      EntryCheck.wordCheck function (res b) (word b) = true)
    (returns : ∀ a, Returns input.program input.function (enc a) (res (f a))) (a₀ : α)
    (types : ∀ a, (enc a).map scalarCType = (enc a₀).map scalarCType)
    (checked : input.checkAt test entry (enc a₀) = true)
    (fresh : Declarations.freshCheck input.program.input entry extra = true)
    (entryProgram : program.input =
      zeroParameterProgram (Declarations.extend input.program.input extra) entry
        (callEntry input.identifier temp input.function (enc a₀)))
    (initial : initialCheck program = true)
    (translated : Translate.program program.input = .OK q₀) (a : α) :
    ∃ q, Translate.program (zeroParameterProgram (Declarations.extend input.program.input extra)
        entry (callEntry input.identifier temp input.function (enc a))) = .OK q ∧
      ∀ cfg selectionOracle inlineCfg regallocOracle enumerationService tp,
        transf_clight_program cfg selectionOracle inlineCfg regallocOracle enumerationService q =
          .OK tp →
        ∀ xi b, program_behaves (Asm.semantics cfg xi tp) b ↔
          b = Terminates E0 (Translate.int32 (word (f a))) := by
  let p : CheckedProgram :=
    ⟨zeroParameterProgram (Declarations.extend input.program.input extra) entry
      (callEntry input.identifier temp input.function (enc a)),
      input.program.composites, input.program.compositeCheck⟩
  rw [entryProgram] at translated
  obtain ⟨q, translatedAt⟩ := Computes.translates (p₂ := p.input) (by rfl) translated
  exact ⟨q, translatedAt, fun _ _ _ _ _ _ compiled xi b =>
    input.computesAt value returns a (by unfold checkAt at checked ⊢; rw [types]; exact checked) fresh
      (program := p) rfl ((initialCheck_callEntry rfl entryProgram).trans initial)
      translatedAt compiled xi b⟩

/-- **CompCert's assembly computes the Lean definition at every argument (every pipeline input,
every Lean function with an integer result row, every return-type test, every argument).** If at
every Clight function whose return type passes `test` the cast of the Clight value of `res b` to
`int` is the 32-bit integer `word b` (`EntryCheck.wordCheck`) for every result `b`, the call of the
function of `input` on the scalars `enc a` returns `res (f a)` for every argument `a` (the statement
of `f.certified.returnsValue`), the Clight types of `enc a` are those of `enc a₀` for every `a`, and
at the one argument `a₀` the check `Computes.checkAt test input entry (enc a₀)` passes, the
definitions `extra` are fresh (`Declarations.freshCheck`), and `program` is a checked program of
the entry program of `input` at `enc a₀` with `extra` appended whose initial-state check passes
and whose Clight translates to `q₀`, then at every argument `a` the entry program of `input` at
`enc a` with `extra` appended translates to some `q`, and for every configuration and oracles of
CompCert's `transf_clight_program` that compile `q` to an x86-64 assembly `tp`, at every
external-call model `xi` the behaviours of `tp` are exactly
`Terminates E0 (Translate.int32 (word (f a)))`. The compile equation stays a premise at each
argument, as in CompCert's correctness theorem. It is `computesAt` at `a` with the checked program
of the entry program at `enc a`. -/
theorem computesEvery {α : Sort _} {β : Sort _} {f : α → β}
    {enc : α → List CertiLean.Runtime.Scalar} {res : β → CertiLean.Runtime.Scalar}
    {test : Clight.CType → Bool} {word : β → UInt32} {input : Closing.Input}
    {entry temp : Clight.Ident} {extra : List (Clight.Ident × Clight.GlobDef)}
    {program : CheckedProgram} {q₀ : CompCert4Lean.Cfrontend.Clight.program}
    (value : ∀ b (function : Clight.Function), test function.returnType = true →
      EntryCheck.wordCheck function (res b) (word b) = true)
    (returns : ∀ a, Returns input.program input.function (enc a) (res (f a))) (a₀ : α)
    (types : ∀ a, (enc a).map scalarCType = (enc a₀).map scalarCType)
    (checked : Computes.checkAt test input entry (enc a₀) = true)
    (fresh : Declarations.freshCheck input.program.input entry extra = true)
    (entryProgram : program.input =
      zeroParameterProgram (Declarations.extend input.program.input extra) entry
        (callEntry input.identifier temp input.function (enc a₀)))
    (initial : initialCheck program = true)
    (translated : Translate.program program.input = .OK q₀) (a : α) :
    ∃ q, Translate.program (zeroParameterProgram (Declarations.extend input.program.input extra)
        entry (callEntry input.identifier temp input.function (enc a))) = .OK q ∧
      ∀ cfg selectionOracle inlineCfg regallocOracle enumerationService tp,
        transf_clight_program cfg selectionOracle inlineCfg regallocOracle enumerationService q =
          .OK tp →
        ∀ xi b, program_behaves (Asm.semantics cfg xi tp) b ↔
          b = Terminates E0 (Translate.int32 (word (f a))) :=
  Declarations.LinkedInput.computesEvery (input := .ofClosing input (Computes.of_checkAt checked).1)
    value returns a₀ types (Declarations.LinkedInput.checkAt_ofClosing checked) fresh entryProgram
    initial translated a

end CertiLean
