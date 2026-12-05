/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import BridgeEmitted
import BridgeGeneralEntry
import LeanCodegen.EndToEnd.ToneOf.Entry
import LeanCodegen.EndToEnd.FlipLoop.Execution
import LeanCodegen.EndToEnd.RocqExport
import LeanCodegen.EndToEnd.Closing.Object

/-!
# Two worked entries for the Rocq composition (short path)

The Rocq theorem `entry_runs_instance` (audit/bridge/compose/ShortPath.v) holds at every exported
`e : BridgeGeneralEntry.Entry` under the imported statement `BridgeGeneralEntry.Entry.Runs e`.
This file gives two such `e`, each with Lean's proof of `Entry.Runs e` (`Entry.runs_of_at` and
`Entry.runs_at` at every runtime interface): worked instances, one example each, not all
programs. Each entry program is `EndToEnd.entryProgram` at the literals of `e`: the program with
the entry `int lean_codegen_entry(void) { $3 = callee(arguments); return $3; }` appended to its
definitions and made `main`.

This file is compiled outside the Lake build, as `Statement.lean` is, and exports only the
literals and the statement `ToneEntryRuns`; the proofs are not exported.

* `toneOfCallee`, `entryIdentifier` (`lean_codegen_entry`), `entryTemp` (`$3`): identifiers as
  literals.
* `toneEntry`: `toneOf` of `tone` (input `BridgeEmitted.toneOfInput`, `EndToEnd.ToneOf.checked`)
  on `[.uint8 1]`, result `.uint32 20`; `toneEntryPremisesAt` proves its premises at every
  runtime interface from `EndToEnd.ToneOf.returns` (at `v := 1`, `toneWord 1 = 20`),
  `toneOfFunction_mem`, `assembled_namesNodup`, `entryIdentifier_fresh` and the input and
  literal equations.
* `ToneEntryRuns` (the statement of the short path before the general apply): every initial state
  of every checked program whose input is `toneEntryInput` (`toneOfInput` with the entry
  `toneOf(1)` appended as `main`) runs, at every runtime interface, to a final state with result
  `20`. It is `Entry.Runs toneEntry` unfolded, and `toneEntryRuns` is one application each of
  the general `BridgeGeneralEntry.Entry.runs_of_at` and `Entry.runs_at`.
* `flipLoopEntry`: `flipLoop` (input `flipLoopInput`, `EndToEnd.FlipLoop.checked`, a self tail
  call that jumps back once on `true`) on `[.uint8 1, .uint8 7]` (`b := true`, `x := 7`), result
  `.uint8 7`; `flipLoopEntryPremisesAt` proves its premises at every runtime interface from
  `EndToEnd.FlipLoop.returns true 7`, `EndToEnd.FlipLoop.function_mem` and evaluation of the
  literals by the kernel, and `flipLoopEntryRuns` proves `Entry.Runs flipLoopEntry`. Its literals
  `flipLoopInput` and `flipLoopFunction` come from `RocqExport.assembled?`;
  `flipLoop_checked_input` and `flipLoop_lowered_function` are one application each of the
  general `BridgeGeneralEntry.input_of_assembled` and `function_of_assembled`.
-/

namespace BridgeShortPath

open LeanCodegen LeanCodegen.CompCert.V318 LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws LeanCodegen.EmitC.EntryPointClight

/-- `toneOf`'s identifier as a literal. -/
kernel_eval toneOfCallee : Clight.Ident := EndToEnd.ToneOf.toneOfIdentifier

/-- `lean_codegen_entry` as a literal. -/
kernel_eval entryIdentifier : Clight.Ident := EndToEnd.ToneOf.entryIdentifier

/-- The temporary `$3` of the entry as a literal. -/
kernel_eval entryTemp : Clight.Ident := EmitC.LP64ClightContext.freshIdentifier 0

/-- The call `toneOf(1)` of `tone`'s program, returning `20`. -/
noncomputable def toneEntry : BridgeGeneralEntry.Entry :=
  ⟨BridgeEmitted.toneOfInput, toneOfCallee, entryIdentifier, entryTemp, BridgeEmitted.toneOfFunction,
    [.uint8 1], .uint32 20, 20⟩

/-- Lean's kernel proves the premises at `toneEntry`, at every runtime interface. -/
theorem toneEntryPremisesAt (runtime : Concrete.Runtime.Interface) :
    toneEntry.PremisesAt runtime := by
  intro program input
  obtain rfl : program = EndToEnd.ToneOf.checked :=
    EndToEnd.CheckedProgram.eq_of_input (input.trans BridgeEmitted.toneOfInput_eq.symm)
  dsimp only [toneEntry]
  rw [← toneOfCallee_eq, ← entryIdentifier_eq, ← BridgeEmitted.toneOfFunction_eq]
  exact ⟨fun memory continuation _ =>
      EndToEnd.ToneOf.returns runtime (v := 1) (by decide) memory continuation,
    EndToEnd.ToneOf.checked_input ▸ EndToEnd.ToneOf.toneOfFunction_mem,
    EndToEnd.ToneOf.checked_input ▸ EndToEnd.ToneOf.assembled_namesNodup,
    EndToEnd.ToneOf.checked_input ▸ EndToEnd.ToneOf.entryIdentifier_fresh,
    by kernel_rfl,
    EndToEnd.converted_of_int (size := .i32) (signedness := .unsigned) (attr := Clight.noAttr)
      (by kernel_rfl) (by rfl)⟩

/-- `toneOfInput` with the entry `int lean_codegen_entry(void) { $3 = toneOf((uint8_t) 1);
return $3; }` appended and made `main`: the input of the entry program of `toneEntry`. -/
noncomputable def toneEntryInput : Clight.ProgramInput :=
  zeroParameterProgram BridgeEmitted.toneOfInput entryIdentifier
    (callEntry toneOfCallee entryTemp BridgeEmitted.toneOfFunction [.uint8 1])

/-- THE STATEMENT of the short path. For every checked program whose input is `toneEntryInput`,
every runtime interface and every initial state (`ClightSemantics.InitialState`: the call of
`main` with no arguments, the empty continuation, at the initial memory of the program), the
Clight steps of `clightModel program runtime` at `Clight1FunctionEntry` reach a final state with
result `20` (`ClightSemantics.FinalState`: `.returning (.int 20) .stop memory`). -/
def ToneEntryRuns : Prop :=
  ∀ (program : CheckedProgram), program.input = toneEntryInput →
    ∀ (runtime : Concrete.Runtime.Interface)
      (state : ClightSemantics.State (clightModel program runtime)),
      ClightSemantics.InitialState (clightModel program runtime) program.input state →
      ∃ traces final,
        ClightSemantics.Steps (clightModel program runtime)
          (Clight1FunctionEntry program runtime) state traces final ∧
        ClightSemantics.FinalState (clightModel program runtime) final 20

/-- Lean's kernel proves `ToneEntryRuns`: `Entry.runs_of_at` and `Entry.runs_at` at `toneEntry`. -/
theorem toneEntryRuns : ToneEntryRuns :=
  BridgeGeneralEntry.Entry.runs_of_at fun runtime =>
    BridgeGeneralEntry.Entry.runs_at (toneEntryPremisesAt runtime)

/--
`flipLoop`'s assembled program as a literal, from `RocqExport.assembled?`, which computes the
program of the certificate from `Config.lp64` and the recording (the certificate's own
definitions are noncomputable, so the interpreter cannot run them).
-/
kernel_eval flipLoopInput : Clight.ProgramInput :=
  EndToEnd.RocqExport.assembled? EndToEnd.Config.lp64 EndToEnd.FlipLoop.recording

/-- The input of `flipLoop`'s checked program is `flipLoopInput` (`input_of_assembled`). -/
theorem flipLoop_checked_input : EndToEnd.FlipLoop.checked.input = flipLoopInput :=
  BridgeGeneralEntry.input_of_assembled EndToEnd.FlipLoop.evaluation_eq EndToEnd.FlipLoop.valid
    EndToEnd.FlipLoop.checks flipLoopInput_eq

/-- `flipLoop`'s identifier as a literal. -/
kernel_eval +compile flipLoopCallee : Clight.Ident :=
  EmitC.LP64ClightContext.sourceIdentifier "lp_leanCodegen_LeanCodegen_EndToEnd_FlipLoop_flipLoop"

theorem flipLoop_identifier : EndToEnd.FlipLoop.identifier = flipLoopCallee := by
  rw [← flipLoopCallee_eq, EndToEnd.FlipLoop.identifier, EndToEnd.FlipLoop.function_name]

/-- `flipLoop`'s Clight function as a literal: the internal function under `flipLoopCallee`. -/
kernel_eval flipLoopFunction : Clight.Function :=
  (EndToEnd.RocqExport.assembled? EndToEnd.Config.lp64 EndToEnd.FlipLoop.recording).bind
    (BridgeGeneralEntry.internalFunction flipLoopCallee)

theorem flipLoop_lowered_function : EndToEnd.FlipLoop.lowered.function = flipLoopFunction :=
  BridgeGeneralEntry.function_of_assembled EndToEnd.FlipLoop.evaluation_eq EndToEnd.FlipLoop.valid
    EndToEnd.FlipLoop.checks (flipLoop_identifier ▸ EndToEnd.FlipLoop.lookup_identifier)
    flipLoopFunction_eq

/-- The call `flipLoop(1, 7)` of `flipLoop`'s program, returning `7`. -/
noncomputable def flipLoopEntry : BridgeGeneralEntry.Entry :=
  ⟨flipLoopInput, flipLoopCallee, entryIdentifier, entryTemp, flipLoopFunction,
    [.uint8 1, .uint8 7], .uint8 7, 7⟩

/-- Lean's kernel proves the premises at `flipLoopEntry`, at every runtime interface. -/
theorem flipLoopEntryPremisesAt (runtime : Concrete.Runtime.Interface) :
    flipLoopEntry.PremisesAt runtime := by
  intro program input
  obtain rfl : program = EndToEnd.FlipLoop.checked :=
    EndToEnd.CheckedProgram.eq_of_input (input.trans flipLoop_checked_input.symm)
  dsimp only [flipLoopEntry]
  refine ⟨?_, ?_, ?_, ?_, by kernel_rfl,
    EndToEnd.converted_of_int (size := .i8) (signedness := .unsigned) (attr := Clight.noAttr)
      (by kernel_rfl) (by rfl)⟩
  · rw [← flipLoop_lowered_function]
    have returns := EndToEnd.FlipLoop.returns true 7
    rw [show EndToEnd.FlipLoop.flipLoop true 7 = 7 by simp [EndToEnd.FlipLoop.flipLoop]] at returns
    exact fun memory continuation _ => returns runtime memory continuation
  · rw [← flipLoop_identifier, ← flipLoop_lowered_function]
    exact EndToEnd.FlipLoop.function_mem
  · rw [flipLoop_checked_input]
    decide +kernel
  · rw [flipLoop_checked_input]
    decide +kernel

/-- Lean's kernel proves `Entry.Runs flipLoopEntry`: `Entry.runs_of_at` and `Entry.runs_at` at
`flipLoopEntry`. -/
theorem flipLoopEntryRuns : flipLoopEntry.Runs :=
  BridgeGeneralEntry.Entry.runs_of_at fun runtime =>
    BridgeGeneralEntry.Entry.runs_at (flipLoopEntryPremisesAt runtime)

end BridgeShortPath

#print axioms BridgeShortPath.toneEntryPremisesAt
#print axioms BridgeShortPath.toneEntryRuns
#print axioms BridgeShortPath.flipLoopEntryPremisesAt
#print axioms BridgeShortPath.flipLoopEntryRuns
