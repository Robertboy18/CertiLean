/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EmitC.ZeroParameterMain
import LeanCodegen.EndToEnd.ExitSevenRocq

/-!
# The `int (void)` entry at `ExitSeven`

`EntryPointClight.zeroParameterMain` at the process entry `ExitSeven.entryPoint` of the module
`main : IO UInt32 := pure 7`: its lowering with the module's Clight context (`lowered`, with
no parameters and no string globals), and `entryProgram`, the assembled program of
`ExitSeven.executable` with the lowered entry at the fresh identifier `entryIdentifier` as its
`main`. `entryProgram?` computes `entryProgram` from the recording (`entryProgram?_eq`);
`audit/bridge/entry/EntryRocqFile.lean` writes its Rocq encoding, for which
`audit/bridge/entry/EntryInitialState.v` proves that CompCert's `Clight.initial_state` holds.
-/

namespace LeanCodegenTest.Program.ZeroParameterMain

open LeanCodegen LeanCodegen.CompCert.V318 LeanCodegen.EmitC LeanCodegen.EmitC.EntryPointClight
open LeanCodegen.EndToEnd

/-- The lowering of the zero-parameter entry of `ExitSeven` with the module's Clight context. -/
noncomputable def lowered : ToClight.LoweredFunction :=
  okValue
    (ToClight.lowerFunction clightContext
      (zeroParameterMain ExitSeven.entryPoint clightContext.target.charSignedness) {})
    (by decide +kernel)

/-- The lowered entry has no parameters, is of type `int (void)` and has no string globals. -/
theorem lowered_facts :
    lowered.function.parameters = [] ∧
      ClightSemantics.functionType lowered.function =
        .function [] (.int .i32 .signed Clight.noAttr) Clight.defaultCallingConvention ∧
      lowered.stringGlobals = [] :=
  ⟨(lowerFunction_zeroParameterMain (eq_okValue _ _)).1,
    (lowerFunction_zeroParameterMain (eq_okValue _ _)).2,
    by decide +kernel⟩

/-- The Clight identifier of `lean_codegen_entry`. -/
def entryIdentifier : Clight.Ident :=
  LP64ClightContext.sourceIdentifier zeroParameterMainName

/-- `entryIdentifier` names no definition of the assembled program of `ExitSeven`. -/
theorem entryIdentifier_fresh :
    entryIdentifier ∉ ExitSeven.executable.assembled.program.definitions.map Prod.fst := by
  decide +kernel

/-- The assembled program of `ExitSeven` with the lowered entry as `main`. -/
noncomputable def entryProgram : Clight.ProgramInput :=
  zeroParameterProgram ExitSeven.executable.assembled.program entryIdentifier lowered.function

/-- The `main` of `entryProgram` is `entryIdentifier`, the lowered entry. -/
theorem entryProgram_main :
    entryProgram.main = entryIdentifier ∧
      entryProgram.definitions.lookup entryIdentifier = some (.function (.internal lowered.function)) :=
  zeroParameterProgram_main _ _ _ entryIdentifier_fresh

/-- `entryProgram`, computed from the recording of `ExitSeven`. -/
def entryProgram? : Option Clight.ProgramInput :=
  (RocqExport.importedInitializers? ExitSeven.recording).bind fun initializers =>
    (RocqExport.assembled? (RocqExport.config initializers) ExitSeven.recording).bind
      fun program =>
        match evaluate (RocqExport.config initializers) ExitSeven.recording with
        | .ok evaluation =>
            evaluation.sections.entryPoint.bind fun entry =>
              match ToClight.lowerFunction clightContext
                  (zeroParameterMain entry clightContext.target.charSignedness) {} with
              | .ok function => some (zeroParameterProgram program entryIdentifier function.function)
              | .error _ => none
        | .error _ => none

/-- The computed program is `entryProgram`. -/
theorem entryProgram?_eq : entryProgram? = some entryProgram := by
  rw [entryProgram?, ExitSeven.importedInitializers?_eq, Option.bind_some]
  change (RocqExport.assembled? ExitSeven.config ExitSeven.recording).bind _ = _
  rw [ExitSeven.assembled?_eq, Option.bind_some]
  change (match evaluate ExitSeven.config ExitSeven.recording with
    | .ok evaluation => _ | .error _ => _) = _
  rw [ExitSeven.evaluation_eq]
  change (ExitSeven.evaluation.sections.entryPoint.bind _) = _
  rw [← Option.some_get ExitSeven.entryPoint_isSome, Option.bind_some]
  change (match ToClight.lowerFunction clightContext
      (zeroParameterMain ExitSeven.entryPoint clightContext.target.charSignedness) {} with
    | .ok function => _ | .error _ => _) = _
  rw [eq_okValue (ToClight.lowerFunction clightContext
      (zeroParameterMain ExitSeven.entryPoint clightContext.target.charSignedness) {})
    (by decide +kernel)]
  rfl

end LeanCodegenTest.Program.ZeroParameterMain
