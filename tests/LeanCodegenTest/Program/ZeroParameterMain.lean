/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EmitC.ZeroParameterMain
import LeanCodegen.EndToEnd.ExitSeven.Certificate

/-!
# The `int (void)` entry at `ExitSeven`

`EntryPointClight.zeroParameterMain` at the process entry `ExitSeven.entryPoint` of the module
`main : IO UInt32 := pure 7`: its lowering with the module's Clight context (`lowered`, with
no parameters and no string globals), and `entryProgram`, the assembled program of
`ExitSeven.executable` with the lowered entry at the fresh identifier `entryIdentifier` as its
`main`.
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

end LeanCodegenTest.Program.ZeroParameterMain
