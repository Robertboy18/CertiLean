/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import LeanCodegen.Tactic.Kernel
import LeanCodegenTest.Program.ZeroParameterMain

/-!
# The `int (void)` executable of `ExitSeven` for the Rocq composition

`audit/bridge/compose/run.sh` compiles this file outside the Lake build and exports
`entryInputWith` and `entryLong` with the roots of the step export, into the one import
universe of `rocq/ImportStep.v`; `compose/EntryCompose.v` runs CompCert's Clight semantics on
the `program_of_lean` image of `entryInputWith entryLong` and composes the run with
`lean_transf_clight_program_certificate`.

* `entryInput`: the program `LeanCodegenTest.Program.ZeroParameterMain.entryProgram` as a
  literal: the assembled program of `EndToEnd.ExitSeven.executable` (the module
  `main : IO UInt32 := pure 7`) with the lowering of `EntryPointClight.zeroParameterMain`, the
  function `int lean_codegen_entry(void)`, appended at a fresh identifier after the definitions and
  as `main` (`EmitC/ZeroParameterMain.lean`). The interpreter computes it from
  `entryProgram?`, and Lean's kernel checks `entryInput_eq : entryProgram? = some entryInput`.
* `entryLong`, `entryInputWith`: the literal has one numeral of at least 5000, the `UInt64`
  constant `18446744073709551615` (`SIZE_MAX` in `LEAN_MAX_SMALL_NAT = SIZE_MAX >> 1` of the
  runtime function `lean_usize_to_nat`). `entryInputWith c` is the literal with that constant
  replaced by `c`, and `entryInputWith_entryLong : entryInputWith entryLong = entryInput` (kernel
  definitional equality). The import's `Nat` is unary, so Rocq's `vm_compute` evaluates
  `entryInputWith c` at a variable `c` and never the numeral.
* `entryInputWith_entryProgram`: `entryProgram = entryInputWith entryLong`.

Only `entryInputWith` and `entryLong` are exported: `entryProgram?` and the emitter are not.
-/
namespace BridgeComposeEntry

open LeanCodegen LeanCodegen.CompCert.V318 LeanCodegen.EndToEnd

/--
The program `LeanCodegenTest.Program.ZeroParameterMain.entryProgram` as a literal
(`entryInput_entryProgram`): ExitSeven's assembled program with the `int (void)` entry
`lean_codegen_entry` as its `main`.
-/
kernel_eval entryInput : Clight.ProgramInput :=
  LeanCodegenTest.Program.ZeroParameterMain.entryProgram?

/-- `entryInput` is the program `entryProgram` of the `int (void)` entry of `ExitSeven`. -/
theorem entryInput_entryProgram :
    LeanCodegenTest.Program.ZeroParameterMain.entryProgram = entryInput :=
  Option.some.inj (LeanCodegenTest.Program.ZeroParameterMain.entryProgram?_eq.symm.trans entryInput_eq)

/-- The one numeral of `entryInput` of at least 5000: `SIZE_MAX` of `lean_usize_to_nat`. -/
def entryLong : UInt64 := 18446744073709551615

open Lean Meta in
/-- Add `entryInputWith : UInt64 → Clight.ProgramInput`, the value of `entryInput` with every
occurrence of the quoted `entryLong` replaced by the parameter; fail if a numeral of at least
5000 is left. -/
def addEntryInputWith : MetaM Unit := do
  let some (.defnInfo input) := (← getEnv).find? ``entryInput
    | throwError "entryInput is not a definition"
  let long := toExpr (18446744073709551615 : UInt64)
  unless (input.value.find? (· == long)).isSome do
    throwError "entryInput has no occurrence of {long}"
  let value ← withLocalDeclD `c (mkConst ``UInt64) fun c => do
    let body := input.value.replace fun e => if e == long then some c else none
    if let some big := body.find? fun e => match e with
        | .lit (.natVal n) => n ≥ 5000
        | _ => false then
      throwError "entryInputWith: the numeral {big} is left"
    mkLambdaFVars #[c] body
  addDecl <| .defnDecl {
    name := `BridgeComposeEntry.entryInputWith
    levelParams := []
    type := ← mkArrow (mkConst ``UInt64) input.type
    value
    hints := .regular 0
    safety := .safe }
  modifyEnv (addNoncomputable · `BridgeComposeEntry.entryInputWith)

run_meta addEntryInputWith

/-- `entryInputWith` at `entryLong` is `entryInput`, by kernel definitional equality. -/
theorem entryInputWith_entryLong : entryInputWith entryLong = entryInput := by
  kernel_rfl

/-- The program `entryProgram` is `entryInputWith entryLong`. -/
theorem entryInputWith_entryProgram :
    LeanCodegenTest.Program.ZeroParameterMain.entryProgram = entryInputWith entryLong :=
  entryInput_entryProgram.trans entryInputWith_entryLong.symm

end BridgeComposeEntry

#print axioms BridgeComposeEntry.entryInputWith_entryProgram
