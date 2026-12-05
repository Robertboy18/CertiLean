/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegenTest.Program.ZeroParameterMain

/-!
# Writing the Rocq file of the `ExitSeven` program with the `int (void)` entry

Run from the repository root (`audit/bridge/entry/run.sh` does):

```bash
lake env lean audit/bridge/entry/EntryRocqFile.lean
```

The command below writes `build/entry/LeanCodegenEntryBackend.v`, the Rocq backend-certificate
file (`RocqEncoding.renderBackendCertificateFile`) of
`LeanCodegenTest.Program.ZeroParameterMain.entryProgram?`, computed by the interpreter: the
assembled program of `ExitSeven.executable` (the module `main : IO UInt32 := pure 7`) with the
lowering of `EntryPointClight.zeroParameterMain` at the fresh identifier of
`lean_codegen_entry` as its `main`. It first checks that `entryProgram?_eq` states
`entryProgram? = some entryProgram` and depends on no axiom beyond `propext`,
`Classical.choice` and `Quot.sound`, so the file is the Rocq encoding of `entryProgram`.
`audit/bridge/entry/EntryInitialState.v` proves CompCert's `Clight.initial_state` at the
program the file defines.
-/

open Lean Elab Command Meta

run_cmd do
  let env ← getEnv
  let some (.thmInfo programEq) :=
      env.find? ``LeanCodegenTest.Program.ZeroParameterMain.entryProgram?_eq
    | throwError "`entryProgram?_eq` is not a theorem"
  let input := Expr.const ``LeanCodegen.CompCert.V318.Clight.ProgramInput []
  let statement :=
    mkApp3 (.const ``Eq [1]) (mkApp (.const ``Option [0]) input)
      (.const ``LeanCodegenTest.Program.ZeroParameterMain.entryProgram? [])
      (mkApp2 (.const ``Option.some [0]) input
        (.const ``LeanCodegenTest.Program.ZeroParameterMain.entryProgram []))
  unless programEq.type == statement do
    throwError "`entryProgram?_eq` does not state \
      `entryProgram? = some entryProgram`:{indentExpr programEq.type}"
  let axioms ← collectAxioms ``LeanCodegenTest.Program.ZeroParameterMain.entryProgram?_eq
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  unless axioms.all allowed.contains do
    throwError "`entryProgram?_eq` depends on {axioms}"
  let some program := LeanCodegenTest.Program.ZeroParameterMain.entryProgram?
    | throwError "the program of `ExitSeven` with the `int (void)` entry is not assembled"
  let file := LeanCodegen.CompCert.V318.RocqEncoding.renderBackendCertificateFile program
  IO.FS.createDirAll "build/entry"
  IO.FS.writeFile "build/entry/LeanCodegenEntryBackend.v" file
  logInfo m!"wrote build/entry/LeanCodegenEntryBackend.v: {file.utf8ByteSize} bytes, \
    {program.definitions.length} definitions"
