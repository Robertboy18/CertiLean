/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.Evaluation

/-!
# The program a recording exports to Rocq

For the recording of a module with a process entry `main`, `program?` is the
Clight program that the Rocq side (audit/compcert) runs: the CompCert helpers, the
inline-closure LP64 header that declares the module's imported initializers,
the lowered C file of the recording, and the zero-parameter wrapper
`lean_codegen_process_entry` around the generated two-parameter `main`, which
is the program's `prog_main`. It is computed from stages the interpreter and
the kernel can both run:

* `importedInitializers?`: the imported initializers of the initialization
  section that `Clight.build` builds for the recording;
* `config`: `Config.lp64InlineClosure` with a header that declares them;
* `assembled?`: the header of the configuration, the CompCert helpers, the
  evaluation of the recording, and `Program.assembled`, when every header
  function a lowered function calls is defined (`Program.unresolvedHeaderCallees`);
* `exported?`: `EntryAdapter.adaptProgram` around the lowered `main`, as
  `EntryAdapter.Certificate.program` builds the adapted program.

`LeanCodegen.EndToEnd.ExitSeven.program?_eq` proves that `program?` of the
recording of `EndToEnd.ExitSeven` is the program of its backend composition
theorem. `lake exe certify --compcert` checks `program? r = some p` by the
kernel for the recording `r` of a module with `main`, and writes the Rocq
encoding of `p` with the theorems of the Rocq run.
-/

namespace LeanCodegen.EndToEnd.RocqExport

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC

/-- The identifier of the zero-parameter wrapper that calls generated `main`. -/
def wrapperIdentifier : Clight.Ident :=
  LP64ClightContext.sourceIdentifier "lean_codegen_process_entry"

/-- The identifier of the wrapper's local holding the result of generated `main`. -/
def resultIdentifier : Clight.Ident :=
  LP64ClightContext.sourceIdentifier "lean_codegen_process_result"

/--
The imported initializers of the initialization section that `Clight.build`
builds for `recording`, or `none` when the build fails.
-/
def importedInitializers? (recording : Recording) : Option (List String) :=
  match Clight.build recording.moduleName recording.emitEnvironment
      recording.localDeclarations with
  | .ok sections => some sections.initialization.importedDeclarations
  | .error _ => none

/-- `Config.lp64InlineClosure` with a header that declares `importedInitializers`. -/
def config (importedInitializers : List String) : Config :=
  { Config.lp64InlineClosure with importedInitializers }

/--
The assembled program of `recording` under `config`, from the header of
`config`, the CompCert helpers and the evaluation of `recording`, in the form
`Evaluation.Valid.programCertificate` gives it; `none` when a lowered function
calls a header function whose prototype the lowering dropped and that no
definition supplies (`Program.unresolvedHeaderCallees`, the check
`Evaluation.Checks.resolved`).
-/
def assembled? (config : Config) (recording : Recording) : Option Clight.ProgramInput :=
  match config.header, Program.helperDefinitions config.context,
      evaluate config recording with
  | .ok header, .ok helpers, .ok evaluation =>
      if Program.unresolvedHeaderCallees config.context evaluation.lowered.definitions
          (helpers ++ evaluation.lowered.stringGlobals ++ header.definitions ++
            evaluation.lowered.definitions) = [] then
        some (Program.assembled helpers header evaluation.lowered
          ⟨evaluation.lowered.stringGlobals, List.Perm.refl _⟩ config.main)
      else none
  | _, _, _ => none

/--
`assembled?` with the wrapper `wrapperIdentifier` around the internal function
it defines under `config.main`, as `EntryAdapter.Certificate.program` builds
the adapted program; `none` when `config.main` names no internal function.
-/
def exported? (config : Config) (recording : Recording) : Option Clight.ProgramInput :=
  (assembled? config recording).bind fun program =>
    match program.definitions.lookup config.main with
    | some (.function (.internal mainFunction)) =>
        some (EntryAdapter.adaptProgram program wrapperIdentifier resultIdentifier
          config.main mainFunction)
    | _ => none

/-- `exported?` under the configuration of the imported initializers of `recording`. -/
def program? (recording : Recording) : Option Clight.ProgramInput :=
  (importedInitializers? recording).bind fun initializers =>
    exported? (config initializers) recording

end LeanCodegen.EndToEnd.RocqExport
