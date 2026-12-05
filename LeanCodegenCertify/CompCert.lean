/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Codegen.Certify
import LeanCodegen.EndToEnd.ExportOffsets
import LeanCodegen.CompCert.V318.Rocq
import LeanCodegenCertify.Literals

/-!
# `lake exe certify --compcert`

`lake exe certify --compcert [--package <Package>] <Module> <Directory>` elaborates the source
of `<Module>` as `lake exe certify` does, records its root declaration `main` with the
declarations it uses (`recordingFor`, what `record_codegen main` records) and checks that
the recording is what the compiler and the emitter compute in the module's environment
(`bridgeRecorded`, as `check_bridge`). In a second environment that imports
`EndToEnd.RocqExport` it adds the recording as `main.codegen.record` and the program
`main.codegen.exported : Clight.ProgramInput`, computed by the interpreter, with the theorem

    main.codegen.exported_eq :
      RocqExport.program? main.codegen.record = some main.codegen.exported

checked by the kernel (`addValueReusing`), and prints its axioms; `run` adds the offset theorem
`main.codegen.exported_offsetsInRange` too. It then writes two Rocq files to `<Directory>`:

* `LeanCodegenProgram.v`: `RocqEncoding.renderBackendCertificateFile` of
  `RocqExport.program?` of the recording, computed by the compiled code of the definitions
  the kernel evaluated (the trust in this step is that compiled code computes what the
  definitions say);
* `LeanCodegenRun.v` (`runFile`): the run of that program, with the internal
  `lean_run_main` of `wrap_run_main`, by the Rocq interpreter `run_program_rec` under
  `contract_oracle`, and general Rocq theorems about that interpreter and the contracts
  instantiated on it (the Rocq development they come from is not part of this tree): CompCert's
  Clight semantics of the program terminates
  with the computed trace and result under the runtime contracts, every recorded call is
  sound and in the model of the contracts, the contracts are satisfiable, and the assembly
  CompCert compiles the program to has that behaviour and no other.

Both files are about the program that `RocqExport.program?` computes from the recording, not
about the Clight program that ccomp's front end makes of the emitted C file (`ccomp
-export-clight`): the comparison of `audit/bridge/frontend/c4.sh` finds the two different for
each of the five modules it checks. `ccomp wrapper.c`, for the wrapper of
`audit/bridge/frontend/README.md`, is the intended target; it is not reached, since the step from
one program to the other is not proved. Before the files are written, `Literals.refuse?` stops with
the reason
`literal outside ccomp's C` when ccomp 3.18 does not compile the C file at all.

The exit code is 0
when the files are written, 1 when the module has no `main` or a step fails, and 2 when the
module does not elaborate or the command line is not understood.
-/

open Lean Elab
open LeanCodegen.EndToEnd
open LeanCodegen.Tactic.Codegen

namespace LeanCodegenCertify

/-- The source file of `module`: under the working directory, or under `tests/`. -/
def sourceOf (module : Name) : IO (Option System.FilePath) := do
  let relative := System.mkFilePath (module.components.map toString) |>.addExtension "lean"
  for root in [("." : System.FilePath), "tests"] do
    if ← (root / relative).pathExists then return some (root / relative)
  return none

/-- Allow the next import to run the imported modules' initializers; each import disallows it. -/
def enableInitializers : IO Unit :=
  unsafe enableInitializersExecution

/-- The source file of the elaborations, its line map and the options. -/
structure Context where
  fileName : String
  fileMap : FileMap
  options : Options

/-- The first words of the error by which `Context.run` passes on a runtime exception of its action
(the limit `maxRecDepth` or `maxHeartbeats` reached, `Exception.isRuntime`), which `try`/`catch` in
`CoreM` and `MetaM` does not catch, so that the caller tells it from the other errors
(`runtimeException?`). -/
def runtimeExceptionMark : String := "runtime exception: "

/-- The message of the runtime exception that `Context.run` passed on as `error`, or `none` when
`error` is not one. -/
def runtimeException? (error : IO.Error) : Option String :=
  match error with
  | .userError text => (text.dropPrefix? runtimeExceptionMark).map (·.toString)
  | _ => none

/-- Run `action` on `env` in a fresh elaboration context; the result and the new environment. A
runtime exception of `action` (`Exception.isRuntime`) is the error `runtimeExceptionMark` followed
by its message (`runtimeException?`), every other exception the error of its message. -/
def Context.run {α : Type} (context : Context) (env : Environment)
    (action : Term.TermElabM α) : IO (α × Environment) := do
  let guarded : Term.TermElabM (Except String α) :=
    tryCatchRuntimeEx (.ok <$> action) fun error => do
      if error.isRuntime then return .error (← error.toMessageData.toString) else throw error
  let (value, state) ← (guarded.run' {} {} |>.run' {} {}).toIO
    { fileName := context.fileName, fileMap := context.fileMap, options := context.options,
      maxHeartbeats := 0 } { env }
  match value with
  | .ok value => return (value, state.env)
  | .error message => throw <| IO.userError (runtimeExceptionMark ++ message)

end LeanCodegenCertify

namespace LeanCodegenCertify.CompCert

/-- The options of `--compcert`. -/
structure Arguments where
  package? : Option String := none
  module : Name := .anonymous
  directory? : Option System.FilePath := none

/-- Read the command line after `--compcert`. -/
def parseArguments : List String → Arguments → Option Arguments
  | [], parsed =>
      if parsed.module.isAnonymous || parsed.directory?.isNone then none else some parsed
  | "--package" :: package :: rest, parsed =>
      parseArguments rest { parsed with package? := some package }
  | word :: rest, parsed =>
      if word.startsWith "-" then none
      else if parsed.module.isAnonymous then
        parseArguments rest { parsed with module := word.toName }
      else if parsed.directory?.isNone then
        parseArguments rest { parsed with directory? := some word }
      else none

/-- The usage line of `--compcert`. -/
def usage : String :=
  "usage: lake exe certify --compcert [--package <Package>] <Module> <Directory>"

/-- The fuel of the Rocq run: the number of steps `run_program_rec` may take. -/
def fuel : Nat := 100000

/--
Whether `name` can be written as a Rocq string literal without escapes: it is not empty and
has only ASCII letters, digits and `_`, as the C identifiers of module initializers.
-/
def isPlainIdentifier (name : String) : Bool :=
  !name.isEmpty && name.all fun c => c.isAlphanum || c == '_'

/--
The Rocq run file of the exported program of `module`, whose imported module initializers
(`RocqExport.importedInitializers?`, each once) are `initializers`.
-/
def runFile (module : Name) (initializers : List String) : String :=
  let inits := " :: ".intercalate (initializers.map fun name => s!"\"{name}\"") ++
    (if initializers.isEmpty then "nil" else " :: nil")
  let run := "run_program_rec leancodegen_run_program
          (contract_oracle (Clight.globalenv leancodegen_run_program) leancodegen_inits)
          leancodegen_fuel"
  s!"(** * The exported program of {module} run by CompCert's own Clight semantics

  Written by `lake exe certify --compcert` for the Lean module {module}.
  LeanCodegenProgram.v is the Rocq encoding of `main.codegen.exported`, the
  program the Lean kernel checked to be
  `LeanCodegen.EndToEnd.RocqExport.program?` of the recording of the module
  (`main.codegen.exported_eq`).  [leancodegen_run_program] is that program
  with the internal [lean_run_main] of [wrap_run_main]
  (audit/compcert/LeanRuntimeContracts.v).  [leancodegen_trace] and
  [leancodegen_result] are the trace and the result that [run_program_rec]
  (audit/compcert/ClightExec.v) computes for it under [contract_oracle] in at
  most [leancodegen_fuel] steps; the file does not check if that run does not
  end in that many steps.

  - [leancodegen_clight_terminates]: if [external_functions_sem] satisfies
    [LeanRuntimeContracts] (the runtime functions) and
    [ModuleInitializerContracts leancodegen_inits] (the module initializers,
    including their isolation assumption), then [Clight.semantics1] of
    [leancodegen_run_program] has the behaviour
    [Terminates leancodegen_trace leancodegen_result].
  - [leancodegen_recorded_calls]: every call of the run is sound under the
    contracts, a member of the model [lean_runtime_model leancodegen_inits],
    and a call of a runtime function or of an initializer of
    [leancodegen_inits].
  - [leancodegen_contracts_satisfiable]: the contracts have a model that
    satisfies [extcall_properties].
  - [leancodegen_variables_defined]: the program declares no global
    variable of another compilation unit.
  - [leancodegen_asm_terminates]: if moreover CompCert's
    [transf_clight_program] compiles the program to [tp], then the assembly
    [tp] has that behaviour and no other. *)

From Stdlib Require Import String List ZArith.
From compcert Require Import Coqlib AST Integers Values Memory Events Globalenvs.
From compcert Require Import Ctypes Clight Smallstep Behaviors Errors.
From compcert Require Asm Compiler.
Require Import ClightExec LeanRuntimeContracts.
Require LeanCodegenProgram.
Require DeterminateTermination.

Local Open Scope string_scope.
Local Open Scope list_scope.

(** The program the binary is compiled from. *)
Definition leancodegen_run_program : Clight.program :=
  wrap_run_main LeanCodegenProgram.leancodegen_source_program.

(** The module initializers of the imports of {module}, each once. *)
Definition leancodegen_inits : list string :=
  {inits}.

Definition leancodegen_fuel : nat := {fuel}.

Lemma leancodegen_inits_disjoint: initializers_disjoint leancodegen_inits = true.
Proof. vm_compute. reflexivity. Qed.

(** Every global variable of the program is defined in it: the program names
  no global of another compilation unit.  A syntactic check; it does not
  establish the isolation assumption of [ModuleInitializerContracts]. *)
Lemma leancodegen_variables_defined: variables_defined leancodegen_run_program = true.
Proof. vm_compute. reflexivity. Qed.

Definition leancodegen_call_name (ef: external_function) : string :=
  match ef with EF_external name _ => name | _ => \"other\" end.

(** The trace, the exit code and the external calls of the run, in order. *)
Eval vm_compute in
  match {run} with
  | Some (t, r, cs) =>
      Some (t, Int.unsigned r, map (fun c => leancodegen_call_name c.(c_ef)) cs)
  | None => None
  end.

Definition leancodegen_trace : trace :=
  Eval vm_compute in
  match {run} with
  | Some (t, _, _) => t
  | None => E0
  end.

Definition leancodegen_result : int :=
  Eval vm_compute in
  match {run} with
  | Some (_, r, _) => r
  | None => Int.zero
  end.

Lemma leancodegen_run_shape:
  match {run} with
  | Some (t, r, _) => t = leancodegen_trace /\\ r = leancodegen_result
  | None => False
  end.
Proof. vm_compute. split; reflexivity. Qed.

Theorem leancodegen_clight_terminates:
  LeanRuntimeContracts external_functions_sem ->
  ModuleInitializerContracts leancodegen_inits external_functions_sem ->
  program_behaves (semantics1 leancodegen_run_program)
    (Terminates leancodegen_trace leancodegen_result).
Proof.
  intros C MI.
  exact (run_contracts_terminates leancodegen_run_program leancodegen_inits leancodegen_fuel
           leancodegen_trace leancodegen_result C MI leancodegen_run_shape).
Qed.

Theorem leancodegen_recorded_calls:
  match {run} with
  | Some (_, _, calls) =>
      (LeanRuntimeContracts external_functions_sem ->
       ModuleInitializerContracts leancodegen_inits external_functions_sem ->
       Forall (CallSound (Clight.globalenv leancodegen_run_program)) calls) /\\
      Forall (CallIn (lean_runtime_model leancodegen_inits)
        (Clight.globalenv leancodegen_run_program)) calls /\\
      Forall (CallContracted leancodegen_inits) calls
  | None => False
  end.
Proof.
  pose proof leancodegen_run_shape as S.
  destruct ({run}) as [[[t r] calls]|] eqn:R; [| (try rewrite R in S); exact S].
  split; [|split].
  - intros C MI. exact (recorded_calls_sound _ _ _ _ _ _ C MI R).
  - exact (recorded_calls_in_model _ _ _ _ _ _ leancodegen_inits_disjoint R).
  - exact (recorded_calls_contracted _ _ _ _ _ _ R).
Qed.

Theorem leancodegen_contracts_satisfiable:
  exists sem: string -> signature -> extcall_sem,
    (forall name sg, extcall_properties (sem name sg) sg) /\\
    LeanRuntimeContracts sem /\\ ModuleInitializerContracts leancodegen_inits sem.
Proof.
  exact (lean_runtime_contracts_satisfiable leancodegen_inits leancodegen_inits_disjoint).
Qed.

Theorem leancodegen_asm_terminates:
  forall tp,
  LeanRuntimeContracts external_functions_sem ->
  ModuleInitializerContracts leancodegen_inits external_functions_sem ->
  Compiler.transf_clight_program leancodegen_run_program = OK tp ->
  program_behaves (Asm.semantics tp) (Terminates leancodegen_trace leancodegen_result) /\\
  (forall b, program_behaves (Asm.semantics tp) b ->
    b = Terminates leancodegen_trace leancodegen_result).
Proof.
  intros tp C MI T.
  apply (DeterminateTermination.clight_asm_terminates leancodegen_run_program tp).
  - exact T.
  - exact (leancodegen_clight_terminates C MI).
  - vm_compute. repeat (split || exact I).
Qed.

Print Assumptions leancodegen_clight_terminates.
Print Assumptions leancodegen_recorded_calls.
Print Assumptions leancodegen_contracts_satisfiable.
Print Assumptions leancodegen_asm_terminates.
"

/-- The modules of the environment where the kernel checks `main.codegen.exported_eq`. -/
def exportImports : Array Import :=
  #[{ module := `LeanCodegen.Tactic.Codegen.Certify },
    { module := `LeanCodegen.EndToEnd.ExportOffsets },
    { module := `LeanCodegen.EndToEnd.Evaluation.Certificates }]

/-- Export the program of `main` of the module and write the two Rocq files; the exit code. -/
def run (arguments : Arguments) : IO UInt32 := do
  let some directory := arguments.directory? | IO.eprintln usage; return 2
  let some path ← sourceOf arguments.module
    | IO.eprintln s!"certify: no source file for {arguments.module}"; return 2
  initSearchPath (← findSysroot)
  enableInitializers
  let input ← IO.FS.readFile path
  let options := Elab.async.set {} false
  let inputCtx := Parser.mkInputContext input path.toString
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let header : HeaderSyntax := header
  let (env, messages) ← processHeaderCore header.startPos header.imports header.isModule
    options messages inputCtx (mainModule := arguments.module) (package? := arguments.package?)
    (headerStx? := header)
  -- The environment where the kernel checks `main.codegen.exported_eq` is imported here, before
  -- the first command of the module elaborates, so that no code of the module has run when its
  -- .olean files are read (the threat model, `docs/TRUST.md`, "Untrusted modules").
  enableInitializers
  let exportEnv ← try importModules exportImports options (loadExts := true)
    catch error => IO.eprintln s!"certify --compcert: {error}"; return 1
  let state ← IO.processCommands inputCtx parserState (Command.mkState env messages options)
  let messages := state.commandState.messages
  if messages.hasErrors then
    for message in messages.toList do
      if message.severity == .error then IO.eprintln (← message.toString)
    IO.eprintln s!"certify: {arguments.module} does not elaborate"
    return 2
  let moduleEnv := state.commandState.env
  let context : Context := { fileName := path.toString, fileMap := inputCtx.fileMap, options }
  unless moduleEnv.contains `main do
    IO.eprintln s!"certify: {arguments.module} has no declaration `main`"
    return 1
  try
    let (recording, _) ← context.run moduleEnv (recordingFor #[`main])
    let env := exportEnv.setMainModule arguments.module
    let (added, env) ← context.run env (addRecorded recording).run
    let (recordName, evaluated) ← match added with
      | .ok added => pure added
      | .error rejection => throw <| IO.userError s!"{rejection.phase}: {rejection.reason}"
    if let .error rejection := (← context.run moduleEnv (bridgeRecorded recordName evaluated).run).1
    then throw <| IO.userError s!"{rejection.phase}: {rejection.reason}"
    if let some code ← Literals.refuse? arguments.module evaluated then return code
    let exportedName := `main.codegen.exported
    let equationName := `main.codegen.exported_eq
    let type := mkConst ``LeanCodegen.CompCert.V318.Clight.ProgramInput
    let term := mkApp (mkConst ``RocqExport.program?) (mkConst recordName)
    let ((_, heartbeats, milliseconds), env) ← context.run env
      (addValueReusing none exportedName equationName type term
        (some s!"The program of `main` of `{arguments.module}` that `lake exe certify \
          --compcert` exports, computed by the interpreter and checked by the kernel in \
          `{equationName}`.") false)
    let (axioms, _) ← context.run env (collectAxioms equationName)
    let some program := RocqExport.program? evaluated
      | throw <| IO.userError "RocqExport.program? of the recording is none"
    -- `main.codegen.exported_offsetsInRange :
    --   Clight.ProgramInput.OffsetsInRange main.codegen.exported`
    -- is the instance of the general theorem `RocqExport.program?_offsetsInRange` at
    -- `main.codegen.exported_eq`: every `addressOf` initializer of the program has its offset in
    -- `[0, 2^64)`, the Lean side of `program_in_range` of `audit/bridge/rocq/Program.v`.
    let rangeName := `main.codegen.exported_offsetsInRange
    let rangeType := mkApp (mkConst ``LeanCodegen.CompCert.V318.Clight.ProgramInput.OffsetsInRange)
      (mkConst exportedName)
    let rangeValue := mkApp3 (mkConst ``RocqExport.program?_offsetsInRange) (mkConst recordName)
      (mkConst exportedName) (mkConst equationName)
    let (rangeHeartbeats, env) ← context.run env
      (addDeclHeartbeats (.thmDecl
        { name := rangeName, levelParams := [], type := rangeType, value := rangeValue }))
    let (rangeAxioms, _) ← context.run env (collectAxioms rangeName)
    let some initializers := RocqExport.importedInitializers? evaluated
      | throw <| IO.userError "RocqExport.importedInitializers? of the recording is none"
    let initializers := initializers.eraseDups
    unless initializers.all isPlainIdentifier do
      throw <| IO.userError s!"an imported initializer is not a plain identifier: {initializers}"
    IO.FS.createDirAll directory
    let programFile := LeanCodegen.CompCert.V318.RocqEncoding.renderBackendCertificateFile program
    IO.FS.writeFile (directory / "LeanCodegenProgram.v") programFile
    IO.FS.writeFile (directory / "LeanCodegenRun.v") (runFile arguments.module initializers)
    IO.println s!"module {arguments.module}"
    IO.println s!"kernel checked {equationName} : RocqExport.program? {recordName} = \
      some {exportedName} ({heartbeats} heartbeats, {milliseconds} ms)"
    IO.println s!"axioms of {equationName}: \
      {if axioms.isEmpty then "none" else ", ".intercalate (axioms.toList.map toString)}"
    IO.println s!"kernel checked {rangeName} : Clight.ProgramInput.OffsetsInRange \
      {exportedName} ({rangeHeartbeats} heartbeats)"
    IO.println s!"axioms of {rangeName}: \
      {if rangeAxioms.isEmpty then "none" else ", ".intercalate (rangeAxioms.toList.map toString)}"
    IO.println s!"imported initializers: {initializers}"
    IO.println s!"wrote {directory / "LeanCodegenProgram.v"} ({programFile.utf8ByteSize} bytes) \
      and {directory / "LeanCodegenRun.v"}"
    return 0
  catch error =>
    IO.eprintln s!"certify --compcert: {error}"
    return 1

end LeanCodegenCertify.CompCert
