/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.ExitSeven.Source
import LeanCodegen.EndToEnd.Evaluation
import LeanCodegen.Simulation.Concrete.Main.Program
import LeanCodegen.Tactic.IdentifierNodup
import LeanCodegen.Tactic.Codegen.Certificate
import LeanCodegen.EndToEnd.Target

/-!
# The checked executable program generated for `main : IO UInt32 := pure 7`

`evaluation` is the run of the pipeline on `recording`, the data recorded in
`EndToEnd.ExitSeven.Source`, under `config`, the LP64 configuration whose
header `header` is built by `InlineRuntimeHeaderClight.build`, defines the
`lean.h` inline helpers generated `main` calls as internal functions, and
declares the initializers `importedInitializers` of the imported modules; the
kernel checks `evaluation_eq : evaluate config recording = .ok evaluation`,
and `valid` gives the facts of every stage. From them:

* `importedInitializers_eq`: `importedInitializers` are the imported
  declarations of the generated initialization section, which keeps them out
  of the executable unit, so the header declares them;
  `importedInitializers_startsWith`: each is named `initialize_…`;

* `translationUnit`, the function-section, file-envelope and translation-unit
  certificates for `output`, the C file the transparent emitter produces for
  the module;
* `checks`, the checks `evaluate` does not compute: the typed sections
  `sections` (module initialization and process entry) render to the
  initialization text of `recording`, and the lowered names are fresh for the
  LP64 prelude;
* `programCertificate`, the `Program.Certificate` of the whole file, and
  `checked`, its program with the checked composite environment of the header;
* `entryPoint`, the typed process entry the emitter generates for `main`
  (`entryPoint_hasExitCode`: `main` returns the `UInt32` result as exit code;
  `LeanCodegenTest.EndToEnd.ExampleFacts` checks that `run_main` calls
  `_lean_main()` with no argument list),
  and `executable`, the `Program.ExecutableCertificate` of `programCertificate`
  with that entry point, so `entryPoint = some` holds for this module;
* `checkedExecutable`, `executable` with the kernel-checked separation of the
  `lean_setup_args` and runtime-initializer declarations from the unit's
  function definitions;
* `adapter`, the process-entry adapter certificate of `executable` (the
  zero-parameter wrapper `wrapperIdentifier` around the two-parameter
  generated `main`), and the adapted program `adaptedProgram` checked against
  `header`, whose `EmittedProgram.Certificate`
  (`EmittedProgram.Certificate.ofEntryAdapter` at `adapter`, an example in
  `LeanCodegenTest.EndToEnd.HeaderForms`) keeps every transparent generated-main
  helper, as the generated-main body simulation `Body.exists_execution_returns`
  requires;
* `generatedMain` and `loweringData`, the exact lowering certificate of the
  generated `main` that `adapter` selects and the lowering data of its
  initialization prefix and retained suffix: the `data` argument of
  `EntryAdapter.Certificate.LP64GeneratedMainBodyExecution` for this module.

This is the first recorded module whose generated program has a process entry
point; the header, the CompCert helpers and their composite environment are
the facts `configFacts` of `config`.
-/

namespace LeanCodegen.EndToEnd.ExitSeven

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC
open LeanCodegen.EmitC.GeneratedMain

noncomputable section

/--
The initializers of the modules `Source` imports, as its generated initializer
declares them: `initialize_Init` for both the `Init` import and its meta
import, then the initializers of `LeanCodegen.Tactic.Codegen.Record` and
`LeanCodegen.Tactic.Kernel`.
-/
def importedInitializers : List String :=
  ["initialize_Init", "initialize_Init",
    "initialize_leanCodegen_LeanCodegen_Tactic_Codegen_Record",
    "initialize_leanCodegen_LeanCodegen_Tactic_Kernel"]

/-- `Config.lp64InlineClosure` with a header that declares `importedInitializers`. -/
def config : Config :=
  { Config.lp64InlineClosure with importedInitializers }

kernel_eval configHeader : Program.HeaderBoundary := config.header

/-- The CompCert helpers and `configHeader` define distinct names. -/
theorem configPrelude_nodup :
    ((lp64Helpers ++ configHeader.definitions).map Prod.fst).Nodup := by
  identifiers_nodup

/-- The composite environment of `configHeader`. -/
def configComposites : Concrete.CompositeEnvironment :=
  okValue (Concrete.buildCompositeEnvironment configHeader.compositeTypes)
    (by decide +kernel)

/-- The facts of `config`, each computed once by the kernel. -/
def configFacts : config.Facts where
  header := configHeader
  header_eq := configHeader_eq
  helpers := lp64Helpers
  helpers_eq := lp64Helpers_eq
  prelude_nodup := configPrelude_nodup
  composites := configComposites
  composites_eq := eq_okValue _ _

kernel_eval evaluation : Evaluation := evaluate config recording

codegen_certificate valid (config := config)

/-- The function section of `recording`. -/
def resolved : Resolve.FunctionSection :=
  valid.section

/-- The pinned LP64 target and the recorded closure-arity limit. -/
abbrev runtime : Resolve.RuntimeBoundary :=
  recording.runtime

/-- The C file of the transparent emitter on `recording`. -/
def output : String :=
  evaluation.output recording

/-- The decomposition of `output`, from the checks of `valid`. -/
def translationUnit :
    Pipeline.GeneratedCTranslationUnitCertificate recording.moduleName
      recording.declarationNames output resolved runtime clightContext :=
  valid.translationUnit

/--
The runtime header built by `InlineRuntimeHeaderClight.build` for the LP64
context and the imported initializers `importedInitializers`.
-/
abbrev header : Program.HeaderBoundary :=
  configFacts.header

theorem header_eq :
    InlineRuntimeHeaderClight.build clightContext importedInitializers =
      .ok header :=
  configFacts.header_eq

codegen_certificate render_eq

/--
The imported declarations of the generated initialization section are
`importedInitializers`, the initializers `header` declares.
-/
theorem importedInitializers_eq :
    evaluation.sections.initialization.importedDeclarations =
      importedInitializers := by
  decide +kernel

/-- Every imported initializer of the module is named `initialize_…`. -/
theorem importedInitializers_startsWith :
    ∀ name ∈ importedInitializers, name.startsWith "initialize_" = true := by
  simp [importedInitializers]

codegen_certificate checks (facts := configFacts)

/-- The complete-program certificate of the generated C file `output`. -/
def programCertificate :
    Program.Certificate recording.moduleName recording.declarationNames
      output resolved runtime clightContext header config.main :=
  valid.programCertificate configFacts checks

/-- The assembled program with the checked composite environment of the header. -/
def checked : Concrete.CheckedProgram :=
  valid.program configFacts checks

codegen_certificate checked_input

/-! ## The process entry point -/

theorem entryPoint_isSome : evaluation.sections.entryPoint.isSome = true := by
  decide +kernel

/-- The typed process entry the emitter generates for `main`. -/
def entryPoint : EntryPointClight.Program :=
  evaluation.sections.entryPoint.get entryPoint_isSome

/-- The generated `main` returns the `UInt32` result of `_lean_main` as exit code. -/
theorem entryPoint_hasExitCode : entryPoint.hasExitCode = true := by
  decide +kernel

/-- The complete program of `output` has the process entry `entryPoint`. -/
theorem entryPoint_eq : programCertificate.clight.sections.entryPoint = some entryPoint := by
  kernel_rfl

/-- The source identifier of `main` is CompCert's `prog_main` atom `config.main`. -/
theorem mainIdentifier_eq :
    clightContext.identifier "main" = some config.main := by
  kernel_rfl

/--
The executable certificate of `output`: the complete program `programCertificate` with
the generated process entry `entryPoint`.
-/
def executable :
    Program.ExecutableCertificate recording.moduleName
      recording.declarationNames output resolved runtime clightContext
      header config.main where
  assembled := programCertificate
  entryPoint
  entryPoint_eq
  mainIdentifier_eq

/--
The `lean_setup_args` and runtime-initializer declarations of `executable` are
not shadowed by function definitions of the unit; the kernel evaluates
`checkRuntimeDeclarations`.
-/
theorem runtimeDeclarationSeparation :
    Program.ExecutableRuntimeDeclarationSeparation executable :=
  executable.checkRuntimeDeclarations_isSome_iff.mp (by decide +kernel)

/-- `executable` with its checked runtime-declaration separation. -/
def checkedExecutable :
    Program.CheckedExecutableCertificate recording.moduleName
      recording.declarationNames output resolved runtime clightContext
      header config.main where
  executable
  runtimeDeclarationSeparation

/-! ## The process-entry adapter -/

/-- The identifier of the zero-parameter wrapper that calls generated `main`. -/
def wrapperIdentifier : Clight.Ident :=
  LP64ClightContext.sourceIdentifier "lean_codegen_process_entry"

/-- The identifier of the wrapper's local holding the result of generated `main`. -/
def resultIdentifier : Clight.Ident :=
  LP64ClightContext.sourceIdentifier "lean_codegen_process_result"

/-- The wrapper identifier names no definition of the assembled program. -/
theorem wrapperFresh :
    wrapperIdentifier ∉ executable.assembled.program.definitions.map Prod.fst := by
  decide +kernel

/-- The process-entry adapter certificate of `executable`. -/
def adapter : EntryAdapter.Certificate executable :=
  .ofExecutable executable wrapperIdentifier resultIdentifier
    wrapperFresh

/-- The adapted program checked against `header`. -/
def adaptedProgram : Concrete.CheckedProgram :=
  adapter.lp64_headerCheckedProgram importedInitializers header_eq

/-- The exact lowering certificate of the generated `main` that `adapter` selects. -/
def generatedMain : GeneratedMain.Certificate adapter.occurrence :=
  GeneratedMain.Certificate.ofOccurrence adapter.occurrence

/--
The lowering data of the initialization prefix and the retained suffix of the
generated `main` of `generatedMain`.
-/
def loweringData :
    GeneratedMainSimulation.InitializationPrefixLoweringData generatedMain :=
  GeneratedMainSimulation.InitializationPrefixLoweringData.select generatedMain

end

end LeanCodegen.EndToEnd.ExitSeven
