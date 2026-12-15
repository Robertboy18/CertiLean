/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.Heap.OwnedCall.Source
import CertiLean.EndToEnd.Target
import CertiLean.Simulation.Concrete.Main.Program
import CertiLean.Tactic.Certify.Certificate

/-!
# The checked complete program generated for `field` and `fieldOfOwned`

`evaluation` is the run of the pipeline on `recording`, the data recorded in
`Heap.OwnedCall.Source`, under `Config.lp64InlineClosure`, the LP64 configuration whose header
is built by `InlineRuntimeHeaderClight.build`; the kernel checks
`evaluation_eq : evaluate Config.lp64InlineClosure recording = .ok evaluation`, and `valid` gives
the facts of every stage. From them:

* `translationUnit`, the function-section, file-envelope and translation-unit certificates for
  `output`, the C file the transparent emitter produces for the module;
* the replacement runtime header is `Config.lp64InlineClosureFacts.header`, the header computed
  by `InlineRuntimeHeaderClight.build` for the LP64 context, which carries the Clight1 bodies of
  `lean_ctor_get` and `lean_unbox_uint32`;
* `checks`, the checks `evaluate` does not compute: the typed sections `sections` render to the
  initialization text of `recording`, and the lowered names are fresh for the prelude of the
  header;
* `programCertificate`, the `Program.Certificate` of the whole file, and `checked`, its program
  with the checked composite environment of the replacement header;
* `emittedProgram`, the fact that `checked` keeps every transparent source-stage helper of that
  header, among them the `lean_ctor_get` and `lean_unbox_uint32` that `field` calls, and
  `checked_composites`, its composite environment;
* `fieldFunction` and `fieldOfOwnedFunction`, the two emitted C functions, with their Clight
  lowerings `fieldLowered` and `fieldOfOwnedLowered`, and `lookup_field`: the checked program
  defines `field` under the identifier of its C name.

Each computation is evaluated by the kernel (`decide +kernel`, `kernel_eval`); no emitter run
occurs in this module.
-/

namespace CertiLeanTest.Heap.OwnedCall

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean CertiLean.EndToEnd
open CertiLean.EmitC.GeneratedMain

noncomputable section

kernel_eval evaluation : Evaluation := evaluate Config.lp64InlineClosure recording

certilean_certificate valid (config := Config.lp64InlineClosure)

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

/-! ## The assembled program -/

certilean_certificate render_eq

certilean_certificate checks (facts := Config.lp64InlineClosureFacts)

/-- The complete-program certificate of the generated C file `output`. -/
def programCertificate :
    Program.Certificate recording.moduleName recording.declarationNames output resolved
      runtime clightContext Config.lp64InlineClosureFacts.header Config.lp64InlineClosure.main :=
  valid.programCertificate Config.lp64InlineClosureFacts checks

/-- The assembled program with the checked composite environment of the replacement runtime
header. -/
def checked : Concrete.CheckedProgram :=
  programCertificate.lp64_headerCheckedProgram [] Config.lp64InlineClosureFacts.header_eq

certilean_certificate checked_input

/--
`checked` defines every transparent source-stage helper of the replacement runtime header at its
generated-main identifier, among them `lean_ctor_get` and `lean_unbox_uint32`.
-/
theorem emittedProgram :
    Concrete.Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate checked :=
  Concrete.Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate.ofProgram
    programCertificate [] Config.lp64InlineClosureFacts.header_eq

/-- The composite environment of `checked` is the generated-main layout environment. -/
theorem checked_composites :
    checked.composites = Concrete.Laws.GeneratedMain.Clight1Execution.Layout.composites :=
  rfl

/-! ## The generated functions -/

/-- The module emits two C functions, the ones of `field` and `fieldOfOwned`. -/
certilean_certificate definitions_length (length := 2)

/-- The emitted C function of `field` and its Clight lowering. -/
def fieldFunction : FunctionEvaluation :=
  evaluation.definitions[0]'(by rw [definitions_length]; decide)

/-- The emitted C function of `fieldOfOwned` and its Clight lowering. -/
def fieldOfOwnedFunction : FunctionEvaluation :=
  evaluation.definitions[1]'(by rw [definitions_length]; decide)

/-- The Clight lowering of the C function of `field`. -/
def fieldLowered : ToClight.LoweredFunction :=
  fieldFunction.lowered

/-- The Clight lowering of the C function of `fieldOfOwned`. -/
def fieldOfOwnedLowered : ToClight.LoweredFunction :=
  fieldOfOwnedFunction.lowered

/-- The CompCert identifier of `field`'s C function. -/
def fieldIdentifier : Clight.Ident :=
  LP64ClightContext.sourceIdentifier fieldFunction.definition.name

certilean_certificate lookup_identifier (name := lookup_field) (identifier := fieldIdentifier)
    (lowered := fieldLowered)

end

end CertiLeanTest.Heap.OwnedCall
