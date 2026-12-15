/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.FieldOf.Source
import CertiLean.EndToEnd.Target
import CertiLean.Simulation.Concrete.Main.Program
import CertiLean.Tactic.Certify.Certificate

/-!
# The checked complete program generated for `field` and `fieldOf`

`evaluation` is the run of the pipeline on `recording`, the data recorded in
`EndToEnd.FieldOf.Source`, under `Config.lp64InlineClosure`, the LP64 configuration whose header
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
* `fieldFunction` and `fieldOfFunction`, the two emitted C functions, with their Clight lowerings
  `fieldLowered` and `fieldOfLowered`, and `lookup_field`: the checked program defines `field`
  under the identifier of its C name.

Each computation is evaluated by the kernel (`decide +kernel`, `kernel_eval`); no emitter run
occurs in this module.
-/

namespace CertiLean.EndToEnd.FieldOf

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain

noncomputable section

kernel_eval evaluation : Evaluation := evaluate Config.lp64InlineClosure recording

certilean_certificate valid (config := Config.lp64InlineClosure)

certilean_certificate resolved

certilean_certificate runtime

certilean_certificate output

certilean_certificate translationUnit (moduleName := recording.moduleName)
    (declarationNames := recording.declarationNames)

/-! ## The assembled program -/

certilean_certificate render_eq

certilean_certificate checks (facts := Config.lp64InlineClosureFacts)

certilean_certificate programCertificate (moduleName := recording.moduleName)
    (declarationNames := recording.declarationNames)
    (header := Config.lp64InlineClosureFacts.header) (main := Config.lp64InlineClosure.main)
    (facts := Config.lp64InlineClosureFacts)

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

/-- The module emits two C functions, the ones of `field` and `fieldOf`. -/
certilean_certificate definitions_length (length := 2)

/-- The emitted C function of `field` and its Clight lowering. -/
certilean_certificate function (name := fieldFunction)

/-- The emitted C function of `fieldOf` and its Clight lowering. -/
certilean_certificate function (name := fieldOfFunction) (index := 1)

/-- The Clight lowering of the C function of `field`. -/
def fieldLowered : ToClight.LoweredFunction :=
  fieldFunction.lowered

/-- The Clight lowering of the C function of `fieldOf`. -/
def fieldOfLowered : ToClight.LoweredFunction :=
  fieldOfFunction.lowered

/-- The CompCert identifier of `field`'s C function. -/
def fieldIdentifier : Clight.Ident :=
  LP64ClightContext.sourceIdentifier fieldFunction.definition.name

certilean_certificate lookup_identifier (name := lookup_field) (identifier := fieldIdentifier)
    (lowered := fieldLowered)

end

end CertiLean.EndToEnd.FieldOf
