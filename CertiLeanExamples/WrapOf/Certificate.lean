/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

import all CertiLean.Tactic.Certify.Reduction
import all CertiLeanExamples.WrapOf.Source
public meta import CertiLean.EndToEnd.Evaluation
public meta import CertiLeanExamples.WrapOf.Source
public import CertiLeanExamples.WrapOf.Source
public import CertiLean.Tactic.Certify.Certificate

/-!
# The checked complete program generated for `wrap` and `wrapOf`

`evaluation` is the run of the pipeline on `recording`, the data recorded in
`CertiLeanExamples.WrapOf.Source`, under the pinned LP64 configuration `Config.lp64`; the
kernel checks `evaluation_eq : evaluate Config.lp64 recording = .ok evaluation`,
and `valid` gives the facts of every stage. From them:

* `translationUnit`, the function-section, file-envelope and translation-unit
  certificates for `output`, the C file the transparent emitter produces for
  the module (built by `GeneratedCTranslationUnitCertificate.ofChecks`);
* `checks`, the checks `evaluate` does not compute: the typed sections
  `sections` render to the initialization text of `recording`, and the lowered
  names are fresh for the LP64 prelude;
* `programCertificate`, the `Program.Certificate` of the whole file with the
  shared LP64 header `Config.lp64Facts.header`, and `checked`, its program with
  the checked composite environment of the header;
* `wrapFunction` and `wrapOfFunction`, the two emitted C functions, with their
  Clight lowerings `wrapLowered` and `wrapOfLowered`, and `lookup_wrap`: the
  checked program defines `wrap` under the identifier of its C name.

Each computation is evaluated by the kernel (`decide +kernel`, `kernel_eval`);
no emitter run occurs in this module.
-/

@[expose] public section

namespace CertiLean.EndToEnd.WrapOf

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC

certilean_certificate declarationNames

noncomputable section

kernel_eval evaluation : Evaluation := evaluate Config.lp64 recording

certilean_certificate valid

certilean_certificate resolved

certilean_certificate runtime

certilean_certificate output

certilean_certificate translationUnit (moduleName := recording.moduleName)
    (declarationNames := recording.declarationNames) (context := Config.lp64.context)

certilean_certificate render_eq

certilean_certificate checks

certilean_certificate programCertificate (moduleName := recording.moduleName)
    (declarationNames := recording.declarationNames) (context := Config.lp64.context)

certilean_certificate checked

certilean_certificate checked_input

/-! ## The generated functions -/

/-- The module emits two C functions, the one of `wrap` and the one of `wrapOf`. -/
certilean_certificate definitions_length (length := 2)

/-- The emitted C function of `wrap` and its Clight lowering. -/
certilean_certificate function (name := wrapFunction)

/-- The emitted C function of `wrapOf` and its Clight lowering. -/
certilean_certificate function (name := wrapOfFunction) (index := 1)

/-- The Clight lowering of the C function of `wrap`. -/
certilean_certificate lowered (name := wrapLowered) (function := wrapFunction)

/-- The Clight lowering of the C function of `wrapOf`. -/
certilean_certificate lowered (name := wrapOfLowered) (function := wrapOfFunction)

/-- The CompCert identifier of `wrap`'s C function. -/
certilean_certificate identifier (name := wrapIdentifier)
    (definition := wrapFunction.definition)

certilean_certificate lookup_identifier (name := lookup_wrap) (identifier := wrapIdentifier)
    (lowered := wrapLowered)

certilean_certificate function_mem (name := wrap_mem) (identifier := wrapIdentifier)
    (lowered := wrapLowered) (lookup := lookup_wrap)

end

end CertiLean.EndToEnd.WrapOf
