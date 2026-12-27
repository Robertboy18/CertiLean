/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

import all CertiLean.Tactic.Certify.Reduction
import all CertiLeanExamples.CallChain.Source
public meta import CertiLean.EndToEnd.Evaluation
public meta import CertiLeanExamples.CallChain.Source
public import CertiLeanExamples.CallChain.Source
public import CertiLean.Tactic.Certify.Certificate

/-!
# The checked complete program generated for `leaf`, `mid` and `top`

`evaluation` is the run of the pipeline on `recording`, the data recorded in
`CertiLeanExamples.CallChain.Source`, under the pinned LP64 configuration `Config.lp64`; the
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
* `leafFunction`, `midFunction` and `topFunction`, the three emitted C
  functions, with their Clight lowerings `leafLowered`, `midLowered` and
  `topLowered`, and `lookup_leaf`: the checked program defines the function of
  `leaf` under the identifier `leafIdentifier` of its C name.

Each computation is evaluated by the kernel (`decide +kernel`, `kernel_eval`);
no emitter run occurs in this module.
-/

@[expose] public section

namespace CertiLean.EndToEnd.CallChain

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC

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

/-- The module emits three C functions, the ones of `leaf`, `mid` and `top`. -/
certilean_certificate definitions_length (length := 3)

/-- The emitted C function of `leaf` and its Clight lowering. -/
certilean_certificate function (name := leafFunction)

/-- The emitted C function of `mid` and its Clight lowering. -/
certilean_certificate function (name := midFunction) (index := 1)

/-- The emitted C function of `top` and its Clight lowering. -/
certilean_certificate function (name := topFunction) (index := 2)

/-- The Clight lowering of the C function of `leaf`. -/
certilean_certificate lowered (name := leafLowered) (function := leafFunction)

/-- The Clight lowering of the C function of `mid`. -/
certilean_certificate lowered (name := midLowered) (function := midFunction)

/-- The Clight lowering of the C function of `top`. -/
certilean_certificate lowered (name := topLowered) (function := topFunction)

/-- The CompCert identifier of `leaf`'s C function. -/
certilean_certificate identifier (name := leafIdentifier)
    (definition := leafFunction.definition)

certilean_certificate lookup_identifier (name := lookup_leaf) (identifier := leafIdentifier)
    (lowered := leafLowered)

end

end CertiLean.EndToEnd.CallChain
