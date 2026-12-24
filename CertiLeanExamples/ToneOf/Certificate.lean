/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Target
import CertiLeanExamples.ToneOf.Source
import CertiLean.Tactic.Certify.Certificate

/-!
# The checked complete program generated for `tone` and `toneOf`

Every certificate of the generated-C pipeline, built by the kernel for the data
recorded in `CertiLeanExamples.ToneOf.Source`:

* the function-section, file-envelope, and translation-unit certificates for
  `output`, the C file the real emitter produces for the module; `output`,
  `functionSection`, `initializationText` and `runtime` are added by
  `certilean_certificate`, and the kernel checks that the transparent emitter on
  `recording` produces `functionSection` and `initializationText` (`emit_eq`,
  `initializationText_eq`);
* `header`, the source-stage (pre-`SimplLocals`) slice of Lean 4.37's `lean.h`
  used by generated code, as computed by `Clight1.RuntimeHeader.build` for the
  LP64 context;
* `programCertificate`, the `Program.Certificate` of the whole file, whose
  assembled CompCert program is `assembled`;
* `checked`, the program with its checked composite environment, on which the
  concrete Clight model is defined;
* for each of `tone` and `toneOf`, its emitted C definition, its checked Clight
  lowering, and the membership of the lowered function in the assembled
  program under the CompCert identifier of its C name (`toneIdentifier` for
  `tone`).

Each computation is evaluated by the kernel (`decide +kernel` or `kernel_rfl`);
no proof runs Lean's compiler or emitter (`check_bridge recording`
in `CertiLeanExamples.ToneOf.Source` runs them outside any proof).
-/

namespace CertiLean.EndToEnd.ToneOf

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC

certilean_certificate runtime

certilean_certificate functionSection

certilean_certificate initializationText

certilean_certificate output

/-! ## The function section -/

certilean_certificate emit_eq

certilean_certificate initializationText_eq

certilean_certificate translationUnit

certilean_certificate functionSectionCertificate

/-! ## Initialization, the header, and the assembled program -/

certilean_certificate build_eq

certilean_certificate render_eq

certilean_certificate clight

/--
The source-stage slice of Lean 4.37's preprocessed `lean.h` that generated
code uses, as reconstructed by `Clight1.RuntimeHeader.build`: the bodies of
`lean_box`, `lean_io_result_mk_ok` and the inline natural-number conversions with memory-bound
parameters, and the external declarations of the remaining
runtime functions. No imported initializer is added: generated code declares
those itself.
-/
def header : Program.HeaderBoundary :=
  okValue (Clight1.RuntimeHeader.build clightContext []) (by decide +kernel)

certilean_certificate programCertificate (header := header)

certilean_certificate assembled

certilean_certificate checked

certilean_certificate checked_input

/-! ## The generated function `tone` -/

/-- The C definition the emitter produces for `tone`. -/
def toneDefinition : Surface.FunctionDefinition :=
  (okValue
      (Direct.emitFunctionDefinition (resolved.context runtime)
        internalToneDeclaration)
      (by decide +kernel)).get
    (by decide +kernel)

/-- The checked Clight lowering of `toneDefinition`. -/
def toneLowered : ToClight.LoweredFunction :=
  okValue (ToClight.lowerFunction clightContext toneDefinition {})
    (by decide +kernel)

/-- The CompCert identifier of `tone`'s C function. -/
def toneIdentifier : Clight.Ident :=
  LP64ClightContext.sourceIdentifier toneDefinition.name

certilean_certificate lookup_identifier (name := lookup_toneIdentifier) (identifier := toneIdentifier)
    (lowered := toneLowered)

certilean_certificate function_mem (name := toneFunction_mem) (identifier := toneIdentifier)
    (lowered := toneLowered) (lookup := lookup_toneIdentifier)

/-! ## The generated function `toneOf` -/

/-- The C definition the emitter produces for `toneOf`. -/
def toneOfDefinition : Surface.FunctionDefinition :=
  (okValue
      (Direct.emitFunctionDefinition (resolved.context runtime)
        internalToneOfDeclaration)
      (by decide +kernel)).get
    (by decide +kernel)

certilean_certificate definition_eq (name := toneOfDefinition_eq)
    (declaration := internalToneOfDeclaration) (definition := toneOfDefinition)

/-- The checked Clight lowering of `toneOfDefinition`. -/
def toneOfLowered : ToClight.LoweredFunction :=
  okValue (ToClight.lowerFunction clightContext toneOfDefinition {})
    (by decide +kernel)

certilean_certificate lowered_eq (name := toneOfLowered_eq) (definition := toneOfDefinition)
    (lowered := toneOfLowered)

/-- The CompCert identifier of `toneOf`'s C function. -/
def toneOfIdentifier : Clight.Ident :=
  LP64ClightContext.sourceIdentifier toneOfDefinition.name

certilean_certificate lookup_identifier (name := lookup_toneOfIdentifier)
    (identifier := toneOfIdentifier) (lowered := toneOfLowered)

certilean_certificate function_mem (name := toneOfFunction_mem) (identifier := toneOfIdentifier)
    (lowered := toneOfLowered) (lookup := lookup_toneOfIdentifier)

end CertiLean.EndToEnd.ToneOf
