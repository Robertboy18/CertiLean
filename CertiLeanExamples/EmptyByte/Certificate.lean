/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

import all CertiLean.Tactic.Certify.Reduction
public meta import CertiLean.EndToEnd.Evaluation
import all CertiLeanExamples.EmptyByte.Source
public import CertiLeanExamples.EmptyByte.Source
public import CertiLean.EndToEnd.Target
public import CertiLean.Tactic.Certify.Certificate

/-!
# The checked complete program generated for `emptyByte`

`evaluation` is the run of the pipeline on `recording`, the data recorded in
`CertiLeanExamples.EmptyByte.Source`, under the LP64 configuration `Config.lp64`; the kernel
checks `evaluation_eq : evaluate Config.lp64 recording = .ok evaluation`, and
`valid` gives the facts of every stage. From them:

* `translationUnit`, the function-section, file-envelope, and translation-unit
  certificates for `output`, the C file the transparent emitter produces for
  the module;
* `unreachableHeader`, the certificate that the shared LP64 header
  `Config.lp64Facts.header` (the Clight1 slice of Lean 4.37's `lean.h` used by
  generated code) declares `lean_internal_panic_unreachable` externally;
* `checks`, the checks `evaluate` does not compute: the typed sections
  `sections` render to the initialization text of `recording` (`simp` unfolds
  the well-founded renderers, then the kernel compares the strings), and the
  lowered names are fresh for the LP64 prelude;
* `programCertificate`, the `Program.Certificate` of the whole file; and
* `checked`, its program with the checked composite environment of the header,
  on which the concrete Clight model is defined.

The header, the CompCert helpers, and their composite environment are the
facts `Config.lp64Facts`, checked once in `EndToEnd.Config`.
-/

@[expose] public section

namespace CertiLean.EndToEnd.EmptyByte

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

/-! ## The function section -/

certilean_certificate translationUnit

certilean_certificate functionSectionCertificate

/-! ## The header and the assembled program -/

/--
The header declares `lean_internal_panic_unreachable` as an external function
of the LP64 context.
-/
theorem unreachableHeader :
    Nonempty
      (UnreachableHeaderClight.HeaderBoundaryCertificate clightContext
        Config.lp64Facts.header) :=
  Clight1.RuntimeHeader.externalBoundaryCertificate_of_build _ _ _
    (UnreachableHeaderClight.spec _)
    (UnreachableHeaderClight.spec_mem_externalSpecs _) Config.lp64Facts.header_eq

certilean_certificate render_eq

certilean_certificate checks

certilean_certificate programCertificate

certilean_certificate checked

certilean_certificate checked_input

/-! ## The generated function -/

/-- The C definition of `emptyByte` and its Clight lowering, the one function of `evaluation`. -/
def functionEvaluation : FunctionEvaluation :=
  evaluation.definitions[0]'(by decide +kernel)

/-- The C definition the emitter produces for `emptyByte`. -/
def definition : Surface.FunctionDefinition :=
  functionEvaluation.definition

/-- The checked Clight lowering of `definition`. -/
def lowered : ToClight.LoweredFunction :=
  functionEvaluation.lowered

/--
The emitter produces `definition` for `emptyByte`, and `definition` lowers to
`lowered` from the empty string table.
-/
theorem functionEvaluation_valid :
    Direct.emitFunctionDefinition (resolved.context runtime)
        internalDeclaration =
      .ok (some definition) ∧
    ToClight.lowerFunction clightContext definition {} = .ok lowered := by
  obtain ⟨declaration, member, emitted, lowers⟩ :=
    valid.stages.definitions_valid functionEvaluation (List.getElem_mem _)
  obtain rfl : declaration = internalDeclaration := List.mem_singleton.mp member
  exact ⟨emitted, lowers⟩

certilean_certificate definition_eq

/-- `definition` lowers to `lowered` from the empty string table. -/
theorem lowered_eq :
    ToClight.lowerFunction clightContext definition {} = .ok lowered :=
  functionEvaluation_valid.2

/-- The CompCert identifier of `emptyByte`'s C function. -/
certilean_certificate identifier

/-- The lowered file unit defines `identifier` as the lowered function. -/
theorem lookup_identifier :
    evaluation.lowered.definitions.lookup identifier =
      some (.function (.internal lowered.function)) := by
  kernel_rfl

end

end CertiLean.EndToEnd.EmptyByte
