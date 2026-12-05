/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.EmptyByte.Source
import LeanCodegen.EndToEnd.Target
import LeanCodegen.Tactic.Codegen.Certificate

/-!
# The checked complete program generated for `emptyByte`

`evaluation` is the run of the pipeline on `recording`, the data recorded in
`EndToEnd.EmptyByte.Source`, under the LP64 configuration `Config.lp64`; the kernel
checks `evaluation_eq : evaluate Config.lp64 recording = .ok evaluation`, and
`valid` gives the facts of every stage. From them:

* `translationUnit`, the function-section, file-envelope, and translation-unit
  certificates for `output`, the C file the transparent emitter produces for
  the module;
* `unreachableHeader`, the certificate that the shared LP64 header
  `Config.lp64Facts.header` (the Clight1 slice of Lean 4.35's `lean.h` used by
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

namespace LeanCodegen.EndToEnd.EmptyByte

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC

noncomputable section

kernel_eval evaluation : Evaluation := evaluate Config.lp64 recording

codegen_certificate valid

/-- The function section of `recording`. -/
def resolved : Resolve.FunctionSection :=
  valid.section

/-- The pinned LP64 target and the recorded closure-arity limit. -/
abbrev runtime : Resolve.RuntimeBoundary :=
  recording.runtime

/-- The C file of the transparent emitter on `recording`. -/
def output : String :=
  evaluation.output recording

/-! ## The function section -/

/-- The decomposition of `output`, from the checks of `valid`. -/
def translationUnit :
    Pipeline.GeneratedCTranslationUnitCertificate moduleName declarationNames
      output resolved runtime clightContext :=
  valid.translationUnit

/-- The function section of `output`, its emission, and its lowering. -/
def functionSectionCertificate :
    Pipeline.FunctionSectionCertificate resolved runtime clightContext
      output :=
  translationUnit.envelope.functionSection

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

codegen_certificate render_eq

codegen_certificate checks

/-- The complete-program certificate of the generated C file `output`. -/
def programCertificate :
    Program.Certificate moduleName declarationNames output resolved
      runtime clightContext Config.lp64Facts.header Config.lp64.main :=
  valid.programCertificate Config.lp64Facts checks

/-- The assembled program with the checked composite environment of the header. -/
def checked : Concrete.CheckedProgram :=
  valid.program Config.lp64Facts checks

codegen_certificate checked_input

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

codegen_certificate definition_eq

theorem lowered_eq :
    ToClight.lowerFunction clightContext definition {} = .ok lowered :=
  functionEvaluation_valid.2

/-- The CompCert identifier of `emptyByte`'s C function. -/
def identifier : Clight.Ident :=
  LP64ClightContext.sourceIdentifier definition.name

/-- The lowered file unit defines `identifier` as the lowered function. -/
theorem lookup_identifier :
    evaluation.lowered.definitions.lookup identifier =
      some (.function (.internal lowered.function)) := by
  kernel_rfl

end

end LeanCodegen.EndToEnd.EmptyByte
