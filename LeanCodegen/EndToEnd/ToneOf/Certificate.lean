/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.Target
import LeanCodegen.EndToEnd.ToneOf.Source
import LeanCodegen.Tactic.Codegen.Certificate

/-!
# The checked complete program generated for `tone` and `toneOf`

Every certificate of the generated-C pipeline, built by the kernel for the data
recorded in `EndToEnd.ToneOf.Source`:

* the function-section, file-envelope, and translation-unit certificates for
  `output`, the C file the real emitter produces for the module;
* `header`, the source-stage (pre-`SimplLocals`) slice of Lean 4.35's `lean.h`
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

Each computation is evaluated by the kernel (`decide +kernel` or
`kernel_rfl`); no emitter run occurs in this module.
-/

namespace LeanCodegen.EndToEnd.ToneOf

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC

/-! ## The function section -/

codegen_certificate emit_eq

codegen_certificate initializationText_eq

/-- The decomposition of `output`, from the kernel's checks of the function section. -/
def translationUnit :
    Pipeline.GeneratedCTranslationUnitCertificate moduleName declarationNames
      output resolved runtime clightContext :=
  .ofChecks rfl (by decide +kernel) emit_eq (by decide +kernel)
    (by decide +kernel) initializationText_eq rfl

/-- The function section of `output`, its emission, and its lowering. -/
def functionSectionCertificate :
    Pipeline.FunctionSectionCertificate resolved runtime clightContext
      output :=
  translationUnit.envelope.functionSection

/-! ## Initialization, the header, and the assembled program -/

codegen_certificate build_eq

codegen_certificate render_eq

/-- The complete generated C file and its Clight lowering. -/
def clight :
    Clight.Certificate moduleName declarationNames output resolved
      runtime clightContext :=
  .ofChecks translationUnit build_eq render_eq (by decide +kernel)
    (by decide +kernel)

/--
The source-stage slice of Lean 4.35's preprocessed `lean.h` that generated
code uses, as reconstructed by `Clight1.RuntimeHeader.build`: the bodies of
`lean_box`, `lean_io_result_mk_ok` and the inline natural-number conversions with memory-bound
parameters, and the external declarations of the remaining
runtime functions. No imported initializer is added: generated code declares
those itself.
-/
def header : Program.HeaderBoundary :=
  okValue (Clight1.RuntimeHeader.build clightContext []) (by decide +kernel)

/-- The complete-program certificate of the generated C file `output`. -/
def programCertificate :
    Program.Certificate moduleName declarationNames output resolved
      runtime clightContext header main :=
  .ofChecks clight (by decide +kernel)

/-- The CompCert program assembled from the complete unit and the header. -/
def assembled : Clight.ProgramInput :=
  programCertificate.program

/-- The assembled program with its checked composite environment. -/
def checked : Concrete.CheckedProgram :=
  okValue (Concrete.checkProgram assembled) (by decide +kernel)

codegen_certificate checked_input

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

codegen_certificate lookup_identifier (name := lookup_toneIdentifier) (identifier := toneIdentifier)
    (lowered := toneLowered)

codegen_certificate function_mem (name := toneFunction_mem) (identifier := toneIdentifier)
    (lowered := toneLowered) (lookup := lookup_toneIdentifier)

/-! ## The generated function `toneOf` -/

/-- The C definition the emitter produces for `toneOf`. -/
def toneOfDefinition : Surface.FunctionDefinition :=
  (okValue
      (Direct.emitFunctionDefinition (resolved.context runtime)
        internalToneOfDeclaration)
      (by decide +kernel)).get
    (by decide +kernel)

codegen_certificate definition_eq (name := toneOfDefinition_eq)
    (declaration := internalToneOfDeclaration) (definition := toneOfDefinition)

/-- The checked Clight lowering of `toneOfDefinition`. -/
def toneOfLowered : ToClight.LoweredFunction :=
  okValue (ToClight.lowerFunction clightContext toneOfDefinition {})
    (by decide +kernel)

codegen_certificate lowered_eq (name := toneOfLowered_eq) (definition := toneOfDefinition)
    (lowered := toneOfLowered)

/-- The CompCert identifier of `toneOf`'s C function. -/
def toneOfIdentifier : Clight.Ident :=
  LP64ClightContext.sourceIdentifier toneOfDefinition.name

codegen_certificate lookup_identifier (name := lookup_toneOfIdentifier)
    (identifier := toneOfIdentifier) (lowered := toneOfLowered)

codegen_certificate function_mem (name := toneOfFunction_mem) (identifier := toneOfIdentifier)
    (lowered := toneOfLowered) (lookup := lookup_toneOfIdentifier)

end LeanCodegen.EndToEnd.ToneOf
