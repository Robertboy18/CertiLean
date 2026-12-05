/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.CallChain.Source
import LeanCodegen.Tactic.Codegen.Certificate

/-!
# The checked complete program generated for `leaf`, `mid` and `top`

`evaluation` is the run of the pipeline on `recording`, the data recorded in
`EndToEnd.CallChain.Source`, under the pinned LP64 configuration `Config.lp64`; the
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

namespace LeanCodegen.EndToEnd.CallChain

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

/-- The decomposition of `output`, from the checks of `valid`. -/
def translationUnit :
    Pipeline.GeneratedCTranslationUnitCertificate recording.moduleName
      recording.declarationNames output resolved runtime Config.lp64.context :=
  valid.translationUnit

codegen_certificate render_eq

codegen_certificate checks

/-- The complete-program certificate of the generated C file `output`. -/
def programCertificate :
    Program.Certificate recording.moduleName recording.declarationNames
      output resolved runtime Config.lp64.context Config.lp64Facts.header Config.lp64.main :=
  valid.programCertificate Config.lp64Facts checks

/-- The assembled program with the checked composite environment of the header. -/
def checked : Concrete.CheckedProgram :=
  valid.program Config.lp64Facts checks

codegen_certificate checked_input

/-! ## The generated functions -/

/-- The module emits three C functions, the ones of `leaf`, `mid` and `top`. -/
codegen_certificate definitions_length (length := 3)

/-- The emitted C function of `leaf` and its Clight lowering. -/
def leafFunction : FunctionEvaluation :=
  evaluation.definitions[0]'(by rw [definitions_length]; decide)

/-- The emitted C function of `mid` and its Clight lowering. -/
def midFunction : FunctionEvaluation :=
  evaluation.definitions[1]'(by rw [definitions_length]; decide)

/-- The emitted C function of `top` and its Clight lowering. -/
def topFunction : FunctionEvaluation :=
  evaluation.definitions[2]'(by rw [definitions_length]; decide)

/-- The Clight lowering of the C function of `leaf`. -/
def leafLowered : ToClight.LoweredFunction :=
  leafFunction.lowered

/-- The Clight lowering of the C function of `mid`. -/
def midLowered : ToClight.LoweredFunction :=
  midFunction.lowered

/-- The Clight lowering of the C function of `top`. -/
def topLowered : ToClight.LoweredFunction :=
  topFunction.lowered

/-- The CompCert identifier of `leaf`'s C function. -/
def leafIdentifier : Clight.Ident :=
  LP64ClightContext.sourceIdentifier leafFunction.definition.name

codegen_certificate lookup_identifier (name := lookup_leaf) (identifier := leafIdentifier)
    (lowered := leafLowered)

end

end LeanCodegen.EndToEnd.CallChain
