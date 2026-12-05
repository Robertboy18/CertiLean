/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.JoinLit.Source
import LeanCodegen.EndToEnd.Target
import LeanCodegen.Runtime.Header.UInt8DecEq
import LeanCodegen.Tactic.Codegen.Certificate

/-!
# The checked complete program generated for `joinLit`

Every certificate of the generated-C pipeline, built by the kernel for the data
recorded in `EndToEnd.JoinLit.Source`:

* the function-section, file-envelope, and translation-unit certificates for
  `output`, the C file the real emitter produces for the module;
* `programCertificate`, the `Program.Certificate` of the whole file with the
  shared LP64 header `Config.lp64Facts.header` (the slice of Lean 4.35's
  `lean.h` used by generated code), whose assembled CompCert program is
  `assembled`;
* `checked`, the program with its checked composite environment, on which the
  concrete Clight model is defined; and
* `uint8DecEq_mem` and `uint8DecEq_count`: the only definition of `lean_uint8_dec_eq` in
  `assembled` is the internal function `UInt8DecEqHeaderClight.function`, the table body that the
  lowered unit adds (`ToClight.headerBodies`), not an external for the generated prototype.

Each computation is evaluated by the kernel (`decide +kernel` or
`kernel_rfl`); no emitter run occurs in this module.
-/

namespace LeanCodegen.EndToEnd.JoinLit

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC

noncomputable section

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

/-! ## Initialization and the assembled program -/

codegen_certificate build_eq

codegen_certificate render_eq

/-- The complete generated C file and its Clight lowering. -/
def clight :
    Clight.Certificate moduleName declarationNames output resolved
      runtime clightContext :=
  .ofChecks translationUnit build_eq render_eq (by decide +kernel)
    (by decide +kernel)

/-- The complete-program certificate of the generated C file `output`. -/
def programCertificate :
    Program.Certificate moduleName declarationNames output resolved
      runtime clightContext Config.lp64Facts.header main :=
  .ofChecks clight (by decide +kernel)

/-- The CompCert program assembled from the complete unit and the header. -/
def assembled : Clight.ProgramInput :=
  programCertificate.program

/-- The assembled program with its checked composite environment. -/
def checked : Concrete.CheckedProgram :=
  okValue (Concrete.checkProgram assembled) (by decide +kernel)

codegen_certificate checked_input

/--
The assembled program contains the definition of `lean_uint8_dec_eq`, the function `joinLit`
calls through the prototype EmitC emits for `@[extern "lean_uint8_dec_eq"] UInt8.decEq`: the
internal function `UInt8DecEqHeaderClight.function` over the source identifiers of the parameters
`a1` and `a2`, the table body `UIntHeaderClight.decEq .uint8` that the lowered unit adds
(`ToClight.headerBodies`), found by its name in the lowered definitions.
-/
theorem uint8DecEq_mem :
    (LP64ClightContext.sourceIdentifier "lean_uint8_dec_eq",
        .function (.internal (UInt8DecEqHeaderClight.function
          (LP64ClightContext.sourceIdentifier "a1")
          (LP64ClightContext.sourceIdentifier "a2")))) ∈
      assembled.definitions :=
  Program.assemble_loweredDefinition_mem _ _ _ _ _ _ (mem_of_lookup (by kernel_rfl))
    programCertificate.assemble_eq

/--
Exactly one definition of the assembled program is named `lean_uint8_dec_eq`, so the generated
prototype of `lean_uint8_dec_eq` adds no external definition next to `uint8DecEq_mem`.
-/
theorem uint8DecEq_count :
    (assembled.definitions.map Prod.fst).count
        (LP64ClightContext.sourceIdentifier "lean_uint8_dec_eq") = 1 := by
  decide +kernel

/-! ## The generated function -/

/--
The C definition the emitter produces for `joinLit`: the join point is a label
after the `if` on `b`, and both branches assign the join parameter and jump
to it.
-/
def definition : Surface.FunctionDefinition :=
  (okValue
      (Direct.emitFunctionDefinition (resolved.context runtime)
        internalDeclaration)
      (by decide +kernel)).get
    (by decide +kernel)

codegen_certificate definition_eq

/-- The checked Clight lowering of `definition`. -/
def lowered : ToClight.LoweredFunction :=
  okValue (ToClight.lowerFunction clightContext definition {})
    (by decide +kernel)

codegen_certificate lowered_eq

/-- The CompCert identifier of `joinLit`'s C function. -/
def identifier : Clight.Ident :=
  LP64ClightContext.sourceIdentifier definition.name

codegen_certificate lookup_identifier

codegen_certificate function_mem

end

end LeanCodegen.EndToEnd.JoinLit
