/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.PairWith.Source
import LeanCodegen.EndToEnd.Target
import LeanCodegen.Program.Certificate.FunctionMember
import LeanCodegen.Simulation.Concrete.Closure.Resolution
import LeanCodegen.Tactic.Codegen.Certificate

/-!
# The checked complete program generated for `pair`, `applyTo` and `pairWith`

Every certificate of the generated-C pipeline, built by the kernel for the data
recorded in `EndToEnd.PairWith.Source`, whose C file contains a partial
application (`lean_alloc_closure` and `lean_closure_set` in `pairWith`) and a
closure application (`lean_apply_1` in `applyTo`):

* the function-section, file-envelope, and translation-unit certificates for
  `output`, the C file the real emitter produces for the module;
* `partialApplicationHeader` and `applicationHeader`, the declarations of
  `lean_alloc_closure`, `lean_closure_set` and `lean_apply_1` in the shared LP64
  header `Config.lp64Facts.header`, the source-stage (pre-`SimplLocals`) slice of
  Lean 4.35's `lean.h` used by generated code, as computed by
  `Clight1.RuntimeHeader.build` for the LP64 context with no imported initializer
  (`Config.lp64Facts.header_eq`);
* `programCertificate`, the `Program.Certificate` of the whole file;
* `checked`, the program with its checked composite environment, on which the
  concrete Clight model is defined; and
* for `pairWith` and `applyTo`, the emitted C definition, its checked Clight
  lowering, which does not depend on the input string table, and the membership
  of the lowered function in the assembled program under the CompCert
  identifier of its C name (`Program.Certificate.function_mem`).

Each computation is evaluated by the kernel (`decide +kernel` or
`kernel_rfl`), and the `ofChecks` constructors of
`EndToEnd.Evaluation.Certificates` build the certificates from these checks; no
emitter run occurs in this module.
-/

namespace LeanCodegen.EndToEnd.PairWith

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
The header declares `lean_alloc_closure` and `lean_closure_set`, which the
partial application in `pairWith` calls.
-/
theorem partialApplicationHeader :
    Nonempty
      (PartialApplicationHeaderClight.HeaderBoundaryCertificate clightContext
        Config.lp64Facts.header) :=
  Clight1.RuntimeHeader.partialApplicationCertificate_of_build _ _ _ Config.lp64Facts.header_eq

/-- The arity `1` of the closure application in `applyTo`. -/
def applicationArity : ClosureApplicationHeaderClight.FixedArity where
  value := 1
  positive := by decide
  bounded := by decide

/-- The header declares `lean_apply_1`, which the closure application in `applyTo` calls. -/
theorem applicationHeader :
    Nonempty
      (ClosureApplicationHeaderClight.FixedHeaderBoundaryCertificate clightContext
        Config.lp64Facts.header applicationArity) :=
  Clight1.RuntimeHeader.closureApplicationCertificate_of_build _ _ _ _
    Config.lp64Facts.header_eq

/-- The complete-program certificate of the generated C file `output`. -/
def programCertificate :
    Program.Certificate moduleName declarationNames output resolved
      runtime clightContext Config.lp64Facts.header main :=
  .ofChecks clight (by decide +kernel)

/-- The assembled program with its checked composite environment. -/
def checked : Concrete.CheckedProgram :=
  okValue (Concrete.checkProgram programCertificate.program) (by decide +kernel)

codegen_certificate checked_input

/-! ## The generated function of `pairWith` -/

/-- The C definition the emitter produces for `pairWith`. -/
def pairWithDefinition : Surface.FunctionDefinition :=
  (okValue
      (Direct.emitFunctionDefinition (resolved.context runtime)
        internalPairWithDeclaration)
      (by decide +kernel)).get
    (by decide +kernel)

/-- The checked Clight lowering of `pairWithDefinition`. -/
def pairWithLowered : ToClight.LoweredFunction :=
  okValue (ToClight.lowerFunction clightContext pairWithDefinition {})
    (by decide +kernel)

/-! ## The generated function of `applyTo` -/

/-- The C definition the emitter produces for `applyTo`. -/
def applyToDefinition : Surface.FunctionDefinition :=
  (okValue
      (Direct.emitFunctionDefinition (resolved.context runtime)
        internalApplyToDeclaration)
      (by decide +kernel)).get
    (by decide +kernel)

codegen_certificate definition_eq (name := applyToDefinition_eq)
    (declaration := internalApplyToDeclaration) (definition := applyToDefinition)

/-- The checked Clight lowering of `applyToDefinition`. -/
def applyToLowered : ToClight.LoweredFunction :=
  okValue (ToClight.lowerFunction clightContext applyToDefinition {})
    (by decide +kernel)

/-- The lowering of `applyToDefinition` gives `applyToLowered.function` at every input string
table. -/
theorem applyToLowering_function :
    (fun stringTable =>
        (ToClight.lowerFunction clightContext applyToDefinition stringTable).map
          ToClight.LoweredFunction.function) =
      fun _ => .ok applyToLowered.function := by
  kernel_rfl

/-- The CompCert identifier of `applyTo`'s C function. -/
def applyToIdentifier : Clight.Ident :=
  LP64ClightContext.sourceIdentifier applyToDefinition.name

/-- The assembled program defines `applyToIdentifier` as the lowered function. -/
theorem applyToFunction_mem :
    (applyToIdentifier, .function (.internal applyToLowered.function)) ∈
      checked.input.definitions := by
  rw [checked_input]
  exact programCertificate.function_mem (declaration := internalApplyToDeclaration)
    (by exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
    applyToDefinition_eq (by kernel_rfl) applyToLowering_function

end

end LeanCodegen.EndToEnd.PairWith
