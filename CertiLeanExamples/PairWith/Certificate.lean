/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanExamples.PairWith.Source
import CertiLean.EndToEnd.Target
import CertiLean.Program.Certificate.FunctionMember
import CertiLean.Simulation.Concrete.Layers.ClosureApplication
import CertiLean.Simulation.Concrete.Closure.Resolution
import CertiLean.Tactic.Certify.Certificate

/-!
# The checked complete program generated for `pair`, `applyTo` and `pairWith`

Every certificate of the generated-C pipeline, built by the kernel for the data
recorded in `CertiLeanExamples.PairWith.Source`, whose C file contains a partial
application (`lean_alloc_closure` and `lean_closure_set` in `pairWith`) and a
closure application (`lean_apply_1` in `applyTo`):

* the function-section, file-envelope, and translation-unit certificates for
  `output`, the C file the real emitter produces for the module; `output`,
  `functionSection`, `initializationText` and `runtime` are added by
  `certilean_certificate`, and the kernel checks that the transparent emitter on
  `recording` produces `functionSection` and `initializationText` (`emit_eq`,
  `initializationText_eq`);
* `partialApplicationHeader` and `applicationHeader`, the declarations of
  `lean_alloc_closure`, `lean_closure_set` and `lean_apply_1` in the shared LP64
  header `Config.lp64Facts.header`, the source-stage (pre-`SimplLocals`) slice of
  Lean 4.37's `lean.h` used by generated code, as computed by
  `Clight1.RuntimeHeader.build` for the LP64 context with no imported initializer
  (`Config.lp64Facts.header_eq`);
* `programCertificate`, the `Program.Certificate` of the whole file;
* `checked`, the program with its checked composite environment, on which the
  concrete Clight model is defined; and
* for `pairWith` and `applyTo`, the emitted C definition, its checked Clight
  lowering, which does not depend on the input string table, and the membership
  of the lowered function in the assembled program under the CompCert
  identifier of its C name (`Program.Certificate.function_mem`).

Each computation is evaluated by the kernel (`decide +kernel` or `kernel_rfl`),
and the `ofChecks` constructors of `EndToEnd.Evaluation.Certificates` build the
certificates from these checks; no proof runs Lean's compiler or emitter (`check_bridge recording`
in `CertiLeanExamples.PairWith.Source` runs them outside any proof).
-/

namespace CertiLean.EndToEnd.PairWith

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer (applyOneArity)

certilean_certificate runtime

certilean_certificate functionSection

certilean_certificate initializationText

certilean_certificate output

noncomputable section

/-! ## The function section -/

certilean_certificate emit_eq

certilean_certificate initializationText_eq

certilean_certificate translationUnit

/-! ## Initialization, the header, and the assembled program -/

certilean_certificate build_eq

certilean_certificate render_eq

certilean_certificate clight

/--
The header declares `lean_alloc_closure` and `lean_closure_set`, which the
partial application in `pairWith` calls.
-/
theorem partialApplicationHeader :
    Nonempty
      (PartialApplicationHeaderClight.HeaderBoundaryCertificate clightContext
        Config.lp64Facts.header) :=
  Clight1.RuntimeHeader.partialApplicationCertificate_of_build _ _ _ Config.lp64Facts.header_eq

/-- The header declares `lean_apply_1`, which the closure application in `applyTo` calls. -/
theorem applicationHeader :
    Nonempty
      (ClosureApplicationHeaderClight.FixedHeaderBoundaryCertificate clightContext
        Config.lp64Facts.header applyOneArity) :=
  Clight1.RuntimeHeader.closureApplicationCertificate_of_build _ _ _ _
    Config.lp64Facts.header_eq

certilean_certificate programCertificate

/-- The assembled program with its checked composite environment. -/
def checked : Concrete.CheckedProgram :=
  okValue (Concrete.checkProgram programCertificate.program) (by decide +kernel)

certilean_certificate checked_input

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

certilean_certificate definition_eq (name := applyToDefinition_eq)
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

end CertiLean.EndToEnd.PairWith
