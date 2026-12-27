/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

import all CertiLean.Tactic.Certify.Reduction
import all CertiLeanExamples.JoinLit.Source
public import CertiLeanExamples.JoinLit.Source
public import CertiLean.EndToEnd.Target
public import CertiLean.Runtime.Header.UInt8DecEq
public import CertiLean.Tactic.Certify.Certificate

/-!
# The checked complete program generated for `joinLit`

Every certificate of the generated-C pipeline, built by the kernel for the data
recorded in `CertiLeanExamples.JoinLit.Source`:

* the function-section, file-envelope, and translation-unit certificates for
  `output`, the C file the real emitter produces for the module; `output`,
  `functionSection`, `initializationText` and `runtime` are added by
  `certilean_certificate`, and the kernel checks that the transparent emitter on
  `recording` produces `functionSection` and `initializationText` (`emit_eq`,
  `initializationText_eq`);
* `programCertificate`, the `Program.Certificate` of the whole file with the
  shared LP64 header `Config.lp64Facts.header` (the slice of Lean 4.37's
  `lean.h` used by generated code), whose assembled CompCert program is
  `assembled`;
* `checked`, the program with its checked composite environment, on which the
  concrete Clight model is defined; and
* `uint8DecEq_mem` and `uint8DecEq_count`: the only definition of `lean_uint8_dec_eq` in
  `assembled` is the internal function `UInt8DecEqHeaderClight.function`, the table body that the
  lowered unit adds (`ToClight.headerBodies`), not an external for the generated prototype.

Each computation is evaluated by the kernel (`decide +kernel` or `kernel_rfl`);
no proof runs Lean's compiler or emitter (`check_bridge recording`
in `CertiLeanExamples.JoinLit.Source` runs them outside any proof).
-/

@[expose] public section

namespace CertiLean.EndToEnd.JoinLit

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC

certilean_certificate runtime

certilean_certificate functionSection

certilean_certificate initializationText

certilean_certificate output

noncomputable section

/-! ## The function section -/

certilean_certificate emit_eq

certilean_certificate initializationText_eq

certilean_certificate translationUnit

certilean_certificate functionSectionCertificate

/-! ## Initialization and the assembled program -/

certilean_certificate build_eq

certilean_certificate render_eq

certilean_certificate clight

certilean_certificate programCertificate

certilean_certificate assembled

certilean_certificate checked

certilean_certificate checked_input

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
        (LP64ClightContext.sourceIdentifier "lean_uint8_dec_eq") = 1 :=
  programCertificate.definitionNamesNodup.count_of_mem (List.mem_map_of_mem uint8DecEq_mem)

/-! ## The generated function -/

/--
The C definition the emitter produces for `joinLit`: the join point is a label
after the `if` on `b`, and both branches assign the join parameter and jump
to it.
-/
certilean_certificate definition

certilean_certificate definition_eq

certilean_certificate lowered

certilean_certificate lowered_eq

/-- The CompCert identifier of `joinLit`'s C function. -/
certilean_certificate identifier

certilean_certificate lookup_identifier

certilean_certificate function_mem

end

end CertiLean.EndToEnd.JoinLit
