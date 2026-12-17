/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.KeepOpt.Certificate
import CertiLeanTest.EndToEnd.ToneOf.Callee
import CertiLean.EndToEnd.ExitSeven.Certificate

/-!
# Header facts of the closed examples

Each example below is one application of a general theorem of the runtime header at the header of
a closed example, with the example's opens:

* the source-stage `lean_box` and literal boundaries of `KeepOpt.header`
  (`InlineRuntimeHeaderClight.boxCertificate_of_build` and `literalCertificate_of_build` at
  `KeepOpt.header_eq`);
* the literal boundary of `ToneOf.header` (`Clight1.LiteralRuntimeHeader.certificate_of_build` at
  `ToneOf.header_eq`);
* the `EmittedProgram.Certificate` of `ExitSeven.adaptedProgram`, the adapted program checked
  against `ExitSeven.header` (`EmittedProgram.Certificate.ofEntryAdapter` at `ExitSeven.adapter`).

These statements restate the retired theorems `KeepOpt.headerCertificates`,
`ToneOf.literalHeader` and `ExitSeven.emittedProgram`.
-/

namespace CertiLean.EndToEnd.KeepOpt

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain

/-- The replacement header supplies the source-stage `lean_box` and literal boundaries consumed by
the straight-line `let` edges. -/
example :
    Nonempty
        (Clight1.BoxHeader.HeaderBoundaryCertificate clightContext header) ∧
      Nonempty
        (Clight1.LiteralRuntimeHeader.BoundaryCertificate clightContext
          header) :=
  ⟨InlineRuntimeHeaderClight.boxCertificate_of_build _ _ _ header_eq,
    InlineRuntimeHeaderClight.literalCertificate_of_build _ _ _ header_eq⟩

end CertiLean.EndToEnd.KeepOpt

namespace CertiLean.EndToEnd.ToneOf

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-- The header of `tone` defines the source-stage natural-literal helpers. -/
example : Nonempty (Clight1.LiteralRuntimeHeader.BoundaryCertificate clightContext header) :=
  Clight1.LiteralRuntimeHeader.certificate_of_build _ _ _ header_eq

end CertiLean.EndToEnd.ToneOf

namespace CertiLean.EndToEnd.ExitSeven

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain

/-- The adapted program keeps every transparent generated-main helper of the inline slice of
`header`, with duplicate-free definition names. -/
example :
    Concrete.Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate
      adaptedProgram :=
  Concrete.Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate.ofEntryAdapter
    adapter importedInitializers header_eq

end CertiLean.EndToEnd.ExitSeven
