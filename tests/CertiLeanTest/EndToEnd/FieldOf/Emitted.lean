/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.FieldOf.Certificate

/-!
# The emitted helpers of the `fieldOf` program

`emittedProgram` is the `EmittedProgram.Certificate` of `FieldOf.checked`: the program keeps every
transparent source-stage helper of the replacement runtime header at its generated-main identifier,
among them `lean_ctor_get` and `lean_unbox_uint32`. It is
`EmittedProgram.Certificate.ofProgram`, which holds for every program, at the certificate
`FieldOf.programCertificate`; the tests that build `field`'s body steps by hand name it.
-/

namespace CertiLean.EndToEnd.FieldOf

open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain

/--
`checked` defines every transparent source-stage helper of the replacement runtime header at its
generated-main identifier, among them `lean_ctor_get` and `lean_unbox_uint32`.
-/
theorem emittedProgram :
    Concrete.Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate checked :=
  Concrete.Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate.ofProgram
    programCertificate [] Config.lp64InlineClosureFacts.header_eq

end CertiLean.EndToEnd.FieldOf
