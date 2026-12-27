/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Config

/-!
# The helpers of the LP64 header

`Config.lp64Facts.header`, the Clight1 slice of Lean 4.37's `lean.h` linked under
`Config.lp64`, defines the Clight1 `lean_box` (`lp64BoxHeader`) and the
natural-literal helpers (`lp64LiteralHeader`). Both are read off the header
equation `Config.lp64Facts.header_eq`; the examples that use them do not
rebuild the header.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open CertiLean.CompCert.V318
open CertiLean.EmitC

/-- The LP64 header defines the Clight1 `lean_box`. -/
theorem lp64BoxHeader :
    Nonempty
      (Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context
        Config.lp64Facts.header) :=
  Clight1.BoxHeader.certificate_of_build _ _ _ Config.lp64Facts.header_eq

/-- The LP64 header defines the Clight1 natural-literal helpers. -/
theorem lp64LiteralHeader :
    Nonempty
      (Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context
        Config.lp64Facts.header) :=
  Clight1.LiteralRuntimeHeader.certificate_of_build _ _ _ Config.lp64Facts.header_eq

end CertiLean.EndToEnd
