/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanAsm.FrontEnd.Witness
import CertiLeanAsm.Witness.ExtSeparator

/-!
# The headline from CompCert C at the witness of `CertiLeanAsm.Witness.ExtSeparator`

`front_end_witness` (`CertiLeanAsm.FrontEnd.Witness`) at the witness
`CertiLean.Witness.extSeparator`: the premises of `FrontEnd.headline` at the CompCert C program of
the emitted C unit, each checked by the kernel, and `behavesC`, the witness's `behaves` with
CompCert's C compiler as the compile premise (one example).
-/

front_end_witness CertiLean.Witness.extSeparator
