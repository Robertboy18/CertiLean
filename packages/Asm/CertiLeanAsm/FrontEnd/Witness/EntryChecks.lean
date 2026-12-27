/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanAsm.FrontEnd.Witness
import CertiLeanAsm.Witness.EntryChecks

/-!
# The headline from CompCert C at the witnesses of `CertiLeanAsm.Witness.EntryChecks`

`front_end_witness` (`CertiLeanAsm.FrontEnd.Witness`) at the witnesses `CertiLean.EntryParen` and
`CertiLean.EntryLambda`: the premises of `FrontEnd.headline` at the CompCert C program of the
emitted C unit, each checked by the kernel, and `behavesC`, the witness's `behaves` with CompCert's
C compiler as the compile premise (two examples).
-/

front_end_witness CertiLean.EntryParen
front_end_witness CertiLean.EntryLambda
