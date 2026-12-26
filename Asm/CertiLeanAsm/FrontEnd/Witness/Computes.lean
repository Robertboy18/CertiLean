/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanAsm.FrontEnd.Corpus
import CertiLeanAsm.Witness.Computes

/-!
# The computation from CompCert C at a witness of `CertiLeanAsm.Witness.Computes`

`front_end_computes` (`CertiLeanAsm.FrontEnd.Corpus`) at the witness `CertiLean.Computes.identity`
(the call `Examples.identity 7`, the row `uint32`): the premises of `FrontEnd.computesAt` that
`CertiLean.computesAt` does not have, at the CompCert C program that the reader and the elaboration
give from the printed C unit, each checked by the kernel (`front_end_checks`), and `computesC`, the
witness's `computes` with CompCert's C compiler as the compile premise (one example).
-/

front_end_computes CertiLean.Computes.identity
