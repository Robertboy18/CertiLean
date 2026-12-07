/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Entry
import LeanCodegen.EndToEnd.Examples

/-!
# Every premise of the headline at the checked entry of `Examples.identity`

The premises of `headline`, with the imported module initializers appended to the entry program,
hold together at one example: the checked entry of `LeanCodegen.EndToEnd.Examples.identity`
(`identity 3 = 3`) at the certificate `⟨recording, false, false, 0, .fragment .return⟩`, the entry
`lean_codegen_entry`, the arguments `[.uint32 3]`, the result `.uint32 3` and the word `3`.
`entry_witness` (`CertiLean.Entry`) generates them, each checked by the kernel, and `behaves`,
`headline` at them (one example, not a family).
-/

open LeanCodegen.EmitC

entry_witness CertiLean.Witness.identity
  (recording := LeanCodegen.EndToEnd.Examples.identity.codegen.record)
  (certificate := ⟨recording, false, false, 0, .fragment .return⟩)
  (entry := LP64ClightContext.sourceIdentifier "lean_codegen_entry")
  (temp := LP64ClightContext.freshIdentifier 0)
  (arguments := [.uint32 3]) (result := .uint32 3) (word := 3)
