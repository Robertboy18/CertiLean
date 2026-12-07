/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Entry
import LeanCodegen.EndToEnd.Examples.Cases

/-!
# Every premise of the headline at the checked entry of `Examples.classify`

The premises of `headline`, with the imported module initializers appended to the entry program,
hold together at one example: the checked entry of `LeanCodegen.EndToEnd.Examples.classify`
(module `LeanCodegen.EndToEnd.Examples.Cases`; `classify .red .green 5 7 = 7`, the constructors
passed by their tags `0` and `1`) at the certificate
`⟨recording, false, false, 0, .fragment .casesLine⟩`, the entry `lean_codegen_entry`, the
arguments `[.uint8 0, .uint8 1, .uint32 5, .uint32 7]`, the result `.uint32 7` and the word `7`.
`entry_witness` (`CertiLean.Entry`) generates them, each checked by the kernel, and `behaves`,
`headline` at them (one example, not a family).
-/

open LeanCodegen.EmitC

entry_witness CertiLean.Witness.classify
  (recording := LeanCodegen.EndToEnd.Examples.classify.codegen.record)
  (certificate := ⟨recording, false, false, 0, .fragment .casesLine⟩)
  (entry := LP64ClightContext.sourceIdentifier "lean_codegen_entry")
  (temp := LP64ClightContext.freshIdentifier 0)
  (arguments := [.uint8 0, .uint8 1, .uint32 5, .uint32 7]) (result := .uint32 7) (word := 7)
