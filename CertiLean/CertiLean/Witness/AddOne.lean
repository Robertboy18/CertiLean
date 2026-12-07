/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Entry
import CertiLean.Record
import LeanCodegen.EndToEnd.Examples

/-!
# Every premise of the headline with calls at the checked entry of `Examples.addOne`

The premises of `headlineCalls`, with the imported module initializers appended to the entry
program, hold together at one example: the entry of `LeanCodegen.EndToEnd.Examples.addOne`
(`addOne 3 = 4`) checked by `EntryCheck.Calls.check` at the certificate
`⟨recording, false, false, 0, 4096⟩` (the fuel `4096`), the entry `lean_codegen_entry`, the
arguments `[.uint32 3]`, the result `.uint32 4` and the word `4`. The recording is
`addOne.codegen.record`, which `record_imported` (`CertiLean.Record`) adds from Lean's compiler and
the emitter's preparation on `LeanCodegen.EndToEnd.Examples` elaborated again from its source.
`entry_witness` (`CertiLean.Entry`) generates them at the calls form
(`type`, `check`, `headline`), each checked by the kernel, and `behaves`, `headlineCalls` at them
(one example, not a family).
-/

open LeanCodegen.EmitC

record_imported LeanCodegen.EndToEnd.Examples.addOne

entry_witness CertiLean.Witness.addOne
  (type := LeanCodegen.EndToEnd.EntryCheck.Calls.Certificate)
  (check := LeanCodegen.EndToEnd.EntryCheck.Calls.check) (headline := CertiLean.headlineCalls)
  (recording := LeanCodegen.EndToEnd.Examples.addOne.codegen.record)
  (certificate := ⟨recording, false, false, 0, 4096⟩)
  (entry := LP64ClightContext.sourceIdentifier "lean_codegen_entry")
  (temp := LP64ClightContext.freshIdentifier 0)
  (arguments := [.uint32 3]) (result := .uint32 4) (word := 4)
