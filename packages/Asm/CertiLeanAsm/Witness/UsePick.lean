/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanAsm.Entry
import CertiLeanTest.Certify.Calls

/-!
# Every premise of the headline with calls at the checked entry of `Calls.usePick`

The premises of `headlineCalls`, with the imported module initializers appended to the entry
program, hold together at one example: the entry of `CertiLeanTest.Certify.Calls.usePick`
(`usePick true 5 = 5`, two calls of the function `pick`, which is not inlined), checked by
`EntryCheck.Calls.check` at the certificate `⟨⟨recording, false, false, 1⟩, 4096⟩` (the index `1`
and the fuel `4096`), the entry `certilean_entry`, the arguments `[.uint8 1, .uint8 5]` (the
`Bool` `true` by its byte `1`), the result `.uint8 5` and the word `5`. The recording is
`usePick.certified.record`, which `certilean usePick` adds in its module, a module of
CertiLean's test library. `entry_witness` (`CertiLeanAsm.Entry`) generates the premises at the calls
form (`type`, `check`, `headline`), each checked by the kernel, and `behaves`, `headlineCalls` at
them (one example, not a family).
-/

open CertiLean.EmitC

entry_witness CertiLean.Witness.usePick
  (type := CertiLean.EndToEnd.EntryCheck.Calls.Certificate)
  (check := CertiLean.EndToEnd.EntryCheck.Calls.check) (headline := CertiLean.headlineCalls)
  (recording := CertiLeanTest.Certify.Calls.usePick.certified.record)
  (certificate := ⟨⟨recording, false, false, 1⟩, 4096⟩)
  (entry := LP64ClightContext.sourceIdentifier "certilean_entry")
  (temp := LP64ClightContext.freshIdentifier 0)
  (arguments := [.uint8 1, .uint8 5]) (result := .uint8 5) (word := 5)
