/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanAsm.Witness.Corpus.ConstUri

/-!
# Every premise of the headline at the checked entry of `System.Uri.UriEscape.letterf`

The premises of `headline`, with the imported module initializers appended to the entry program,
hold together at one example from the core library: the checked entry of
`System.Uri.UriEscape.letterf` (module `Init.System.Uri`; `'f'.toNat.toUInt8 = 102`) at the
certificate `⟨⟨recording, false, false, 0⟩, .fragment .straightLine⟩`, the entry `certilean_entry`,
no arguments, the result `.uint8 102` and the word `102`. The recording is
`letterf.certified.record`, which `certilean` adds in `CertiLeanAsm.Witness.Corpus.ConstUri` from
Lean's compiler and the emitter's preparation on `Init.System.Uri` elaborated again from its source.
`entry_witness` (`CertiLeanAsm.Entry`) generates the premises, each checked by the kernel, and
`behaves`, `headline` at them (one example, not a family).
-/

open CertiLean.EmitC

entry_witness CertiLean.Witness.letterf
  (recording := System.Uri.UriEscape.letterf.certified.record)
  (certificate := ⟨⟨recording, false, false, 0⟩, .fragment .straightLine⟩)
  (entry := LP64ClightContext.sourceIdentifier "certilean_entry")
  (temp := LP64ClightContext.freshIdentifier 0)
  (arguments := []) (result := .uint8 102) (word := 102)
