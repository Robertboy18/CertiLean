/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanAsm.Entry
import CertiLean.Tactic.Certify.Imported
import CertiLean.EndToEnd.ToneOf.Source

/-!
# Every premise of the headline at the checked entry of `ToneOf.tone`

The premises of `headline`, with the imported module initializers appended to the entry program,
hold together at one example: the checked entry of `CertiLean.EndToEnd.ToneOf.tone` (module
`CertiLean.EndToEnd.ToneOf.Source`; `tone .green = 20`, the constructor passed by its tag `1`)
at the certificate `⟨⟨recording, false, false, 0⟩, .fragment .casesLine⟩`, the entry
`certilean_entry`, the arguments `[.uint8 1]`, the result `.uint32 20` and the word `20`. The
recording is `tone.certified.record`, which `certilean_record`
(`CertiLean.Tactic.Certify.Imported`) adds from Lean's compiler and the emitter's preparation on
`CertiLean.EndToEnd.ToneOf.Source` elaborated again from its source. `entry_witness`
(`CertiLean.Entry`) generates the premises, each checked by the kernel, and `behaves`, `headline`
at them (one example, not a family).
-/

open CertiLean.EmitC

certilean_record CertiLean.EndToEnd.ToneOf.tone

entry_witness CertiLean.Witness.tone
  (recording := CertiLean.EndToEnd.ToneOf.tone.certified.record)
  (certificate := ⟨⟨recording, false, false, 0⟩, .fragment .casesLine⟩)
  (entry := LP64ClightContext.sourceIdentifier "certilean_entry")
  (temp := LP64ClightContext.freshIdentifier 0)
  (arguments := [.uint8 1]) (result := .uint32 20) (word := 20)
