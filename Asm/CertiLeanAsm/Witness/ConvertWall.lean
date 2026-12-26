/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanAsm.Witness.Corpus.Time

/-!
# Every premise of the headline at the checked entry of `Std.Time.TimeZone.convertWall`

The premises of `headline`, with the imported module initializers appended to the entry program,
hold together at one example from the standard library: the checked entry of
`Std.Time.TimeZone.convertWall` (module `Std.Time.Zoned.Database.Basic`; `convertWall true = .standard`, the argument `true`
passed as `1` and the constructor returned by its tag `1`) at the certificate
`⟨⟨recording, false, false, 0⟩, .fragment .casesLine⟩`, the entry `certilean_entry`, the
arguments `[.uint8 1]`, the result `.uint8 1` and the word `1`. The recording is
`convertWall.certified.record`, which `certilean` adds in `CertiLeanAsm.Witness.Corpus.Time`
from Lean's compiler and the emitter's preparation on `Std.Time.Zoned.Database.Basic`
elaborated again from its source.
`entry_witness` (`CertiLeanAsm.Entry`) generates the premises, each checked by the kernel, and
`behaves`, `headline` at them (one example, not a family).
-/

open CertiLean.EmitC

entry_witness CertiLean.Witness.convertWall
  (recording := Std.Time.TimeZone.convertWall.certified.record)
  (certificate := ⟨⟨recording, false, false, 0⟩, .fragment .casesLine⟩)
  (entry := LP64ClightContext.sourceIdentifier "certilean_entry")
  (temp := LP64ClightContext.freshIdentifier 0)
  (arguments := [.uint8 1]) (result := .uint8 1) (word := 1)
