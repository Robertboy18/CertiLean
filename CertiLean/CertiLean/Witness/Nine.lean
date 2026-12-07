/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Witness.Corpus.ConstUri

/-!
# Every premise of the headline at the checked entry of `System.Uri.UriEscape.nine`

The premises of `headline`, with the imported module initializers appended to the entry program,
hold together at one example from the core library: the checked entry of
`System.Uri.UriEscape.nine` (module `Init.System.Uri`; `'9'.toNat.toUInt8 = 57`) at the certificate
`⟨recording, false, false, 0, .fragment .straightLine⟩`, the entry `lean_codegen_entry`, no
arguments, the result `.uint8 57` and the word `57`. The recording is `nine.codegen.record`, which
`certify_imported` adds in `CertiLean.Witness.Corpus.ConstUri` from Lean's compiler and the
emitter's preparation on `Init.System.Uri` elaborated again from its source. `entry_witness`
(`CertiLean.Entry`) generates the premises, each checked by the kernel, and `behaves`, `headline` at
them (one example, not a family).
-/

open LeanCodegen.EmitC

entry_witness CertiLean.Witness.nine
  (recording := System.Uri.UriEscape.nine.codegen.record)
  (certificate := ⟨recording, false, false, 0, .fragment .straightLine⟩)
  (entry := LP64ClightContext.sourceIdentifier "lean_codegen_entry")
  (temp := LP64ClightContext.freshIdentifier 0)
  (arguments := []) (result := .uint8 57) (word := 57)
