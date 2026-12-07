/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Witness.Corpus.ConstInit

/-!
# Every premise of the headline at the checked entry of `System.FilePath.extSeparator`

The premises of `headline`, with the imported module initializers appended to the entry program,
hold together at one example from the core library: the checked entry of
`System.FilePath.extSeparator` (module `Init.System.FilePath`; the character `'.'`, returned as its
code point `46`) at the certificate `⟨recording, false, false, 0, .fragment .straightLine⟩`, the
entry `lean_codegen_entry`, no arguments, the result `.uint32 46` and the word `46`. The recording
is `extSeparator.codegen.record`, which `certify_imported` adds in
`CertiLean.Witness.Corpus.ConstInit` from Lean's compiler and the emitter's preparation on
`Init.System.FilePath` elaborated again from its source. `entry_witness` (`CertiLean.Entry`)
generates the premises, each checked by the kernel, and `behaves`, `headline` at them (one example,
not a family).
-/

open LeanCodegen.EmitC

entry_witness CertiLean.Witness.extSeparator
  (recording := System.FilePath.extSeparator.codegen.record)
  (certificate := ⟨recording, false, false, 0, .fragment .straightLine⟩)
  (entry := LP64ClightContext.sourceIdentifier "lean_codegen_entry")
  (temp := LP64ClightContext.freshIdentifier 0)
  (arguments := []) (result := .uint32 46) (word := 46)
