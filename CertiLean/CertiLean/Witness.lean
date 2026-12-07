/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Entry
import LeanCodegen.EndToEnd.Examples

/-!
# Every premise of the headline at one checked entry

The premises of `headline`, with the imported module initializers appended to the entry program,
hold together at one example: the checked entry of `LeanCodegen.EndToEnd.Examples.answer`
(`answer 3 = 42`) at the certificate `⟨recording, false, false, 0, .fragment .straightLine⟩`, the
entry `lean_codegen_entry`, the arguments `[.uint32 3]`, the result `.uint32 42` and the word `42`.
`entry_witness` (`CertiLean.Entry`) generates them, each checked by the kernel:
- `checked`: `EntryCheck.check` passes;
- `initializers_eq`, `fresh`: `extra`, LeanCodegen's own lowering of the initializers of the
  modules that `Examples` imports (`initialize_Init` and
  `initialize_leanCodegen_LeanCodegen_Tactic_Codegen_Certify`, external functions of one `uint8_t`
  argument and the result `lean_object *`), has new and distinct names;
- `entryProgram`, `initial`: `program` is a checked program of the entry program with `extra`
  appended, and its initial-state check passes;
- `translated`: its Clight translates to `q`;
- `compiled`: CompCert4Lean's compiler at `Prototype.cfg`, with the certificate oracles of the
  tables `allocated` and `ordered` (`Oracles`), compiles `q` to the x86-64 assembly `tp`.

`extra`, `q`, `allocated`, `ordered` and `tp` are closed terms of values that compiled code computes
(`def_eval`), never copied by hand. `q` is computed from `pipeline`, the program of the pipeline
input computed by computable definitions (`Entry.target`); `translated` checks it against the real
pipeline input. This is a witness that the premises can hold together (one example, not a
family); `behaves` is `headline` at it.
-/

open LeanCodegen.EmitC

entry_witness CertiLean.Witness
  (recording := LeanCodegen.EndToEnd.Examples.answer.codegen.record)
  (certificate := ⟨recording, false, false, 0, .fragment .straightLine⟩)
  (entry := LP64ClightContext.sourceIdentifier "lean_codegen_entry")
  (temp := LP64ClightContext.freshIdentifier 0)
  (arguments := [.uint32 3]) (result := .uint32 42) (word := 42)
