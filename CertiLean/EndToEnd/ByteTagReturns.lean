/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Returns
public import CertiLean.ToClight.Header.Inline.LP64ByteTag

/-! # Return value of the 64-bit byte-tag caller

`returns_byteTag` proves `Returns` for a Clight function `fn` that equals
`ByteTagCaller.function caller` for the layout `caller` recovered by `lp64Layout?`, in a checked
program with distinct definition names that contains every entry of
`required LP64ClightContext.context lp64Ids`. For any `encode : α → UInt8` and `index : α → Nat`
with `(encode value).toNat = index value`, the call on the byte `encode value` returns the tagged
word of `index value`, at every runtime interface, memory and continuation.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open CompCert.V318 Concrete EmitC ByteTagCaller

/-- The original byte caller returns the index of every represented source value, in every
runtime and continuation. Its encoding equation is about the Lean function, not a C oracle. -/
theorem returns_byteTag {program : CheckedProgram} {fn caller}
    (layout : lp64Layout? fn = some caller) (body : fn = function caller)
    (unique : (program.input.definitions.map Prod.fst).Nodup)
    (present : ∀ entry ∈ required LP64ClightContext.context lp64Ids, entry ∈ program.input.definitions)
    {α : Type} {encode : α → UInt8} {index : α → Nat} (encoded : ∀ value, (encode value).toNat = index value)
    (value : α) : Returns program fn [.uint8 (encode value)] (.uint64 (Concrete.Runtime.taggedWord (index value))) := by
  intro runtime memory continuation
  obtain ⟨final, _, runs⟩ := lp64_steps (runtime := runtime) layout body unique present (encode value) memory
  rw [← encoded value]
  exact ⟨_, final, runs continuation⟩

end CertiLean.EndToEnd
