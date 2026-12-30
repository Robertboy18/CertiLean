/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.CanonicalAnswer
public import CertiLean.Source.Claim.FreshCall

import all Lean.DocString.Links

/-!
# Build strings returned as Lean objects

Lean 4.37's `lean_system_platform_target`, `lean_version_get_special_desc` and
`lean_manual_get_root` each call `lean_mk_string` on a C string from `version.h`.
In `runtime/platform.cpp`,
`lean_get_githash` calls the same allocator on `LEAN_GITHASH`. The contract asks what a
foreign call that returns the text leaves (`Returned`): a new string with one reference and
room for the terminator, and no change to an earlier block. It does not say which block
the string gets, where the C string is, or which other blocks the function allocates and
frees. The three C functions allocate the string alone.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract.Build

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete CertiLean.EmitC
open CertiLean.Source.Model (BuildText)

/-- The ignored unit argument is a tagged zero. The result is a new string with the build text. -/
def entry (q : BuildText) : Entry where
  spec :=
    let obj := RuntimeHeaderClight.objectPointerType LP64ClightContext.context
    ⟨q.symbol, [obj], obj⟩
  rule ghost args m v out :=
    args = [.long (taggedWord 0)] ∧ Returned ghost args (.text q.literal) m v out

/-- From every memory the contract has a call: one that copies the literal from a buffer of its own. -/
theorem model (q : BuildText) (ghost : MpzGhost) (m : Memory.State) :
    ∃ v out, PrintBuffer.run m q.literal = some (v, out) ∧
      (entry q).rule ghost [.long (taggedWord 0)] m v out :=
  have ⟨_, out, run, returned⟩ := Returned.printed m q.literal q.wellFormed.2
  ⟨_, out, run, rfl, returned⟩

attribute [contract_family BuildText.all model BuildText.name] entry

end CertiLean.CompCert.V318.Concrete.Runtime.Contract.Build
