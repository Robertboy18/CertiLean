/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import Lean.Meta.Tactic.AuxLemma

/-!
# A proof without the auxiliary lemmas of the file

`mkAuxLemma`, which `decide +kernel` uses too, gives a statement the lemma that the file already has
for it. That lemma can depend on an axiom, or have no check by the kernel (`debug.skipKernelTC`).
`withoutFileLemmas` hides these lemmas from a tactic whose proof must not depend on them.
-/

@[expose] public section

namespace CertiLean

open Lean

/-- `x` with an empty table of auxiliary lemmas (`auxLemmasExt`), and the table of the file again
after it, also when `x` fails. So every lemma that `x` makes with `mkAuxLemma` gets a proof of its
own. -/
def withoutFileLemmas {m : Type → Type} {α : Type} [Monad m] [MonadEnv m] [MonadFinally m]
    (x : m α) : m α := do
  let table := Meta.auxLemmasExt.getState (← getEnv)
  modifyEnv (Meta.auxLemmasExt.setState · {})
  try x finally modifyEnv (Meta.auxLemmasExt.setState · table)

end CertiLean
