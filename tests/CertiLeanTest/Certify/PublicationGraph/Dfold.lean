/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Linked

/-!
# A publication chain over a graph of once cells

`Nat.dfold._auto_1`, the syntax of the tactic of an auto-param, reads the once cell
`Nat.dfoldCast._auto_1._closed_26`. The initializers of its cells form a graph, not a chain:
`_closed_12` is an atom (a call of `Lean.mkAtom`, a function of another module), `_closed_13`
pushes it onto the static empty array `_closed_5`, `_closed_17` pushes a static string onto
`_closed_5` and `_closed_18` packs that array into a syntax node; `_closed_19` reads two cells, it
pushes `_closed_18` onto the array `_closed_13`; then three pairs of a node and a push onto
`_closed_5` end at the node `_closed_26`.

`certilean Nat.dfold._auto_1 with_imports` links `Lean.mkAtom` and proves `refines_published_chain`
(`Closing.Pack.ChainReturns`, with no premise, at every ghost state `MpzGhost` of the runtime of the
pushes): the program has an initial memory from which the twelve initializers run in the order of
`publicationPath?` (`_closed_17`, `_closed_18`, `_closed_12`, `_closed_13`, `_closed_19`, ...,
`_closed_26`: each after the cells it reads, the array of each push in the current run of pushes), each
publishes its cell (`Prefix.pack`, `Prefix.push`), and the getter returns the published object to
every caller frame (`Prefix.finish`). The claim is of this one function; the lemmas hold for every
program.
-/

namespace CertiLean.Tactic.PublicationGraphTests

/--
info: certilean: checking the C file with recompiled imports [Lean.mkAtom]
---
info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (drop warning, all) in
certilean Nat.dfold._auto_1 with_imports

/-- The chain claim holds outright: the ghost reading of the big-number objects is any reading,
here the one that reads no object. -/
example : ∃ read path,
    CertiLean.EndToEnd.Closing.Pack.ChainReturns Nat.dfold._auto_1.certified.input read path :=
  ⟨_, _, Nat.dfold._auto_1.certified.refines_published_chain ⟨fun _ _ => none⟩⟩

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms Nat.dfold._auto_1.certified.refines_published_chain
  Nat.dfold._auto_1.certified.total
  Nat.dfold._auto_1.certified.total_warm
  Nat.dfold._auto_1.certified.total_after_cells

end CertiLean.Tactic.PublicationGraphTests
