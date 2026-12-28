/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Linked

/-!
# A publication chain with one helper for three atoms

`Lean.Grind.Ring.intCast_neg._autoParam` reads
`Lean.Grind.Semiring.ofNat_succ._autoParam._closed_32`, whose graph has three atoms (`_closed_12`,
`_closed_19` and `_closed_24` call `Lean.mkAtom`). The three nodes call the same helper, so
`missingHelper?` names it once, one linked body serves all of them, and the chain claim holds as
for `Nat.dfold._auto_1` (`PublicationGraph/Dfold.lean`).
-/

namespace CertiLean.Tactic.PublicationGraphTests

/--
info: certilean: checking the C file with recompiled imports [Lean.mkAtom]
---
info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (drop warning, all) in
certilean Lean.Grind.Ring.intCast_neg._autoParam with_imports

example : ∃ read path, CertiLean.EndToEnd.Closing.Pack.ChainReturns
    Lean.Grind.Ring.intCast_neg._autoParam.certified.input read path :=
  ⟨_, _, Lean.Grind.Ring.intCast_neg._autoParam.certified.refines_published_chain
    ⟨fun _ _ => none⟩⟩

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms Lean.Grind.Ring.intCast_neg._autoParam.certified.refines_published_chain
  Lean.Grind.Ring.intCast_neg._autoParam.certified.total
  Lean.Grind.Ring.intCast_neg._autoParam.certified.total_warm
  Lean.Grind.Ring.intCast_neg._autoParam.certified.total_after_cells

end CertiLean.Tactic.PublicationGraphTests
