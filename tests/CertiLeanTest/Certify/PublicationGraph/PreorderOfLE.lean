/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Linked

/-!
# A publication chain that pushes one array twice

`Std.PreorderPackage.ofLE._auto_1` pushes one array twice: `_closed_6` pushes `_closed_5` onto
the static empty array, and both `_closed_9` and `_closed_14` push onto `_closed_6`. The push
copies its array, so `_closed_6` must still hold its array after `_closed_9` is published. The
push stage proves that every heap object at its entry keeps its address, its block and the memory
of that block (`Entry.Kept`, through the push call, the persistence walk and the stores of the
publication), so the checked prefix keeps the image of every array published in the current run
of pushes (`Prefix.push`), and the chain claim holds over its 27 cells.
-/

namespace CertiLean.Tactic.PublicationGraphTests

/--
info: certilean: checking the C file with recompiled imports [Lean.mkAtom]
---
info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (drop warning, all) in
set_option maxHeartbeats 400000 in
certilean Std.PreorderPackage.ofLE._auto_1 with_imports

example : ∃ read path, CertiLean.EndToEnd.Closing.Pack.ChainReturns
    Std.PreorderPackage.ofLE._auto_1.certified.input read path :=
  ⟨_, _, Std.PreorderPackage.ofLE._auto_1.certified.refines_published_chain ⟨fun _ _ => none⟩⟩

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms Std.PreorderPackage.ofLE._auto_1.certified.refines_published_chain
  Std.PreorderPackage.ofLE._auto_1.certified.total
  Std.PreorderPackage.ofLE._auto_1.certified.total_warm
  Std.PreorderPackage.ofLE._auto_1.certified.total_after_cells

end CertiLean.Tactic.PublicationGraphTests
