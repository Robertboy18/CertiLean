/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Linked

/-!
# A publication chain that packs a constant of another module

`Lean.Parser.Tactic.Conv.ext`, the syntax of the conv tactic `ext`, reads the once cell
`_closed_12`. Its order pushes nothing: `_closed_9` packs `Lean.binderIdent`, a constant of another
module, with two cells, and `_closed_10`, `_closed_11` and `_closed_12` each pack the cell before.
The module's file declares `Lean.binderIdent` but gives it no value, so the chain is not proved
from that file. `certilean ... with_imports` compiles `Lean.binderIdent` into the file from its own
module's declarations, where it is a static object, and proves `refines_published_chain` from that
file alone: the claim is about the program that holds the imported constant, not an assumption that
its module was initialized.
-/

namespace CertiLean.Tactic.PublicationGraphTests

/--
info: certilean: checking the C file with recompiled imports [Lean.binderIdent,
 Lean.Name.mkStr1,
 Lean.Name.str._override,
 Lean.Name.mkStr2,
 Lean.Name.mkStr5]
---
info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (drop warning, all) in
certilean Lean.Parser.Tactic.Conv.ext with_imports

example : ∃ read path, CertiLean.EndToEnd.Closing.Pack.ChainReturns
    Lean.Parser.Tactic.Conv.ext.certified.input read path :=
  ⟨_, _, Lean.Parser.Tactic.Conv.ext.certified.refines_published_chain ⟨fun _ _ => none⟩⟩

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms Lean.Parser.Tactic.Conv.ext.certified.refines_published_chain
  Lean.Parser.Tactic.Conv.ext.certified.total
  Lean.Parser.Tactic.Conv.ext.certified.total_warm
  Lean.Parser.Tactic.Conv.ext.certified.total_after_cells

end CertiLean.Tactic.PublicationGraphTests
