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

`Lean.Grind.Ring.intCast_neg._autoParam` reads
`Lean.Grind.Semiring.ofNat_succ._autoParam._closed_32`, whose graph has three atoms (`_closed_12`,
`_closed_19` and `_closed_24` call `Lean.mkAtom`). The three nodes call the same helper, so
`missingHelper?` names it once, one linked body serves all of them, and the chain claim holds as
for `Nat.dfold._auto_1`.

`Lean.Parser.Tactic.Conv.ext`, the syntax of the conv tactic `ext`, reads the once cell
`_closed_12`. Its order pushes nothing: `_closed_9` packs `Lean.binderIdent`, a constant of another
module, with two cells, and `_closed_10`, `_closed_11` and `_closed_12` each pack the cell before.
The module's file declares `Lean.binderIdent` but gives it no value, so the chain is not proved
from that file. `certilean ... with_imports` compiles `Lean.binderIdent` into the file from its own
module's declarations, where it is a static object, and proves `refines_published_chain` from that
file alone: the claim is about the program that holds the imported constant, not an assumption that
its module was initialized.

`Lean.Parser.Tactic.Conv.liftLets` packs `Lean.Parser.Tactic.optConfig` the same way. That constant
is a static object only when the constants that its closed terms read were compiled before it:
`configItem`, and `posConfigItem`, `negConfigItem` and `valConfigItem` below it, all of
`Init.Tactics`, the module of `optConfig`. The linker therefore compiles the constants of its own
module that such a constant reads before it (`uncompiledConstants`). The list of
recompiled imports shows that order, and the chain claim holds (its evaluation is larger, so the
command gets twice the default heartbeats, less than a publication retry of `certify` has).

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
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (drop warning, all) in
certilean Nat.dfold._auto_1 with_imports

/-- The chain claim holds outright: the ghost reading of the big-number objects is any reading,
here the one that reads no object. -/
example : ∃ read path,
    CertiLean.EndToEnd.Closing.Pack.ChainReturns Nat.dfold._auto_1.certified.input read path :=
  ⟨_, _, Nat.dfold._auto_1.certified.refines_published_chain ⟨fun _ _ => none⟩⟩

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms Nat.dfold._auto_1.certified.refines_published_chain

/--
info: certilean: checking the C file with recompiled imports [Lean.mkAtom]
---
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (drop warning, all) in
certilean Lean.Grind.Ring.intCast_neg._autoParam with_imports

example : ∃ read path, CertiLean.EndToEnd.Closing.Pack.ChainReturns
    Lean.Grind.Ring.intCast_neg._autoParam.certified.input read path :=
  ⟨_, _, Lean.Grind.Ring.intCast_neg._autoParam.certified.refines_published_chain
    ⟨fun _ _ => none⟩⟩

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms Lean.Grind.Ring.intCast_neg._autoParam.certified.refines_published_chain

/--
info: certilean: checking the C file with recompiled imports [Lean.binderIdent,
 Lean.Name.mkStr1,
 Lean.Name.str._override,
 Lean.Name.mkStr2,
 Lean.Name.mkStr5]
---
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (drop warning, all) in
certilean Lean.Parser.Tactic.Conv.ext with_imports

example : ∃ read path, CertiLean.EndToEnd.Closing.Pack.ChainReturns
    Lean.Parser.Tactic.Conv.ext.certified.input read path :=
  ⟨_, _, Lean.Parser.Tactic.Conv.ext.certified.refines_published_chain ⟨fun _ _ => none⟩⟩

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms Lean.Parser.Tactic.Conv.ext.certified.refines_published_chain

/--
info: certilean: checking the C file with recompiled imports [Lean.Parser.Tactic.posConfigItem,
 Lean.Parser.Tactic.negConfigItem,
 Lean.Parser.Tactic.valConfigItem,
 Lean.Parser.Tactic.configItem,
 Lean.Parser.Tactic.optConfig,
 Lean.Name.mkStr1,
 Lean.Name.str._override,
 Lean.Name.mkStr2,
 Lean.Name.mkStr4,
 Lean.Name.mkStr5]
---
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (drop warning, all) in
set_option maxHeartbeats 400000 in
certilean Lean.Parser.Tactic.Conv.liftLets with_imports

example : ∃ read path, CertiLean.EndToEnd.Closing.Pack.ChainReturns
    Lean.Parser.Tactic.Conv.liftLets.certified.input read path :=
  ⟨_, _, Lean.Parser.Tactic.Conv.liftLets.certified.refines_published_chain ⟨fun _ _ => none⟩⟩

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms Lean.Parser.Tactic.Conv.liftLets.certified.refines_published_chain

/--
info: certilean: checking the C file with recompiled imports [Lean.mkAtom]
---
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (drop warning, all) in
set_option maxHeartbeats 400000 in
certilean Std.PreorderPackage.ofLE._auto_1 with_imports

example : ∃ read path, CertiLean.EndToEnd.Closing.Pack.ChainReturns
    Std.PreorderPackage.ofLE._auto_1.certified.input read path :=
  ⟨_, _, Std.PreorderPackage.ofLE._auto_1.certified.refines_published_chain ⟨fun _ _ => none⟩⟩

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms Std.PreorderPackage.ofLE._auto_1.certified.refines_published_chain

end CertiLean.Tactic.PublicationGraphTests
