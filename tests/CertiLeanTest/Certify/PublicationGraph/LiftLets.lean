/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Linked

/-!
# A publication chain over constants compiled in their order

`Lean.Parser.Tactic.Conv.liftLets` packs `Lean.Parser.Tactic.optConfig` as `Lean.Parser.Tactic.Conv.ext`
packs `Lean.binderIdent` (`PublicationGraph/ConvExt.lean`). That constant is a static object only when
the constants that its closed terms read were compiled before it: `configItem`, and `posConfigItem`,
`negConfigItem` and `valConfigItem` below it, all of `Init.Tactics`, the module of `optConfig`. The
linker therefore compiles the constants of its own module that such a constant reads before it
(`uncompiledConstants`). The list of recompiled imports shows that order, and the chain claim holds (its
evaluation is larger, so the command gets twice the default heartbeats, less than a publication retry of
`certify` has).
-/

namespace CertiLean.Tactic.PublicationGraphTests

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
info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (drop warning, all) in
set_option maxHeartbeats 400000 in
certilean Lean.Parser.Tactic.Conv.liftLets with_imports

example : ∃ read path, CertiLean.EndToEnd.Closing.Pack.ChainReturns
    Lean.Parser.Tactic.Conv.liftLets.certified.input read path :=
  ⟨_, _, Lean.Parser.Tactic.Conv.liftLets.certified.refines_published_chain ⟨fun _ _ => none⟩⟩

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms Lean.Parser.Tactic.Conv.liftLets.certified.refines_published_chain
  Lean.Parser.Tactic.Conv.liftLets.certified.total
  Lean.Parser.Tactic.Conv.liftLets.certified.total_warm
  Lean.Parser.Tactic.Conv.liftLets.certified.total_after_cells

end CertiLean.Tactic.PublicationGraphTests
