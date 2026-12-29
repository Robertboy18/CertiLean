/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.Certify
import Lean.Data.Markdown.InlineCursor
import Lean.Data.PersistentArray
import Lean.Meta.Tactic.Try.Collect
import Std.Sync.StreamMap

/-!
# Forwarded tests with one retained argument

Each wrapper supplies one word to a worker. Its type, instance and index
arguments remain in the source theorem. The emitted call independently
fixes which word the worker receives.
-/

namespace CertiLean.Tactic.ForwardComparisonTests

open CompCert.V318 Concrete Concrete.Runtime
open EmitC

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Std.StreamMap.isEmpty

example (xs : Std.StreamMap α β) := Std.StreamMap.isEmpty.certified.total xs

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Lean.Meta.Try.Collector.OrdSet.isEmpty

example [Hashable α] [BEq α] (xs : Lean.Meta.Try.Collector.OrdSet α) :=
  Lean.Meta.Try.Collector.OrdSet.isEmpty.certified.total xs

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Lean.PersistentArray.isEmpty

example (xs : Lean.PersistentArray α) := Lean.PersistentArray.isEmpty.certified.total xs

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Lean.Markdown.InlineCursor.isEmpty

example {s : String.Slice} (cur : Lean.Markdown.InlineCursor s) :=
  Lean.Markdown.InlineCursor.isEmpty.certified.total cur

private def last : DirectCall.Slots 1 := ⟨4, [3], rfl, by decide, by decide⟩

-- Dropped parameters may alias the selected word.
example (p : CheckedProgram) (rt : Interface) (r : ForwardingTest.Borrowed) :
    ∃ m v, (r.inputs last p rt).Rep () ⟨[v, v, v, v], m, .stop⟩ := by
  obtain ⟨m, v, h⟩ := r.covers
  exact ⟨m, v, [v], ⟨rfl, rfl⟩, v, rfl, h⟩

-- Passing the wrong slot fails even at the correct arity.
example (x y : Value) (h : x ≠ y) : ¬ last.Selects [x, x, x, y] [x] := by
  intro bad
  exact h (Option.some.inj (List.cons.inj bad.2).1).symm

end CertiLean.Tactic.ForwardComparisonTests
