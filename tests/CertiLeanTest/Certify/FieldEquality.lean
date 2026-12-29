/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.Certify
import Init.Data.Rat.Basic
import Lean.Data.Lsp.BasicAux
import Lean.Data.Position
import Std.Tactic.BVDecide.Bitblast.BVExpr.Basic
import Std.Time.Duration
import Std.Time.Time.PlainTime

/-!
# Short-circuiting equality of numerical fields

The direct Boolean procedure, the decision worker and its instance
wrapper all return the complete source answer. A rational has both an
integer and a natural field, and the time quantities carry extra proofs.
-/

namespace CertiLean.Tactic.FieldEqualityTests

open CompCert.V318 Concrete Concrete.Runtime
open EmitC FieldEquality

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Lean.Lsp.instBEqPosition.beq

example (x y : Lean.Lsp.Position) := Lean.Lsp.instBEqPosition.beq.certified.total x y

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Lean.instDecidableEqPosition.decEq

example (x : Lean.Position) := Lean.instDecidableEqPosition.decEq.certified.total x x

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Lean.instDecidableEqPosition

example := Lean.instDecidableEqPosition.certified.total ⟨2 ^ 130, 17⟩ ⟨2 ^ 130, 18⟩

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean instDecidableEqRat.decEq

example (x y : Rat) := instDecidableEqRat.decEq.certified.total x y

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Std.Time.instDecidableEqDuration.decEq

example (x y : Std.Time.Duration) := Std.Time.instDecidableEqDuration.decEq.certified.total x y

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Std.Time.instDecidableEqPlainTime.decEq

example (x y : Std.Time.PlainTime) := Std.Time.instDecidableEqPlainTime.decEq.certified.total x y

-- The final indices have different types until the width comparison succeeds.
/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Std.Tactic.BVDecide.instDecidableEqBVBit.decEq

example (x y : Std.Tactic.BVDecide.BVBit) :=
  Std.Tactic.BVDecide.instDecidableEqBVBit.decEq.certified.total x y

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Std.Tactic.BVDecide.instDecidableEqBVBit

example := Std.Tactic.BVDecide.instDecidableEqBVBit.certified.total
  { var := 3, w := 2, idx := ⟨1, by decide⟩ }
  { var := 3, w := 4, idx := ⟨1, by decide⟩ }

-- The domain contains calls where the very same parent is passed twice.
example (p : CheckedProgram) (rt : Interface) (items : List Item)
    (distinct : Distinct (items.map Item.column))
    (same : ∀ s ∈ items, s.column.first.field = s.column.second.field ∧ s.x = s.y) :
    ∃ m b, (inputs p rt items distinct).Rep ()
      ⟨[.pointer b .zero, .pointer b .zero], m, .stop⟩ := by
  obtain ⟨m, b, _, placed⟩ := NumberSlots.place Memory.empty (fs := items.map Item.first)
    (by simpa only [List.map_map, Function.comp_def, Item.first] using distinct.1)
  refine ⟨m, b, b, b, rfl, placed, ?_⟩
  intro f mem
  obtain ⟨s, h, rfl⟩ := List.mem_map.mp mem
  obtain ⟨slot, value⟩ := same s h
  change ∃ v, NumericField.Holds s.column.kind m b s.column.second.field v s.y
  rw [← slot, ← value]
  exact placed s.first (List.mem_map_of_mem h)

-- A signed helper may compare equal words, but the same helper cannot
-- pass the check for a natural comparison.
example (c : Column) (h : c.kind = .integer) : operation c.kind ≠ .eq := by
  rw [h]
  intro impossible
  cases impossible

end CertiLean.Tactic.FieldEqualityTests
