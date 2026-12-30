/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.ByteOrder.Whole

/-!
# Comparison results at the Lean calling convention

Connect the unsigned-byte lexicographic order to Lean's actual array
and string definitions. A three-way result uses the constructor index
of `Ordering`. A decidable proposition uses its Boolean decision.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.ByteOrder

open CertiLean.CompCert.V318 Concrete Concrete.Runtime

def Reply.result (q : Reply) (o : Ordering) : CertiLean.Runtime.Value :=
  .scalar (.uint8 (q.encode o).toUInt8)

theorem Reply.typed (q : Reply) (o : Ordering) (w : BlockAllocation) :
    w.ValueRelation (q.result o) (.int (q.encode o)) := by
  cases q <;> cases o <;> exact ⟨.uint8 _, trivial⟩

def Reply.pair {α : Type} [Represents α] (q : Reply) (view : α → ByteArray) : Step :=
  fun args s t result => ∃ x y : α, ∃ a b, args = [a, b] ∧
    Represents.Is s x a ∧ Represents.Is s y b ∧ t = s ∧
      result = q.result (compare (view x) (view y))

theorem Reply.order_eq (o : Ordering) : order.result o = Word.source o := by cases o <;> rfl

theorem Reply.less_eq (x y : ByteArray) :
    less.result (compare x y) = Word.source (decide (x < y)) := by
  rw [show decide (x < y) = decide (compare x y = .lt) from
    Bool.eq_iff_iff.mpr (by simp [Std.compare_eq_lt])]
  cases compare x y <;> rfl

theorem bytes_within :
    (Reply.order.pair (id : ByteArray → ByteArray)).Within (.calls ByteArray.compare) := by
  rintro _ _ _ _ _ ⟨x, y, a, b, rfl, hx, hy, rfl, rfl⟩
  exact ⟨x, a, _, rfl, hx, y, b, [], rfl, hy, rfl, Reply.order_eq _⟩

theorem strict_within :
    (Reply.less.pair (id : ByteArray → ByteArray)).Within (.calls ByteArray.decidableLT) := by
  rintro _ _ _ _ _ ⟨x, y, a, b, rfl, hx, hy, rfl, rfl⟩
  exact ⟨x, a, _, rfl, hx, y, b, [], rfl, hy, rfl, Reply.less_eq x y⟩

theorem text_within : (Reply.order.pair String.toByteArray).Within (.calls String.compare) := by
  rintro _ _ _ _ _ ⟨x, y, a, b, rfl, hx, hy, rfl, rfl⟩
  exact ⟨x, a, _, rfl, hx, y, b, [], rfl, hy, rfl, Reply.order_eq _⟩

end CertiLean.Tactic.Header.Inline.ByteOrder
