/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public meta import CertiLean.Contract.Rows.Inline.ByteOrder.SliceRun
public import CertiLean.Contract.Rows.Inline.ByteOrder.SliceRun

/-!
# The three string-slice operations

The existing array table defines the source steps by Lean's
`memcmpStrCompare` with two bounds proofs and the chosen result code.
The only erased arguments are those proofs. The Clight body implements
the corresponding external rule on every admissible pair of slices.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.ByteOrder.Slice

open CertiLean.CompCert.V318 Concrete Concrete.Runtime
open CertiLean.EmitC ScalarClight
open CertiLean.Source.Model (ArrayOp)
open CertiLean.Tactic.Certify

theorem step_eq (q : Reply) : ArrayOp.table.Step (operation q) =
    ArrayOp.MemcmpStep (ArrayOp.memcmpCode (operation q)) := by cases q <;> rfl

theorem dropped (q : Reply) : (operation q).dropped =
    [false, false, false, false, false, true, true] := by cases q <;> rfl

theorem members (q : Reply) : entry q ∈ ArrayCall.arrayEntries := by
  cases q with
  | equal => exact (show Contract.stringMemcmpEqEntry ∈ ArrayCall.arrayEntries by
      simp [ArrayCall.arrayEntries])
  | less => exact (show Contract.stringMemcmpLtEntry ∈ ArrayCall.arrayEntries by
      simp [ArrayCall.arrayEntries])
  | order => exact (show Contract.stringMemcmpCompareEntry ∈ ArrayCall.arrayEntries by
      simp [ArrayCall.arrayEntries])

theorem covered (q : Reply) : Covers (ArrayOp.table.Step (operation q)) Objects (code q) := by
  rw [step_eq]
  refine Sample.covers (by simp [Code.definitions, code])
    (show (code .order).placed = true from by decide +kernel) Sample.tied
    ⟨[.heap 3, .heap 3, .tagged 0, .tagged 0, .tagged 1, .tagged 0, .tagged 0], Sample.state,
      .scalar (.uint8 ((operation q).memcmpCode .eq)), ?_, by cases q <;> passes⟩
  refine ⟨3, 3, _, _, _, _, _, _, _, _, _, _, "a", "a", 0, 0, 1, _, _,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide,
    by decide +kernel, by decide +kernel, rfl, ?_⟩
  rw [String.Slice.Pattern.Internal.memcmpStrCompare_eq_compare, Std.compare_self]

/-- Apply the existing array-operation proof to the implementation of
each rule. Both object arguments are in the source heap. -/
theorem refines (q : Reply) :
    Refines (ArrayOp.table.Step (operation q)) Objects (code q) := by
  refine refines_array (operation q) (members q) (resultType := uint8Type)
    (by cases q <;> rfl) (by cases q <;> rfl) rfl [0, 1] ?_
    (fun within _ _ => meets within) (by simp [code]) (covered q)
  rw [step_eq, dropped]
  rintro _ _ _ _ ⟨a, b, o, o', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl,
    first, _, second, _⟩ i pos addr read
  rcases (by simpa using pos : i = 0 ∨ i = 1) with rfl | rfl
  · cases read
    exact ⟨o, first⟩
  · cases read
    exact ⟨o', second⟩

/-- Equal slices, including two empty slices. -/
@[inline_row _root_.String.Slice.Pattern.Internal.memcmpStr]
theorem equal_refines : Refines (ArrayOp.table.Step .memcmp) Objects (code .equal) :=
  refines .equal

/-- Unsigned lexicographic order at the given byte offsets. -/
@[inline_row _root_.String.Slice.Pattern.Internal.memcmpStrLt]
theorem less_refines : Refines (ArrayOp.table.Step .memcmpLt) Objects (code .less) :=
  refines .less

/-- The three-way result encoded as the constructor index of `Ordering`. -/
@[inline_row _root_.String.Slice.Pattern.Internal.memcmpStrCompare]
theorem order_refines : Refines (ArrayOp.table.Step .memcmpCompare) Objects (code .order) :=
  refines .order

end CertiLean.Tactic.Header.Inline.ByteOrder.Slice
