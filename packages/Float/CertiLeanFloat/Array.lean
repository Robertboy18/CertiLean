/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLeanFloat.Words
public import CertiLean.Contract.Rows.Inline.ScalarArrays

/-!
# FloatArray reads as FloatLib words

The indexed read covers both boxed natural and unboxed machine-word indices.
A load transports the eight bytes as stored, even for signaling NaNs and negative
zero. The proof is an equality of source relations, preserving the bounds check,
the erased proof argument and the whole heap relation of the existing C theorem.
-/

@[expose] public section

namespace CertiLean.IEEE.Binary64

open FloatLib.Floats FloatLib.Floats.ExecFloat.Binary
open Source.Model (ScalarKind ScalarIndex)
open Tactic.Header.Inline
open CompCert.V318.Concrete.Memory (natOfBytes)

/-- Decode complete little-endian words, with the same stride as `lean_sarray_object`. -/
def words (bytes : List UInt8) : List Binary64 :=
  (ScalarKind.float.elements bytes).map ofBits64

/-- The word at an in-range index has exactly the bits of the corresponding eight bytes. -/
theorem bits_at (bytes : List UInt8) (i : Nat) (x : Binary64) :
    (words bytes)[i]? = some x ↔
      i < bytes.length / 8 ∧ UInt64.ofNat (natOfBytes ((bytes.drop (8 * i)).take 8)) = bits x := by
  simp only [words, ScalarKind.elements, List.getElem?_map]
  by_cases h : i < bytes.length / 8
  · simp only [h, List.getElem?_range h, Option.map_some, Option.some.injEq, true_and]
    exact ⟨fun e => congrArg bits e, fun e => congrArg ofBits64 e⟩
  · simp [h]

/-- Reading the chosen word in the FloatLib view leaves all state unchanged. -/
def read (idx : ScalarIndex) : Step := fun args s t r =>
  ∃ a o n c bytes i p x, args = [.heap a, idx.source i, p] ∧ s.heap a = some o ∧
    o.payload = .scalarArray 8 n c bytes ∧ i < idx.limit ∧
    (words bytes)[i]? = some x ∧ t = s ∧ r = .scalar (.floatBits (bits x))

/-- The view is reversible for every input, state and result, including failed reads. -/
theorem read_eq (idx : ScalarIndex) : read idx = ScalarKind.float.Get idx := by
  funext args s t r
  apply propext
  constructor
  · rintro ⟨a, o, n, c, bs, i, p, x, h, found, payload, bound, get, same, eq⟩
    refine ⟨a, o, n, c, bs, i, p, bits x, h, found, payload, bound, ?_, same, eq⟩
    rw [words, List.getElem?_map] at get
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp get
    exact hz
  · rintro ⟨a, o, n, c, bs, i, p, x, h, found, payload, bound, get, same, eq⟩
    exact ⟨a, o, n, c, bs, i, p, ofBits64 x, h, found, payload, bound,
      by rw [words, List.getElem?_map, get]; rfl, same, eq⟩

/-- Both FloatArray accessors refine a read of the corresponding binary64 word. -/
theorem read_refines (idx : ScalarIndex) :
    Refines (read idx) (Scalars .float) (ScalarArray.get .float idx) := by
  rw [read_eq]
  exact ScalarArray.get_refines .float idx

end CertiLean.IEEE.Binary64
