/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.ByteOrder.Body

/-!
# Two read-only byte windows

Each cursor keeps a pointer, the original length and the bytes still to
be compared. The two windows may overlap or even start at the same byte.
They need no permission to read past their ends.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.ByteOrder

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Runtime
open CertiLean.CompCert.V318.Clight (Expr Statement Ident)
open CertiLean.EmitC ScalarClight
open CertiLean.Runtime.Header.Inline
open Utf8Position (current)
open ObjectBody (size t1 t2 t3 t4 t5)

variable {p : CheckedProgram} {rt : Runtime.Interface}

/-- One window of the comparison loop, starting at offset `start`. -/
structure Cursor (m : Memory.State) (t : TempEnvironment (clightModel p rt))
    (data count : Ident) (i : Nat) (xs : List UInt8) : Prop where
  size : t count = some (.long (UInt64.ofNat (i + xs.length)))
  held : ∃ (block : Block) (start : Offset),
    t data = some (.pointer block start) ∧ m.validBlock block ∧
    start.toNat + i + xs.length < 2 ^ 64 ∧
    ∀ j x, xs[j]? = some x →
      m.load .int8Unsigned block (Int.ofNat (start.toNat + (i + j))) = some (.int x.toUInt32)

variable {l : LocalEnvironment (clightModel p rt)} {m : Memory.State}
    {t : TempEnvironment (clightModel p rt)} {a b n k : Ident}
    {xs ys : List UInt8} {x y : UInt8} {i : Nat}

theorem Cursor.next (c : Cursor m t a n i (x :: xs)) (ptr : a ≠ t2) (len : n ≠ t2) :
    Cursor m (t.set t2 (.long (UInt64.ofNat (i + 1)))) a n (i + 1) xs := by
  obtain ⟨sz, block, start, data, live, fit, read⟩ := c
  rw [List.length_cons] at sz fit
  refine ⟨?_, block, start, ?_, live, by omega, ?_⟩
  · rw [show i + 1 + xs.length = i + (xs.length + 1) by omega]
    simpa [TempEnvironment.set, len, Ne.symm len] using sz
  · simpa [TempEnvironment.set, ptr, Ne.symm ptr] using data
  · intro j z hj
    rw [show i + 1 + j = i + (j + 1) by omega]
    exact read (j + 1) z hj

/-- The guard is true exactly when an element remains. -/
theorem Cursor.test (c : Cursor m t a n i xs)
    (at_i : t t2 = some (.long (UInt64.ofNat i))) :
    EvalExpr (clightModel p rt) l t m (more n)
      (Scalar.valueOfBool (decide (0 < xs.length))) := by
  obtain ⟨_, _, _, _, fit, _⟩ := c.held
  have test := ObjectBody.less_words (program := p) (runtime := rt)
    (i := i) (n := i + xs.length) (by omega) (by omega) m
  rw [show decide (i < i + xs.length) = decide (0 < xs.length) by simp] at test
  exact .binary (.temp at_i) (.temp c.size) test

theorem Cursor.read (c : Cursor m t a n i (x :: xs))
    (at_i : t t2 = some (.long (UInt64.ofNat i))) :
    EvalExpr (clightModel p rt) l t m (cell a) (.int x.toUInt32) := by
  obtain ⟨block, start, data, live, fit, read⟩ := c.held
  rw [List.length_cons] at fit
  have cast := UInt64.toNat_ofNat_of_lt' (show i < 2 ^ 64 by omega)
  refine Utf8Validate.evaluate (.cast (u := .int x.toUInt32) ?_ (fun _ => rfl))
  exact .element (width := 1) (byte := start.toNat) (.temporary data) (.temporary at_i)
    rfl rfl (by decide) rfl rfl live (by rw [cast]; omega)
    (by rw [cast, Nat.one_mul]; exact read 0 x rfl)

/-- Both bytes are compared as nonnegative unsigned values. -/
theorem Cursor.less (left : Cursor m t a n i (x :: xs)) (right : Cursor m t b k i (y :: ys))
    (at_i : t t2 = some (.long (UInt64.ofNat i))) :
    EvalExpr (clightModel p rt) l t m (before a b) (Scalar.valueOfBool (decide (x < y))) := by
  refine .binary (left.read at_i) (right.read at_i) ?_
  change some (Scalar.valueOfBool (decide (x.toUInt32.toNat < y.toUInt32.toNat))) = _
  apply congrArg (fun b => some (Scalar.valueOfBool b))
  exact Bool.eq_iff_iff.mpr (by simp [UInt8.lt_iff_toNat_lt])

end CertiLean.Tactic.Header.Inline.ByteOrder
