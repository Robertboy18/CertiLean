/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.Utf8Validate.Execution

/-!
# Byte access in the validator

Only byte-array size and live unsigned-byte reads are needed. The loop
compares indices, so even an empty array requires no comparison of its
payload pointer. Bounds come from the concrete size of the represented array.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.Utf8Validate

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Runtime
open CertiLean.CompCert.V318.Clight (Expr Statement)
open CertiLean.EmitC ScalarClight
open CertiLean.Runtime.Header.Inline
open CertiLean.Source.Model (ScalarKind)
open Utf8Position
open ObjectBody (size t2 t3 t4)

/-- The unsigned byte reads needed in one memory. -/
structure Buffer (m : Memory.State) (block : Block) (xs : ByteArray) : Prop where
  live : m.validBlock block
  fits : 24 + xs.size < 2 ^ 64
  sizeWord : m.load .int64 block 8 = some (.long (UInt64.ofNat xs.size))
  read : ∀ i (h : i < xs.size),
    m.load .int8Unsigned block (Int.ofNat (24 + i)) = some (.int xs[i].toUInt32)

variable {p : CheckedProgram} {rt : Runtime.Interface}
    {l : LocalEnvironment (clightModel p rt)} {m saved : Memory.State}
    {t : TempEnvironment (clightModel p rt)}
    {P : TempEnvironment (clightModel p rt) → Prop} {b : Bool}
    {block : Block} {xs : ByteArray} {i j count : Nat}

/-- Recover the four fields from the existing scalar-array tie. -/
theorem Buffer.of_rep (live : m.validBlock block)
    (held : ScalarKind.byte.rep.holds m xs.data.toList (.pointer block Offset.zero)) :
    Buffer m block xs := by
  obtain ⟨_, same, fits, sizeWord, read⟩ := held
  cases same
  simp only [Array.length_toList] at fits sizeWord
  refine ⟨live, fits, sizeWord, fun i h => read i xs[i] ?_⟩
  exact List.getElem?_eq_getElem (show i < xs.data.toList.length by simpa using h)

theorem Buffer.later (input : Buffer saved block xs) (kept : saved.PreservesExistingBlocks m) :
    Buffer m block xs := by
  have same := kept.agrees block input.live
  have live : m.validBlock block := Nat.lt_of_lt_of_le input.live kept.frontierMonotone
  exact ⟨live, input.fits, (same.load _ _).symm.trans input.sizeWord,
    fun i h => (same.load _ _).symm.trans (input.read i h)⟩

theorem Buffer.byte_value (input : Buffer m block xs)
    (c : Cursor t block xs.size i count)
    {e : Expr} (type : e.typeOf = size) (before : j < xs.size)
    (idx : HasValue p rt m (fun _ _ => none) t e (.long (UInt64.ofNat j))) :
    EvalExpr (clightModel p rt) l t m (byte e) (.int xs[j].toUInt32) := by
  have fits := input.fits
  have cast : (UInt64.ofNat j).toNat = j := UInt64.toNat_ofNat_of_lt' (show j < 2 ^ 64 by omega)
  refine evaluate (.cast (u := .int xs[j].toUInt32) ?_ (fun _ => rfl))
  exact .element (width := 1) (byte := 24) (.temporary c.data) idx
    (by rw [type]; rfl) rfl (by decide) rfl (by decide +kernel)
    input.live (by rw [cast]; omega)
    (by rw [cast, Nat.one_mul]; exact input.read j before)

/-- Check that the last byte of a sequence fits before loading any of
its continuations. A truncated sequence returns false immediately. -/
theorem Buffer.enough_runs (input : Buffer m block xs)
    (c : Cursor t block xs.size i count) (inside : i < xs.size)
    (low : 1 ≤ j) (high : j ≤ 3) {r : i + j < xs.size → Bool} {body : Statement}
    (next : ∀ h, Check l m t body (r h) P) :
    Check l m t (enough j body) (if h : i + j < xs.size then r h else false) P := by
  have fits := input.fits
  have test := ObjectBody.atLeast_words (program := p) (runtime := rt)
    (i := i + j) (n := xs.size) (by omega) (by omega) m
  refine .split (decide (xs.size ≤ i + j))
    (.binary (evaluate (Advance.add c.pos low (by omega))) (.temp c.size) test)
    (by cases decide (xs.size ≤ i + j) <;> rfl) ?_
  by_cases ok : i + j < xs.size
  · rw [decide_eq_false (Nat.not_le_of_gt ok), dite_eq_left ok]
    exact next ok
  · rw [decide_eq_true (Nat.le_of_not_gt ok), dite_eq_right ok]
    exact .fail

theorem Buffer.fetch (input : Buffer m block xs)
    (c : Cursor t block xs.size i count) (inside : i + j < xs.size)
    (low : 1 ≤ j) (high : j ≤ 3) {id : Clight.Ident} {rest : Statement}
    (next : Check l m (t.set id (.int xs[i+j].toUInt32)) rest b P) :
    Check l m t (load id j rest) b P :=
  .set (input.byte_value c rfl inside (Advance.add c.pos low (by omega))) next

end CertiLean.Tactic.Header.Inline.Utf8Validate
