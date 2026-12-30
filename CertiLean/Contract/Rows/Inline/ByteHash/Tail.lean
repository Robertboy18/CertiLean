/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.ByteHash.Arithmetic
public import CertiLean.Contract.Rows.Inline.ByteHash.Region

/-!
# The last zero through seven bytes

The switch visits the highest present byte first and reaches case 1
exactly on a nonempty tail. In particular it reads no byte at an empty
buffer's one-past pointer.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.ByteHash

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Runtime
open CertiLean.CompCert.V318.Clight (Expr)
open CertiLean.EmitC ScalarClight
open CertiLean.Runtime.Header.Inline
open ObjectBody (bytePointer sizeTemp size t1 t3 t5)

variable {p : CheckedProgram} {rt : Runtime.Interface}
  {locals : LocalEnvironment (clightModel p rt)}
  {temps : TempEnvironment (clightModel p rt)} {m : Memory.State}
  {xs : List UInt8} {block : Block} {base : Nat} {h : UInt64}

/-- Reading through a typed pointer at a byte offset represented on LP64. -/
theorem fetch {e : Expr} {type : Clight.CType} {chunk : Clight.MemoryChunk} {v : Value}
    (read : EvalExpr (clightModel p rt) locals temps m e (cursor block base))
    (mode : accessMode type = .byValue chunk) (fits : base < 2 ^ 64)
    (load : m.load chunk block (Int.ofNat base) = some v) :
    EvalExpr (clightModel p rt) locals temps m (.dereference e type) v := by
  refine .lvalue (block := block) (offset := UInt64.ofNat base) (bitfield := (clightModel p rt).fullBitfield) ?_ ?_
  · apply EvalLValue.dereference
    exact read
  change Memory.dereferenceLocation type m block (UInt64.ofNat base) .full = some v
  exact HasValue.dereferenced mode (by rw [UInt64.toNat_ofNat_of_lt' fits]; exact load)

/-- The read and shift of one case. The final byte has no shift in C. -/
theorem part_eval {n : Nat} (r : Region m block base xs)
    (atData : temps t1 = some (cursor block base)) (idx : n < xs.length) (tiny : n < 7) :
    EvalExpr (clightModel p rt) locals temps m (part n)
      (.long ((xs[n]?.getD 0).toUInt64 <<< UInt64.ofNat (8 * n))) := by
  have fits : base + n < 2^64 := Nat.lt_trans (Nat.add_lt_add_left idx _) r.fits
  have byte : EvalExpr (clightModel p rt) locals temps m
      (.dereference (.binary .add data (.constInt (UInt32.ofNat n) signedIntType) bytePointer)
        uint8Type) (.int xs[n].toUInt32) :=
    fetch (.binary (.temp atData) .constInt (int_add fits (by omega))) rfl fits
      (r.get n _ (List.getElem?_eq_getElem idx))
  rw [List.getElem?_eq_getElem idx, Option.getD_some]
  unfold part
  split
  · next z =>
    subst n
    simpa using (show EvalExpr (clightModel p rt) locals temps m _ (.long xs[0].toUInt64)
      from EvalExpr.cast (type := size) byte (widen _))
  · exact .binary (.cast byte (widen _)) .constInt (shift_byte n tiny _)

/-- Execute every fallthrough from a nonempty case and the empty case. -/
theorem run_cases (r : Region m block base xs) (atData : temps t1 = some (cursor block base))
    (current : temps t3 = some (.long h)) {n : Nat} (idx : n ≤ xs.length) (tiny : n ≤ 7) :
    ∃ next, Runs (clightModel p rt) locals size (casesFrom n) temps m (.normal next m) ∧
      next t3 = some (.long (lastBytes xs n h)) := by
  induction n generalizing h temps with
  | zero => exact ⟨temps, .skip, current⟩
  | succ n ih =>
    let piece := (xs[n]?.getD 0).toUInt64 <<< UInt64.ofNat (8 * n)
    let advance := temps.set t3 (.long (h ^^^ piece))
    have update : Runs (clightModel p rt) locals size
        (.setTemp t3 (.binary .xor (sizeTemp t3) (part n) size)) temps m (.normal advance m) :=
      .setTemp (.binary (.temp current) (part_eval r atData idx tiny) (by unfold part; split <;> rfl))
    rw [casesFrom, lastBytes]
    by_cases zero : n = 0
    · simp only [ite_eq_left zero]
      refine ⟨advance.set t3 (.long ((h ^^^ piece) * multiplier)), .sequence update ?_, rfl⟩
      exact .setTemp (times_eval rfl (.temp rfl))
    · simp only [ite_eq_right zero]
      obtain ⟨next, run, out⟩ := ih (temps := advance) (h := h ^^^ piece) atData rfl
        (by omega) (by omega)
      exact ⟨next, .sequence update run, out⟩

/-- The selector chooses exactly one entry point into the fallthroughs. -/
theorem run_jump (r : Region m block base xs) (atData : temps t1 = some (cursor block base))
    (current : temps t3 = some (.long h)) (selected : temps t5 = some (.long (UInt64.ofNat xs.length)))
    {k : Nat} (below : xs.length ≤ k) (tiny : k ≤ 7) :
    ∃ next, Runs (clightModel p rt) locals size (jump k) temps m (.normal next m) ∧
      next t3 = some (.long (lastBytes xs xs.length h)) := by
  induction k with
  | zero =>
    rw [Nat.eq_zero_of_le_zero below]
    exact ⟨temps, .skip, current⟩
  | succ k ih =>
    have cmp := case_test (p := p) (rt := rt) (m := m) (Nat.le_trans below tiny) tiny
    rw [jump]
    by_cases same : xs.length = k + 1
    · rw [decide_eq_true same] at cmp
      obtain ⟨next, run, out⟩ := run_cases (p := p) (rt := rt) (locals := locals) r atData
        current (Nat.le_of_eq same.symm) tiny
      rw [same]
      exact ⟨_, .ifThenElse (decision := true) (.binary (.temp selected) .constInt cmp) rfl run, out⟩
    · rw [decide_eq_false same] at cmp
      obtain ⟨next, run, out⟩ := ih (by omega) (by omega)
      exact ⟨_, .ifThenElse (decision := false) (.binary (.temp selected) .constInt cmp) rfl run, out⟩

/-- Discarding whole words preserves the low three bits of the length. -/
theorem run_dispatch {n : Nat} (r : Region m block base xs)
    (atData : temps t1 = some (cursor block base)) (current : temps t3 = some (.long h))
    (len : EvalExpr (clightModel p rt) locals temps m lengthArg (.long (UInt64.ofNat n)))
    (small : n < 2 ^ 64) (rem : n % 8 = xs.length) :
    ∃ next, Runs (clightModel p rt) locals size dispatch temps m (.normal next m) ∧
      next t3 = some (.long (lastBytes xs xs.length h)) := by
  have sel := mask (p := p) (rt := rt) (m := m) small
  rw [rem] at sel
  let next := temps.set t5 (.long (UInt64.ofNat xs.length))
  obtain ⟨final, run, out⟩ := run_jump (p := p) (rt := rt) (locals := locals)
    (temps := next) r atData current rfl (k := 7) (by omega) (Nat.le_refl _)
  exact ⟨final, .sequence (.setTemp (.binary len .constInt sel)) run, out⟩

/-- Execute the three final mixing statements before the return. -/
theorem run_finish (current : temps t3 = some (.long h)) :
    Runs (clightModel p rt) locals size finish temps m
      (.returned (.long (scramble (scramble h * multiplier))) m) := by
  refine .sequence (.setTemp (flipped_eval rfl (.temp current))) ?_
  refine .sequence (.setTemp (times_eval (x := scramble h) rfl (.temp rfl))) ?_
  refine .sequence (.setTemp (flipped_eval (x := scramble h * multiplier) rfl (.temp rfl))) ?_
  exact .returnSome (.temp (value := Value.long (scramble (scramble h * multiplier))) rfl) rfl

end CertiLean.Tactic.Header.Inline.ByteHash
