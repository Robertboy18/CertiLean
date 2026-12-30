/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.ByteHash.Tail

/-!
# Traversal of the complete byte blocks

The pointer runs from the first byte to the aligned end of the last
complete block. The original length stays in its parameter block,
so its low three bits select the remaining individual bytes.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.ByteHash

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Runtime
open CertiLean.EmitC ScalarClight
open CertiLean.Runtime.Header.Inline
open ObjectBody (size t1 t2 t3 t4)

variable {p : CheckedProgram} {rt : Runtime.Interface}
  {locals : LocalEnvironment (clightModel p rt)} {m : Memory.State}
  {block : Block}

/-- One copy, pointer increment, and block mix. The stop pointer does
not change. -/
theorem run_block {temps : TempEnvironment (clightModel p rt)} {base : Nat}
    {xs : List UInt8} {h : UInt64} (r : Region m block base xs)
    (atData : temps t1 = some (cursor block base))
    (current : temps t3 = some (.long h)) (enough : 8 ≤ xs.length) :
    ∃ next, Runs (clightModel p rt) locals size blockStep temps m (.normal next m) ∧
      next t1 = some (cursor block (base + 8)) ∧ next t2 = temps t2 ∧
      next t3 = some (.long (mix h (UInt64.ofNat (Memory.natOfBytes (xs.take 8))))) := by
  let k := UInt64.ofNat (Memory.natOfBytes (xs.take 8))
  have fits : base + 8 < 2^64 := Nat.lt_of_le_of_lt (Nat.add_le_add_left enough _) r.fits
  have read : EvalExpr (clightModel p rt) locals temps m
      (.dereference (.cast data (.pointer size Clight.noAttr)) size) (.long k) :=
    fetch (.cast (.temp atData) rfl) rfl (by omega) (r.copy enough)
  let readKey := temps.set t4 (.long k)
  let moved := readKey.set t1 (cursor block (base + 8))
  let k1 := moved.set t4 (.long (k * multiplier))
  let k2 := k1.set t4 (.long (scramble (k * multiplier)))
  let full := scramble (k * multiplier) * multiplier
  let k3 := k2.set t4 (.long full)
  let h1 := k3.set t3 (.long (h ^^^ full))
  let h2 := h1.set t3 (.long (mix h k))
  refine ⟨h2, ?_, rfl, rfl, rfl⟩
  refine .sequence (.setTemp read) ?_
  refine .sequence (.setTemp (.binary (.temp atData) .constInt (int_add fits (by decide)))) ?_
  refine .sequence (.setTemp (times_eval (x := k) rfl (.temp rfl))) ?_
  refine .sequence (.setTemp (flipped_eval (x := k * multiplier) rfl (.temp rfl))) ?_
  refine .sequence (.setTemp (times_eval (x := scramble (k * multiplier)) rfl (.temp rfl))) ?_
  refine .sequence (.setTemp (v := Value.long (h ^^^ full))
    (.binary (.temp current) (.temp (value := Value.long full) rfl) rfl)) ?_
  exact .setTemp (times_eval (x := h ^^^ full) rfl (.temp rfl))

/-- Run the pointer loop and the final switch. The stop pointer is
computed once before the loop, even when the buffer is empty. -/
theorem run_words {n : Nat}
    (length : ∀ t, EvalExpr (clightModel p rt) locals t m lengthArg (.long (UInt64.ofNat n)))
    (small : n < 2^64)
    {temps : TempEnvironment (clightModel p rt)} {base : Nat} {xs : List UInt8} {h : UInt64}
    (r : Region m block base xs) (rem : n % 8 = xs.length % 8)
    (atData : temps t1 = some (cursor block base))
    (endpoint : temps t2 = some (cursor block (Region.limit base xs)))
    (current : temps t3 = some (.long h)) :
    ∃ last next, Runs (clightModel p rt) locals size loop temps m (.normal last m) ∧
      Runs (clightModel p rt) locals size dispatch last m (.normal next m) ∧
        next t3 = some (.long (words xs h)) := by
  have test : EvalExpr (clightModel p rt) locals temps m condition
      (Scalar.valueOfBool (decide (8 ≤ xs.length))) :=
    .binary (.temp atData) (.temp endpoint) r.more
  rw [words]
  split
  · rename_i enough
    rw [decide_eq_true enough] at test
    obtain ⟨moved, run, head, stop, hash⟩ := run_block (locals := locals) r atData current enough
    obtain ⟨last, next, rest, tail, out⟩ := run_words length small (r.advance enough)
      (by rw [List.length_drop]; omega) head (by rw [Region.limit_advance enough, stop, endpoint]) hash
    exact ⟨last, next, .loopNext
      (.sequence (.ifThenElse (decision := true) test rfl .skip) run) (Or.inl rfl) .skip rest,
      tail, out⟩
  · rename_i done
    rw [decide_eq_false done] at test
    obtain ⟨next, run, out⟩ := run_dispatch r atData current (length temps) small
      (rem.trans (Nat.mod_eq_of_lt (Nat.lt_of_not_ge done)))
    exact ⟨temps, next,
      .loopBreak (.sequenceBreak (.ifThenElse (decision := false) test rfl .break)), run, out⟩
termination_by xs.length
decreasing_by simp only [List.length_drop]; omega

end CertiLean.Tactic.Header.Inline.ByteHash
