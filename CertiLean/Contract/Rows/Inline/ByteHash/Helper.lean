/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.ByteHash.Loop
public import CertiLean.Contract.Rows.Inline.ByteHash.Reads

/-!
# Execution of `hash_str`

For any seed and any representable aligned byte range the function
returns the value of `hashBytes` and preserves the caller's memory.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.ByteHash

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Runtime Concrete.Laws
open CertiLean.EmitC ScalarClight
open CertiLean.Runtime.Header.Inline
open ObjectBody (size t1 t2 t3)

variable {p : CheckedProgram} {rt : Runtime.Interface}
  {locals : LocalEnvironment (clightModel p rt)}
  {temps : TempEnvironment (clightModel p rt)} {m : Memory.State}
  {xs : List UInt8} {block : Block} {base : Nat}

/-- The end calculation rounds down to a multiple of eight. The
multiplication fits even when `len` is the largest unsigned word. -/
theorem end_eval (r : Region m block base xs)
    (len : EvalExpr (clightModel p rt) locals temps m lengthArg (.long (UInt64.ofNat xs.length)))
    (atData : temps t1 = some (cursor block base)) :
    EvalExpr (clightModel p rt) locals temps m endpoint
      (cursor block (Region.limit base xs)) := by
  let n := UInt64.ofNat xs.length
  have fits := r.fits
  have small : n.toNat = xs.length :=
    UInt64.toNat_ofNat_of_lt' (by change xs.length < 2^64; omega)
  have width : n / 8 * 8 = UInt64.ofNat (xs.length / 8 * 8) := by
    rw [UInt64.ofNat_mul]
    have div : n / 8 = UInt64.ofNat (xs.length / 8) := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_div, small, UInt64.toNat_ofNat_of_lt'
        (by change xs.length / 8 < 2^64; omega)]
      rfl
    rw [div]
    rfl
  have words : EvalExpr (clightModel p rt) locals temps m
      (.binary .mul (.binary .div lengthArg (.constInt 8 signedIntType) size)
        (.constInt 8 signedIntType) size) (.long (n / 8 * 8)) :=
    .binary (.binary (result := Value.long (n / 8)) len .constInt rfl) .constInt rfl
  rw [width] at words
  exact .binary (.temp atData) words (long_add (by omega))

/-- The helper's parameters are length, data pointer and seed in that
order. This is the order at both callers, before the inlined body. -/
theorem helper (r : Region m block base xs) (valid : m.validBlock block) (seed : UInt64) :
    Reads p rt m function [.long (UInt64.ofNat xs.length), cursor block base, .long seed]
      (.long (hashBytes xs seed)) := by
  refine reads_of_runs (by decide +kernel) ?_ rfl ?_
  · intro param member
    simp only [function, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> constructor
  intro initial locals temps mem entry kept
  have region := r.transport (kept.agrees _ valid)
  have separated : LocalEnvironment.BlocksInjective locals := (functionEntryLocalBlocksInjective p rt) entry
  obtain ⟨_, lookup, load⟩ := entry.parameterDereference (assignmentSeparation p rt)
    separated (.head _ _) ((byValueAssignment p rt).byValueReadback
      (by constructor) (fun _ => rfl))
  have length : ∀ t, EvalExpr (clightModel p rt) locals t mem lengthArg
      (.long (UInt64.ofNat xs.length)) := fun _ => .lvalue (.local lookup) load
  obtain ⟨_, lookup, load⟩ := entry.parameterDereference (assignmentSeparation p rt)
    separated (.tail _ _ _ (.head _ _)) ((byValueAssignment p rt).byValueReadback
      (by constructor) (fun _ => rfl))
  have ptr : ∀ t, EvalExpr (clightModel p rt) locals t mem bytesArg (cursor block base) :=
    fun _ => .lvalue (.local lookup) load
  obtain ⟨_, lookup, load⟩ := entry.parameterDereference (assignmentSeparation p rt)
    separated (.tail _ _ _ (.tail _ _ _ (.head _ _))) ((byValueAssignment p rt).byValueReadback
      (by constructor) (fun _ => rfl))
  have value : EvalExpr (clightModel p rt) locals temps mem seedArg (.long seed) :=
    .lvalue (.local lookup) load
  let h := seed ^^^ (UInt64.ofNat xs.length * multiplier)
  have hashed : EvalExpr (clightModel p rt) locals temps mem initHash (.long h) :=
    .binary value (times_eval rfl (length temps)) rfl
  let first := temps.set t3 (.long h)
  let moved := first.set t1 (cursor block base)
  let start := moved.set t2 (cursor block (Region.limit base xs))
  have small : xs.length < 2^64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) r.fits
  obtain ⟨last, next, run, tail, out⟩ := run_words (temps := start) (h := h) length small
    region rfl rfl rfl rfl
  have setData : Runs (clightModel p rt) locals size
      (.setTemp t1 (.cast bytesArg ObjectBody.bytePointer)) first mem (.normal moved mem) :=
    .setTemp (.cast (ptr first) rfl)
  have setEnd : Runs (clightModel p rt) locals size
      (.setTemp t2 endpoint) moved mem (.normal start mem) :=
    .setTemp (end_eval region (length moved) rfl)
  exact ⟨mem, .sequence (.setTemp hashed) <| .sequence setData <| .sequence setEnd <|
    .sequence run <| .sequence tail (run_finish out)⟩

end CertiLean.Tactic.Header.Inline.ByteHash
