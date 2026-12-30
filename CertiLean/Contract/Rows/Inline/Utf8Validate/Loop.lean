/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.Utf8Validate.Step

/-!
# The complete UTF-8 validation loop

A normal iteration uses the same increment as the recursive call of
`ByteArray.validateUTF8.go`. The count of completed characters never
exceeds the offset, so its increment is also exact on LP64. Rejection
leaves the loop without touching the next byte.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.Utf8Validate

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Runtime
open CertiLean.EmitC ScalarClight
open CertiLean.Runtime.Header.Inline
open Utf8Position

variable {xs : ByteArray} {i : Nat}

theorem go_bad (inside : i < xs.size) (bad : xs.validateUTF8At i = false) :
    ByteArray.validateUTF8.go xs i (Nat.le_of_lt inside) = false := by
  rw [ByteArray.validateUTF8.go, dite_eq_left inside]
  split
  · rfl
  next eq => rw [bad] at eq; contradiction

theorem go_good (inside : i < xs.size) (good : xs.validateUTF8At i = true) :
    ByteArray.validateUTF8.go xs i (Nat.le_of_lt inside) =
      ByteArray.validateUTF8.go xs (i + (width xs[i]).getD 0) (fits inside good) := by
  rw [ByteArray.validateUTF8.go, dite_eq_left inside]
  split
  · next eq => rw [good] at eq; contradiction
  next eq =>
    congr 1
    rw [width_eq (ByteArray.isUTF8FirstByte_of_validateUTF8At eq)]

variable {p : CheckedProgram} {rt : Runtime.Interface}
    {l : LocalEnvironment (clightModel p rt)} {m : Memory.State} {block : Block}

/-- Run until the first invalid sequence or exhaustion. The byte array
may contain arbitrary bytes and may be empty. -/
theorem Buffer.loop_runs (input : Buffer m block xs)
    {t : TempEnvironment (clightModel p rt)} {i count : Nat}
    (within : i ≤ xs.size) (bounded : count ≤ i) (c : Cursor t block xs.size i count) :
    Runs (clightModel p rt) l uint8Type loop t m
      (.returned (.int (ByteArray.validateUTF8.go xs i within).toUInt8.toUInt32) m) := by
  have limit := input.fits
  have test := ObjectBody.less_words (program := p) (runtime := rt)
    (i := i) (n := xs.size) (by omega) (by omega) m
  by_cases inside : i < xs.size
  · rw [decide_eq_true inside] at test
    have stepRun := input.step_runs (l := l) c inside
    cases eq : xs.validateUTF8At i with
    | false =>
      rw [eq] at stepRun
      rw [go_bad inside eq]
      exact .loopReturn (.ifThenElse (decision := true)
        (.binary (.temp c.pos) (.temp c.size) test) rfl (.sequenceReturn stepRun))
    | true =>
      rw [eq] at stepRun
      obtain ⟨u, run, cu⟩ := stepRun
      have more : 0 < (width xs[i]).getD 0 := by
        have first := ByteArray.isUTF8FirstByte_of_validateUTF8At eq
        rw [width_eq first]
        exact UInt8.utf8ByteSize_pos _ _
      let next := u.set counter (.long (UInt64.ofNat (count + 1)))
      have updated : Cursor next block xs.size (i + (width xs[i]).getD 0) (count + 1) :=
        ⟨cu.pos, cu.size, cu.data, rfl⟩
      have inc : Runs (clightModel p rt) l uint8Type tick u m (.normal next m) :=
        .setTemp (.binary (.temp cu.chars) .constInt (ObjectBody.size_add _ _))
      rw [go_good inside eq]
      exact .loopNext (.ifThenElse (decision := true)
        (.binary (.temp c.pos) (.temp c.size) test) rfl (.sequence run inc))
        (.inl rfl) .skip (input.loop_runs (Utf8Validate.fits inside eq) (by omega) updated)
  · rw [decide_eq_false inside] at test
    rw [ByteArray.validateUTF8.go, dite_eq_right inside]
    exact .loopReturn (.ifThenElse (decision := false)
      (.binary (.temp c.pos) (.temp c.size) test) rfl (.returnSome .constInt rfl))
termination_by xs.size - i
decreasing_by omega

end CertiLean.Tactic.Header.Inline.Utf8Validate
