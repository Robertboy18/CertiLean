/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.Utf8Validate.Buffer
public import CertiLean.Contract.Rows.Inline.Utf8Validate.Range
public import CertiLean.Contract.Rows.Inline.Utf8Validate.Source

/-!
# Validating a single byte position

The cursor advances exactly when `ByteArray.validateUTF8At` succeeds.
Otherwise the validation loop returns false immediately.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.Utf8Validate

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Runtime
open CertiLean.CompCert.V318.Clight (Statement)
open CertiLean.EmitC ScalarClight
open CertiLean.Runtime.Header.Inline
open Utf8Position
open ObjectBody (t5 t6 t7 t8)
open ByteArray.utf8DecodeChar?

variable {p : CheckedProgram} {rt : Runtime.Interface}
    {l : LocalEnvironment (clightModel p rt)} {m : Memory.State}
    {t : TempEnvironment (clightModel p rt)}
    {P : TempEnvironment (clightModel p rt) → Prop} {b : Bool}
    {block : Block} {xs : ByteArray} {i count : Nat}

/-- The short-circuit test on an unsigned leading byte. -/
theorem mask_runs {x mask pattern : UInt8} {yes no : Statement}
    (read : t t5 = some (.int x.toUInt32))
    (hit : x &&& mask = pattern → Check l m t yes b P)
    (miss : x &&& mask ≠ pattern → Check l m t no b P) :
    Check l m t (.ifThenElse (Input.unsigned.test mask pattern) yes no) b P := by
  refine .split (decide (x &&& mask = pattern))
    (evaluate (Input.unsigned.test_value mask pattern read))
    (by cases decide (x &&& mask = pattern) <;> rfl) ?_
  by_cases h : x &&& mask = pattern
  · rw [decide_eq_true h]
    exact hit h
  · rw [decide_eq_false h]
    exact miss h

theorem Buffer.branch_runs (input : Buffer m block xs)
    (c : Cursor t block xs.size i count) (inside : i < xs.size)
    (lead : t t5 = some (.int xs[i].toUInt32)) (k : Nat) (low : 1 ≤ k) (high : k ≤ 4) :
    Check l m t (branch k) (validAt xs i inside (some k))
      (fun u => Cursor u block xs.size (i+k) count) := by
  have variants : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases variants with rfl | rfl | rfl | rfl
  · exact c.advance (by decide) (by decide)
  · rw [branch, validAt]
    refine input.enough_runs c inside (by decide) (by decide) (fun last => ?_)
    let u := t.set t6 (.int xs[i+1].toUInt32)
    have cu : Cursor u block xs.size i count := c.put (by decide +kernel)
    exact input.fetch c last (by decide) (by decide) (cu.two lead rfl)
  · rw [branch, validAt]
    refine input.enough_runs c inside (by decide) (by decide) (fun last => ?_)
    let u := t.set t6 (.int xs[i+1].toUInt32)
    let v := u.set t7 (.int xs[i+2].toUInt32)
    have cu : Cursor u block xs.size i count := c.put (by decide +kernel)
    have cv : Cursor v block xs.size i count := cu.put (by decide +kernel)
    exact input.fetch c (j := 1) (by omega) (by decide) (by decide) <|
      input.fetch cu last (by decide) (by decide) (cv.three lead rfl rfl)
  · rw [branch, validAt]
    refine input.enough_runs c inside (by decide) (by decide) (fun last => ?_)
    let u := t.set t6 (.int xs[i+1].toUInt32)
    let v := u.set t7 (.int xs[i+2].toUInt32)
    let w := v.set t8 (.int xs[i+3].toUInt32)
    have cu : Cursor u block xs.size i count := c.put (by decide +kernel)
    have cv : Cursor v block xs.size i count := cu.put (by decide +kernel)
    have cw : Cursor w block xs.size i count := cv.put (by decide +kernel)
    exact input.fetch c (j := 1) (by omega) (by decide) (by decide) <|
      input.fetch cu (j := 2) (by omega) (by decide) (by decide) <|
      input.fetch cv last (by decide) (by decide) (cw.four lead rfl rfl rfl)

theorem Buffer.step_runs (input : Buffer m block xs)
    (c : Cursor t block xs.size i count) (inside : i < xs.size) :
    Check l m t step (xs.validateUTF8At i)
      (fun u => Cursor u block xs.size (i + (width xs[i]).getD 0) count) := by
  let u := t.set t5 (.int xs[i].toUInt32)
  have cu : Cursor u block xs.size i count := c.put (by decide +kernel)
  rw [specification xs i inside]
  refine Check.set (input.byte_value c (e := current) rfl inside (.temporary c.pos)) ?_
  refine Input.unsigned.select_cases (b := xs[i])
    (P := fun stmt => Check l m u stmt (validAt xs i inside (width xs[i]))
      (fun next => Cursor next block xs.size (i + (width xs[i]).getD 0) count))
    (fun _ _ _ _ => mask_runs (x := xs[i]) rfl) ?_ ?_
  · intro k hit
    rw [hit]
    exact input.branch_runs cu inside rfl k (Advance.bounds hit).1 (Advance.bounds hit).2
  · intro miss
    rw [miss]
    exact .fail

end CertiLean.Tactic.Header.Inline.Utf8Validate
