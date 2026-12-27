/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.ReplayApply

import all CertiLean.Contract.Replay
import all CertiLean.Contract.Replay.Step

/-! # Bounded replay using saved caller rows

Charge each exposed transition to the same step bound as the ordinary
checker, while reusing the rows justified by ReplayFrames.
-/

public section

namespace CertiLean.EndToEnd.Replay.Stack

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete.Runtime

variable {p : CheckedProgram} {r : Runtime.Interface}

local notation "M" => clightModel p r
local notation "Q" => ClightSemantics.State M

/-- Count the transitions elided by expose. -/
private def boundary : Q → Q × Nat
  | .returning v (.call x f l env (.sequence (.sequence a b) k)) m =>
    (.executing f a (.sequence b k) l (setOptionalTemp x v env) m, 3)
  | .returning v (.call x f l env (.sequence a k)) m =>
    (.executing f a k l (setOptionalTemp x v env) m, 2)
  | .executing f .skip (.sequence (.sequence a b) k) l env m =>
    (.executing f a (.sequence b k) l env m, 2)
  | .executing f .skip (.sequence a k) l env m =>
    (.executing f a k l env m, 1)
  | .executing f (.sequence a b) k l env m =>
    (.executing f a (.sequence b k) l env m, 1)
  | q => (q, 0)

/-- Exposing a statement only changes control state. -/
private theorem expose_mem (q : Q) : q.memory = (boundary q).1.memory := by
  unfold boundary
  split <;> rfl

/-- Each boundary consumes precisely the charged steps. -/
private theorem expose_run (handler : Handler r) (q : Q) (n : Nat) :
    run handler (n + (boundary q).2) q = run handler n (boundary q).1 := by
  unfold boundary
  split <;> rfl

/-- Execute statements in batches, charging each elided control step to
the original single-step budget. -/
private def loop (pureCall : ScalarTest r) (handler : Handler r) :
    Nat → Nat → (q : Q) → Frames q.memory → Option Value
  | 0, left, q, _ => run handler left q
  | n+1, left, q, frames =>
    if (boundary q).2 < left then
      let s := (boundary q).1
      match run handler 0 s with
      | some v => some v
      | none => (next handler s).bind fun t =>
        let cursor := reuseAt pureCall s (retarget (expose_mem q) frames) t.val t.property
        loop pureCall handler n (left - ((boundary q).2 + 1)) cursor.state cursor.frames
    else run handler left q

/-- Each cached transition produces exactly the same successor as next.
The counter accounts for all bookkeeping before each such transition. -/
private theorem loop_eq (pureCall : ScalarTest r) (handler : Handler r)
    (n left : Nat) (q : Q) (frames : Frames q.memory) :
    loop pureCall handler n left q frames = run handler left q := by
  induction n generalizing q left with
  | zero => rfl
  | succ n ih =>
    by_cases h : (boundary q).2 < left
    · have same := expose_run handler q (left - ((boundary q).2 + 1) + 1)
      rw [show left - ((boundary q).2 + 1) + 1 + (boundary q).2 = left by omega] at same
      rw [same, loop.eq_def]
      simp only [ite_eq_left h, ih, Cursor.exactState]
      rfl
    · rw [loop.eq_def]; simp only [ite_eq_right h]

/-- Replay with the same bounded application runtime and the same step limit
as the single-step certificate. -/
def check (start : Option Memory.State) (p : CheckedProgram) (id : Clight.Ident)
    (args : List Value) (fuel : Nat) : Option (Clight.Function × Value) := do
  let f ← entry? p id
  let m ← start
  let n := stepBound fuel
  let v ← loop (p := p) (applicationScalarTest p) (applications p fuel) n n (.calling (.internal f) args .stop m) .empty
  return (f, v)

/-- The optimized checker agrees on failures and successes at every budget. -/
theorem check_eq (start : Option Memory.State) (p : CheckedProgram) (id : Clight.Ident)
    (args : List Value) (fuel : Nat) :
    check start p id args fuel =
      checkFrom start p (applications p fuel) id args (stepBound fuel) := by
  simp only [check, loop_eq, checkFrom]

/-- A successful cached execution supplies the original checker equation. -/
theorem checked (start : Option Memory.State) (p : CheckedProgram) (id : Clight.Ident)
    (args : List Value) (fuel : Nat) (out : Clight.Function × Value)
    (h : check start p id args fuel = some out) :
    checkFrom start p (applications p fuel) id args (stepBound fuel) = some out := by
  exact (check_eq start p id args fuel).symm.trans h

end CertiLean.EndToEnd.Replay.Stack
