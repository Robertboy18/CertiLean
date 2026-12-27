/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Clight

/-!
# The number of a positive identifier by its recursor

`Clight.Positive.number` is `Clight.Positive.toNat` (`number_eq_toNat`), written with the recursor
`Clight.Positive.rec` in place of structural recursion. A kernel evaluation of `number` takes one recursor step per
bit, without the `Positive.below` tables of the structural recursion that `toNat` is compiled to, so the checks
evaluated by the kernel that compare identifiers by their numbers use `number`. The compiler runs `Positive.rec` as
`Positive.recCompiled`, its structural form (`rec_eq_recCompiled`).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Clight.Positive

universe u

/-- `Positive.rec` by structural recursion: the form in which compiled code runs the recursor. -/
def recCompiled {motive : Positive → Sort u} (one : motive .one)
    (bit0 : (rest : Positive) → motive rest → motive (.bit0 rest))
    (bit1 : (rest : Positive) → motive rest → motive (.bit1 rest)) :
    (value : Positive) → motive value
  | .one => one
  | .bit0 rest => bit0 rest (recCompiled one bit0 bit1 rest)
  | .bit1 rest => bit1 rest (recCompiled one bit0 bit1 rest)

/-- The recursor of `Positive` is its structural form `recCompiled`. -/
@[csimp]
theorem rec_eq_recCompiled : @Positive.rec = @Positive.recCompiled := by
  funext motive one bit0 bit1 value
  induction value with
  | one => rfl
  | bit0 rest inductionHypothesis => exact congrArg (bit0 rest) inductionHypothesis
  | bit1 rest inductionHypothesis => exact congrArg (bit1 rest) inductionHypothesis

/-- The natural-number value of a positive identifier, by the recursor: `toNat` (`number_eq_toNat`). It names `Nat.mul` and
`Nat.succ`, which the kernel computes on literals, so an evaluation unfolds no arithmetic instance. -/
def number (value : Positive) : Nat :=
  Positive.rec (motive := fun _ => Nat) 1 (fun _ rest => Nat.mul 2 rest) (fun _ rest => Nat.succ (Nat.mul 2 rest)) value

/-- `number` is `toNat`. -/
theorem number_eq_toNat : number = toNat := by
  funext value
  induction value with
  | one => rfl
  | bit0 rest inductionHypothesis =>
      show 2 * number rest = 2 * rest.toNat
      rw [inductionHypothesis]
  | bit1 rest inductionHypothesis =>
      show 2 * number rest + 1 = 2 * rest.toNat + 1
      rw [inductionHypothesis]

end CertiLean.CompCert.V318.Clight.Positive
