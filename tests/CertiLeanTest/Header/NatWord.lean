/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

import CertiLean.Contract.Rows.Inline.NatWord.Log
import CertiLean.Contract.Rows.Inline.NatWord.Shift
import CertiLean.Tactic.Axioms
import CertiLean.Tactic.Certify.Info

/-! Tagged naturals at the LP64 boundary, with an unrestricted count at zero. -/

open Lean Elab Command CertiLean.Tactic.Certify
open CertiLean.Tactic.Header.Inline
open CertiLean.Tactic.Header.Inline.NatWord
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline

#assert_axioms prefix CertiLean.Tactic.Header.Inline.NatWord

example (s) : Logarithm.step [.tagged 0] s s (.tagged 0) :=
  ⟨0, rfl, by decide, rfl, rfl⟩

example (s) : Logarithm.step [.tagged (2^63-1)] s s (.tagged 62) :=
  ⟨2^63-1, rfl, by decide, rfl, by decide +kernel⟩

example (s) : immediate (fun n => .scalar (.uint64 (UInt64.ofNat n)))
    [.tagged (2^63-1)] s s (.scalar (.uint64 0x7fffffffffffffff)) :=
  ⟨2^63-1, rfl, by decide, rfl, by decide +kernel⟩

-- The first value above the bound cannot enter either unary row.
example (s t r out) : ¬ immediate out [.tagged (2^63)] s t r := by
  rintro ⟨n, args, small, _⟩
  have : 2^63 = n := CertiLean.Runtime.Value.tagged.inj (List.cons.inj args).1
  subst n
  exact Nat.lt_irrefl _ small

example (s) : Shift.step [.tagged 1, .tagged 62] s s (.tagged (2^62)) :=
  ⟨1, 62, _, rfl, CertiLean.Source.Model.NatRep.small (by decide), by decide, rfl, rfl⟩

-- The first rejected result has only bit 63 set. Also test a bit
-- entirely lost by a machine shift, where the reverse check matters.
example (s t r) (a : Nat) (positive : 0 < a) :
    ¬ Shift.step [.tagged a, .tagged 63] s t r := by
  rintro ⟨x, b, y, args, count, fits, _⟩
  obtain ⟨rfl, rfl⟩ : a = x ∧ y = .tagged 63 := by
    simpa [eq_comm] using args
  rcases count with ⟨_, eq⟩ | ⟨_, _, _, eq, _⟩
  · obtain rfl := CertiLean.Runtime.Value.tagged.inj eq
    rw [Nat.shiftLeft_eq] at fits
    exact Nat.not_le_of_gt fits (Nat.le_mul_of_pos_left _ positive)
  · contradiction

-- No bound on the count, even in the execution claim. This includes
-- an MPZ pointer and checks the argument order independently.
example (p rt) (b : Nat) (y) :
    Computes p rt Shift.function [.long (taggedWord 0), y] (.long (taggedWord (0 <<< b))) :=
  Shift.computes (a := 0) (b := b) (by rw [Nat.zero_shiftLeft]; decide)
    (fun impossible => absurd rfl impossible)

example : Covers Shift.step Untied Shift.code := Shift.refines.covered
example : Covers Logarithm.step Untied Logarithm.code := Logarithm.refines.covered
example : Covers (immediate (fun n => .scalar (.uint64 (UInt64.ofNat n)))) Untied Hash.code :=
  Hash.refines.covered

run_cmd do
  let env ← getEnv
  for n in [``Nat.log2, ``Nat.shiftLeft, ``Lean.Literal.natHash] do
    let (row, _) ← certifyAudited (← `(certilean $(mkCIdent n)))
    unless row.fragment == headerFragment do
      throwError "expected a Clight body proof for {n}"
    setEnv env
