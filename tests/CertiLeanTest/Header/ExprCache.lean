/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

import CertiLean.Contract.Rows.Inline.ExprCache.Claim
import CertiLean.Tactic.Axioms
import CertiLean.Tactic.Certify.Info

/-! The cached expression word needs a constructor with the correct tag,
arity and at least eight initial scalar bytes. -/

open Lean Elab Command CertiLean.Tactic.Certify
open CertiLean.Tactic.Header.Inline
open CertiLean.Tactic.Header.Inline.ExprCache
open CertiLean.CompCert.V318.Concrete.Runtime

#assert_axioms prefix CertiLean.Tactic.Header.Inline.ExprCache
#assert_axioms named HeapImage.exists_scalarHeap

example : Covers step tie code := refines.covered

example (e : Lean.Expr) : 1 ≤ slots e ∧ slots e ≤ 4 := by
  cases e <;> simp [slots]

example (e : Lean.Expr) : (bytes e.data).length = 8 := rfl

-- The positive witness is a real `bvar` with its index and cached word.
example : step [.heap 0] image.source image.source (.scalar (.uint64 (Lean.Expr.bvar 0).data)) :=
  ⟨.bvar 0, _, rfl, image_rep, rfl, rfl⟩

-- A different expression constructor with the same object count must
-- still have a matching tag.
example : ¬ Represents.Is image.source (Lean.Expr.sort .zero) (.heap 0) := by
  rintro ⟨a, o, _, _, matched, found, tag, _⟩
  obtain rfl := CertiLean.Runtime.Value.heap.inj matched
  have actual : image.source.heap 0 =
      some ((image.head (by decide)).sourceObject [.tagged 0]) := rfl
  rw [actual] at found
  obtain rfl := Option.some.inj found
  exact (by decide : (0 : Nat) ≠ 3) tag

-- Removing a byte excludes the resulting object regardless of what is
-- stored in the preceding seven bytes.
example {s : CertiLean.Runtime.State} {a o} (found : s.heap a = some o)
    {fields short} (payload : o.payload = .constructor fields [] short)
    (few : short.length < 8) (e : Lean.Expr) : ¬ Represents.Is s e (.heap a) := by
  rintro ⟨_, _, _, rest, matched, lookup, _, _, shape⟩
  obtain rfl := CertiLean.Runtime.Value.heap.inj matched
  rw [found] at lookup
  obtain rfl := Option.some.inj lookup
  rw [payload] at shape
  have h := congrArg List.length (CertiLean.Runtime.Payload.constructor.inj shape).2.2
  rw [List.length_append, show (bytes e.data).length = 8 from rfl] at h
  omega

run_cmd do
  let (row, _) ← certifyAudited (← `(certilean Lean.Expr.data))
  unless row.fragment == headerFragment do
    throwError "expected an expression cache projection proof"
