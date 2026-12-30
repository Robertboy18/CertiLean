/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

import CertiLean.Contract.Rows.Inline.Kernel.AppRun
import CertiLean.Contract.Rows.Inline.Kernel.Expression
import CertiLean.Contract.Rows.Inline.Kernel.Level
import CertiLean.Tactic.Axioms
import CertiLean.Tactic.Certify.Info

/-! Saturation, hash order, flag positions, successful boundaries and
both excluded panic paths in the kernel's cache constructors. -/

open Lean Elab Command CertiLean.Tactic.Certify
open CertiLean.Tactic.Header.Inline
open CertiLean.Tactic.Header.Inline.KernelData

#assert_axioms prefix CertiLean.Tactic.Header.Inline.KernelData

example : App.data 0x7ffff5ff00000001 0xfffffafd00000002 = 0xffffffffdcd26a15 :=
  by decide +kernel
example : App.data 1 2 ≠ App.data 2 1 := by decide +kernel
example : Expression.data 0 0 0xffffffff 1 0 1 0 = 0x5ff00000000 := by decide +kernel
example : Level.data 0x123456789abcdef0 0xffffff 0 1 = 0xffffff029abcdef0 := by decide +kernel

-- A represented call is required even at the exact upper boundaries.
example (s) : Expression.step
    [.scalar (.uint32 0), .tagged 1048575, .scalar (.uint32 255), .scalar (.uint8 1),
      .scalar (.uint8 1), .scalar (.uint8 1), .scalar (.uint8 1)]
    s s (.scalar (.uint64 0xffffffff00000000)) :=
  ⟨0, 1048575, 255, true, true, true, true, rfl, by decide, rfl, rfl⟩

example (s) : Level.step [.scalar (.uint64 0), .tagged 16777215, .scalar (.uint8 1),
    .scalar (.uint8 0)] s s (.scalar (.uint64 0xffffff0100000000)) :=
  ⟨0, 16777215, true, false, rfl, by decide, rfl, rfl⟩

example (s t r) : ¬ Expression.step
    [.scalar (.uint32 0), .tagged 1048576, .scalar (.uint32 0), .scalar (.uint8 0),
      .scalar (.uint8 0), .scalar (.uint8 0), .scalar (.uint8 0)] s t r := by
  rintro ⟨_, n, _, _, _, _, _, eq, fits, _⟩
  have over : 1048576 = n := by
    exact CertiLean.Runtime.Value.tagged.inj (List.cons.inj (List.cons.inj eq).2).1
  subst n
  exact (by decide : ¬ 1048576 ≤ Cache.expression.bound) fits

example (s t r x) : ¬ Level.step
    [.scalar (.uint64 0), .heap x, .scalar (.uint8 0), .scalar (.uint8 0)] s t r := by
  rintro ⟨_, _, _, _, eq, _⟩
  simp at eq

-- The relationships checked above support actual calls of all three bodies.
example : Covers App.step Untied App.code := App.refines.covered
example : Covers Level.step Untied (Cache.level.code Level.function) := Level.refines.covered
example : Covers Expression.step Untied (Cache.expression.code Expression.function) :=
  Expression.refines.covered

run_cmd do
  let env ← getEnv
  for n in [``Lean.Expr.mkData, ``Lean.Expr.mkAppData, ``Lean.Level.mkData] do
    let (row, _) ← certifyAudited (← `(certilean $(mkCIdent n)))
    unless row.fragment == headerFragment do
      throwError "expected a Clight body proof for {n}"
    setEnv env
