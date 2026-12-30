/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

import CertiLean.Contract.Rows.BinderInfo
import CertiLean.Tactic.Axioms
import CertiLean.Tactic.Certify.Info

/-! The four enum constructors have their ABI indices. The total
correctness row covers them all and is accepted by the tactic. -/

open Lean Elab Command CertiLean.Tactic.Certify
open CertiLean.Tactic.Header.Binder

#assert_axioms prefix CertiLean.Tactic.Header.Binder

example : [.default, .implicit, .strictImplicit, .instImplicit].map arguments =
    [[.int 0], [.int 1], [.int 2], [.int 3]] := rfl

run_cmd do
  let (row, _) ← certifyAudited (← `(certilean Lean.BinderInfo.toUInt64))
  unless row.fragment == headerFragment && row.total?.isSome do
    throwError "expected a total correctness header row for Lean.BinderInfo.toUInt64"
