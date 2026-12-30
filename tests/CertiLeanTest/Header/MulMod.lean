/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

import CertiLean.Contract.Rows.Inline.MulMod
import CertiLean.Tactic.Axioms
import CertiLean.Tactic.Certify.Info

/-! Edge cases for the branch without 128-bit words. In the first example
reducing the low half of the product alone would incorrectly give 1. -/

open Lean Elab Command CertiLean.Tactic.Certify
open CertiLean.CompCert.V318 Concrete
open CertiLean.Runtime.Header.Inline
open CertiLean.Tactic.Header.Inline.MulMod

#assert_axioms prefix CertiLean.Tactic.Header.Inline.MulMod

variable (p : CheckedProgram) (rt : Runtime.Interface)

local notation "top" => (0xffffffffffffffff : UInt64)

example : Computes p rt function [.long top, .long top, .long top] (.long 0) :=
  computes top top top

example : (top * top) % top ≠ UInt64.mulMod top top top := by decide +kernel

example : Computes p rt function [.long top, .long top, .long 0] (.long 1) :=
  computes top top 0

example : Computes p rt function [.long top, .long top, .long 1] (.long 0) :=
  computes top top 1

example : Computes p rt function [.long 65537, .long 0, .long 7] (.long 0) :=
  computes 65537 0 7

run_cmd do
  let env ← getEnv
  let (row, _) ← certifyAudited (← `(certilean UInt64.mulMod))
  unless row.fragment == headerFragment && row.total? == some `UInt64.mulMod.certified.total do
    throwError "expected a total header proof for UInt64.mulMod"
  setEnv env
