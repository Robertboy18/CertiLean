/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

import CertiLean.Contract.Rows.Inline.FloatMinMax
import CertiLean.Tactic.Axioms
import CertiLean.Tactic.Certify.Info

/-! The portable fallback preserves the signs of zeros and either
propagates NaNs or prefers a number according to the operation. -/

open Lean Elab Command CertiLean.Tactic.Certify
open CertiLean.Tactic.Header.Inline.Extremum

#assert_axioms prefix CertiLean.Runtime.Header.Inline.BitCast
#assert_axioms prefix CertiLean.Tactic.Header.Inline.Extremum

-- Swapping the operands must never change the sign of an extremal zero.
example : result .double ⟨false, false⟩ 0 0x8000000000000000 = 0x8000000000000000 :=
  by decide +kernel
example : result .single ⟨true, true⟩ 0x80000000 0 = 0 := by decide +kernel

-- Prefer the infinite number to either a signaling or a quiet NaN.
example : result .double ⟨false, true⟩ 0xfff0000000000001 0x7ff0000000000000 =
    0x7ff0000000000000 := by decide +kernel
example : result .single ⟨true, true⟩ 0xff800000 0x7fc00001 = 0xff800000 :=
  by decide +kernel

-- Opposite signs and unequal magnitudes use strict comparison.
example : result .double ⟨true, false⟩ 0xfff0000000000000 1 = 1 := by decide +kernel
example : result .single ⟨false, false⟩ 0x7f800000 1 = 1 := by decide +kernel

run_cmd do
  let env ← getEnv
  for n in [``Float.minimum, ``Float.minimumNumber, ``Float.maximum, ``Float.maximumNumber,
      ``Float32.minimum, ``Float32.minimumNumber, ``Float32.maximum, ``Float32.maximumNumber] do
    let (row, _) ← certifyAudited (← `(certilean $(mkCIdent n)))
    unless row.fragment == headerFragment && row.total? == some (n ++ `certified.total) do
      throwError "expected a total correctness proof for {n}"
    setEnv env
