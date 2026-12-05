/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Header.USize
import LeanCodegen.Tactic.Axioms

/-!
# Tests for the `size_t` functions of `lean.h`

* Every theorem of `Tactic.Header.USize` depends on no axiom outside `propext`,
  `Classical.choice` and `Quot.sound`.
* The theorems at the concrete parameter identifiers `1` and `2` (`Positive.one` and
  `Positive.bit0 .one`) and the temporary `3`, on symbolic arguments (a `USize` numeral does not
  reduce, since `System.Platform.numBits` is opaque): `lean_usize_div` on `a` and `0` returns
  `0`, `lean_usize_mod` on `a` and `0` returns `a`, `lean_usize_neg` returns `-a` when
  `System.Platform.numBits = 64`, `lean_usize_dec_lt` returns `decide (a < b)`.
-/

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.Runtime.Header.Inline
open LeanCodegen.EmitC
open LeanCodegen.Tactic.Header.USize

#assert_axioms prefix LeanCodegen.Tactic.Header.USize

variable (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)

example (a : USize) :
    Computes program runtime (UIntHeaderClight.div .uint64 .one (.bit0 .one) (.bit1 .one))
      [.long a.toUInt64, .long (0 : USize).toUInt64] (.long (0 : USize).toUInt64) := by
  have h := computes_div (program := program) (runtime := runtime) (first := .one)
    (second := .bit0 .one) (by decide) (.bit1 .one) a 0
  rwa [show USize.div a 0 = 0 from USize.div_zero] at h

example (a : USize) :
    Computes program runtime (UIntHeaderClight.mod .uint64 .one (.bit0 .one) (.bit1 .one))
      [.long a.toUInt64, .long (0 : USize).toUInt64] (.long a.toUInt64) := by
  have h := computes_mod (program := program) (runtime := runtime) (first := .one)
    (second := .bit0 .one) (by decide) (.bit1 .one) a 0
  rwa [show USize.mod a 0 = a from USize.mod_zero] at h

example (numBits : System.Platform.numBits = 64) (a : USize) :
    Computes program runtime (UIntHeaderClight.neg .uint64 .one) [.long a.toUInt64]
      (.long (-a).toUInt64) :=
  computes_neg numBits a

example (a b : USize) :
    Computes program runtime (UIntHeaderClight.decLt .uint64 .one (.bit0 .one))
      [.long a.toUInt64, .long b.toUInt64] (.int (decide (a < b)).toUInt8.toUInt32) :=
  computes_decLt (by decide) a b
