/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Header.UInt16
import LeanCodegen.Tactic.Axioms

/-!
# Tests for the `uint16_t` functions of `lean.h`

* Every theorem of `Tactic.Header.UInt16` depends on no axiom outside `propext`,
  `Classical.choice` and `Quot.sound`.
* The theorems at the concrete parameter identifiers `1` and `2` (`Positive.one` and
  `Positive.bit0 .one`) and the temporary `3`, on concrete arguments: `lean_uint16_div` on
  `7` and `0` returns `0`, `lean_uint16_mod` on `7` and `0` returns `7`, `lean_uint16_shift_left`
  on `1` and `17` returns `2`, `lean_uint16_add` on `65535` and `2` returns `1`,
  `lean_uint16_neg` on `1` returns `65535`, `lean_uint16_dec_lt` on `65535` and `1` returns `0`.
-/

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.Runtime.Header.Inline
open LeanCodegen.EmitC
open LeanCodegen.Tactic.Header.UInt16

#assert_axioms prefix LeanCodegen.Tactic.Header.UInt16

variable (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)

example : Computes program runtime (UIntHeaderClight.div .uint16 .one (.bit0 .one) (.bit1 .one))
    [.int 7, .int 0] (.int 0) :=
  computes_div (a := 7) (b := 0) (by decide) _

example : Computes program runtime (UIntHeaderClight.mod .uint16 .one (.bit0 .one) (.bit1 .one))
    [.int 7, .int 0] (.int 7) :=
  computes_mod (a := 7) (b := 0) (by decide) _

example : Computes program runtime (UIntHeaderClight.shiftLeft .uint16 .one (.bit0 .one))
    [.int 1, .int 17] (.int 2) :=
  computes_shiftLeft (a := 1) (b := 17) (by decide)

example : Computes program runtime (UIntHeaderClight.add .uint16 .one (.bit0 .one))
    [.int 65535, .int 2] (.int 1) :=
  computes_add (a := 65535) (b := 2) (by decide)

example : Computes program runtime (UIntHeaderClight.neg .uint16 .one) [.int 1] (.int 65535) :=
  computes_neg (a := 1)

example : Computes program runtime (UIntHeaderClight.decLt .uint16 .one (.bit0 .one))
    [.int 65535, .int 1] (.int 0) :=
  computes_decLt (a := 65535) (b := 1) (by decide)
