/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Header.UInt64
import LeanCodegen.Tactic.Axioms

/-!
# Tests for the `uint64_t` functions of `lean.h`

* Every theorem of `Tactic.Header.UInt64` depends on no axiom outside `propext`,
  `Classical.choice` and `Quot.sound`.
* The theorems at the concrete parameter identifiers `1` and `2` (`Positive.one` and
  `Positive.bit0 .one`) and the temporary `3`, on concrete arguments: `lean_uint64_div` on
  `7` and `0` returns `0`, `lean_uint64_mod` on `7` and `0` returns `7`, `lean_uint64_shift_left`
  on `1` and `65` returns `2`, `lean_uint64_add` on `2^64 - 1` and `2` returns `1`,
  `lean_uint64_to_uint32` on `2^32 + 5` returns `5`.
-/

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.Runtime.Header.Inline
open LeanCodegen.EmitC
open LeanCodegen.Tactic.Header.UInt64

#assert_axioms prefix LeanCodegen.Tactic.Header.UInt64

variable (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)

example : Computes program runtime (UIntHeaderClight.div .uint64 .one (.bit0 .one) (.bit1 .one))
    [.long 7, .long 0] (.long 0) :=
  computes_div (by decide) _ 7 0

example : Computes program runtime (UIntHeaderClight.mod .uint64 .one (.bit0 .one) (.bit1 .one))
    [.long 7, .long 0] (.long 7) :=
  computes_mod (by decide) _ 7 0

example : Computes program runtime (UIntHeaderClight.shiftLeft .uint64 .one (.bit0 .one))
    [.long 1, .long 65] (.long 2) :=
  computes_shiftLeft (by decide) 1 65

example : Computes program runtime (UIntHeaderClight.add .uint64 .one (.bit0 .one))
    [.long 0xFFFFFFFFFFFFFFFF, .long 2] (.long 1) :=
  computes_add (by decide) 0xFFFFFFFFFFFFFFFF 2

example : Computes program runtime (UIntHeaderClight.conversion .uint64 .uint32 .one)
    [.long 0x100000005] (.int 5) :=
  computes_toUInt32 0x100000005
