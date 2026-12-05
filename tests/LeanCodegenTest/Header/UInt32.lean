/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Header.UInt32
import LeanCodegen.Tactic.Axioms

/-!
# Tests for the `uint32_t` functions of `lean.h`

* Every theorem of `Tactic.Header.UInt32` depends on no axiom outside `propext`,
  `Classical.choice` and `Quot.sound`.
* The theorems at the concrete parameter identifiers `1` and `2` (`Positive.one` and
  `Positive.bit0 .one`) and the temporary `3`, on concrete arguments: `lean_uint32_div` on
  `7` and `0` returns `0`, `lean_uint32_mod` on `7` and `0` returns `7`, `lean_uint32_shift_left`
  on `1` and `33` returns `2`, `lean_uint32_dec_lt` on `3` and `4` returns `1`.
* `header_computes` directly on concrete identifiers and arguments, where the parameter names
  are distinct by evaluation: `lean_uint32_add` on `0xFFFFFFFF` and `2` returns `1`,
  `lean_uint32_div` on `7` and `2` returns `3`.
-/

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.Runtime.Header.Inline
open LeanCodegen.EmitC
open LeanCodegen.Tactic.Header.UInt32

#assert_axioms prefix LeanCodegen.Tactic.Header.UInt32

variable (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)

example : Computes program runtime (UIntHeaderClight.div .uint32 .one (.bit0 .one) (.bit1 .one))
    [.int 7, .int 0] (.int 0) :=
  computes_div (by decide) _ 7 0

example : Computes program runtime (UIntHeaderClight.mod .uint32 .one (.bit0 .one) (.bit1 .one))
    [.int 7, .int 0] (.int 7) :=
  computes_mod (by decide) _ 7 0

example : Computes program runtime (UIntHeaderClight.shiftLeft .uint32 .one (.bit0 .one))
    [.int 1, .int 33] (.int 2) :=
  computes_shiftLeft (by decide) 1 33

example : Computes program runtime (UIntHeaderClight.decLt .uint32 .one (.bit0 .one))
    [.int 3, .int 4] (.int 1) :=
  computes_decLt (by decide) 3 4

example : Computes program runtime (UIntHeaderClight.add .uint32 .one (.bit0 .one))
    [.int 0xFFFFFFFF, .int 2] (.int 1) := by
  header_computes [UIntHeaderClight.Width.uint32, UIntHeaderClight.add,
    UIntHeaderClight.binaryOperation, UIntHeaderClight.binaryFunction]

example : Computes program runtime (UIntHeaderClight.div .uint32 .one (.bit0 .one) (.bit1 .one))
    [.int 7, .int 2] (.int 3) := by
  header_computes [UIntHeaderClight.Width.uint32, UIntHeaderClight.div,
    UIntHeaderClight.conditionalOnZero, UIntHeaderClight.binaryFunction]
