/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Header.Float
import LeanCodegen.Tactic.Axioms

/-!
# Tests for the `double` functions of `lean.h`

* Every theorem of `Tactic.Header.Float` depends on no axiom outside `propext`,
  `Classical.choice` and `Quot.sound`.
* The theorems at the concrete parameter identifiers `1` and `2` (`Positive.one` and
  `Positive.bit0 .one`), on concrete arguments with the result evaluated by `decide`:
  `lean_float_add` on `1.0` and `2.0` returns `3.0`, `lean_float_div` on `1.0` and `0.0`
  returns `+Inf`, `lean_float_div` on `0.0` and `0.0` returns the x86-64 default NaN,
  `lean_float_decLt` on `1.0` and `2.0` returns `1`, `lean_uint32_to_float` on `3` returns `3.0`.
-/

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.Runtime.Header.Inline
open LeanCodegen.EmitC
open LeanCodegen.Tactic.Header.Float

#assert_axioms prefix LeanCodegen.Tactic.Header.Float

variable (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)

example : Computes program runtime (FloatHeaderClight.add .one (.bit0 .one))
    [.float 0x3FF0000000000000, .float 0x4000000000000000] (.float 0x4008000000000000) := by
  have h : Binary64.add 0x3FF0000000000000 0x4000000000000000 = 0x4008000000000000 := by decide
  exact h ▸ computes_add (by decide) _ _

example : Computes program runtime (FloatHeaderClight.div .one (.bit0 .one))
    [.float 0x3FF0000000000000, .float 0] (.float 0x7FF0000000000000) := by
  have h : Binary64.div 0x3FF0000000000000 0 = 0x7FF0000000000000 := by decide
  exact h ▸ computes_div (by decide) _ _

example : Computes program runtime (FloatHeaderClight.div .one (.bit0 .one))
    [.float 0, .float 0] (.float Binary64.defaultNaN) := by
  have h : Binary64.div 0 0 = Binary64.defaultNaN := by decide
  exact h ▸ computes_div (by decide) _ _

example : Computes program runtime (FloatHeaderClight.decLt .one (.bit0 .one))
    [.float 0x3FF0000000000000, .float 0x4000000000000000] (.int 1) := by
  have h : Binary64.less 0x3FF0000000000000 0x4000000000000000 = true := by decide
  have := computes_decLt (program := program) (runtime := runtime) (first := .one)
    (second := .bit0 .one) (by decide) 0x3FF0000000000000 0x4000000000000000
  rw [h] at this
  exact this

example : Computes program runtime (FloatHeaderClight.ofUInt32 .one) [.int 3]
    (.float 0x4008000000000000) := by
  have h : Binary64.ofWord32 .unsigned 3 = 0x4008000000000000 := by decide
  exact h ▸ computes_ofUInt32 _
