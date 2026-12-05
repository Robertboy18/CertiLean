/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Header.Log2
import LeanCodegen.Tactic.Axioms

/-!
# Tests for `lean_uintN_log2`

* The theorems of `Runtime.Header.Inline.Loop` and `Tactic.Header.Log2` depend on no axiom
  outside `propext`, `Classical.choice` and `Quot.sound`.
* `UIntType.computes_log2` at the parameter `1` and the variable `2` (so `distinct` holds), at
  `uint8_t`, `uint16_t`, `uint32_t` and `uint64_t` (`UIntType.Platform` is `True`) and at `size_t`
  when `System.Platform.numBits = 64`: the body `UIntHeaderClight.log2` on `a` has an execution
  returning `a.log2`.
* The body on `200` has an execution returning `7` at `uint8_t`, on `0` and `1` one returning `0` at
  `uint16_t`, and on `2 ^ 63` one returning `63` at `uint64_t`.

Here a call *has an execution returning* a value when it `Computes` that value: for every initial
memory there exists a final memory preserving its existing blocks such that, for every continuation,
some finite execution returns the stated value to `continuation.callContinuation` in that final
memory. Nothing is said about the other executions.
-/

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.Runtime.Header.Inline
open LeanCodegen.EmitC
open LeanCodegen.Tactic.Header

#assert_axioms LeanCodegen.Runtime.Header.Inline.Runs.sound
  LeanCodegen.Runtime.Header.Inline.Runs.frame
  LeanCodegen.Runtime.Header.Inline.computes_of_runs
  LeanCodegen.Tactic.Header.UIntType.toNat_add_one
  LeanCodegen.Tactic.Header.UIntType.toNat_div_two
  LeanCodegen.Tactic.Header.UIntType.probe_ge
  LeanCodegen.Tactic.Header.UIntType.probe_add
  LeanCodegen.Tactic.Header.UIntType.probe_div
  LeanCodegen.Tactic.Header.UIntType.probe_zero
  LeanCodegen.Tactic.Header.UIntType.runs_log2Loop
  LeanCodegen.Tactic.Header.UIntType.computes_log2

namespace LeanCodegenTest.Header.Log2

variable (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)

example (a : UInt8) :
    Computes program runtime (UIntHeaderClight.log2 .uint8 .one (.bit0 .one))
      [.int a.toUInt32] (.int a.log2.toUInt32) :=
  UIntType.computes_log2 .uint8 trivial (by decide) a

example (a : UInt16) :
    Computes program runtime (UIntHeaderClight.log2 .uint16 .one (.bit0 .one))
      [.int a.toUInt32] (.int a.log2.toUInt32) :=
  UIntType.computes_log2 .uint16 trivial (by decide) a

example (a : UInt32) :
    Computes program runtime (UIntHeaderClight.log2 .uint32 .one (.bit0 .one))
      [.int a] (.int a.log2) :=
  UIntType.computes_log2 .uint32 trivial (by decide) a

example (a : UInt64) :
    Computes program runtime (UIntHeaderClight.log2 .uint64 .one (.bit0 .one))
      [.long a] (.long a.log2) :=
  UIntType.computes_log2 .uint64 trivial (by decide) a

-- `size_t` on 64-bit targets: the body of `uint64_t`, on the `UInt64` of the word.
example (numBits : System.Platform.numBits = 64) (a : USize) :
    Computes program runtime (UIntHeaderClight.log2 .uint64 .one (.bit0 .one))
      [.long a.toUInt64] (.long a.log2.toUInt64) :=
  UIntType.computes_log2 .usize numBits (by decide) a

-- `log2 200 = 7`.
example : Computes program runtime (UIntHeaderClight.log2 .uint8 .one (.bit0 .one))
    [.int (200 : UInt8).toUInt32] (.int (7 : UInt8).toUInt32) := by
  have h : Computes program runtime (UIntHeaderClight.log2 .uint8 .one (.bit0 .one))
      [.int (200 : UInt8).toUInt32] (.int (UInt8.log2 200).toUInt32) :=
    UIntType.computes_log2 .uint8 trivial (by decide) 200
  rw [show UInt8.log2 200 = 7 by decide] at h
  exact h

-- `log2 0 = log2 1 = 0`.
example : Computes program runtime (UIntHeaderClight.log2 .uint16 .one (.bit0 .one))
    [.int (0 : UInt16).toUInt32] (.int (0 : UInt16).toUInt32) := by
  have h : Computes program runtime (UIntHeaderClight.log2 .uint16 .one (.bit0 .one))
      [.int (0 : UInt16).toUInt32] (.int (UInt16.log2 0).toUInt32) :=
    UIntType.computes_log2 .uint16 trivial (by decide) 0
  rw [show UInt16.log2 0 = 0 by decide] at h
  exact h

example : Computes program runtime (UIntHeaderClight.log2 .uint16 .one (.bit0 .one))
    [.int (1 : UInt16).toUInt32] (.int (0 : UInt16).toUInt32) := by
  have h : Computes program runtime (UIntHeaderClight.log2 .uint16 .one (.bit0 .one))
      [.int (1 : UInt16).toUInt32] (.int (UInt16.log2 1).toUInt32) :=
    UIntType.computes_log2 .uint16 trivial (by decide) 1
  rw [show UInt16.log2 1 = 0 by decide] at h
  exact h

-- `log2 (2 ^ 63) = 63`.
example : Computes program runtime (UIntHeaderClight.log2 .uint64 .one (.bit0 .one))
    [.long 9223372036854775808] (.long 63) := by
  have h : Computes program runtime (UIntHeaderClight.log2 .uint64 .one (.bit0 .one))
      [.long 9223372036854775808] (.long (UInt64.log2 9223372036854775808)) :=
    UIntType.computes_log2 .uint64 trivial (by decide) 9223372036854775808
  rw [show UInt64.log2 9223372036854775808 = 63 by decide] at h
  exact h

end LeanCodegenTest.Header.Log2
