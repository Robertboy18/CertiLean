/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Header.Bool
import LeanCodegen.Tactic.Axioms

/-!
# Tests for the `Bool` conversions of `lean.h`

* Every theorem of `Tactic.Header.Bool` depends on no axiom outside `propext`,
  `Classical.choice` and `Quot.sound`.
* The theorems at the concrete parameter identifier `1` (`Positive.one`) on `true` and `false`:
  `lean_bool_to_uint32` on `1` has an execution returning `1`, and so do `lean_bool_to_uint64` on
  `0` (returning `0`), `lean_bool_to_uint8` on `1` (`1`), `lean_bool_to_int8` on `1` (`1`),
  `lean_bool_to_int16` on `0` (`0`), `lean_bool_to_int32` on `1` (`1`), `lean_bool_to_int64` on `1`
  (`1`) and `lean_bool_to_isize` on `1` (`1`, at every `System.Platform.numBits`).
* `lean_box` (`computes_box`, not a header row) on the widened `true`, the `size_t` word `1`, has an
  execution returning `3`, and on every widened Boolean `b` one returning the tagged word
  `taggedWord b.toNat`.

Here a call *has an execution returning* a value when it `Computes` that value: for every initial
memory there exists a final memory preserving its existing blocks such that, for every continuation,
some finite execution returns the stated value to `continuation.callContinuation` in that final
memory. Nothing is said about the other executions.
-/

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.Runtime.Header.Inline
open LeanCodegen.EmitC
open LeanCodegen.Tactic.Header.Bool

#assert_axioms prefix LeanCodegen.Tactic.Header.Bool

variable (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)

example : Computes program runtime (UIntHeaderClight.conversion .uint8 .uint32 .one)
    [.int 1] (.int 1) :=
  computes_toUInt32 true

example : Computes program runtime (UIntHeaderClight.conversion .uint8 .uint64 .one)
    [.int 0] (.long 0) :=
  computes_toUInt64 false

example : Computes program runtime (BoolHeaderClight.toUInt8 .one) [.int 1] (.int 1) :=
  computes_toUInt8 true

example : Computes program runtime
    (BoolHeaderClight.toSigned BoolHeaderClight.int8Type .uint8 .one) [.int 1] (.int 1) :=
  computes_toInt8 true

example : Computes program runtime
    (BoolHeaderClight.toSigned BoolHeaderClight.int16Type .uint16 .one) [.int 0] (.int 0) :=
  computes_toInt16 false

example : Computes program runtime
    (BoolHeaderClight.toSigned ScalarClight.signedIntType .uint32 .one) [.int 1] (.int 1) :=
  computes_toInt32 true

example : Computes program runtime
    (BoolHeaderClight.toSigned (.long .signed Clight.noAttr) .uint64 .one) [.int 1] (.long 1) :=
  computes_toInt64 true

example : Computes program runtime
    (BoolHeaderClight.toSigned (.long .signed Clight.noAttr) .usize .one) [.int 1] (.long 1) :=
  have one : true.toISize.toUSize.toUInt64 = 1 :=
    UInt64.toNat_inj.mp (by simp [toISize_toUSize_toNat]; rfl)
  one ▸ computes_toISize true

example (ids : InitializationHeaderClight.Identifiers) :
    Computes program runtime
      (Clight1.InitializationHeader.boxFunction LP64ClightContext.context ids) [.long 1]
      (.long 3) :=
  computes_box ids 1

example (ids : InitializationHeaderClight.Identifiers) (b : Bool) :
    Computes program runtime
      (Clight1.InitializationHeader.boxFunction LP64ClightContext.context ids)
      [.long b.toUInt64] (.long (Concrete.Runtime.taggedWord b.toNat)) := by
  cases b <;> exact computes_box ids _
