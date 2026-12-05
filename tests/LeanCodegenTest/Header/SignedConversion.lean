/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Header.SignedConversion
import LeanCodegen.Tactic.Axioms

/-!
# Tests for the conversions between the signed integer types of `lean.h`

* Every theorem of `Tactic.Header.SignedConversion` (and of the other modules of the namespaces
  `Tactic.Header.Int8`, …, `Tactic.Header.Int64` that it imports) depends on no axiom outside
  `propext`, `Classical.choice` and `Quot.sound`.
* The twelve theorems at the concrete parameter identifier `1` (`Positive.one`) on concrete
  arguments, given as their bits: `lean_int8_to_int16` on `-1` returns `-1` (bits `65535`),
  `lean_int8_to_int32` on `-128` returns `-128`, `lean_int8_to_int64` on `-1` returns `-1`,
  `lean_int16_to_int8` on `300` returns `44`, `lean_int16_to_int32` on `-2` returns `-2`,
  `lean_int16_to_int64` on `32767` returns `32767`, `lean_int32_to_int8` on `384` returns `-128`
  (bits `128`), `lean_int32_to_int16` on `-1` returns `-1`, `lean_int32_to_int64` on
  `-2147483648` returns `-2147483648`, `lean_int64_to_int8` on `-1` returns `-1`,
  `lean_int64_to_int16` on `65541` returns `5` and `lean_int64_to_int32` on `4294967303` returns
  `7`.
-/

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.Runtime.Header.Inline
open LeanCodegen.EmitC
open LeanCodegen.Tactic.Header

#assert_axioms prefix LeanCodegen.Tactic.Header.Int8
#assert_axioms prefix LeanCodegen.Tactic.Header.Int16
#assert_axioms prefix LeanCodegen.Tactic.Header.Int32
#assert_axioms prefix LeanCodegen.Tactic.Header.Int64

variable (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)

example : Computes program runtime
    (SignedHeaderClight.conversion ScalarClight.uint8Type
      BoolHeaderClight.int8Type BoolHeaderClight.int16Type .uint16 .one)
    [.int 255] (.int 65535) :=
  Int8.computes_toInt16 (-1)

example : Computes program runtime
    (SignedHeaderClight.conversion ScalarClight.uint8Type
      BoolHeaderClight.int8Type ScalarClight.signedIntType .uint32 .one)
    [.int 128] (.int 4294967168) :=
  Int8.computes_toInt32 (-128)

example : Computes program runtime
    (SignedHeaderClight.conversion ScalarClight.uint8Type
      BoolHeaderClight.int8Type (.long .signed Clight.noAttr) .uint64 .one)
    [.int 255] (.long 18446744073709551615) :=
  Int8.computes_toInt64 (-1)

example : Computes program runtime
    (SignedHeaderClight.conversion ScalarClight.uint16Type
      BoolHeaderClight.int16Type BoolHeaderClight.int8Type .uint8 .one)
    [.int 300] (.int 44) :=
  Int16.computes_toInt8 (300)

example : Computes program runtime
    (SignedHeaderClight.conversion ScalarClight.uint16Type
      BoolHeaderClight.int16Type ScalarClight.signedIntType .uint32 .one)
    [.int 65534] (.int 4294967294) :=
  Int16.computes_toInt32 (-2)

example : Computes program runtime
    (SignedHeaderClight.conversion ScalarClight.uint16Type
      BoolHeaderClight.int16Type (.long .signed Clight.noAttr) .uint64 .one)
    [.int 32767] (.long 32767) :=
  Int16.computes_toInt64 (32767)

example : Computes program runtime
    (SignedHeaderClight.conversion UIntHeaderClight.uint32Type
      ScalarClight.signedIntType BoolHeaderClight.int8Type .uint8 .one)
    [.int 384] (.int 128) :=
  Int32.computes_toInt8 (384)

example : Computes program runtime
    (SignedHeaderClight.conversion UIntHeaderClight.uint32Type
      ScalarClight.signedIntType BoolHeaderClight.int16Type .uint16 .one)
    [.int 4294967295] (.int 65535) :=
  Int32.computes_toInt16 (-1)

example : Computes program runtime
    (SignedHeaderClight.conversion UIntHeaderClight.uint32Type
      ScalarClight.signedIntType (.long .signed Clight.noAttr) .uint64 .one)
    [.int 2147483648] (.long 18446744071562067968) :=
  Int32.computes_toInt64 (-2147483648)

example : Computes program runtime
    (SignedHeaderClight.conversion ScalarClight.uint64Type
      (.long .signed Clight.noAttr) BoolHeaderClight.int8Type .uint8 .one)
    [.long 18446744073709551615] (.int 255) :=
  Int64.computes_toInt8 (-1)

example : Computes program runtime
    (SignedHeaderClight.conversion ScalarClight.uint64Type
      (.long .signed Clight.noAttr) BoolHeaderClight.int16Type .uint16 .one)
    [.long 65541] (.int 5) :=
  Int64.computes_toInt16 (65541)

example : Computes program runtime
    (SignedHeaderClight.conversion ScalarClight.uint64Type
      (.long .signed Clight.noAttr) ScalarClight.signedIntType .uint32 .one)
    [.long 4294967303] (.int 7) :=
  Int64.computes_toInt32 (4294967303)
