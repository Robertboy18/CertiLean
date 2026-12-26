/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Rows.Signed
import CertiLean.Tactic.Axioms
import CertiLean.Simulation.Rows.SignedConversion

section

/-!
# Tests for the signed-integer functions of `lean.h` with unsigned bodies

* Every theorem of `Simulation.Rows.Signed` depends on no axiom outside `propext`,
  `Classical.choice` and `Quot.sound`.
* The theorems at the concrete parameter identifiers `1` and `2` (`Positive.one` and
  `Positive.bit0 .one`) on concrete arguments, given as their bits:
  * `lean_int8_add` on `127` and `1` returns `-128` (bits `128`), `lean_int8_sub` on `-128`
    and `1` returns `127`, `lean_int8_mul` on `-1` and `-1` returns `1`, `lean_int8_neg` on `1`
    returns `-1` (bits `255`);
  * `lean_int16_add` on `32767` and `1` returns `-32768`, `lean_int16_sub` on `0` and `1`
    returns `-1`, `lean_int16_mul` on `256` and `256` returns `0`, `lean_int16_neg` on `1`
    returns `-1`;
  * `lean_int32_add` on `2147483647` and `1` returns `-2147483648`, `lean_int32_sub` on `0`
    and `1` returns `-1`, `lean_int32_mul` on `-1` and `2` returns `-2`, `lean_int32_neg` on
    `-2147483648` returns `-2147483648`;
  * `lean_int64_add` on `2^63 - 1` and `1` returns `-2^63`, `lean_int64_sub` on `0` and `1`
    returns `-1`, `lean_int64_mul` on `2^32` and `2^32` returns `0`, `lean_int64_neg` on `1`
    returns `-1`.
-/

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.Tactic.Header

#assert_axioms prefix CertiLean.Tactic.Header.Int8
#assert_axioms prefix CertiLean.Tactic.Header.Int16
#assert_axioms prefix CertiLean.Tactic.Header.Int32
#assert_axioms prefix CertiLean.Tactic.Header.Int64

variable (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)

example : Computes program runtime (UIntHeaderClight.add .uint8 .one (.bit0 .one))
    [.int 127, .int 1] (.int 128) :=
  Int8.computes_add (a := 127) (b := 1) (by decide)

example : Computes program runtime (UIntHeaderClight.sub .uint8 .one (.bit0 .one))
    [.int 128, .int 1] (.int 127) :=
  Int8.computes_sub (a := -128) (b := 1) (by decide)

example : Computes program runtime (UIntHeaderClight.mul .uint8 .one (.bit0 .one))
    [.int 255, .int 255] (.int 1) :=
  Int8.computes_mul (a := -1) (b := -1) (by decide)

example : Computes program runtime (UIntHeaderClight.neg .uint8 .one) [.int 1] (.int 255) :=
  Int8.computes_neg (a := 1)

example : Computes program runtime (UIntHeaderClight.add .uint16 .one (.bit0 .one))
    [.int 32767, .int 1] (.int 32768) :=
  Int16.computes_add (a := 32767) (b := 1) (by decide)

example : Computes program runtime (UIntHeaderClight.sub .uint16 .one (.bit0 .one))
    [.int 0, .int 1] (.int 65535) :=
  Int16.computes_sub (a := 0) (b := 1) (by decide)

example : Computes program runtime (UIntHeaderClight.mul .uint16 .one (.bit0 .one))
    [.int 256, .int 256] (.int 0) :=
  Int16.computes_mul (a := 256) (b := 256) (by decide)

example : Computes program runtime (UIntHeaderClight.neg .uint16 .one) [.int 1] (.int 65535) :=
  Int16.computes_neg (a := 1)

example : Computes program runtime (UIntHeaderClight.add .uint32 .one (.bit0 .one))
    [.int 2147483647, .int 1] (.int 2147483648) :=
  Int32.computes_add (a := 2147483647) (b := 1) (by decide)

example : Computes program runtime (UIntHeaderClight.sub .uint32 .one (.bit0 .one))
    [.int 0, .int 1] (.int 4294967295) :=
  Int32.computes_sub (a := 0) (b := 1) (by decide)

example : Computes program runtime (UIntHeaderClight.mul .uint32 .one (.bit0 .one))
    [.int 4294967295, .int 2] (.int 4294967294) :=
  Int32.computes_mul (a := -1) (b := 2) (by decide)

example : Computes program runtime (UIntHeaderClight.neg .uint32 .one) [.int 2147483648]
    (.int 2147483648) :=
  Int32.computes_neg (a := -2147483648)

example : Computes program runtime (UIntHeaderClight.add .uint64 .one (.bit0 .one))
    [.long 9223372036854775807, .long 1] (.long 9223372036854775808) :=
  Int64.computes_add (a := 9223372036854775807) (b := 1) (by decide)

example : Computes program runtime (UIntHeaderClight.sub .uint64 .one (.bit0 .one))
    [.long 0, .long 1] (.long 18446744073709551615) :=
  Int64.computes_sub (a := 0) (b := 1) (by decide)

example : Computes program runtime (UIntHeaderClight.mul .uint64 .one (.bit0 .one))
    [.long 4294967296, .long 4294967296] (.long 0) :=
  Int64.computes_mul (a := 4294967296) (b := 4294967296) (by decide)

example : Computes program runtime (UIntHeaderClight.neg .uint64 .one) [.long 1]
    (.long 18446744073709551615) :=
  Int64.computes_neg (a := 1)

end

section

/-!
# Tests for the conversions between the signed integer types of `lean.h`

* Every theorem of `Simulation.Rows.SignedConversion` (and of the other modules of the namespaces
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

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.Tactic.Header

#assert_axioms prefix CertiLean.Tactic.Header.Int8
#assert_axioms prefix CertiLean.Tactic.Header.Int16
#assert_axioms prefix CertiLean.Tactic.Header.Int32
#assert_axioms prefix CertiLean.Tactic.Header.Int64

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

end
