/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Rows.UInt16
import CertiLean.Tactic.Axioms
import CertiLean.Simulation.Rows.UInt32
import CertiLean.Simulation.Rows.UInt64
import CertiLean.Simulation.Rows.UInt8
import CertiLean.Contract.Rows.UIntOfNat
import CertiLean.Simulation.Rows.USize

section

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

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.Tactic.Header.UInt16

#assert_axioms prefix CertiLean.Tactic.Header.UInt16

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

end

section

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

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.Tactic.Header.UInt32

#assert_axioms prefix CertiLean.Tactic.Header.UInt32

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

end

section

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

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.Tactic.Header.UInt64

#assert_axioms prefix CertiLean.Tactic.Header.UInt64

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

end

section

/-!
# Tests for the `uint8_t` functions of `lean.h`

* Every theorem of `Tactic.Header.UInt8` depends on no axiom outside `propext`,
  `Classical.choice` and `Quot.sound`.
* The theorems at the concrete parameter identifiers `1` and `2` (`Positive.one` and
  `Positive.bit0 .one`) and the temporary `3`, on concrete arguments: `lean_uint8_div` on
  `7` and `0` returns `0`, `lean_uint8_mod` on `7` and `0` returns `7`, `lean_uint8_shift_left`
  on `1` and `9` returns `2`, `lean_uint8_add` on `255` and `2` returns `1`,
  `lean_uint8_neg` on `1` returns `255`, `lean_uint8_dec_lt` on `255` and `1` returns `0`.
-/

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.Tactic.Header.UInt8

#assert_axioms prefix CertiLean.Tactic.Header.UInt8

variable (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)

example : Computes program runtime (UIntHeaderClight.div .uint8 .one (.bit0 .one) (.bit1 .one))
    [.int 7, .int 0] (.int 0) :=
  computes_div (a := 7) (b := 0) (by decide) _

example : Computes program runtime (UIntHeaderClight.mod .uint8 .one (.bit0 .one) (.bit1 .one))
    [.int 7, .int 0] (.int 7) :=
  computes_mod (a := 7) (b := 0) (by decide) _

example : Computes program runtime (UIntHeaderClight.shiftLeft .uint8 .one (.bit0 .one))
    [.int 1, .int 9] (.int 2) :=
  computes_shiftLeft (a := 1) (b := 9) (by decide)

example : Computes program runtime (UIntHeaderClight.add .uint8 .one (.bit0 .one))
    [.int 255, .int 2] (.int 1) :=
  computes_add (a := 255) (b := 2) (by decide)

example : Computes program runtime (UIntHeaderClight.neg .uint8 .one) [.int 1] (.int 255) :=
  computes_neg (a := 1)

example : Computes program runtime (UIntHeaderClight.decLt .uint8 .one (.bit0 .one))
    [.int 255, .int 1] (.int 0) :=
  computes_decLt (a := 255) (b := 1) (by decide)

end

section

/-!
# `lean_uintN_of_nat` on a small tagged word in a checked program

Scope: `Tactic.Header.UIntOfNat.computes_uintOfNat_small`.

* `testProgram kind`: a checked program with the adapted external `lean_is_scalar`, the inline
  header's `lean_unbox` (`Clight1Header.unboxFunction` at the generated programs' inline header
  identifiers) and the Clight1 `lean_uintN_of_nat` of `kind` at the identifiers `ids`.
* `uintOfNat_computes`: at every kind and every runtime `IsScalarRuntimeLayer.extend base`,
  `lean_uintN_of_nat` of `testProgram kind` has an execution returning
  `Contract.OfNat.resultValue kind n` on `taggedWord n` for every `n < 2 ^ 63`: the premises of
  `computes_uintOfNat_small` hold at that program and runtime (the satisfiability instance, at each
  of the five kinds).
* `uint32OfNat_computes_65`: the instance of `lean_uint32_of_nat` (the C function of
  `Char.ofNatAux`, Init/Prelude.lean:3001 of Lean 4.35.0, which `Char.ofNat` calls) at `n = 65`,
  whose word is `65`.

Here a call *has an execution returning* a value when it `Computes` that value: for every initial
memory there exists a final memory preserving its existing blocks such that, for every continuation,
some finite execution returns the stated value to `continuation.callContinuation` in that final
memory. Nothing is said about the other executions.
-/

namespace CertiLeanTest.Header.UIntOfNatSmall

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.Tactic.Header.UIntOfNat
open CertiLean.EmitC.OfNatClight (clight1OfNatFunction)

/-- The inline header identifiers of the generated programs. -/
abbrev headerIds : InlineHeaderClight.Identifiers := Program.GeneratedMainInlineHeader.identifiers

/-- The identifiers `1` to `10` of `lean_uintN_of_nat` and the functions it calls. -/
abbrev ids : OfNatClight.Identifiers where
  isScalar := .one
  unbox := .bit0 .one
  big := .bit1 .one
  argument := .bit0 (.bit0 .one)
  isScalarTemporary := .bit1 (.bit0 .one)
  resultTemporary := .bit0 (.bit1 .one)
  unboxTemporary := .bit1 (.bit1 .one)
  bigTemporary := .bit0 (.bit0 (.bit0 .one))
  intBig := .bit1 (.bit0 (.bit0 .one))
  intResult := .bit0 (.bit1 (.bit0 .one))

/-- The identifier of `lean_uintN_of_nat`, `11`, distinct from those of `ids`. -/
abbrev ofNatId : Clight.Ident := .bit1 (.bit1 (.bit0 .one))

/-- The program input of the adapted `lean_is_scalar`, the header's `lean_unbox` and the Clight1
`lean_uintN_of_nat` of `kind`. -/
def testInput (kind : CertiLean.Source.ScalarKind) : Clight.ProgramInput where
  compositeTypes := []
  definitions :=
    [(ids.isScalar, .function
        (AdaptedHeader.isScalarFundef (InlineHeaderClight.objectPointerType headerIds))),
      (ids.unbox, .function (.internal (Clight1Header.unboxFunction headerIds))),
      (ofNatId, .function (.internal
        (clight1OfNatFunction (Contract.OfNat.clightKind kind)
          (InlineHeaderClight.objectPointerType headerIds) ids)))]
  publicNames := []
  main := ofNatId

/-- The checked program of `testInput kind`. -/
def testProgram (kind : CertiLean.Source.ScalarKind) : CheckedProgram where
  input := testInput kind
  composites := CompositeEnvironment.empty
  compositeCheck := rfl

/-- **The satisfiability instance of `computes_uintOfNat_small`.** At every kind and every runtime
`IsScalarRuntimeLayer.extend base`, `lean_uintN_of_nat` of `testProgram kind` has an execution
returning `Contract.OfNat.resultValue kind n` on `taggedWord n` for every `n < 2 ^ 63`. The
statement is `Computes`: for every initial memory there exists a final memory preserving its
existing blocks such that, for every continuation, some finite execution returns the stated value to
`continuation.callContinuation` in that final memory. -/
theorem uintOfNat_computes (kind : CertiLean.Source.ScalarKind) (base : Interface) {n : Nat}
    (small : n < 2 ^ 63) :
    Computes (testProgram kind) (IsScalarRuntimeLayer.extend base)
      (clight1OfNatFunction (Contract.OfNat.clightKind kind)
        (InlineHeaderClight.objectPointerType headerIds) ids)
      [.long (taggedWord n)] (Contract.OfNat.resultValue kind n) := by
  cases kind <;>
    exact computes_uintOfNat_small _ ⟨by decide, .head _, by decide⟩
      ⟨by decide, .tail _ (.head _), by decide⟩ (IsScalarRuntimeLayer.includes_extend base) small

/-- The instance of `uintOfNat_computes` for `lean_uint32_of_nat` at `n = 65`: the word is
`65`. -/
theorem uint32OfNat_computes_65 (base : Interface) :
    Computes (testProgram .uint32) (IsScalarRuntimeLayer.extend base)
      (clight1OfNatFunction (Contract.OfNat.clightKind .uint32)
        (InlineHeaderClight.objectPointerType headerIds) ids)
      [.long (taggedWord 65)] (.int 65) :=
  uintOfNat_computes .uint32 base (n := 65) (by decide)

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms uintOfNat_computes uint32OfNat_computes_65

end CertiLeanTest.Header.UIntOfNatSmall

end

section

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

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.Tactic.Header.USize

#assert_axioms prefix CertiLean.Tactic.Header.USize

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

end
