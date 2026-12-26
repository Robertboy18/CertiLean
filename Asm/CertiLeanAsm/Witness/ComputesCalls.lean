/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanAsm.Entry
import CertiLean.Tactic.Certify.Certify

/-!
# The assembly of a call of a function certified on the call route computes the Lean definition

On the call route `certilean f` proves `f.certified.returns : ∀ x₀ … xₙ, Returns
f.certified.program f.certified.function [.row₀ x₀, …] (.row (f x₀ …))` and no `returnsValue`;
`computes_witness` (`CertiLeanAsm.Entry`) takes it, uncurried to the tuple of the arguments, at the
functions certified below, whose bodies add through the `lean.h` helpers. It adds every premise of
`computes_uint32` or `computes_uint64`, each checked by the kernel, and `computes`: at every
external-call model, the only behaviour of the x86-64 assembly `tp` that CompCert4Lean compiles
from the entry `certilean_entry` calling the function on the arguments is to terminate with the
empty trace and `Translate.int32` of the Lean definition at the arguments, of its low 32 bits at
the `UInt64` result. The value comes from `f.certified.returns`; no run of the LCNF gives it.
- `Computes.addPair.computes`: `addPair 2 3`, two `UInt32` arguments (one example);
- `Computes.addLong.computes`: `(addLong 2000000000).toUInt32`, a `UInt64` result of
  `5000000000`, at least `2 ^ 32`, whose upper word the entry's `int` return drops (one example).

In each namespace the command also adds `every`: at every argument, every assembly that CompCert
compiles from the translation of the entry program has the behaviour of `computes` at that
argument (`computesEvery`, from the kernel checks at the one argument; the compile equation stays
a premise).

Three negative tests. The first two stop before any kernel check: `computes_witness` at `same 2`,
the identity of `UInt32` with the recording and pipeline input of `addPair` supplied by hand and a
`returnsValue` whose result `.uint32 (same x + 3)` is arithmetic around the call, refuses that
theorem because its result is not the scalar `.uint32 (same 2)` of the call; at `Int.neg 1` it
names `Int`, a type outside its table of scalar results. The third is at `flag true`, a constant
function of a `Bool` with the certificate of `addPair` supplied by hand and a `returnsValue` whose
argument list is an `if` on the argument. The command passes every kernel check at `true` and adds
`computes`, then stops at `every`: at a variable argument the argument list does not reduce, so
its Clight types are not those at `true` by definitional equality (the premise `types` of
`computesEvery`).

For `addLong`, `wide_witness` also proves `full` and `fullEvery`
by compiling a second entry that returns the upper half of the same word.
-/

namespace CertiLean.Calls

/-- The sum of two `UInt32`, modulo `2 ^ 32`. -/
def addPair (x y : UInt32) : UInt32 := x + y

/-- The sum of a `UInt64` and `3000000000`, modulo `2 ^ 64`. -/
def addLong (x : UInt64) : UInt64 := x + 3000000000

certilean addPair
certilean addLong

/-- The identity of `UInt32`, the function of the negative test of `computes_witness` below, whose
certificate is supplied by hand. -/
def same (x : UInt32) : UInt32 := x

/-- The recording of `addPair`, supplied by hand as that of `same` (the negative test). -/
def same.certified.record : CertiLean.EndToEnd.Recording := addPair.certified.record

/-- The pipeline input of `addPair`, supplied by hand as that of `same` (the negative test). -/
noncomputable def same.certified.input : CertiLean.EndToEnd.Closing.Input := addPair.certified.input

/-- The return theorem of `addPair` at the second argument `3`, supplied by hand as a return
theorem of `same` whose result is arithmetic around the call (the negative test): the call of the
function of `same.certified.input` on `[.uint32 x, .uint32 3]` returns `.uint32 (same x + 3)` (every
`x`). -/
theorem same.certified.returnsValue (x : UInt32) :
    CertiLean.EndToEnd.Returns same.certified.input.program same.certified.input.function
      [.uint32 x, .uint32 3] (.uint32 (same x + 3)) :=
  addPair.certified.returns x 3

/-- A constant function of a `Bool`, the function of the negative test of `every` below, whose
certificate is supplied by hand: `addPair 2 3` at every argument. -/
def flag (_ : Bool) : UInt32 := addPair 2 3

/-- The recording of `addPair`, that of `same`, supplied by hand as that of `flag` (the negative
test). -/
def flag.certified.record : CertiLean.EndToEnd.Recording := same.certified.record

/-- The pipeline input of `addPair`, that of `same`, supplied by hand as that of `flag` (the
negative test). -/
noncomputable def flag.certified.input : CertiLean.EndToEnd.Closing.Input := same.certified.input

/-- The return theorem of `addPair` at `2` and `3`, supplied by hand as a return theorem of `flag`
whose argument list is an `if` on the argument (the negative test): at every `x`, the call of the
function of `flag.certified.input` on `[.uint32 2, .uint32 3]`, written as both branches of an `if`
on `x`, returns `.uint32 (flag x)`. -/
theorem flag.certified.returnsValue (x : Bool) :
    CertiLean.EndToEnd.Returns flag.certified.input.program flag.certified.input.function
      (if x then [.uint32 2, .uint32 3] else [.uint32 2, .uint32 3]) (.uint32 (flag x)) := by
  cases x <;> exact addPair.certified.returns 2 3

end CertiLean.Calls

open CertiLean.EmitC

computes_witness CertiLean.Computes.addPair
  (call := CertiLean.Calls.addPair 2 3)
  (entry := LP64ClightContext.sourceIdentifier "certilean_entry")
  (temp := LP64ClightContext.freshIdentifier 0)

wide_witness CertiLean.Computes.addLong
  (call := CertiLean.Calls.addLong 2000000000)
  (entry := LP64ClightContext.sourceIdentifier "certilean_entry")
  (temp := LP64ClightContext.freshIdentifier 0) (row := uint64)

/--
error: computes_witness: neither theorem states `Returns program function arguments s` at the arguments with the result scalar of the call
  CertiLean.Calls.same 2
which is
  CertiLean.Runtime.Scalar.uint32 (CertiLean.Calls.same 2)
CertiLean.Calls.same.certified.returnsValue: the result
  CertiLean.Runtime.Scalar.uint32 (CertiLean.Calls.same 2 + 3)
of `CertiLean.Calls.same.certified.returnsValue` at the arguments is not the result scalar of the call
  CertiLean.Runtime.Scalar.uint32 (CertiLean.Calls.same 2)
CertiLean.Calls.same.certified.returns: no such declaration
-/
#guard_msgs in
computes_witness CertiLean.Computes.same
  (call := CertiLean.Calls.same 2)
  (entry := LP64ClightContext.sourceIdentifier "certilean_entry")
  (temp := LP64ClightContext.freshIdentifier 0)

/--
error: computes_witness: the type
  Int
of the call
  Int.neg 1
is not a scalar result: `Bool`, `Char`, `UInt8`, `UInt16`, `UInt32`, `UInt64`, `USize`, `Nat`, an enumeration with 2 to 255 constructors, a structure with one field of such a type other than `Nat`, or a type with one value
-/
#guard_msgs in
computes_witness CertiLean.Computes.neg
  (call := Int.neg 1)
  (entry := LP64ClightContext.sourceIdentifier "certilean_entry")
  (temp := LP64ClightContext.freshIdentifier 0)

/--
error: computes_witness: `every`: the Clight types of the arguments of `CertiLean.Calls.flag.certified.returnsValue` depend on the argument
-/
#guard_msgs in
computes_witness CertiLean.Computes.flag
  (call := CertiLean.Calls.flag true)
  (entry := LP64ClightContext.sourceIdentifier "certilean_entry")
  (temp := LP64ClightContext.freshIdentifier 0)
