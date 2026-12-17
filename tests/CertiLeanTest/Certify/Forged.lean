/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.Certify.Forge

/-!
# Theorems named like certificates that do not certify

A declaration is never certified by the name of a theorem. In this module
every function but `source` and `calleeSource` has a constant named like one
of its certificates that does not certify it, and
`lake exe certify CertiLeanTest.Certify.Forged` reports it as not
certified, with the reason; `--strict` exits with 1.

* `increment.certified.refines` states `True`; no fragment covers `increment`.
* `pass.certified.refines` states `True`; `pass` itself is certifiable.
* `borrowed.certified.refines` is the refinement theorem of `source`, a
  different declaration with the same body.
* `assumed.certified.refines` and `assumed.certified.returns` state the generated
  statements, but are proved from the axiom `bogus : False`, which only this
  test module declares.
* `orphan.certified.refines` states `True` and names no function.
* On the validator route (`CallRefines`): `calleeBorrowed.certified.refines` is
  the refinement theorem of `calleeSource`, and `calleeAssumed.certified.refines`
  states the generated statement proved from `bogus`.

`source` is certified by `certilean`, whose theorems the executable
validates like the others. `certilean` refuses to add a certificate
that exists, and a recording `f.certified.record` that is not `f`'s (the
`#guard_msgs` tests). The executable validates every constant named like a
certificate, the recording `recorded.certified.record` among them, so it reports
`recorded` as not certified: its recording is `source`'s. The definition
`recorded.certified.record`, which is not the recording certify generates under
its name, gets an entry of its own, not certified, and so does
`orphan.certified.refines`.
-/

namespace CertiLean.Tactic.ForgedTests

open CertiLean.EndToEnd

/-- An axiom of this test module only. -/
axiom bogus : False

/-- The successor on `UInt32`. -/
def increment (x : UInt32) : UInt32 := x + 1

/-- A theorem named like a certificate of `increment` that states `True`. -/
theorem increment.certified.refines : True := True.intro

/-- The identity on `UInt32`, which `certilean` certifies. -/
def pass (x : UInt32) : UInt32 := x

/-- A theorem named like a certificate of `pass` that states `True`. -/
theorem pass.certified.refines : True := True.intro

/--
error: certilean: R (record): CertiLean.Tactic.ForgedTests.pass.certified.refines exists already; certilean adds it
-/
#guard_msgs (drop warning, all) in
certilean pass

/-- The identity on `UInt32`, certified by `certilean`. -/
def source (x : UInt32) : UInt32 := x

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean source

/-- The identity on `UInt32` again. -/
def borrowed (x : UInt32) : UInt32 := x

/-- The refinement theorem of `source`, named like a certificate of `borrowed`. -/
theorem borrowed.certified.refines :
    Refines source.certified.program source.certified.function source.certified.params
      source.certified.code (Fragment.Contract .return) :=
  source.certified.refines

/-- The identity on `UInt32` once more. -/
def assumed (x : UInt32) : UInt32 := x

forge_certificate assumed from bogus

/-- The generated statement holds, proved from `bogus`. -/
example (x : UInt32) :
    Returns assumed.certified.program assumed.certified.function [.uint32 x] (.uint32 x) :=
  assumed.certified.returns x

/-- A byte constant with an erased type parameter, certified by `certilean` on the
validator route. -/
def calleeSource {α : Type} (_ : α) : UInt8 := 7

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean calleeSource

/-- The same byte constant. -/
def calleeBorrowed {α : Type} (_ : α) : UInt8 := 7

/-- The validator-route refinement of `calleeSource`, named like a certificate of
`calleeBorrowed`. -/
theorem calleeBorrowed.certified.refines :
    CallRefines calleeSource.certified.program calleeSource.certified.function
      calleeSource.certified.declaration calleeSource.certified.code :=
  calleeSource.certified.refines

/-- The same byte constant once more. -/
def calleeAssumed {α : Type} (_ : α) : UInt8 := 7

forge_certificate calleeAssumed from bogus

/-- A theorem named like a certificate of a name that is not a function. -/
theorem orphan.certified.refines : True := True.intro

/-- The identity on `UInt32`, with a recording of `source` under its name. -/
def recorded (x : UInt32) : UInt32 := x

/-- The recording of `source`, named like a recording of `recorded`. -/
def recorded.certified.record : Recording := source.certified.record

/--
error: certilean: R (record): CertiLean.Tactic.ForgedTests.recorded.certified.record exists but is not the recording of CertiLean.Tactic.ForgedTests.recorded
-/
#guard_msgs (drop warning, all) in
certilean recorded

end CertiLean.Tactic.ForgedTests
