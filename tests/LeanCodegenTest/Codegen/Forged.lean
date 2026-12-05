/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegenTest.Codegen.Forge

/-!
# Theorems named like certificates that do not certify

A declaration is never certified by the name of a theorem. In this module
every function but `source` and `calleeSource` has a constant named like one
of its certificates that does not certify it, and
`lake exe certify LeanCodegenTest.Codegen.Forged` reports it as not
certified, with the reason; `--strict` exits with 1.

* `increment.codegen.refines` states `True`; no fragment covers `increment`.
* `pass.codegen.refines` states `True`; `pass` itself is certifiable.
* `borrowed.codegen.refines` is the refinement theorem of `source`, a
  different declaration with the same body.
* `assumed.codegen.refines` and `assumed.codegen.returns` state the generated
  statements, but are proved from the axiom `bogus : False`, which only this
  test module declares.
* `orphan.codegen.refines` states `True` and names no function.
* On the validator route (`CallRefines`): `calleeBorrowed.codegen.refines` is
  the refinement theorem of `calleeSource`, and `calleeAssumed.codegen.refines`
  states the generated statement proved from `bogus`.

`source` is certified by `certify_codegen`, whose theorems the executable
validates like the others. `certify_codegen` refuses to add a certificate
that exists, and a recording `f.codegen.record` that is not `f`'s (the
`#guard_msgs` tests). The executable validates every constant named like a
certificate, the recording `recorded.codegen.record` among them, so it reports
`recorded` as not certified: its recording is `source`'s. The definition
`recorded.codegen.record`, which is not the recording certify generates under
its name, gets an entry of its own, not certified, and so does
`orphan.codegen.refines`.
-/

namespace LeanCodegen.Tactic.ForgedTests

open LeanCodegen.EndToEnd

/-- An axiom of this test module only. -/
axiom bogus : False

/-- The successor on `UInt32`. -/
def increment (x : UInt32) : UInt32 := x + 1

/-- A theorem named like a certificate of `increment` that states `True`. -/
theorem increment.codegen.refines : True := True.intro

/-- The identity on `UInt32`, which `certify_codegen` certifies. -/
def pass (x : UInt32) : UInt32 := x

/-- A theorem named like a certificate of `pass` that states `True`. -/
theorem pass.codegen.refines : True := True.intro

/--
error: certify_codegen: R (record): LeanCodegen.Tactic.ForgedTests.pass.codegen.refines exists already; certify_codegen adds it
-/
#guard_msgs (drop warning, all) in
certify_codegen pass

/-- The identity on `UInt32`, certified by `certify_codegen`. -/
def source (x : UInt32) : UInt32 := x

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen source

/-- The identity on `UInt32` again. -/
def borrowed (x : UInt32) : UInt32 := x

/-- The refinement theorem of `source`, named like a certificate of `borrowed`. -/
theorem borrowed.codegen.refines :
    Refines source.codegen.program source.codegen.function source.codegen.params
      source.codegen.code (Fragment.Contract .return) :=
  source.codegen.refines

/-- The identity on `UInt32` once more. -/
def assumed (x : UInt32) : UInt32 := x

forge_certificate assumed from bogus

/-- The generated statement holds, proved from `bogus`. -/
example (x : UInt32) :
    Returns assumed.codegen.program assumed.codegen.function [.uint32 x] (.uint32 x) :=
  assumed.codegen.returns x

/-- A byte constant with an erased type parameter, certified by `certify_codegen` on the
validator route. -/
def calleeSource {α : Type} (_ : α) : UInt8 := 7

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen calleeSource

/-- The same byte constant. -/
def calleeBorrowed {α : Type} (_ : α) : UInt8 := 7

/-- The validator-route refinement of `calleeSource`, named like a certificate of
`calleeBorrowed`. -/
theorem calleeBorrowed.codegen.refines :
    CallRefines calleeSource.codegen.program calleeSource.codegen.function
      calleeSource.codegen.declaration calleeSource.codegen.code :=
  calleeSource.codegen.refines

/-- The same byte constant once more. -/
def calleeAssumed {α : Type} (_ : α) : UInt8 := 7

forge_certificate calleeAssumed from bogus

/-- A theorem named like a certificate of a name that is not a function. -/
theorem orphan.codegen.refines : True := True.intro

/-- The identity on `UInt32`, with a recording of `source` under its name. -/
def recorded (x : UInt32) : UInt32 := x

/-- The recording of `source`, named like a recording of `recorded`. -/
def recorded.codegen.record : Recording := source.codegen.record

/--
error: certify_codegen: R (record): LeanCodegen.Tactic.ForgedTests.recorded.codegen.record exists but is not the recording of LeanCodegen.Tactic.ForgedTests.recorded
-/
#guard_msgs (drop warning, all) in
certify_codegen recorded

end LeanCodegen.Tactic.ForgedTests
