/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-!
# Names like `certified` and like certificates

`lake exe certify` lists every function of a module whatever its name, and
validates every constant named like one that certification adds
(`CertiLean.Tactic.Certify.certificateOwner?`), of every suffix, against the
constant it generates under that name (`checkCertificate`). This module
imports nothing, and `--strict` exits with 1 on it:

* `certified`, the successor on `UInt32` at the root, is listed, not certified
  (no fragment covers it); `NamesTests.certified`, the identity inside a
  namespace, and `outer.certified` are listed and certified.
* `identity.certified.total : True` is not taken as the total correctness
  theorem of `identity`: `identity` is not certified, since the theorem does
  not state the generated statement. `orphan.certified.total : True` has an
  entry, not certified.
* `lone.certified.total`, the identity on `UInt32`, a definition named like the
  total correctness theorem of `lone`, which does not exist, is listed and
  certified, and `lone` has no entry. A definition named like a certificate is
  listed unless it is the constant that certification generates under its name:
  `residue.certified.residual` and `recorded.certified.record` are listed, not
  certified.

Then a theorem named like a certificate with a true statement that is not the
generated one, for `refines` and for `returns`; a definition named like the
residual of a function whose certification states none; a recording named
like the recording of a function that is not it; and for every suffix that
certification adds, a theorem named like it of a name that is no function.
-/

/-- The successor on `UInt32`, named `certified`. -/
def certified (x : UInt32) : UInt32 := x + 1

namespace CertiLean.Tactic.NamesTests

/-- The identity on `UInt32`, named `certified` inside a namespace. -/
def certified (x : UInt32) : UInt32 := x

/-- The identity on `UInt32` under the name `outer.certified`. -/
def outer.certified (x : UInt32) : UInt32 := x

/-- The identity on `UInt32`, whose certification proves `identity.certified.total`. -/
def identity (x : UInt32) : UInt32 := x

/-- Named like the total correctness theorem of `identity`, stating `True`. -/
theorem identity.certified.total : True := trivial

/-- Named like the total correctness theorem of a name that is no function. -/
theorem orphan.certified.total : True := trivial

/-- The identity on `UInt32`, with a true theorem about it named like its refinement. -/
def truth (x : UInt32) : UInt32 := x

/-- A true statement about `truth`, named like its refinement theorem. -/
theorem truth.certified.refines : ∀ x : UInt32, truth x = x := fun _ => rfl

/-- The identity on `UInt32`, with a true theorem about it named like its return theorem. -/
def returned (x : UInt32) : UInt32 := x

/-- A true statement about `returned`, named like its return theorem. -/
theorem returned.certified.returns : ∀ x : UInt32, returned x = x := fun _ => rfl

/-- The identity on `UInt32`, whose certification leaves no residual. -/
def residue (x : UInt32) : UInt32 := x

/-- Named like the residual of `residue`, which certification does not state. -/
def residue.certified.residual : Prop := True

/-- The identity on `UInt32`, with a definition named like its recording. -/
def recorded (x : UInt32) : UInt32 := x

/-- A number, named like the recording of `recorded`. -/
def recorded.certified.record : Nat := 0

/-- The identity on `UInt32`, named like the total correctness theorem of `lone`, which does not
exist. -/
def lone.certified.total (x : UInt32) : UInt32 := x

/-! For each suffix that certification adds, a theorem named like it of a name that is no
function. -/

theorem missing.record.certified.record : True := trivial
theorem missing.evaluation.certified.evaluation : True := trivial
theorem missing.evaluation_eq.certified.evaluation_eq : True := trivial
theorem missing.valid.certified.valid : True := trivial
theorem missing.sections.certified.sections : True := trivial
theorem missing.sections_eq.certified.sections_eq : True := trivial
theorem missing.sections_render.certified.sections_render : True := trivial
theorem missing.checks.certified.checks : True := trivial
theorem missing.input.certified.input : True := trivial
theorem missing.ready.certified.ready : True := trivial
theorem missing.program.certified.program : True := trivial
theorem missing.function.certified.function : True := trivial
theorem missing.params.certified.params : True := trivial
theorem missing.declaration.certified.declaration : True := trivial
theorem missing.code.certified.code : True := trivial
theorem missing.parameter.certified.parameter : True := trivial
theorem missing.holes.certified.holes : True := trivial
theorem missing.residual.certified.residual : True := trivial
theorem missing.body_ready.certified.body_ready : True := trivial
theorem missing.refines.certified.refines : True := trivial
theorem missing.returns.certified.returns : True := trivial
theorem missing.computes.certified.computes : True := trivial
theorem missing.total.certified.total : True := trivial
theorem missing.callee.certified.callee.g.input : True := trivial
theorem missing.callee.certified.callee.g.computes : True := trivial

end CertiLean.Tactic.NamesTests
