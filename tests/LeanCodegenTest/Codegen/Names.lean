/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-!
# Names like `codegen` and like certificates

`lake exe certify` lists every function of a module whatever its name, and
validates every constant named like one that certification adds
(`LeanCodegen.Tactic.Codegen.certificateOwner?`), of every suffix, against the
constant it generates under that name (`checkCertificate`). This module
imports nothing, and `--strict` exits with 1 on it:

* `codegen`, the successor on `UInt32` at the root, is listed, not certified
  (no fragment covers it); `NamesTests.codegen`, the identity inside a
  namespace, and `outer.codegen` are listed and certified.
* `identity.codegen.total : True` is not taken as the total correctness
  theorem of `identity`: `identity` is not certified, since the theorem does
  not state the generated statement. `orphan.codegen.total : True` has an
  entry, not certified.
* `lone.codegen.total`, the identity on `UInt32`, a definition named like the
  total correctness theorem of `lone`, which does not exist, is listed and
  certified, and `lone` has no entry. A definition named like a certificate is
  listed unless it is the constant that certification generates under its name:
  `residue.codegen.residual` and `recorded.codegen.record` are listed, not
  certified.

Then a theorem named like a certificate with a true statement that is not the
generated one, for `refines` and for `returns`; a definition named like the
residual of a function whose certification states none; a recording named
like the recording of a function that is not it; and for every suffix that
certification adds, a theorem named like it of a name that is no function.
-/

/-- The successor on `UInt32`, named `codegen`. -/
def codegen (x : UInt32) : UInt32 := x + 1

namespace LeanCodegen.Tactic.NamesTests

/-- The identity on `UInt32`, named `codegen` inside a namespace. -/
def codegen (x : UInt32) : UInt32 := x

/-- The identity on `UInt32` under the name `outer.codegen`. -/
def outer.codegen (x : UInt32) : UInt32 := x

/-- The identity on `UInt32`, whose certification proves `identity.codegen.total`. -/
def identity (x : UInt32) : UInt32 := x

/-- Named like the total correctness theorem of `identity`, stating `True`. -/
theorem identity.codegen.total : True := trivial

/-- Named like the total correctness theorem of a name that is no function. -/
theorem orphan.codegen.total : True := trivial

/-- The identity on `UInt32`, with a true theorem about it named like its refinement. -/
def truth (x : UInt32) : UInt32 := x

/-- A true statement about `truth`, named like its refinement theorem. -/
theorem truth.codegen.refines : ∀ x : UInt32, truth x = x := fun _ => rfl

/-- The identity on `UInt32`, with a true theorem about it named like its return theorem. -/
def returned (x : UInt32) : UInt32 := x

/-- A true statement about `returned`, named like its return theorem. -/
theorem returned.codegen.returns : ∀ x : UInt32, returned x = x := fun _ => rfl

/-- The identity on `UInt32`, whose certification leaves no residual. -/
def residue (x : UInt32) : UInt32 := x

/-- Named like the residual of `residue`, which certification does not state. -/
def residue.codegen.residual : Prop := True

/-- The identity on `UInt32`, with a definition named like its recording. -/
def recorded (x : UInt32) : UInt32 := x

/-- A number, named like the recording of `recorded`. -/
def recorded.codegen.record : Nat := 0

/-- The identity on `UInt32`, named like the total correctness theorem of `lone`, which does not
exist. -/
def lone.codegen.total (x : UInt32) : UInt32 := x

/-! For each suffix that certification adds, a theorem named like it of a name that is no
function. -/

theorem missing.record.codegen.record : True := trivial
theorem missing.evaluation.codegen.evaluation : True := trivial
theorem missing.evaluation_eq.codegen.evaluation_eq : True := trivial
theorem missing.valid.codegen.valid : True := trivial
theorem missing.sections.codegen.sections : True := trivial
theorem missing.sections_eq.codegen.sections_eq : True := trivial
theorem missing.sections_render.codegen.sections_render : True := trivial
theorem missing.checks.codegen.checks : True := trivial
theorem missing.input.codegen.input : True := trivial
theorem missing.ready.codegen.ready : True := trivial
theorem missing.program.codegen.program : True := trivial
theorem missing.function.codegen.function : True := trivial
theorem missing.params.codegen.params : True := trivial
theorem missing.declaration.codegen.declaration : True := trivial
theorem missing.code.codegen.code : True := trivial
theorem missing.parameter.codegen.parameter : True := trivial
theorem missing.holes.codegen.holes : True := trivial
theorem missing.residual.codegen.residual : True := trivial
theorem missing.body_ready.codegen.body_ready : True := trivial
theorem missing.refines.codegen.refines : True := trivial
theorem missing.returns.codegen.returns : True := trivial
theorem missing.computes.codegen.computes : True := trivial
theorem missing.total.codegen.total : True := trivial
theorem missing.callee.codegen.callee.g.input : True := trivial
theorem missing.callee.codegen.callee.g.computes : True := trivial

end LeanCodegen.Tactic.NamesTests
