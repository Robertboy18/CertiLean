/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-!
# Macros for `CertiLeanTest.Certify.Hygiene`

The macros of a function with theorems of `True` named like its certificates and of an orphan
with other macro scopes, in a module of their own: certify lists the functions that a macro
declaration adds (its macro rules and its syntax kind), and their rows would only add noise to
the report on `CertiLeanTest.Certify.Hygiene`. The test behaves the same with the macros in the
module that uses them.
-/

namespace CertiLean.Tactic.HygieneTests

/-- A function `hyg` with two theorems of `True` named like its certificates. -/
macro "hyg_pair" : command => `(
  def hyg (x : UInt32) : UInt32 := x
  theorem hyg.certified.total : True := trivial
  theorem hyg.certified.refines : True := trivial)

/-- A theorem of `True` named like a certificate of `orphan`, which is not a function. -/
macro "hyg_orphan" : command => `(
  theorem orphan.certified.total : True := trivial)

/-- A theorem of `True` named like a certificate of `hyg`, with the macro scopes of its own
expansion, which are not those of the function `hyg` of `hyg_pair`. -/
macro "hyg_late" : command => `(
  theorem hyg.certified.returns : True := trivial)

end CertiLean.Tactic.HygieneTests
