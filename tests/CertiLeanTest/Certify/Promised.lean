/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-!
# Axioms of constants that certify does not certify

`lake exe certify --strict` exits with 1 on this module. The trusted axioms of the report are
those of every definition and theorem of the module, certified or not:

* `f` returns the axiom `promised` and has no code: it is not certified, and `promised` is among
  the trusted axioms.
* The theorem `claim` is proved from the axiom `claimed`, which is among the trusted axioms.
* The axiom `unused`, which no constant of the module uses, is not.
-/

/-- A natural number nothing defines. -/
axiom promised : Nat

/-- The axiom `promised`. -/
noncomputable def f (_ : Unit) : Nat := promised

/-- A statement nothing proves. -/
axiom claimed : (1 : Nat) + 1 = 2 + 0

/-- A theorem proved from `claimed`. -/
theorem claim : (1 : Nat) + 1 = 2 + 0 := claimed

/-- An axiom no constant of the module uses. -/
axiom unused : Nat
