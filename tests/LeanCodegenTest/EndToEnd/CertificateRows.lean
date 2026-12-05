/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegenCertify.Certificate

/-!
# The fragment marks and the closure of `certify --emit-certificate`

`LeanCodegenCertify.Certificate.rowReasons` marks a certificate as in the fragment of the first
`Entry.check` only when the function takes C scalars and returns one of the result types: the
argument types are `scalarTypes` (`EntryCheck.typedCheck` takes `UInt64` and `USize` arguments),
the result types `resultTypes`, kept apart. With the cast check of `EntryCheck.wordCheck` (it
decides the cast of the result from the C return type to `int`, a `UInt64` or `USize` result, a
Clight `long`, at its low 32 bits) the result types are the scalar types.

Here: a `UInt64` result and a `USize` result are inside, a `UInt64` argument with a `UInt32`
result is inside, a structure over `UInt64` as a result is inside and `Char` (its `UInt32`) and
`Bool` results are inside, a `Float` parameter and a `Float` result are outside, and a route other
than `return`, `straightLine` and `casesLine` is named.

The closure: `inlineRun` replaces each constant that the file cannot import (`inlined`: in no
imported module and not in the module's environment, here an empty one, or private) by its value,
again until none is left, and `closureMissing` names the constant without a value that is left
(an opaque constant) with its kind; a constant of an imported module is kept. A private constant
with an implicit and an instance parameter, applied, is replaced by its value applied by
β-reduction, and the text of the result (`sourceWith`) elaborates to the same term; so does the
text of a β-redex whose `fun` has an implicit binder (`explicitBinders`).
-/

namespace LeanCodegenTest.EndToEnd.CertificateRows

/-- A `UInt64` result (a C `long`). -/
def wide (x : UInt64) : UInt64 := x + 1

/-- A `USize` result (a C `long` on the 64-bit target). -/
def size (x : UInt32) : USize := x.toUSize

/-- A `UInt64` argument and a `UInt32` result (a C `int`). -/
def narrow (x : UInt64) : UInt32 := x.toUInt32

/-- A structure over `UInt64`, passed as its field. -/
structure Wide where
  value : UInt64

/-- A result passed as a `UInt64`. -/
def wrapped (x : UInt32) : Wide := ⟨x.toUInt64⟩

/-- A `Char` result (its `UInt32`). -/
def letter (x : UInt8) : Char := Char.ofNat x.toNat

/-- A `Bool` result. -/
def zero (x : UInt16) : Bool := x == 0

/-- A `Float` result (a C `double`). -/
def half (x : UInt32) : Float := x.toFloat / 2

/-- A `Float` parameter. -/
def floor (x : Float) : UInt32 := x.toUInt32

open Lean Meta LeanCodegenCertify.Certificate

/-- info: [] -/
#guard_msgs in
#eval show MetaM _ from rowReasons ``wide (some "straightLine") #[]

/-- info: [] -/
#guard_msgs in
#eval show MetaM _ from rowReasons ``size (some "return") #[]

/-- info: [] -/
#guard_msgs in
#eval show MetaM _ from rowReasons ``narrow (some "straightLine") #[]

/-- info: [] -/
#guard_msgs in
#eval show MetaM _ from rowReasons ``wrapped (some "return") #[]

/-- info: ["the result type Float"] -/
#guard_msgs in
#eval show MetaM _ from rowReasons ``half (some "straightLine") #[]

/-- info: [] -/
#guard_msgs in
#eval show MetaM _ from rowReasons ``letter (some "casesLine") #[]

/-- info: [] -/
#guard_msgs in
#eval show MetaM _ from rowReasons ``zero (some "casesLine") #[]

/-- info: ["the parameter type Float"] -/
#guard_msgs in
#eval show MetaM _ from rowReasons ``floor (some "straightLine") #[]

/-- info: ["the route calls"] -/
#guard_msgs in
#eval show MetaM _ from rowReasons ``wide (some "calls") #[]

/-- info: (true, true, true) -/
#guard_msgs in
#eval show MetaM _ from do
  return (← isScalarType (.const ``UInt64 []), ← isCScalar resultTypes (.const ``UInt64 []),
    ← isCScalar resultTypes (.const ``Char []))

/-- A constant of this module, which the empty environment does not have. -/
def base : UInt32 := 7

/-- A constant whose value names `base`. -/
def twice : UInt32 := base + base

/-- A constant without a value to replace it. -/
opaque hidden : UInt32

/-- A constant whose value names `hidden` and `base`. -/
def withHidden : UInt32 := hidden + base

-- `twice` replaced by its value names neither `base` nor itself; `HAdd.hAdd` is kept.
/-- info: (false, false, true) -/
#guard_msgs in
#eval show MetaM _ from do
  let e ← inlineRun (← mkEmptyEnvironment) (.const ``twice [])
  let used := e.getUsedConstants
  return (used.contains ``base, used.contains ``twice, used.contains ``HAdd.hAdd)

-- `withHidden` replaced by its value: `hidden` is left, without a value.
/-- info: ["LeanCodegenTest.EndToEnd.CertificateRows.hidden (an opaque constant)"] -/
#guard_msgs in
#eval show MetaM _ from do
  let e ← inlineRun (← mkEmptyEnvironment) (.const ``withHidden [])
  closureMissing (← mkEmptyEnvironment) (e.getUsedConstants.foldl (·.insert ·) {})

/-- A private constant with an implicit and an instance parameter. -/
private def poly {α : Type} [Inhabited α] (a : α) : α := a

/-- A constant whose value applies `poly`. -/
def usesPoly : Nat := poly 3

open Elab Term in
/-- The text of `e` (`sourceWith`), elaborated at `type`, and whether it is `e` again. -/
def roundTrip (e type : Expr) : TermElabM Bool := do
  let .ok text := sourceWith {} #[] e | throwError "no text"
  let .ok stx := Parser.runParserCategory (← getEnv) `term text | throwError "no parse: {text}"
  let result ← elabTerm stx (some type)
  synthesizeSyntheticMVarsNoPostponing
  let result ← instantiateMVars result
  return !result.hasSyntheticSorry && (← isDefEq result e)

-- `usesPoly` replaced by its value: `poly`'s value applied to `Nat`, its instance and `3` by
-- β-reduction (no `fun` at the head), the literal `3` again; its text elaborates to it.
/-- info: (false, true, true) -/
#guard_msgs in
#eval show Elab.TermElabM _ from do
  let e ← inlineRun (← mkEmptyEnvironment) (.const ``usesPoly [])
  let three := mkApp3 (.const ``OfNat.ofNat [.zero]) (.const ``Nat []) (mkRawNatLit 3)
    (mkApp (.const ``instOfNatNat []) (mkRawNatLit 3))
  return (e.getAppFn.isLambda, e == three, ← roundTrip e (.const ``Nat []))

-- A β-redex whose `fun` has an implicit binder: its text takes `Nat` for the binder.
/-- info: true -/
#guard_msgs in
#eval show Elab.TermElabM _ from do
  roundTrip (mkApp2 (.lam `α (.sort 1) (.lam `a (.bvar 0) (.bvar 0) .default) .implicit)
    (.const ``Nat []) (mkNatLit 3)) (.const ``Nat [])

/-- Four, a constant that the elaborator does not unfold. -/
@[irreducible] def four : Nat := 4

-- An argument `Eq.refl 4` at the binder type `four = 4`, which the elaborator does not see as an
-- instance of `a = a` (`four` is irreducible), as in `evaluate_valid (Eq.refl s)` of an inlined
-- value: its text is `(by validate_rfl)`, the kernel's check at the binder's type.
/-- info: (true, true) -/
#guard_msgs in
#eval show Elab.TermElabM _ from do
  let type := mkApp3 (.const ``Eq [.succ .zero]) (.const ``Nat []) (.const ``four []) (mkNatLit 4)
  let e := mkApp2 (.const ``id [.zero]) type
    (mkApp2 (.const ``Eq.refl [.succ .zero]) (.const ``Nat []) (mkNatLit 4))
  let .ok text := sourceWith {} #[] e | throwError "no text"
  return ((text.splitOn "(by validate_rfl)").length == 2, ← roundTrip e type)

end LeanCodegenTest.EndToEnd.CertificateRows
