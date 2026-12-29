/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# The initializer of an object once cell whose body is a small `Int` literal

`withInt x` is `(x, 7)` at the type `Nat × Int`: the compiler extracts the integer `7` into the
closed term `withInt._closed_0`, whose body is `let x := 7; let y := Int.ofNat x; return y`, and
the body of `withInt` reads it through its object once cell (`lean_obj_once`). The body of the
closed term is a small `Int` literal (`EndToEnd.intLiteral?`), so certify evaluates `withInt` under
the inline-closure header, where the call route gives the initializer of the cell, a call of
`lean_nat_to_int` on the literal, its `computes` theorem at the dispatcher, and the declarations
of the initializer (`Tactic.Certify.Once.intInitRefines`): `init_refines`, the premise
`ObjectInitRefines` at the source runs `EndToEnd.ClosedInitRun` of its body, then
`refines_cold_closed` and `refines_initial_closed`, the claim from the initial memory of the
program with no premise (`OnceObjectInitialRefines`), the principal claim. `nest2 f` is
`Std.Format.nest 2 f`, whose closed term is the integer `2`: the same claims.

The examples check the statements of `init_refines` and `refines_initial_closed`; that
`withBigInt`, whose closed integer `3000000000` is not small, gets the cold claim `refines_cold`
and no `refines_cold_closed` and no `refines_initial_closed`; that `nonneg`, which reads the closed
integer `0` before a comparison that the once route does not take there, keeps the claim of the
contract module route; and `intLiteral?` on a small literal,
which it takes, on the literal `2 ^ 31`, which it rejects, and on a call of a function other than
`Int.ofNat`, which it rejects.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EndToEnd

namespace CertiLeanTest.Certify.OnceInitInt

/-- A pair of `x` and the closed integer `7`. -/
def withInt (x : Nat) : Nat × Int := (x, 7)

/-- `f` nested by the closed integer `2`. -/
def nest2 (f : Std.Format) : Std.Format := .nest 2 f

/-- A pair of `x` and the closed integer `3000000000`, which is not a small integer. -/
def withBigInt (x : Nat) : Nat × Int := (x, 3000000000)

/-- Whether `a` is at least the closed integer `0`: a comparison of the contract registry after
the read. -/
def nonneg (a : Int) : Bool := a ≥ 0

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean withInt

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean nest2

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean withBigInt

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean nonneg

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms nonneg.certified.refines nonneg.certified.total

/-- The initializer of the once cell of `withInt._closed_0` refines the source runs of its body
(`ObjectInitRefines` at `ClosedInitRun`), at the IR type `tobj` of its read. -/
example : ObjectInitRefines withInt.certified.init._closed_0.certified.program
    withInt.certified.init._closed_0.certified.function
    (ClosedInitRun withInt.certified.init._closed_0.certified.input.declaration
      withInt.certified.init._closed_0.certified.input.code) ImpureType.tobject :=
  withInt.certified.init._closed_0.certified.init_refines

/-- `OnceInitRefines.of_computes_tagged` at the initializer of `withInt._closed_0`, whose
`computes` theorem says that it returns `lean_box(7)`: the premise `OnceInitRefines` of that
initializer at the stored value `.tagged 7`. -/
example : OnceInitRefines withInt.certified.init._closed_0.certified.program
    withInt.certified.init._closed_0.certified.function (.tagged 7) :=
  OnceInitRefines.of_computes_tagged (by decide) rfl
    (by first
      | exact withInt.certified.init._closed_0.certified.computes
      | exact withInt.certified.init._closed_0.certified.computes ())

/-- `refines_initial_closed` of `withInt`, its principal claim, has no premise: the cold claim
from the initial memory of the program at every stored object (`OnceObjectInitialRefines`), at the
cell of `_closed_0` (for some slot and cell identifiers), the IR type `tobj` of its read and the
source runs of its initializer. -/
example : ∃ slot cell, OnceObjectInitialRefines withInt.certified.program
    (`CertiLeanTest.Certify.OnceInitInt.withInt._closed_0, slot, cell) ImpureType.tobject
    (onceInitsAt `CertiLeanTest.Certify.OnceInitInt.withInt._closed_0
      (ClosedInitRun withInt.certified.init._closed_0.certified.input.declaration
        withInt.certified.init._closed_0.certified.input.code))
    withInt.certified.function withInt.certified.declaration withInt.certified.code :=
  ⟨_, _, withInt.certified.refines_initial_closed⟩

/- `nest2` gets its principal claim `refines_initial_closed` too. -/
run_meta do
  unless (← getEnv).contains ``nest2.certified.refines_initial_closed do
    throwError "no refines_initial_closed claim at the closed integer of nest2"

/- The closed integer of `withBigInt` is not small: certify states its cold claim `refines_cold`
and no `refines_cold_closed`. -/
run_meta do
  let env ← getEnv
  unless env.contains ``withBigInt.certified.refines_cold do
    throwError "no cold claim at the object once read of withBigInt"
  let closed := `CertiLeanTest.Certify.OnceInitInt.withBigInt.certified.refines_cold_closed
  if env.contains closed then
    throwError "a refines_cold_closed claim at the closed integer of withBigInt"
  let initial := `CertiLeanTest.Certify.OnceInitInt.withBigInt.certified.refines_initial_closed
  if env.contains initial then
    throwError "a refines_initial_closed claim at the closed integer of withBigInt"

/- `nonneg` reads the closed integer `0`, but the once route at the inline-closure header does not
take its comparison `Int.decLe`: certify decides it again without that header, where the contract
module route takes it with the claim `refines` under the premise that its once cell is warm, and
states no cold claim. -/
run_meta do
  let env ← getEnv
  unless env.contains ``nonneg.certified.refines do
    throwError "no claim at nonneg"
  if env.contains `CertiLeanTest.Certify.OnceInitInt.nonneg.certified.refines_cold then
    throwError "a cold claim at nonneg"

/-- The body `let x := n; let y := f x; return y` of a closed term. -/
def literalBody (n : Nat) (f : Name) : Code .impure :=
  .let { fvarId := ⟨`x⟩, binderName := `x, type := ImpureType.object, value := .lit (.nat n) }
    (.let { fvarId := ⟨`y⟩, binderName := `y, type := ImpureType.object,
            value := .fap f #[.fvar ⟨`x⟩] } (.return ⟨`y⟩))

/-- `intLiteral?` takes the small literal `7` converted by `Int.ofNat`. -/
example : intLiteral? (literalBody 7 ``Int.ofNat) = some 7 := rfl

/-- `intLiteral?` rejects the literal `2 ^ 31`, which is not a small integer. -/
example : intLiteral? (literalBody (2 ^ 31) ``Int.ofNat) = none := rfl

/-- `intLiteral?` rejects a call of a function other than `Int.ofNat`. -/
example : intLiteral? (literalBody 7 ``Int.negSucc) = none := rfl

/-- A `Nat` that reduces to the literal `2`. -/
def twoNat : Nat := 2

/-! `Tactic.Certify.Once.taggedIntLiteral?` on the meanings of closed terms: `Int.ofNat twoNat` (its
argument reduces to `2`) and the `Int` literal `7` give their payloads; `Int.ofNat (2 ^ 31)`,
`Int.negSucc 0` and the `Nat` literal `7` give none. -/

/-- info: [some (2), some (7), none, none, none] -/
#guard_msgs in
run_meta do
  let int := mkConst ``Int
  let results ← [mkApp (mkConst ``Int.ofNat) (mkConst ``twoNat), ← Meta.mkNumeral int 7,
      mkApp (mkConst ``Int.ofNat) (mkNatLit (2 ^ 31)), mkApp (mkConst ``Int.negSucc) (mkNatLit 0),
      ← Meta.mkNumeral (mkConst ``Nat) 7].mapM CertiLean.Tactic.Certify.Once.taggedIntLiteral?
  logInfo m!"{results}"

end CertiLeanTest.Certify.OnceInitInt
