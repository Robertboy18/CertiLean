/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLeanCertify.Claim
import CertiLeanTest.Certify.EarlierDecision

/-!
# Closed terms passed to a member at a call position without marks

`boolRepr b prec` has the shape of `Decidable.repr`: it reads one of two closed formats through its
once cell and passes it, with `prec`, to `parenP`, the shape of `Repr.addAppParen`:

```
case b of
| false => let x := boolRepr._closed_1; inc x; let r := parenP x prec; return r
| true => let y := boolRepr._closed_3; inc y; let s := parenP y prec; return s
```

A `let` whose local the body passes to a call of the module reads a closed term, so the module of
`boolRepr` and `parenP` fails `warmBigLetsModule` at the names of its tables. It passes
`markedWarmModule` at the marking `marksOf (closingMarks P)`, which marks no position here, and the
names `markedNames`: the route takes it at both tables at that marking, at the claim
`EndToEnd.CountedMarkedTablesModuleCallRefines`, from
`Closing.Input.CalleeEntryReady.countedMarkedTablesModuleCallRefines_linked`, without the `Int`
arithmetic. `ofIntP i := withPrec i 0`, the shape of `Dyadic.ofInt`, passes the closed `Int` term
`0` to a member with the `Int` arithmetic, and its `let`s pass `countedBigLetsModule`; the route
takes it at the same marking at `EndToEnd.CountedMarkedIntArithTablesModuleCallRefines`, from
`Closing.Input.CalleeEntryReady.countedMarkedIntArithTablesModuleCallRefines_linked`. These are
examples: the route takes every module at the LP64 header with drops and count steps, without the
Nat arithmetic, `Int.natAbs`, `Int.ofNat` and the calls of the table, that reads ground statics or
closed terms, fails `warmBigLetsModule` at them and passes `markedWarmModule` at that marking and
those names.

That route does not take `divBig a := divN a 100000000000000000000`: its member `divN` calls the
Nat arithmetic of `lean.h`, which the marking does not take. The counted route
(`Tactic.Certify.CountedRoute`), one of the last passes, takes the calls of that arithmetic beside
the closed term, and certifies it.
-/

namespace CertiLean.Tactic.MarkedCellsTests

open CertiLean.CompCert.V318.Concrete.Runtime (Contract.registry Contract.NatArith.family)

/-- The format `f` in parentheses at precedences at or above `max_prec`, as `Repr.addAppParen`. -/
@[noinline] def parenP (f : Std.Format) (prec : Nat) : Std.Format :=
  if prec >= max_prec then Std.Format.paren f else f

/-- The format of a decision at the precedence `prec`, as `Decidable.repr`. -/
def boolRepr (b : Bool) (prec : Nat) : Std.Format :=
  if b then parenP "isTrue _" prec else parenP "isFalse _" prec

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean parenP

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean boolRepr

/-- The claim of `boolRepr`: at every value of the closed terms read that have the IR types of
their cells, its Clight function refines its body under the counts and the contracts, from big
arguments at the marked positions (none here), from a caller world whose once cells are warm. -/
example (value : Lean.Name → CertiLean.Runtime.Value)
    (typed : ∀ entry ∈ boolRepr.certified.cells,
      CompCert.V318.Concrete.Runtime.GeneratedValueType (value entry.1) entry.2.1) :
    EndToEnd.CountedMarkedTablesModuleCallRefines
      (CompCert.V318.Concrete.Runtime.marksOf [(``boolRepr, []), (``parenP, [])])
      boolRepr.certified.program
      [boolRepr.certified.input,
        boolRepr.certified.callee.CertiLean.Tactic.MarkedCellsTests.parenP.input]
      boolRepr.certified.module_statics boolRepr.certified.cells value
      (List.map EndToEnd.Closing.Input.declaration
        [boolRepr.certified.input,
          boolRepr.certified.callee.CertiLean.Tactic.MarkedCellsTests.parenP.input])
      boolRepr.certified.function boolRepr.certified.declaration boolRepr.certified.code :=
  boolRepr.certified.refines value typed

/-- The premises and the runtime scope of the claim of `boolRepr`, as the report of certify states
them (`CertiLeanCertify.claimForm?`): the statics placed, the once cells warm, the counts ready
and big arguments at the marked positions only. -/
def boolReprClaim : Lean.CoreM String := do
  let env ← Lean.getEnv
  let premises := match CertiLeanCertify.claimPremises env ``boolRepr.certified.refines with
    | some premises => toString premises
    | none => "unclassified"
  return s!"{premises} | {CertiLeanCertify.claimScope env ``boolRepr.certified.refines}"

/--
info: "#[StaticValues.PlacedAt caller, OnceStatics.Warm caller, CountsReady entry, countedBigArgumentsAt marks caller arguments] | EndToEnd.dispatcher with the assumed big-number contracts; in a model that permits every outcome of each number contract"
-/
#guard_msgs in
#eval boolReprClaim

/-- The table of once cells of `boolRepr`'s module is not empty. -/
example : boolRepr.certified.cells ≠ [] := by
  rw [← List.length_pos_iff]
  decide +kernel

/-- `i` less `prec`, or `prec` at `i = 0`, as `Dyadic.ofIntWithPrec`. -/
@[noinline] def withPrec (i : Int) (prec : Int) : Int := if i = 0 then prec else i - prec

/-- `withPrec` at the closed term `0`, as `Dyadic.ofInt`. -/
def ofIntP (i : Int) : Int := withPrec i 0

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean ofIntP

/-- The claim of `ofIntP`: as the one of `boolRepr`, with the `Int` arithmetic of `lean.h`. -/
example (value : Lean.Name → CertiLean.Runtime.Value)
    (typed : ∀ entry ∈ ofIntP.certified.cells,
      CompCert.V318.Concrete.Runtime.GeneratedValueType (value entry.1) entry.2.1) :
    EndToEnd.CountedMarkedIntArithTablesModuleCallRefines
      (CompCert.V318.Concrete.Runtime.marksOf [(``ofIntP, []), (``withPrec, [])])
      ofIntP.certified.program
      [ofIntP.certified.input,
        ofIntP.certified.callee.CertiLean.Tactic.MarkedCellsTests.withPrec.input]
      ofIntP.certified.module_statics ofIntP.certified.cells value
      (List.map EndToEnd.Closing.Input.declaration
        [ofIntP.certified.input,
          ofIntP.certified.callee.CertiLean.Tactic.MarkedCellsTests.withPrec.input])
      ofIntP.certified.function ofIntP.certified.declaration ofIntP.certified.code :=
  ofIntP.certified.refines value typed

/-- `a` divided by `b + 1`, with the Nat arithmetic of `lean.h`. -/
@[noinline] def divN (a b : Nat) : Nat := a / (b + 1)

/-- `divN` at a closed big number. -/
def divBig (a : Nat) : Nat := divN a 100000000000000000000

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLean.Tactic.MarkedCellsTests.divBig (witness hole, without node checks): let _x.8 := CertiLean.Tactic.MarkedCellsTests.divBig._closed_0; a hole reads a constant, which the validator has no case for, so certify stops before the kernel evaluation; the contract module route fails: drops: a `let` whose local a body drops or passes to a call of the module calls a ground static or a closed term that the body reads (`warmBigLetsModule`)
-/
#guard_msgs (drop warning, all) in
certilean_before_passes divBig

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean divBig

example := (divBig.certified.refines :
  ∀ value, _ → EndToEnd.HeaderRouteTablesModuleCallRefines _ _ _ _ _ value _ _ _ _
    (asked := Contract.registry ++ Contract.NatArith.family.entries))

end CertiLean.Tactic.MarkedCellsTests
