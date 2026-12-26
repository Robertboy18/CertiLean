/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# Shaped bodies of the contract route that read once cells

`isUnsatEq` has the shape of `Int.Internal.Linear.Poly.isUnsatEq` and its siblings: an object
`cases` on a parameter of an inductive type with an `Int` field, whose arm compares that field with
the literal `0` by `Int.decEq`. Lean extracts the literal as the closed term
`isUnsatEq._closed_0`, which the arm reads through its once cell before the comparison.

The search of the shaped contract route reads the closed term through its once cell
(`Body.SearchContext.onceNames`), and `certilean` takes the body at the warm claim of a shaped
body: `isUnsatEq.certified.refines` is, for every map of stored values of the IR types of the cells
`isUnsatEq.certified.cells`, `EndToEnd.HeaderContractWarmShapedCallRefines` at no ground static and
these cells, from `Closing.Input.CalleeEntryReady.headerContractWarmShapedCallRefines_linked`. Its
premise beside those of `EndToEnd.HeaderContractShapedCallRefines` is `OnceStatics.Warm caller`
(the cells hold the stored values). These are examples: the route takes every counted body with
object `cases` whose arms call comparisons of the contract registry and read closed terms through
their once cells, without self calls outside tail position. `isValidLe` (`Int.decLe`) is another.

`anyZero` also calls itself in tail position, and so does `coeff`, with the body of
`Int.Internal.Linear.Poly.coeff` (a `Nat.decEq` comparison, an increment of the field it returns,
and the literal `0` read through the once cell of a closed term that Lean extracted for another
declaration). Both are certified at the same claim from
`Closing.Input.CalleeEntryReady.headerContractWarmShapedTailsCallRefines_linked`, which holds for
every program, every table of cells and every stored value of their types: each self tail call
restarts the body at the caller's frame, where the cells still hold their values.

`noneZero` calls itself outside tail position, so the self tail route does not take it; the contract
module route takes the module of its definition at the inline-closure header, with its object
`cases` checked by the shaped validator. Its claim is
`EndToEnd.HeaderContractOnceShapedModuleCallRefines` at the generated-main data runtime with the
assumed big-number contracts, under the premises `ParametersShaped entry`, `CountsReady caller`
and `MpzTied caller` (the run of the claim is at `WithCounts 0` of its tie: every counted object of
the caller's heap has its count, and the caller's memory holds the big numbers of its heap) and
`OnceStatics.Warm caller`, one example of that route.
-/

namespace CertiLean.Tactic.ContractWarmShapedTests

/-- Polynomials with `Int` coefficients, as `Int.Internal.Linear.Poly`. -/
inductive Poly where
  | num (k : Int)
  | add (k : Int) (v : Nat) (p : Poly)

/-- Whether a constant polynomial is nonzero, as `Int.Internal.Linear.Poly.isUnsatEq`. -/
def isUnsatEq : Poly → Bool
  | .num k => k != 0
  | _ => false

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean isUnsatEq

/-- The warm claim of `isUnsatEq` at no ground static and its once cells, at every map of stored
values of their types. -/
example (value : Lean.Name → CompCert.V318.Concrete.Runtime.SourceValue)
    (valueTyped : ∀ entry ∈ isUnsatEq.certified.cells,
      CompCert.V318.Concrete.Runtime.GeneratedValueType (value entry.1) entry.2.1) :
    EndToEnd.HeaderContractWarmShapedCallRefines
      (fun entry entryHeap => CompCert.V318.Concrete.Runtime.MpzTied
        (CompCert.V318.Concrete.Runtime.MpzGhost.withWord entry entryHeap) entry)
      isUnsatEq.certified.program isUnsatEq.certified.shapes isUnsatEq.certified.input.directContext []
      isUnsatEq.certified.cells value isUnsatEq.certified.function isUnsatEq.certified.declaration
      isUnsatEq.certified.code :=
  isUnsatEq.certified.refines value valueTyped

/-- The public claim is exactly the counted reader's proof from reached memories with warm cells. -/
example := @isUnsatEq.certified.again.refines_reached
example := @isUnsatEq.certified.refines_reached

/-- Whether a constant polynomial is at most zero, as `Int.Internal.Linear.Poly.isValidLe`. -/
def isValidLe : Poly → Bool
  | .num k => k ≤ 0
  | _ => false

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean isValidLe

/-- `isValidLe` at the same claim. -/
example := @isValidLe.certified.refines

/-- Whether the constant tail is zero: it calls itself in tail position. -/
def anyZero : Poly → Bool
  | .num k => k == 0
  | .add _ _ p => anyZero p

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean anyZero

/-- `anyZero` at the warm claim of a shaped body, at every map of stored values of the types of
its cells. -/
example (value : Lean.Name → CompCert.V318.Concrete.Runtime.SourceValue)
    (valueTyped : ∀ entry ∈ anyZero.certified.cells,
      CompCert.V318.Concrete.Runtime.GeneratedValueType (value entry.1) entry.2.1) :
    EndToEnd.HeaderContractWarmShapedCallRefines
      (fun entry entryHeap => CompCert.V318.Concrete.Runtime.MpzTied
        (CompCert.V318.Concrete.Runtime.MpzGhost.withWord entry entryHeap) entry)
      anyZero.certified.program anyZero.certified.shapes anyZero.certified.input.directContext []
      anyZero.certified.cells value anyZero.certified.function anyZero.certified.declaration
      anyZero.certified.code :=
  anyZero.certified.refines value valueTyped

/-- Expressions with `Int` literals, as `Int.Internal.Linear.Expr`, with a derived `Inhabited`
instance whose default is the literal `0`. -/
inductive Expr where
  | num (v : Int)
  | var (i : Nat)
  deriving Inhabited

/-- The coefficient of a variable, as `Int.Internal.Linear.Poly.coeff`. -/
def coeff : Poly → Nat → Int
  | .num _, _ => 0
  | .add a x p, y => bif x == y then a else coeff p y

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean coeff

/-- `coeff` at the same claim. -/
example := @coeff.certified.refines

/-- Whether the constant tail is nonzero: it calls itself outside tail position. -/
def noneZero : Poly → Bool
  | .num k => k != 0
  | .add _ _ p => !noneZero p

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean noneZero

/-- `noneZero` at the once module claim with shaped members at the inline-closure header. -/
example := (noneZero.certified.refines : ∀ value, _ →
  EndToEnd.HeaderContractOnceShapedModuleCallRefines _ ⟨_, value⟩ _ _ _ _ _)

end CertiLean.Tactic.ContractWarmShapedTests
