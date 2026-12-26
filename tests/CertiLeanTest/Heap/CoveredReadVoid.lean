/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Certify.EarlierDecision

/-!
# The covered read route at a void parameter

An action of `BaseIO` takes the world token, a parameter of the void type `lcVoid`, which the
emitter leaves out of the parameters of its C function. `eSome` below returns a constant: its body
reads the closed term `some (.ok ())` that the compiler extracts, through its once cell, and returns
it. The methods `close`, `isClosed`, `recv` and `tryRecv` of `Std.Http.Body.Empty`
(Std.Http.Data.Body.Empty) have the same shape.

certify takes `eSome` by the covered read route at owned reads (`CoveredReadRoute`), whose claim
`ReadCallRefines true` gives every closed call the outcome `CoveredCallAbove`: the counted call of
the C function from the Clight values of the arguments of the parameters that are not void
(`nonvoidEntries`). So the claim says something at a void parameter, and the check of void
parameters (`voidParameterCheck`) takes it. The claim holds for every program the route takes;
`eSome` is one example of it.

`eSel` chooses between two closed terms on a `Bool`. The claim `TaggedStaticsCountedRefines` relates
the argument values of the C function to the arguments of all of the parameters, so certify does not
take it at a void parameter (the pin of `certilean_before_passes`). The counted route certifies
`eSel` with its own claim, `HeaderRouteTablesModuleCallRefines`, from the arguments of the parameters
that are not void.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.EmitC CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLeanTest.Heap.CoveredReadVoid

/-- A structure with no field. -/
structure E where

set_option compiler.postponeCompile false in
/-- The constant `some (.ok ())` in `BaseIO`, ignoring an `E`. -/
@[inline] def eSome (_ : E) : BaseIO (Option (Except String Unit)) := pure (some (.ok ()))

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean eSome

/-- `refines` of `eSome` is the claim of the covered read route at owned reads. -/
example := (eSome.certified.refines : ∀ _, _ → ∃ signature, _ ∧ _ ∧ _ ∧
  ReadCallRefines true _ _ _ _ _ _ _ signature)

-- The declaration of `eSome` has two parameters, the last one void, and its C function one: one
-- per entry of two arguments at the parameters that are not void.
example :
    eSome.certified.declaration.params.size = 2 ∧
      (nonvoidEntries eSome.certified.declaration.params.toList [0, 1]).length =
          eSome.certified.function.parameters.length ∧
      eSome.certified.function.parameters.length = 1 := by
  decide

set_option compiler.postponeCompile false in
/-- `some (.ok ())` or `none` in `BaseIO`, by a `Bool`. -/
def eSel (b : Bool) : BaseIO (Option (Except String Unit)) :=
  if b then pure (some (.ok ())) else pure none

/--
error: certilean: S (selection): voidParameter: CertiLeanTest.Heap.CoveredReadVoid.eSel has a void parameter, and the claim CertiLean.CompCert.V318.Concrete.Runtime.TaggedStaticsCountedRefines of the counted route relates the argument values of its C function to the arguments of all of its parameters
-/
#guard_msgs (substring := true, drop warning, all) in
certilean_before_passes eSel

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean eSel
example := fun value typed => (eSel.certified.refines value typed :
  HeaderRouteTablesModuleCallRefines _ _ _ _ _ _ _ _ _ _ (asked := []))

end CertiLeanTest.Heap.CoveredReadVoid
