/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Certify.EarlierDecision

/-!
# `cases` on fields of a structure parameter, with comparisons of the contract registry

`Span.exact` reads both fields of its structure parameter, makes a `cases` on each (an `Option`),
and compares the two payloads by `Nat.decEq`, a comparison of the contract registry
(`CallResultType.contractNames`). The `cases` are on read fields, not on a parameter, so the
contract route needs a shape for the parameter that names the constructors of its fields: the
route gives the parameter the shape `ObjectShape.fields` (each read position with the constructors
of its type) and each read field the tree shape of those constructors. `f.certified.refines` is
`EndToEnd.HeaderContractShapedCallRefines`, from
`Closing.Input.CalleeEntryReady.headerContractShapedCallRefines_linked`, which holds for every
program and every shape context; `Span.exact` is one example. `Constraint.isImpossible` and
`Constraint.isExact` make the same `cases` on fields of type `Option Int` and compare by
`Int.decLt` and `Int.decEq`; the same claim holds.

`Span.width` subtracts by `Nat.sub`. `Span.both` makes no call at all. The counted route
takes the field reads in both functions without a comparison from the contract registry.
-/

namespace CertiLeanTest.Certify.ContractFields

open CertiLean.CompCert.V318.Concrete.Runtime (Contract.registry Contract.NatArith.family)

/-- An interval with optional bounds. -/
structure Span where
  lo : Option Nat
  hi : Option Nat

/-- Whether both bounds are present and equal: `cases` on both fields and a call of `Nat.decEq`. -/
def Span.exact : Span → Bool
  | ⟨some x, some y⟩ => x == y
  | _ => false

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Span.exact

example := (Span.exact.certified.refines : CertiLean.EndToEnd.HeaderContractShapedCallRefines _ _ _ _ _)

/-- A pair of optional integer bounds. -/
structure Constraint where
  lowerBound : Option Int
  upperBound : Option Int

/-- Whether the upper bound is below the lower bound: a call of `Int.decLt`. -/
def Constraint.isImpossible : Constraint → Bool
  | ⟨some x, some y⟩ => y < x
  | _ => false

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Constraint.isImpossible

example := (Constraint.isImpossible.certified.refines : CertiLean.EndToEnd.HeaderContractShapedCallRefines _ _ _ _ _)

/-- Whether both bounds are present and equal: a call of `Int.decEq`. -/
def Constraint.isExact : Constraint → Bool
  | ⟨some x, some y⟩ => x = y
  | _ => false

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Constraint.isExact

example := (Constraint.isExact.certified.refines : CertiLean.EndToEnd.HeaderContractShapedCallRefines _ _ _ _ _)

/-- The distance between the bounds: a call of `Nat.sub`, no comparison of the contract
registry. -/
def Span.width : Span → Nat
  | ⟨some x, some y⟩ => y - x
  | _ => 0

/-- error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Certify.ContractFields.Span.width (witness hole): let lo.2 := proj[0] x.1; the search has no case for this node, and the search with node checks leaves a hole at it or above it; the residual CertiLeanTest.Certify.ContractFields.Span.width.certified.residual is open: ∀ (hole : Lean.Compiler.LCNF.Code Lean.Compiler.LCNF.Purity.impure), hole ∈ Span.width.certified.holes → CertiLean.CompCert.V318.Concrete.Runtime.CalleeBodyReady Span.width.certified.input.programCertificate Span.width.certified.program (CertiLean.EndToEnd.dispatcher Span.width.certified.program) CertiLean.EndToEnd.dispatcherIds [Span.width.certified.declaration] (CertiLean.Source.Model.prims.withPartialApply (CertiLean.GlobalInfo.ofDecls [Span.width.certified.declaration])) Span.width.certified.input.functions (Span.width.certified.ready.callee Span.width.certified.program (CertiLean.EndToEnd.dispatcher Span.width.certified.program)) hole -/
#guard_msgs (drop warning, all) in
certilean_before_passes Span.width

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Span.width
example := (Span.width.certified.refines :
  CertiLean.EndToEnd.HeaderRouteModuleCallRefines
    { drops := false, closures := false, tags := true, scalars := false, arrays := false }
    _ _ _ _ _ .none true (asked := Contract.registry ++ Contract.NatArith.family.entries))

/-- Whether both bounds are present: no call. -/
def Span.both : Span → Bool
  | ⟨some _, some _⟩ => true
  | _ => false

/-- error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Certify.ContractFields.Span.both (witness hole): let lo.2 := proj[0] x.1; the residual CertiLeanTest.Certify.ContractFields.Span.both.certified.residual is open: ∀ (hole : Lean.Compiler.LCNF.Code Lean.Compiler.LCNF.Purity.impure), hole ∈ Span.both.certified.holes → CertiLean.CompCert.V318.Concrete.Runtime.CalleeBodyReady Span.both.certified.input.programCertificate Span.both.certified.program (CertiLean.EndToEnd.dispatcher Span.both.certified.program) CertiLean.EndToEnd.dispatcherIds [Span.both.certified.declaration] (CertiLean.Source.Model.prims.withPartialApply (CertiLean.GlobalInfo.ofDecls [Span.both.certified.declaration])) Span.both.certified.input.functions (Span.both.certified.ready.callee Span.both.certified.program (CertiLean.EndToEnd.dispatcher Span.both.certified.program)) hole -/
#guard_msgs (drop warning, all) in
certilean_before_passes Span.both

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Span.both

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms Span.both.certified.refines Span.both.certified.total
example := (Span.both.certified.refines :
  CertiLean.EndToEnd.HeaderRouteModuleCallRefines
    { drops := false, closures := false, tags := true, scalars := false, arrays := false }
    _ _ _ _ _ .none true (asked := []))

end CertiLeanTest.Certify.ContractFields
