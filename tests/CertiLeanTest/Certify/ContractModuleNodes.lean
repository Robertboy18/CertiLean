/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Certify.EarlierDecision

/-!
# Tests for the node checks of the contract module route

Each function below has a member whose body begins with a `cases` on an object and calls a
comparison of the contract registry: `instBEqBounds.beq`, the derived `BEq` of a structure of two
`Option Int` fields (the shape of `Lean.Omega.instBEqConstraint.beq`), whose member, a
specialization of `instBEqOption.beq`, calls `Int.decEq`; `instDecidableEqDy`, a derived
`DecidableEq` of a type with `Int` fields (the shape of `instDecidableEqDyadic`), whose member
`instDecidableEqDy.decEq` calls `Int.decEq`; and `RA.getImpl` (the shape of
`Lean.RArray.getImpl`), whose member `RA.getImpl._redArg` calls `Nat.decLt`. The witness of the
member without node checks has no hole, but the kernel's evaluation of the body validator, which
checks the nodes, rejects it. The route then takes the witness with node checks, as
`Module.memberShapedReady` does; that witness has a hole at the `cases`.

The route then retries with the shaped validator, with the constructor shapes of every parameter
that a member cases on (`Module.ShapedMember.others`):
- `instDecidableEqDy` is certified there. Its member cases on both parameters, and the module reads
  no closed term.
- `instBEqBounds.beq` is rejected there: the caller passes the fields of the structure, which its
  shape context does not claim. The decision again without the contract module route certifies it on
  the join route with calls of members (`JoinContractModule.candidate`), a body with no join point
  whose member has an object `cases` on a parameter and calls a comparison:
  `instBEqBounds.beq.certified.refines` is its `HeaderContractMemberCallRefines`.
- `RA.getImpl` is certified by the decision without the contract module route. Its member calls
  itself in tail position, which the shaped retry does not run; the wrapper route then takes the
  member by the counted self tail route of the contract scope, and the claim is
  `HeaderContractShapedModuleCallRefines` over the member.
- `RA.getOff` is rejected with the first message only. Its member calls itself at `n - p`, and
  `Nat.sub` is no function of the contract scope. The counted route (`Tactic.Certify.CountedRoute`),
  one of the last passes, certifies it, with the claim `HeaderRouteModuleCallRefines`.

The kernel's first check is deep, so each test raises `maxRecDepth`. The functions are four
examples; the retry, the wrapper route and the text of the holes are general (every member of every
module on the contract module route).
-/

namespace CertiLean.Tactic.CertiLeanTests.ContractModuleNodes

open CertiLean.CompCert.V318.Concrete.Runtime (Contract.registry Contract.NatArith.family)

/-- Two optional integer bounds, a structure with a derived `BEq`. -/
structure Bounds where
  lower : Option Int
  upper : Option Int
  deriving BEq

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option maxRecDepth 100000 in
certilean instBEqBounds.beq

/--
info: instBEqBounds.beq.certified.refines : EndToEnd.HeaderContractMemberCallRefines instBEqBounds.beq.certified.input.program
  instBEqBounds.beq.certified.member_shapes (fun localId => [])
  (List.map EndToEnd.Closing.Input.declaration
    [instBEqBounds.beq.certified.callee.instBEqOption.beq._at_.CertiLean.Tactic.CertiLeanTests.ContractModuleNodes.instBEqBounds.beq.spec_0.input])
  instBEqBounds.beq.certified.input.function instBEqBounds.beq.certified.input.declaration
  instBEqBounds.beq.certified.input.code
-/
#guard_msgs in
#check @instBEqBounds.beq.certified.refines

/-- Zero or an odd integer with an exponent, a type with a derived `DecidableEq`. -/
inductive Dy where
  | zero
  | ofOdd (n : Int) (k : Int) (hn : n % 2 = 1)
  deriving DecidableEq

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
set_option maxRecDepth 100000 in
certilean instDecidableEqDy

/-- A binary tree of values with a split point at each branch. -/
inductive RA (α : Type) where
  | leaf (x : α)
  | branch (p : Nat) (l r : RA α)

/-- The value at `n`: the left subtree below the split point, the right one otherwise. -/
def RA.getImpl {α : Type} (a : RA α) (n : Nat) : α :=
  match a with
  | .leaf x => x
  | .branch p l r => if n < p then l.getImpl n else r.getImpl n

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
set_option maxRecDepth 100000 in
certilean RA.getImpl

/--
info: RA.getImpl.certified.refines : EndToEnd.HeaderContractShapedModuleCallRefines RA.getImpl.certified.input.program
  RA.getImpl.certified.shapes
  [RA.getImpl.certified.callee.CertiLean.Tactic.CertiLeanTests.ContractModuleNodes.RA.getImpl._redArg.declaration]
  RA.getImpl.certified.function RA.getImpl.certified.declaration RA.getImpl.certified.code
-/
#guard_msgs in
#check @RA.getImpl.certified.refines

/-- The value at `n`, with the offset of the split point taken off in the right subtree. -/
def RA.getOff {α : Type} (a : RA α) (n : Nat) : α :=
  match a with
  | .leaf x => x
  | .branch p l r => if n < p then l.getOff n else r.getOff (n - p)

/-- error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLean.Tactic.CertiLeanTests.ContractModuleNodes.RA.getOff (witness hole, without node checks): let _x.14 := CertiLean.Tactic.CertiLeanTests.ContractModuleNodes.RA.getOff._redArg a.12 n.13; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation; the contract module route fails: the witness hole of the member CertiLean.Tactic.CertiLeanTests.ContractModuleNodes.RA.getOff._redArg has holes under the contract profile with node checks: cases on a.1 : obj; the body validator takes a `cases` only on a discriminant of the type `UInt8` (`checkCases`), and a `cases` on an object is a node of the validator of bodies with object `cases` (`BodyModule.validateShaped`), which the route does not run -/
#guard_msgs in
set_option maxRecDepth 100000 in
certilean_before_passes RA.getOff

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option maxRecDepth 100000 in
certilean RA.getOff

example :=
  (RA.getOff.certified.refines : EndToEnd.HeaderRouteModuleCallRefines _ _ _ _ _ _
    (asked := Contract.registry ++ Contract.NatArith.family.entries))

end CertiLean.Tactic.CertiLeanTests.ContractModuleNodes
