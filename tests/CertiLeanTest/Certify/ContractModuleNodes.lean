/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# Tests for the node checks of the contract module route

Each function below has a member whose body begins with a `cases` on an object and calls a
comparison of the contract registry: `instBEqBounds.beq`, the derived `BEq` of a structure of two
`Option Int` fields (the shape of `Lean.Omega.instBEqConstraint.beq`), whose member, a
specialization of `Option.instBEq.beq`, calls `Int.decEq`; `instDecidableEqDy`, a derived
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
- `instBEqBounds.beq` is rejected, with the first message and the reason of the retry. The member
  passes the fields of the structure, which the shape context of the caller does not claim.
- `RA.getImpl` is rejected with the first message only. Its member calls itself in tail position,
  which the shaped retry does not run.

The kernel's first check is deep, so each test raises `maxRecDepth`. The functions are three
examples; the retry and the text of the holes are general (every member of every module on the
contract module route).
-/

namespace CertiLean.Tactic.CertiLeanTests.ContractModuleNodes

/-- Two optional integer bounds, a structure with a derived `BEq`. -/
structure Bounds where
  lower : Option Int
  upper : Option Int
  deriving BEq

/-- error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLean.Tactic.CertiLeanTests.ContractModuleNodes.instBEqBounds.beq (witness value (value (value (value (hole)))), without node checks): let _x.15 := Option.instBEq.beq._at_.CertiLean.Tactic.CertiLeanTests.ContractModuleNodes.instBEqBounds.beq.spec_0 _uniq.11 _uniq.13; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation; the contract module route fails: the witness hole of the member Option.instBEq.beq._at_.CertiLean.Tactic.CertiLeanTests.ContractModuleNodes.instBEqBounds.beq.spec_0 has holes under the contract profile with node checks: cases on x.1 : tobj; the body validator takes a `cases` only on a discriminant of the type `UInt8` (`checkCases`), and a `cases` on an object is a node of the validator of bodies with object `cases` (`BodyModule.validateShaped`), which the route does not run; with the shaped validator: the call of Option.instBEq.beq._at_.CertiLean.Tactic.CertiLeanTests.ContractModuleNodes.instBEqBounds.beq.spec_0 in the body of CertiLean.Tactic.CertiLeanTests.ContractModuleNodes.instBEqBounds.beq passes the local _uniq.11 at a parameter whose shape the signature of the module claims, and the shape context of CertiLean.Tactic.CertiLeanTests.ContractModuleNodes.instBEqBounds.beq claims no shape for that local, so the shape checker (`checkModule`) rejects the call (`argumentsFit`) -/
#guard_msgs in
set_option maxRecDepth 100000 in
certilean instBEqBounds.beq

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

/-- error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLean.Tactic.CertiLeanTests.ContractModuleNodes.RA.getImpl (witness hole, without node checks): let _x.13 := CertiLean.Tactic.CertiLeanTests.ContractModuleNodes.RA.getImpl._redArg a.11 n.12; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation; the contract module route fails: the witness hole of the member CertiLean.Tactic.CertiLeanTests.ContractModuleNodes.RA.getImpl._redArg has holes under the contract profile with node checks: cases on a.1 : obj; the body validator takes a `cases` only on a discriminant of the type `UInt8` (`checkCases`), and a `cases` on an object is a node of the validator of bodies with object `cases` (`BodyModule.validateShaped`), which the route does not run -/
#guard_msgs in
set_option maxRecDepth 100000 in
certilean RA.getImpl

end CertiLean.Tactic.CertiLeanTests.ContractModuleNodes
