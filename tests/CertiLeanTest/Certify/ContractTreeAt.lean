/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify

/-!
# Derived equalities of trees whose constructors hold a `Nat` where others hold a subtree

`instBEqE.beq` is the derived `BEq` of a tree with a `Nat` leaf and a binary node, of the form of
`Lean.Data.AC.Expr`: it has an object `cases` on each parameter, compares the leaves by `Nat.decEq`,
a comparison of the contract registry (`CallResultType.contractNames`), calls itself on the left
subtrees outside tail position and on the right subtrees in tail position. The leaf holds a `Nat`
at the position where the node holds its left subtree, so the tree shape has no recursive
position there, and the shaped route gives the first parameter the shape `ObjectShape.treeAt`, with
the positions of each constructor (`Shaped.Candidate.treeEntries`). The contract route at the
inline-closure header (`Tactic.Certify.ContractShaped`) gives that shape to the second parameter
too, and to the subtrees read out of it (`Module.treeAtLocals`), when the shape checker accepts the
declaration with it there, so that the call outside tail position has shaped arguments:
`f.certified.refines` is `EndToEnd.HeaderContractShapedCallRefines`, from
`Closing.Input.CalleeEntryReady.headerContractShapedCallRefines_member`, which holds for every
program; `instBEqE.beq` is one example. `instBEqL.beq`, of the form of
`Nat.Internal.Linear.Expr`, has five constructors with a `Nat` and a subtree at both positions in
either order, and the same claim holds.
-/

namespace CertiLeanTest.Certify.ContractTreeAt

/-- A tree with a `Nat` leaf and a binary node. -/
inductive E where
  | var (x : Nat)
  | op (lhs rhs : E)
  deriving BEq

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean instBEqE.beq

example :=
  (instBEqE.beq.certified.refines : CertiLean.EndToEnd.HeaderContractShapedCallRefines _ _ _ _ _)

/-- A linear expression over `Nat`: a `Nat` and a subtree at the first two positions, in either
order. -/
inductive L where
  | num (v : Nat)
  | var (i : Nat)
  | add (a b : L)
  | mulL (k : Nat) (a : L)
  | mulR (a : L) (k : Nat)
  deriving BEq

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean instBEqL.beq

example :=
  (instBEqL.beq.certified.refines : CertiLean.EndToEnd.HeaderContractShapedCallRefines _ _ _ _ _)

end CertiLeanTest.Certify.ContractTreeAt
