/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Certify.EarlierDecision

/-!
# Tests for the leaves with self tail calls of the once shaped module route

A module with count steps and no once reads takes the once shaped module route when one of its
members calls itself in tail position, calls no other member and has the tree shape
(`ContractOnceShaped.tailLeaves`): that member is certified alone, at the table without its own
name and with its self tail calls as holes (the second alternative of the premise `callees` of
`Closing.Input.CalleeEntryReady.contractOnceShapedModuleCallRefinesTied_linked`, by
`EndToEnd.tailLeaf`), and the other members in the module. A member that passes its parameter to
the leaf claims the leaf's tree shape for it (`ContractOnceShaped.claimMembers`).

- `RT.getBoth` is certified there. Its module is `RT.getBoth`, `RT.getBoth._redArg` and
  `RT.get._redArg`, whose body cases on the tree, compares by `Nat.decLt` and calls itself in tail
  position; the module has count steps. The claim is `HeaderContractOnceShapedModuleCallRefines`
  over the three members, `RT.get._redArg` by its certificate alone.
- `RT.getLeft` is certified there too. Its member `RT.getLeft._redArg` cases on the tree, has a
  count step itself and passes a tree field of its parameter to the leaf: it is a shaped member
  with the leaf's tree shape (`Shaped.memberShape?` at `counts` and `trees`), so its shape context
  claims that field, and its body is certified in the module.
- `RT.getSelf` is certified there too. Its member `RT.getSelf._redArg` cases on the tree and
  passes its parameter itself to the leaf in the arm of a branch: it is a shaped member with the
  leaf's tree shape (`Shaped.memberShape?` at `trees`), so its parameter has that shape at the
  call.
- `Sized.get` is rejected there: it passes a field of a structure, which is no tree, to the leaf,
  and the shape context of its member claims no shape for that field (`checkModule`,
  `argumentsFit`). The counted route (`Tactic.Certify.CountedRoute`), one of the last passes, reads
  no shape and certifies it.

The functions are four examples; the route, the leaf's certificate alone, the members' tree shapes
and the claim are general (every leaf with self tail calls of every module on the route and every
member that passes its parameter or a tree field of it to the leaf).
-/

namespace CertiLean.Tactic.CertiLeanTests.OnceTailLeaf

/-- A binary tree of values with a split point at each branch. -/
inductive RT (α : Type) where
  | leaf (x : α)
  | branch (p : Nat) (l r : RT α)

/-- The value at `n`: the left subtree below the split point, the right one otherwise. -/
def RT.get {α : Type} (a : RT α) (n : Nat) : α :=
  match a with
  | .leaf x => x
  | .branch p l r => if n < p then l.get n else r.get n

/-- The values at `n` and at `m`. -/
def RT.getBoth {α : Type} (a : RT α) (n m : Nat) : α × α :=
  (a.get n, a.get m)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option maxRecDepth 100000 in
certilean RT.getBoth

/--
info: RT.getBoth.certified.refines : ∀ (value : Lean.Name → CompCert.V318.Concrete.Runtime.SourceValue),
  (∀ (entry : Lean.Name × Lean.Expr × CompCert.V318.Clight.Ident × CompCert.V318.Clight.Ident),
      entry ∈ [] → CompCert.V318.Concrete.Runtime.GeneratedValueType (value entry.fst) entry.snd.fst) →
    EndToEnd.HeaderContractOnceShapedModuleCallRefines RT.getBoth.certified.program
      { cells := List.map (fun entry => (entry.fst, entry.snd.snd)) [], value := value }
      (RT.getBoth.certified.signature.locals RT.getBoth.certified.input.declaration.name)
      (List.map EndToEnd.Closing.Input.declaration
        [RT.getBoth.certified.input,
          RT.getBoth.certified.callee.CertiLean.Tactic.CertiLeanTests.OnceTailLeaf.RT.getBoth._redArg.input,
          RT.getBoth.certified.callee.CertiLean.Tactic.CertiLeanTests.OnceTailLeaf.RT.get._redArg.input])
      RT.getBoth.certified.function RT.getBoth.certified.declaration RT.getBoth.certified.code
-/
#guard_msgs in
#check @RT.getBoth.certified.refines

/-- The value at `n` of the left subtree of a branch, the value of a leaf. -/
def RT.getLeft {α : Type} (a : RT α) (n : Nat) : α :=
  match a with
  | .leaf x => x
  | .branch _ l _ => l.get n

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option maxRecDepth 100000 in
certilean RT.getLeft

/--
info: RT.getLeft.certified.refines : ∀ (value : Lean.Name → CompCert.V318.Concrete.Runtime.SourceValue),
  (∀ (entry : Lean.Name × Lean.Expr × CompCert.V318.Clight.Ident × CompCert.V318.Clight.Ident),
      entry ∈ [] → CompCert.V318.Concrete.Runtime.GeneratedValueType (value entry.fst) entry.snd.fst) →
    EndToEnd.HeaderContractOnceShapedModuleCallRefines RT.getLeft.certified.program
      { cells := List.map (fun entry => (entry.fst, entry.snd.snd)) [], value := value }
      (RT.getLeft.certified.signature.locals RT.getLeft.certified.input.declaration.name)
      (List.map EndToEnd.Closing.Input.declaration
        [RT.getLeft.certified.input,
          RT.getLeft.certified.callee.CertiLean.Tactic.CertiLeanTests.OnceTailLeaf.RT.getLeft._redArg.input,
          RT.getLeft.certified.callee.CertiLean.Tactic.CertiLeanTests.OnceTailLeaf.RT.get._redArg.input])
      RT.getLeft.certified.function RT.getLeft.certified.declaration RT.getLeft.certified.code
-/
#guard_msgs in
#check @RT.getLeft.certified.refines

/-- The value at `n` of a branch, looked up from the branch itself, the value of a leaf. -/
def RT.getSelf {α : Type} (a : RT α) (n : Nat) : α :=
  match a with
  | .leaf x => x
  | .branch _ _ _ => a.get n

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option maxRecDepth 100000 in
certilean RT.getSelf

/--
info: RT.getSelf.certified.refines : ∀ (value : Lean.Name → CompCert.V318.Concrete.Runtime.SourceValue),
  (∀ (entry : Lean.Name × Lean.Expr × CompCert.V318.Clight.Ident × CompCert.V318.Clight.Ident),
      entry ∈ [] → CompCert.V318.Concrete.Runtime.GeneratedValueType (value entry.fst) entry.snd.fst) →
    EndToEnd.HeaderContractOnceShapedModuleCallRefines RT.getSelf.certified.program
      { cells := List.map (fun entry => (entry.fst, entry.snd.snd)) [], value := value }
      (RT.getSelf.certified.signature.locals RT.getSelf.certified.input.declaration.name)
      (List.map EndToEnd.Closing.Input.declaration
        [RT.getSelf.certified.input,
          RT.getSelf.certified.callee.CertiLean.Tactic.CertiLeanTests.OnceTailLeaf.RT.getSelf._redArg.input,
          RT.getSelf.certified.callee.CertiLean.Tactic.CertiLeanTests.OnceTailLeaf.RT.get._redArg.input])
      RT.getSelf.certified.function RT.getSelf.certified.declaration RT.getSelf.certified.code
-/
#guard_msgs in
#check @RT.getSelf.certified.refines

/-- A tree with its number of values. -/
structure Sized (α : Type) where
  size : Nat
  tree : RT α

/-- The value at `n` of the tree of `s`. -/
def Sized.get {α : Type} (s : Sized α) (n : Nat) : α :=
  s.tree.get n

/-- error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLean.Tactic.CertiLeanTests.OnceTailLeaf.Sized.get (witness hole, without node checks): let _x.17 := CertiLean.Tactic.CertiLeanTests.OnceTailLeaf.Sized.get._redArg s.15 n.16; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation; the contract module route fails: the witness hole of the member CertiLean.Tactic.CertiLeanTests.OnceTailLeaf.RT.get._redArg has holes under the contract profile with node checks: cases on a.1 : obj; the body validator takes a `cases` only on a discriminant of the type `UInt8` (`checkCases`), and a `cases` on an object is a node of the validator of bodies with object `cases` (`BodyModule.validateShaped`), which the route does not run; with the shaped validator: the call of CertiLean.Tactic.CertiLeanTests.OnceTailLeaf.RT.get._redArg in the body of CertiLean.Tactic.CertiLeanTests.OnceTailLeaf.Sized.get._redArg passes the local _uniq.12 at a parameter whose shape the signature of the module claims, and the shape context of CertiLean.Tactic.CertiLeanTests.OnceTailLeaf.Sized.get._redArg claims no shape for that local, so the shape checker (`checkModule`) rejects the call (`argumentsFit`) -/
#guard_msgs in
set_option maxRecDepth 100000 in
certilean_before_passes Sized.get

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option maxRecDepth 100000 in
certilean Sized.get

example := (Sized.get.certified.refines : EndToEnd.HeaderRouteModuleCallRefines _ _ _ _ _ _ .none false
    (asked := CertiLean.CompCert.V318.Concrete.Runtime.Contract.registry))

end CertiLean.Tactic.CertiLeanTests.OnceTailLeaf
