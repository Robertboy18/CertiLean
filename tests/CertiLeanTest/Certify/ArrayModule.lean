/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.Certify.EarlierDecision
import CertiLeanTest.Certify.Verdict

/-!
# The array module route of `certilean`

A definition whose type parameter the compiler erases compiles to a wrapper that calls its
reduced-arity copy (`_redArg`), and the calls of the array externs sit in that copy. The array
route of one body does not take the wrapper: its call of the copy is a call of another function of
the C file. The array module route takes the module of the wrapper and the copy
(`ArrayModule.certify`): it certifies every member body under `BodyProfile.array` with the calls
of the members as call targets, and `refines` states `ArrayModuleCallRefines`
(`Closing.arrayMembersCallRefines`), the claim at the source model with the `Array` calls under
the calls of the module and the array tie.

`mkPair` is the literal of two elements at any element type, the body of `Array.mkArray2`: the
route certifies it. `node2` builds a constructor around the copy of `mkPair`, as
`Lean.Syntax.node2` does around the copy of `Array.mkArray2`.

A module whose copy increments a count (`inc`) passes `ContractLine.checkCounted` but not
`ContractLine.check`, and a program that defines an owned read (`Array.getInternal`, `Array.uget`)
has no plain claim: the route then certifies the bodies at `counted = true` and `refines` states
`CountedArrayModuleCallRefines` (`Closing.countedArrayMembersCallRefines`), under the counts.
`pairOf` pushes its argument twice (the copy increments it once), and `getPush` and `ugetPush`
push an element that they read from the array. A module whose copy releases an array (`dec`)
passes neither line check, and the route does not take it; the counted route certifies it
(`sizeOfPushed`).

`triple` is three copies of an element at any element type, whose copy calls `lean_mk_array`, an
owned operation: the route certifies it under the counts, and the verdict notes that the source
step of `Array.replicate` takes a heap element only at 1 to 65,537 copies.
-/

namespace CertiLeanTest.Certify.ArrayModule

/-- The array of `a` and `b`, at any element type: the wrapper `mkPair` calls `mkPair._redArg`,
whose body is `Array.emptyWithCapacity` and two calls of `Array.push`. -/
def mkPair {α : Type} (a b : α) : Array α := ((Array.emptyWithCapacity 2).push a).push b

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: array: the array module route states no total; CertiLeanTest.Certify.ArrayModule.mkPair.certified.refines holds at the source model with the `Array` calls under the calls of the module and the array tie (`EndToEnd.ArrayModuleCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
certilean? mkPair

/-- The claim of `mkPair`: the generated function refines its body at the source model with the
`Array` calls under the calls of the module of `mkPair` and `mkPair._redArg` (the declarations
`P`) and the array tie, at every ghost. -/
example : ∃ P, CertiLean.EndToEnd.ArrayModuleCallRefines mkPair.certified.program P
    mkPair.certified.function mkPair.certified.declaration mkPair.certified.code :=
  ⟨_, mkPair.certified.refines⟩

/-- A tree whose nodes hold an array. -/
inductive Tree (α : Type) where
  | leaf
  | node (n : Nat) (kids : Array α)

/-- A node with the two children `a` and `b`. -/
def node2 {α : Type} (n : Nat) (a b : α) : Tree α := .node n (mkPair a b)

/--
info: array: the array module route states no total; CertiLeanTest.Certify.ArrayModule.node2.certified.refines holds at the source model with the `Array` calls under the calls of the module and the array tie (`EndToEnd.ArrayModuleCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``node2

/-- The array of `a` twice, at any element type: the copy increments `a` once before its two
pushes. -/
def pairOf {α : Type} (a : α) : Array α := ((Array.emptyWithCapacity 2).push a).push a

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: array: the array module route states no total; CertiLeanTest.Certify.ArrayModule.pairOf.certified.refines holds at the source model with the `Array` calls under the calls of the module, the array tie and the counts (`EndToEnd.CountedArrayModuleCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
certilean? pairOf

/-- The claim of `pairOf`: the generated function refines its body at the source model with the
`Array` calls under the calls of the module of `pairOf` and `pairOf._redArg`, the array tie and
the counts, at every ghost. -/
example : ∃ P, CertiLean.EndToEnd.CountedArrayModuleCallRefines pairOf.certified.program P
    pairOf.certified.function pairOf.certified.declaration pairOf.certified.code :=
  ⟨_, pairOf.certified.refines⟩

/-- `xs` with its element at `i` pushed, at any element type: the copy reads the element with
`Array.getInternal`, which returns it incremented. -/
def getPush {α : Type} (xs : Array α) (i : Fin xs.size) : Array α := xs.push xs[i]

/--
info: array: the array module route states no total; CertiLeanTest.Certify.ArrayModule.getPush.certified.refines holds at the source model with the `Array` calls under the calls of the module, the array tie and the counts (`EndToEnd.CountedArrayModuleCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``getPush

/-- `getPush` at a `USize` index: the copy reads the element with `Array.uget`. -/
def ugetPush {α : Type} (xs : Array α) (i : USize) (h : i.toNat < xs.size) : Array α :=
  xs.push (xs.uget i h)

/--
info: array: the array module route states no total; CertiLeanTest.Certify.ArrayModule.ugetPush.certified.refines holds at the source model with the `Array` calls under the calls of the module, the array tie and the counts (`EndToEnd.CountedArrayModuleCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``ugetPush

/-- Three copies of `a`, at any element type: the wrapper `triple` calls `triple._redArg`, whose
body is the literal `3` and `Array.replicate`. -/
def triple {α : Type} (a : α) : Array α := Array.replicate 3 a

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: array: the array module route states no total; CertiLeanTest.Certify.ArrayModule.triple.certified.refines holds at the source model with the `Array` calls under the calls of the module, the array tie and the counts (`EndToEnd.CountedArrayModuleCallRefines`), whose `Array.push` steps only in place (count one, size < capacity), and `Array.replicate` steps on a heap element only at 1 to 65,537 copies
-/
#guard_msgs (drop warning, all) in
certilean? triple

/-- The claim of `triple`: the generated function refines its body at the source model with the
`Array` calls under the calls of the module of `triple` and `triple._redArg`, the array tie and
the counts, at every ghost. -/
example : ∃ P, CertiLean.EndToEnd.CountedArrayModuleCallRefines triple.certified.program P
    triple.certified.function triple.certified.declaration triple.certified.code :=
  ⟨_, triple.certified.refines⟩

/-- The size of `xs` after a push, at any element type: the copy releases the pushed array. -/
def sizeOfPushed {α : Type} (xs : Array α) (a : α) : Nat := (xs.push a).size

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Certify.ArrayModule.sizeOfPushed (witness hole, without node checks): let _x.8 := CertiLeanTest.Certify.ArrayModule.sizeOfPushed._redArg xs.6 a.7; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certilean_before_passes sizeOfPushed

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (drop warning, all) in
certilean sizeOfPushed

example := (sizeOfPushed.certified.refines :
  ∀ gives, CertiLean.EndToEnd.HeaderRouteModuleCallRefines _ _ _ _ _ _ (.tables gives))

end CertiLeanTest.Certify.ArrayModule
