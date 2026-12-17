/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.Certify.Calls

/-!
# The array route at header rows

A body that calls an operation of the `Array` table and a `lean.h` function of the header rows
(`lean_usize_add`, `lean_usize_dec_lt`) is certified by the array route over the function map
linked with the header rows (`Closing.Input.linkedFunctions`):
`Closing.Input.CalleeEntryReady.arrayCallRefines_linked` states `ArrayCallRefines` from
`body_ready` over that map, with the kernel's check that the links name no operation of the table.
Before, the array route took no body with header rows, and both bodies below stopped at the open
residual of the body validator (`G (residual)`, hole `let _x.2 := Array.usize ◾ xs.1`).

* `sizeSucc` is `xs.usize + 1` (`Array.usize`, then `lean_usize_add`);
* `sizeLt` is `xs.usize < 5` (`Array.usize`, then `lean_usize_dec_lt`);
* `bytesSucc` is `b.usize + 1` on a `ByteArray`: `ByteArray.usize` is no operation of the table,
  and the body keeps its rejection.

The array module route (`ArrayModule.certify`) takes header rows the same way: its function map
is `Closing.moduleLinkedFunctions` of the members and the links, and the members claims
(`Closing.arrayMembersCallRunAt` and its three variants) hold over every such linked map. Before,
the route took no module with header rows, and the first two bodies below stopped at the call
of their reduced-arity copy (`G (residual)`, as `bytesSuccOf` still does).

* `usizeSuccOf` is `sizeSucc` at any element type: the wrapper calls `usizeSuccOf._redArg`, whose
  body is `Array.usize` and `lean_usize_add`;
* `usizeLtOf` is `sizeLt` at any element type, the same with `lean_usize_dec_lt`;
* `bytesSuccOf` is `bytesSucc` with an argument of any type: its copy calls `ByteArray.usize`, and
  the body keeps its rejection.

The array module route takes members with a self call in tail position on its counted route: the
loop of `Array.map` (`Array.mapMUnsafe.map`) jumps back to its start, and its body is certified at
`tails = true` with a hole at that call (`Closing.countedArraySelfTailMembersCallRunAt`). Before,
the route stopped at that call (the search's `call` node of the current function).

* `vals` maps the second component over an array of pairs: its loop is such a member, at the
  inline-closure header (it projects the pair).
* `keysOf` is the same loop at any element type (the wrapper calls the reduced-arity copy), and
  `strip` drops the proofs of an array of subtypes (the loop of `Array.unattach`), on the counted
  route without the header.

Each is one example; the theorems hold for every body the route takes.
-/

namespace CertiLeanTest.Certify.ArrayLinked

open CertiLeanTest.Certify.Calls (verdictOf)

/-- The size of `xs` as a `USize`, plus one. -/
def sizeSucc (xs : Array Nat) : USize := xs.usize + 1

/-- Whether `xs` has fewer than five elements, compared as `USize`. -/
def sizeLt (xs : Array Nat) : Bool := xs.usize < 5

/-- The size of the byte array `b` as a `USize`, plus one. -/
def bytesSucc (b : ByteArray) : USize := b.usize + 1

/--
info: array: the array route states no total; CertiLeanTest.Certify.ArrayLinked.sizeSucc.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``sizeSucc

/--
info: array: the array route states no total; CertiLeanTest.Certify.ArrayLinked.sizeLt.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``sizeLt

/--
info: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Certify.ArrayLinked.bytesSucc (witness hole, without node checks): let _x.2 := ByteArray.usize b.1; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``bytesSucc

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean sizeSucc

/--
info: sizeSucc.certified.refines : CertiLean.EndToEnd.ArrayCallRefines sizeSucc.certified.program sizeSucc.certified.function
  sizeSucc.certified.declaration sizeSucc.certified.code
-/
#guard_msgs in
#check @sizeSucc.certified.refines

/--
info: 'CertiLeanTest.Certify.ArrayLinked.sizeSucc.certified.refines' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sizeSucc.certified.refines

/-- `sizeSucc` at any element type: the wrapper calls the reduced-arity copy, which calls
`Array.usize` and `lean_usize_add`. -/
def usizeSuccOf {α : Type} (xs : Array α) : USize := xs.usize + 1

/-- `sizeLt` at any element type: the copy calls `Array.usize` and `lean_usize_dec_lt`. -/
def usizeLtOf {α : Type} (xs : Array α) : Bool := xs.usize < 5

/-- `bytesSucc` with an argument of any type: the copy calls `ByteArray.usize`. -/
def bytesSuccOf {α : Type} (_a : α) (b : ByteArray) : USize := b.usize + 1

/--
info: array: the array module route states no total; CertiLeanTest.Certify.ArrayLinked.usizeSuccOf.certified.refines holds at the source model with the `Array` calls under the calls of the module and the array tie (`EndToEnd.ArrayModuleCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``usizeSuccOf

/--
info: array: the array module route states no total; CertiLeanTest.Certify.ArrayLinked.usizeLtOf.certified.refines holds at the source model with the `Array` calls under the calls of the module and the array tie (`EndToEnd.ArrayModuleCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``usizeLtOf

/--
info: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Certify.ArrayLinked.bytesSuccOf (witness hole, without node checks): let _x.8 := CertiLeanTest.Certify.ArrayLinked.bytesSuccOf._redArg b.7; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``bytesSuccOf

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean usizeSuccOf

/-- The claim of `usizeSuccOf`: the generated function refines its body at the source model with
the `Array` calls under the calls of the module of `usizeSuccOf` and `usizeSuccOf._redArg` (the
declarations `P`) and the array tie, at every ghost. -/
example : ∃ P, CertiLean.EndToEnd.ArrayModuleCallRefines usizeSuccOf.certified.program P
    usizeSuccOf.certified.function usizeSuccOf.certified.declaration usizeSuccOf.certified.code :=
  ⟨_, usizeSuccOf.certified.refines⟩

/--
info: 'CertiLeanTest.Certify.ArrayLinked.usizeSuccOf.certified.refines' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms usizeSuccOf.certified.refines

/-- The second components of the pairs of `xs`. -/
def vals (xs : Array (Nat × Nat)) : Array Nat := xs.map (·.2)

/--
info: array: the array module route at the inline-closure header states no total; CertiLeanTest.Certify.ArrayLinked.vals.certified.refines holds at the source model with the `Array` calls under the calls of the module, the array tie and the counts (`EndToEnd.HeaderCountedArrayModuleCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``vals

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean vals

/-- The claim of `vals`: the generated function refines its body at the source model with the
`Array` calls under the calls of the module of `vals` and its loop (the declarations `P`), the
array tie and the counts, at every ghost. -/
example : ∃ P, CertiLean.EndToEnd.HeaderCountedArrayModuleCallRefines vals.certified.program P
    vals.certified.function vals.certified.declaration vals.certified.code :=
  ⟨_, vals.certified.refines⟩

/--
info: 'CertiLeanTest.Certify.ArrayLinked.vals.certified.refines' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms vals.certified.refines

/-- The first components of the pairs of `xs`, at any type of first component. -/
def keysOf {α : Type} (xs : Array (α × Nat)) : Array α := xs.map (·.1)

/--
info: array: the array module route at the inline-closure header states no total; CertiLeanTest.Certify.ArrayLinked.keysOf.certified.refines holds at the source model with the `Array` calls under the calls of the module, the array tie and the counts (`EndToEnd.HeaderCountedArrayModuleCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``keysOf

/-- The values of an array of subtypes, without their proofs. -/
def strip {p : Nat → Prop} (xs : Array {x // p x}) : Array Nat := xs.map (·.1)

/--
info: array: the array module route states no total; CertiLeanTest.Certify.ArrayLinked.strip.certified.refines holds at the source model with the `Array` calls under the calls of the module, the array tie and the counts (`EndToEnd.CountedArrayModuleCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``strip

end CertiLeanTest.Certify.ArrayLinked
