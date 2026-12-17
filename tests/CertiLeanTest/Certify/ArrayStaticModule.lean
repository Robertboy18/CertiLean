/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.Certify.Calls

/-!
# The array module route at closed statics

`Lean.Syntax.mkNameLit` and `Lean.Syntax.mkNumLit` pass the kind of their literal, a closed static
(`nameLitKind`, `numLitKind`), to `Lean.Syntax.mkLit`, whose body builds a node with the `Array`
calls. The array route of one body takes the static but not the call of `mkLit`, and the array
module route took the call but not the static. The array module route now reads the closed statics
of all members (`ArrayModule.moduleReads`), certifies every member body at them, and `refines`
states `ArrayStaticModuleCallRefines` (`Closing.arrayStaticMembersCallRefines`): the claim at the
source model with the `Array` calls under the calls of the module and the array tie, at every
value of the statics that the caller world places (`StaticValues.PlacedAt`).

`nameLit` and `numLit` are the bodies of `mkNameLit` and `mkNumLit` over a copy of `mkLit`: the
route certifies both. `kindLit` passes its kind as a parameter and reads no static: its claim stays
`ArrayModuleCallRefines`. `nameNodeOf` reads no static but calls `nameNode`, which does: the route
reads the statics of every member and certifies it at them. `twiceLit` reads a static and calls a
member whose body increments a count: the route certifies the module under the counts and states
`CountedArrayStaticModuleCallRefines`, the claim at the statics under the array tie and the
counts.
-/

namespace CertiLeanTest.Certify.ArrayStaticModule

open Lean
open CertiLeanTest.Certify.Calls (verdictOf)

/-- A node of the kind `kind` with the one atom `val` (the body of `Lean.Syntax.mkLit`). -/
def mkLit (kind : SyntaxNodeKind) (val : String) (info := SourceInfo.none) : Syntax :=
  Syntax.node SourceInfo.none kind #[Syntax.atom info val]

/-- A name literal (the body of `Lean.Syntax.mkNameLit`). -/
def nameLit (val : String) (info := SourceInfo.none) : Syntax := mkLit nameLitKind val info

/-- A number literal (the body of `Lean.Syntax.mkNumLit`). -/
def numLit (val : String) (info := SourceInfo.none) : Syntax := mkLit numLitKind val info

/-- A literal of the kind `kind`, which reads no static. -/
def kindLit (kind : SyntaxNodeKind) (val : String) : Syntax := mkLit kind val

/-- A name node with the atom `val`, which reads the static itself. -/
def nameNode (val : String) (info := SourceInfo.none) : Syntax :=
  Syntax.node SourceInfo.none nameLitKind #[Syntax.atom info val]

/-- A name node over `nameNode`: it reads no static, its member does. -/
def nameNodeOf (val : String) : Syntax := nameNode val

/-- A node of the kind `kind` with the atom of `val` twice: its body increments the atom. -/
def mkTwice (kind : SyntaxNodeKind) (val : String) : Syntax :=
  let atom := Syntax.atom SourceInfo.none val
  Syntax.node SourceInfo.none kind #[atom, atom]

/-- A name literal with the atom twice. -/
def twiceLit (val : String) : Syntax := mkTwice nameLitKind val

/--
info: array: the array module route states no total; CertiLeanTest.Certify.ArrayStaticModule.nameLit.certified.refines holds at the source model with the `Array` calls under the calls of the module and the array tie (`EndToEnd.ArrayStaticModuleCallRefines`), with the premise that the caller world places the statics CertiLeanTest.Certify.ArrayStaticModule.nameLit.certified.statics (StaticValues.PlacedAt), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``nameLit

/--
info: array: the array module route states no total; CertiLeanTest.Certify.ArrayStaticModule.numLit.certified.refines holds at the source model with the `Array` calls under the calls of the module and the array tie (`EndToEnd.ArrayStaticModuleCallRefines`), with the premise that the caller world places the statics CertiLeanTest.Certify.ArrayStaticModule.numLit.certified.statics (StaticValues.PlacedAt), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``numLit

/--
info: array: the array module route states no total; CertiLeanTest.Certify.ArrayStaticModule.kindLit.certified.refines holds at the source model with the `Array` calls under the calls of the module and the array tie (`EndToEnd.ArrayModuleCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``kindLit

/--
info: array: the array module route states no total; CertiLeanTest.Certify.ArrayStaticModule.nameNodeOf.certified.refines holds at the source model with the `Array` calls under the calls of the module and the array tie (`EndToEnd.ArrayStaticModuleCallRefines`), with the premise that the caller world places the statics CertiLeanTest.Certify.ArrayStaticModule.nameNodeOf.certified.statics (StaticValues.PlacedAt), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``nameNodeOf

/--
info: array: the array module route states no total; CertiLeanTest.Certify.ArrayStaticModule.twiceLit.certified.refines holds at the source model with the `Array` calls under the calls of the module, the array tie and the counts (`EndToEnd.CountedArrayStaticModuleCallRefines`), with the premise that the caller world places the statics CertiLeanTest.Certify.ArrayStaticModule.twiceLit.certified.statics (StaticValues.PlacedAt), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``twiceLit

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean nameLit

/-- The claim of `nameLit`: the generated function refines its body at the source model with the
`Array` calls under the calls of the module of `nameLit` and `mkLit` (the declarations `P`) and the
array tie, at every ghost and every value of its statics `nameLit.certified.statics`. -/
example : ∃ P, ∀ value, CertiLean.EndToEnd.ArrayStaticModuleCallRefines nameLit.certified.program
    nameLit.certified.input.directContext ⟨nameLit.certified.statics, value⟩ P
    nameLit.certified.function nameLit.certified.declaration nameLit.certified.code :=
  ⟨_, nameLit.certified.refines⟩

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean twiceLit

/-- The claim of `twiceLit`: the generated function refines its body at the source model with the
`Array` calls under the calls of the module of `twiceLit` and `mkTwice` (the declarations `P`), the
array tie and the counts, at every ghost and every value of its statics `twiceLit.certified.statics`. -/
example : ∃ P, ∀ value, CertiLean.EndToEnd.CountedArrayStaticModuleCallRefines
    twiceLit.certified.program twiceLit.certified.input.directContext
    ⟨twiceLit.certified.statics, value⟩ P twiceLit.certified.function twiceLit.certified.declaration
    twiceLit.certified.code :=
  ⟨_, twiceLit.certified.refines⟩

end CertiLeanTest.Certify.ArrayStaticModule
