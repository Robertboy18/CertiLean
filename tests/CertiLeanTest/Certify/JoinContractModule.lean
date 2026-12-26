/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Certify.EarlierDecision

/-!
# `certilean` on join points with calls of members of the module

A structure equality whose last field is an `Option` compiles to join points whose bodies read a
scalar field with `sproj`, call a comparison of the contract registry (`Nat.decEq`) and call the
equality of the `Option` field, another definition of the same C file, which calls no definition
of the file. The theorem for this construct is general: for every module of such members and
every body that `Closing.joinShapedCallsBodyWith` accepts with the `let` check
`Closing.Input.joinContractMembersCheck`,
`Closing.Input.CalleeEntryReady.joinContractMembersDataRefines_linked` gives the claim
`HeaderContractMemberCallRefines` at every entry world and entry heap, for the caller with the
members as callees and for each member with the earlier members it calls as callees. This file
pins examples of each side of the route:
* `cfgEq` calls `optEq`: `cfgEq.certified.refines` is its `HeaderContractMemberCallRefines`, at
  the module of `optEq`, from the shape context `cfgEq.certified.member_shapes`, which gives the
  parameters the fields shape of the `Option` field;
* `tripleEq` calls `pairEq`, which reads a scalar field and calls `optEq`: the members are
  `optEq` and `pairEq`, in that order, `pairEq`'s claim has `optEq` as its callee, and
  `pairEq`, which calls no comparison, states it at the comparison nodes of `optEq`;
* `optThenEq` has an object `cases` on its first parameter, whose arms call `Nat.decEq` and `optEq`
  and jump to one join point: its claim is the same `HeaderContractMemberCallRefines` at the module
  of `optEq`, and `optThenEq.certified.member_shapes` gives that parameter the constructor shape of
  `Option` (`JoinShaped.claims?`), the shape of the parameter of `optEq` it is passed at;
* `optOrEq` has the same object `cases` and calls, with no join point: the route takes a body with
  no join point when it or a member has an object `cases` on a parameter and one of them calls a
  comparison of the contract registry (`JoinContractModule.candidate`), and its claim is again
  `HeaderContractMemberCallRefines` at the module of `optEq`;
* `cfgBump` and `optOrBump` call `bumpOpt`, which calls `Nat.add`. The counted route
  certifies both the body with a join point and the body without one.
-/

namespace CertiLean.Tactic.JoinContractModuleTests

open CertiLean.CompCert.V318.Concrete.Runtime (Contract.registry Contract.NatArith.family)

/-- Equality of two optional numbers. -/
def optEq (a b : Option Nat) : Bool :=
  match a, b with
  | none, none => true
  | some x, some y => x == y
  | _, _ => false

/-- A configuration with one scalar field, one number and one optional number. -/
structure Cfg where
  flag : Bool
  size : Nat
  limit : Option Nat

/-- Field-wise equality of two configurations, through `optEq` on the optional field. -/
def cfgEq (a b : Cfg) : Bool :=
  a.flag == b.flag && a.size == b.size && optEq a.limit b.limit

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean cfgEq

/--
info: cfgEq.certified.refines : EndToEnd.HeaderContractMemberCallRefines cfgEq.certified.input.program
  cfgEq.certified.member_shapes (fun localId => [])
  (List.map EndToEnd.Closing.Input.declaration
    [cfgEq.certified.callee.CertiLean.Tactic.JoinContractModuleTests.optEq.input])
  cfgEq.certified.input.function cfgEq.certified.input.declaration cfgEq.certified.input.code
-/
#guard_msgs in
#check @cfgEq.certified.refines

/-- A pair of a scalar field and an optional number. -/
structure Pair where
  flag : Bool
  limit : Option Nat

/-- Field-wise equality of two pairs, through `optEq` on the optional field. -/
def pairEq (a b : Pair) : Bool :=
  a.flag == b.flag && optEq a.limit b.limit

/-- Equality of two flags, two numbers and two pairs, through `pairEq`. -/
def tripleEq (a b : Pair) (n m : Nat) (f g : Bool) : Bool :=
  f == g && n == m && pairEq a b

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean tripleEq

/--
info: tripleEq.certified.refines : EndToEnd.HeaderContractMemberCallRefines tripleEq.certified.input.program
  tripleEq.certified.member_shapes (fun localId => [])
  (List.map EndToEnd.Closing.Input.declaration
    [tripleEq.certified.callee.CertiLean.Tactic.JoinContractModuleTests.optEq.input,
      tripleEq.certified.callee.CertiLean.Tactic.JoinContractModuleTests.pairEq.input])
  tripleEq.certified.input.function tripleEq.certified.input.declaration tripleEq.certified.input.code
-/
#guard_msgs in
#check @tripleEq.certified.refines

/-- Whether the two numbers are equal, and, when the first optional number is not `none`, whether
the two optional numbers are equal: the result of an object `cases` that both arms pass to one
join point. -/
def optThenEq (a b : Option Nat) (n m : Nat) : Bool :=
  let c := match a with
    | none => n == m
    | some _ => optEq a b
  c && n == m

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean optThenEq

/--
info: optThenEq.certified.refines : EndToEnd.HeaderContractMemberCallRefines optThenEq.certified.input.program
  optThenEq.certified.member_shapes (fun localId => [])
  (List.map EndToEnd.Closing.Input.declaration
    [optThenEq.certified.callee.CertiLean.Tactic.JoinContractModuleTests.optEq.input])
  optThenEq.certified.input.function optThenEq.certified.input.declaration optThenEq.certified.input.code
-/
#guard_msgs in
#check @optThenEq.certified.refines

/-- Whether the two numbers are equal, and, when the first optional number is not `none`, whether
the two optional numbers are equal: an object `cases` on a parameter whose arms return, with no
join point. -/
def optOrEq (a b : Option Nat) (n m : Nat) : Bool :=
  match a with
  | none => n == m
  | some _ => n == m && optEq a b

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean optOrEq

/--
info: optOrEq.certified.refines : EndToEnd.HeaderContractMemberCallRefines optOrEq.certified.input.program
  optOrEq.certified.member_shapes (fun localId => [])
  (List.map EndToEnd.Closing.Input.declaration
    [optOrEq.certified.callee.CertiLean.Tactic.JoinContractModuleTests.optEq.input])
  optOrEq.certified.input.function optOrEq.certified.input.declaration optOrEq.certified.input.code
-/
#guard_msgs in
#check @optOrEq.certified.refines

/-- Whether the successor of the first optional number is the second. -/
def bumpOpt (a b : Option Nat) : Bool :=
  match a, b with
  | some x, some y => x + 1 == y
  | _, _ => false

/-- Field-wise comparison of two configurations, through `bumpOpt` on the optional field. -/
def cfgBump (a b : Cfg) : Bool :=
  a.flag == b.flag && a.size == b.size && bumpOpt a.limit b.limit

/--
error: certilean: S (selection): callee: the validator route takes the bodies of the fragment casesLine after increments, field projections, UInt32 unboxes, partial applications and constructors: let flag.12 := sproj[2, 0] a.10 is not an erased value, a small natural literal or a scalar literal
  line: join point _jp.18 is not a let, a cases block, an inc, a dec, a scalar set, a return or unreachable
-/
#guard_msgs (drop warning, all) in
certilean_before_passes cfgBump

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean cfgBump
example := (cfgBump.certified.refines :
  EndToEnd.HeaderRouteModuleCallRefines
    { drops := true, closures := false, tags := true, scalars := true, arrays := false }
    _ _ _ _ _ .none true (asked := Contract.registry ++ Contract.NatArith.family.entries))

/-- Whether the two numbers are equal, and, when the first optional number is not `none`, whether
the successor of it is the second: an object `cases` on a parameter with no join point, whose
member `bumpOpt` calls `Nat.add`. -/
def optOrBump (a b : Option Nat) (n m : Nat) : Bool :=
  match a with
  | none => n == m
  | some _ => n == m && bumpOpt a b

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLean.Tactic.JoinContractModuleTests.optOrBump (witness hole): cases on a.10 : tobj; the holes call `Nat.decEq`, comparisons of the contract registry (`CallResultType.contractNames`): the lowered unit defines `lean_nat_dec_eq` (`ToClight.natCompareBodies`), but it has a call run only under the memory-reading invariant (`MpzTied`, `ClightCallRunAt`), and the contract route of the validator takes only bodies that pass `ContractLine.check` (lets of erased values, projections, literals other than strings and `Nat` literals at or above `2 ^ 63`, full applications of names that no declaration of the module has, constructors and the boxes of `UInt8`, `UInt16` and `UInt32`; persistent increments, byte cases lowered to an `if` or a `switch`, `return`s and `unreachable`s) or, in a body without a header comparison, cell read, `Nat` to `Int` call or `Int` arithmetic node, `ContractLine.checkCounted` (the same with increments of any count and scalar setters), which this body does not; the search with node checks leaves a hole at each of them or above it; the residual CertiLean.Tactic.JoinContractModuleTests.optOrBump.certified.residual is open: ∀ (hole : Lean.Compiler.LCNF.Code Lean.Compiler.LCNF.Purity.impure), hole ∈ optOrBump.certified.holes → CompCert.V318.Concrete.Runtime.CalleeBodyReady optOrBump.certified.input.programCertificate optOrBump.certified.program (EndToEnd.dispatcher optOrBump.certified.program) EndToEnd.dispatcherIds [optOrBump.certified.declaration] (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [optOrBump.certified.declaration])) optOrBump.certified.input.functions (optOrBump.certified.ready.callee optOrBump.certified.program (EndToEnd.dispatcher optOrBump.certified.program)) hole; the contract module route fails: the witness hole of the member CertiLean.Tactic.JoinContractModuleTests.optOrBump has holes under the contract profile with node checks: cases on a.10 : tobj; the body validator takes a `cases` only on a discriminant of the type `UInt8` (`checkCases`), and a `cases` on an object is a node of the validator of bodies with object `cases` (`BodyModule.validateShaped`), which the route does not run
-/
#guard_msgs (drop warning, all) in
certilean_before_passes optOrBump

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean optOrBump
example := (optOrBump.certified.refines :
  EndToEnd.HeaderRouteModuleCallRefines
    { drops := true, closures := false, tags := true, scalars := false, arrays := false }
    _ _ _ _ _ .none true (asked := Contract.registry ++ Contract.NatArith.family.entries))

end CertiLean.Tactic.JoinContractModuleTests
