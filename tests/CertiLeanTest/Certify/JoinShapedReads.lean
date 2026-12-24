/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Certify.EarlierDecision

/-!
# `certilean` on a join point and an object `cases` on a parameter with field reads

Each body below declares a join point for `k` and then a `cases` on the borrowed `Option`
parameter `o`, whose `some` arm projects the structure and reads one of its scalar fields (a
scalar field read `sproj` or a `usize` field read `uproj`). The theorem for this construct is
general: for every body whose `let`s `joinStepCheck` at the call table of the header targets or
`ScalarPrefix.readCheck` accepts, and every shape context that names each object parameter's
constructors, `Closing.Input.CalleeEntryReady.joinShapedReadsRefines_header` gives the shaped
call refinement from every caller memory with `ScalarHeapReady` at the inline-closure header.
This file pins examples:
* `scalarJoin` (a `UInt32` field of a structure with a `UInt8` field) and `usizeJoin` (a `USize`
  field of a structure with an object field) are certified; `scalarJoin.certified.refines` is its
  `ScalarShapedCallRefines`;
* `wideRead` (a `UInt64` field, unboxed from an `Option UInt64` after the read) needs the
  counted heap unbox. Check the earlier rejection and the certified call.
-/

set_option linter.unusedVariables false

namespace CertiLean.Tactic.JoinShapedReadsTests

/-- A structure with a `UInt32` and a `UInt8` field, both in its scalar area. -/
structure Pt where
  a : UInt32
  b : UInt8

/-- A structure with a `USize` field and an object field. -/
structure Sz where
  n : USize
  o : Option Nat

/-- `k` for `none` and the field `a` for `some`, where `k` is `3` or `5` by two flags. -/
def scalarJoin (o : @& Option Pt) (a b : Bool) : UInt32 :=
  let k : UInt32 := if a && b then 3 else 5
  match o with
  | none => k
  | some p => p.a

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean scalarJoin

/--
info: scalarJoin.certified.refines : CompCert.V318.Concrete.Runtime.ScalarShapedCallRefines
  (scalarJoin.certified.input.headerProgram scalarJoin.certified.inline_closure)
  (scalarJoin.certified.input.headerRuntime scalarJoin.certified.inline_closure)
  CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims
  scalarJoin.certified.shapes (fun localId => []) [scalarJoin.certified.input.declaration]
  scalarJoin.certified.input.function scalarJoin.certified.input.declaration scalarJoin.certified.input.code
-/
#guard_msgs in
#check @scalarJoin.certified.refines

/-- `k` for `none` and the field `n` for `some`, where `k` is `3` or `5` by two flags. -/
def usizeJoin (o : @& Option Sz) (a b : Bool) : USize :=
  let k : USize := if a && b then 3 else 5
  match o with
  | none => k
  | some p => p.n

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean usizeJoin

/-- `k` for `none` and the field `a` plus the `UInt64` of `w` for `some`. -/
def wideRead (o : @& Option Pt) (w : @& Option UInt64) (a b : Bool) : UInt64 :=
  let k : UInt64 := if a && b then 3 else 5
  match o, w with
  | some p, some x => p.a.toUInt64 + x
  | _, _ => k

/--
error: certilean: S (selection): callee: the validator route takes the bodies of the fragment casesLine after increments, field projections, UInt32 unboxes, partial applications and constructors: join point _jp.5 is not a let, a cases block on a byte or a return
  line: join point _jp.5 is not a let, a cases block, an inc, a dec, a scalar set, a return or unreachable
-/
#guard_msgs (drop warning, all) in
certilean_before_passes wideRead

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean wideRead

end CertiLean.Tactic.JoinShapedReadsTests
