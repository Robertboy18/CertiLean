/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Certify.EarlierDecision

/-!
# `certilean` on a join point and an object `cases` on a parameter with field `let`s

Each body below declares a join point for `k` and then a `cases` on the borrowed or owned `Option`
parameter `o`, whose `some` arm reads the field of `o` (a projection `let`, then an unbox `let`).
The theorem for this construct is general: for every body that `joinStepCheck` accepts at the call
table of the header targets (call `let`s of functions of `lean.h` with a header row, projection
`let`s at object types and unbox `let`s at `UInt8`, `UInt16` and `UInt32`) and every shape context
that names each object parameter's constructors,
`Closing.Input.CalleeEntryReady.joinShapedDataRefines_linked` gives the shaped call refinement at
the inline-closure header. The selection sends such a body to that route also when it has no call
`let` (`Verdict.joinShapedCalls`), and keeps it out of the join route with projections at the
inline-closure header, whose check takes no object `cases`. This file pins examples of each side:
* `fieldJoin` (a `UInt32` field widened to `UInt64`, beside a call `let` of `UInt64.add`),
  `fieldOnly` (a `UInt32` field and no call), `byteJoin` (a `UInt8` field added to `k`) and
  `ownedJoin` (`fieldOnly` on an owned parameter) are certified; `fieldJoin.certified.refines` is its
  `ShapedCallRefines`;
* `wideJoin` needs a heap unbox at `UInt64`. Check the rejection of the earlier routes and the
  counted certificate.
-/

namespace CertiLean.Tactic.JoinShapedFieldsTests

/-- `k` for `none` and the field widened to `UInt64` for `some`, where `k` is `n + 1` (a call of
`UInt64.add`) or `n` by two flags. -/
def fieldJoin (o : @& Option UInt32) (a b : Bool) (n : UInt64) : UInt64 :=
  let k := if a && b then n + 1 else n
  match o with
  | none => k
  | some y => y.toUInt64

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean fieldJoin

/--
info: fieldJoin.certified.refines : CompCert.V318.Concrete.Runtime.ShapedCallRefines
  (fieldJoin.certified.input.headerProgram fieldJoin.certified.inline_closure)
  (fieldJoin.certified.input.headerRuntime fieldJoin.certified.inline_closure)
  CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims
  fieldJoin.certified.shapes fieldJoin.certified.input.function fieldJoin.certified.input.declaration
  fieldJoin.certified.input.code
-/
#guard_msgs in
#check @fieldJoin.certified.refines

/-- `k` for `none` and the field for `some`, where `k` is `3` or `5` by two flags. -/
def fieldOnly (o : @& Option UInt32) (a b : Bool) : UInt32 :=
  let k : UInt32 := if a && b then 3 else 5
  match o with
  | none => k
  | some y => y

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean fieldOnly

/-- `k` for `none` and the field plus `k` for `some`, where `k` is `3` or `5` by two flags. -/
def byteJoin (o : @& Option UInt8) (a b : Bool) : UInt8 :=
  let k : UInt8 := if a && b then 3 else 5
  match o with
  | none => k
  | some y => y + k

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean byteJoin

/-- `fieldOnly` on an owned parameter. -/
def ownedJoin (o : Option UInt32) (a b : Bool) : UInt32 :=
  let k : UInt32 := if a && b then 3 else 5
  match o with
  | none => k
  | some y => y

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean ownedJoin

/-- `fieldOnly` at `UInt64`. -/
def wideJoin (o : @& Option UInt64) (a b : Bool) : UInt64 :=
  let k : UInt64 := if a && b then 3 else 5
  match o with
  | none => k
  | some y => y

/--
error: certilean: S (selection): callee: the validator route takes the bodies of the fragment casesLine after increments, field projections, UInt32 unboxes, partial applications and constructors: join point _jp.4 is not a let, a cases block on a byte or a return
  line: join point _jp.4 is not a let, a cases block, an inc, a dec, a scalar set, a return or unreachable
-/
#guard_msgs (drop warning, all) in
certilean_before_passes wideJoin

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean wideJoin

end CertiLean.Tactic.JoinShapedFieldsTests
