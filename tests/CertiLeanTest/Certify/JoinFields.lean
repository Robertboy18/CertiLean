/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import Std.Http.Protocol.H1.Writer
import CertiLeanTest.Certify.EarlierDecision

/-!
# `certilean` on a join point and an object `cases` on a field of a parameter

The Lean 4.35 compiler emits a `match` on a field of a structure parameter `x` as a read
`let y := proj[i] x` and an object `cases` on `y`. When the body also declares a join point, the
join route takes it at a shape context with field claims (`JoinFields.shapes?`): `x` has the
fields shape (`ObjectShape.fields`) at the position `i`, with the layouts of all the constructors
of the type of the `cases`, and `y` the constructor shape of those layouts. The theorems are
general, for every body that the checks of the route accept and every shape context:
`Closing.Input.JoinShapedReady.shapedCallRefines` gives `ShapedCallRefines`, and with scalar field
reads `Closing.Input.CalleeEntryReady.joinShapedReadsRefines_header` gives
`ScalarShapedCallRefines` from every caller memory with `ScalarHeapReady`. This file pins
examples:
* `pick` (a join point for `k` whose body has the `cases` on the field `phase`) is certified with
  `ShapedCallRefines`;
* `canAcceptReceiving`, the body of `Std.Http.Protocol.H1.Writer.canAcceptData` at the direction
  `.receiving` (a `cases` on field `2` of the writer and the scalar read `sproj[6, 1]` of
  `userClosedBody` before a join point), is certified with `ScalarShapedCallRefines`;
* `canAccept`, the same body at any direction, is certified on the wrapper route: the compiler
  emits a wrapper that drops the erased direction and calls the body `canAccept._redArg`, whose
  claim is that of the join route with field claims and scalar reads;
* `pickInner` branches on a field of a field. The counted route handles both that
  nested read and its wrapper `pickInnerAt`.
-/

set_option linter.unusedVariables false

namespace CertiLean.Tactic.JoinFieldsTests

open Std.Http Std.Http.Protocol.H1

/-- A phase: four constructors without fields and one with a field. -/
inductive Phase where
  | idle
  | busy (n : Nat)
  | flushing
  | closing
  | done

/-- A connection with a name, a phase and a flag. -/
structure Conn where
  name : String
  phase : Phase
  closed : Bool

/-- A connection and a tag. -/
structure Pair where
  conn : Conn
  tag : Nat

/-- `k` for the phases other than `busy` of `c`, and `1` for `busy`, where `k` is `3` or `5` by
two flags. -/
def pick (c : @& Conn) (a b : Bool) : UInt8 :=
  let k : UInt8 := if a && b then 3 else 5
  match c.phase with
  | .idle => k
  | .busy _ => 1
  | _ => k

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pick

/--
info: pick.certified.refines : CompCert.V318.Concrete.Runtime.ShapedCallRefines
  (pick.certified.input.headerProgram pick.certified.inline_closure)
  (pick.certified.input.headerRuntime pick.certified.inline_closure)
  CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims
  pick.certified.shapes pick.certified.input.function pick.certified.input.declaration pick.certified.input.code
-/
#guard_msgs in
#check @pick.certified.refines

/-- The body of `Std.Http.Protocol.H1.Writer.canAcceptData` at the direction `.receiving`. -/
def canAcceptReceiving (writer : Writer .receiving) : Bool :=
  match writer.state with
  | .waitingHeaders => true
  | .waitingForFlush => true
  | .writingBodyFixed _
  | .writingBodyChunked
  | .writingBodyClosingFrame => !writer.userClosedBody
  | _ => false

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean canAcceptReceiving

/--
info: canAcceptReceiving.certified.refines : CompCert.V318.Concrete.Runtime.ScalarShapedCallRefines
  (canAcceptReceiving.certified.input.headerProgram canAcceptReceiving.certified.inline_closure)
  (canAcceptReceiving.certified.input.headerRuntime canAcceptReceiving.certified.inline_closure)
  CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims
  canAcceptReceiving.certified.shapes (fun localId => []) [canAcceptReceiving.certified.input.declaration]
  canAcceptReceiving.certified.input.function canAcceptReceiving.certified.input.declaration
  canAcceptReceiving.certified.input.code
-/
#guard_msgs in
#check @canAcceptReceiving.certified.refines

/-- The body of `Std.Http.Protocol.H1.Writer.canAcceptData` at any direction. -/
def canAccept (writer : Writer dir) : Bool :=
  match writer.state with
  | .waitingHeaders => true
  | .waitingForFlush => true
  | .writingBodyFixed _
  | .writingBodyChunked
  | .writingBodyClosingFrame => !writer.userClosedBody
  | _ => false

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean canAccept

/--
info: canAccept.certified.refines : CompCert.V318.Concrete.Runtime.ScalarShapedCallRefines
  (canAccept.certified.input.headerProgram canAccept.certified.inline_closure)
  (canAccept.certified.input.headerRuntime canAccept.certified.inline_closure)
  CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims
  canAccept.certified.shapes canAccept.certified.claims
  [canAccept.certified.callee.CertiLean.Tactic.JoinFieldsTests.canAccept._redArg.declaration]
  canAccept.certified.function canAccept.certified.declaration canAccept.certified.code
-/
#guard_msgs in
#check @canAccept.certified.refines

/-- `pick` on the connection of a pair: the `cases` is on a field of a field. -/
def pickInner (p : @& Pair) (a b : Bool) : UInt8 :=
  let k : UInt8 := if a && b then 3 else 5
  match p.conn.phase with
  | .idle => k
  | .busy _ => 1
  | _ => k

/--
error: certilean: S (selection): callee: the validator route takes the bodies of the fragment casesLine after increments, field projections, UInt32 unboxes, partial applications and constructors: join point _jp.4 is not a let, a cases block on a byte or a return
  line: join point _jp.4 is not a let, a cases block, an inc, a dec, a scalar set, a return or unreachable
-/
#guard_msgs (drop warning, all) in
certilean_before_passes pickInner

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pickInner
example := (pickInner.certified.refines :
  EndToEnd.HeaderRouteModuleCallRefines
    { drops := false, closures := false, tags := true, scalars := false, arrays := false }
    _ _ _ _ _ .none true (asked := []))

/-- `pickInner` with an unused parameter: the compiler emits a wrapper that drops it and calls
`pickInnerAt._redArg`. -/
def pickInnerAt (unused : Nat) (p : @& Pair) (a b : Bool) : UInt8 :=
  let k : UInt8 := if a && b then 3 else 5
  match p.conn.phase with
  | .idle => k
  | .busy _ => 1
  | _ => k

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLean.Tactic.JoinFieldsTests.pickInnerAt (witness hole, without node checks): let _x.16 := CertiLean.Tactic.JoinFieldsTests.pickInnerAt._redArg p.13 a.14 b.15; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certilean_before_passes pickInnerAt

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pickInnerAt
example := (pickInnerAt.certified.refines :
  EndToEnd.HeaderRouteModuleCallRefines
    { drops := false, closures := false, tags := true, scalars := false, arrays := false }
    _ _ _ _ _ .none true (asked := []))

end CertiLean.Tactic.JoinFieldsTests
