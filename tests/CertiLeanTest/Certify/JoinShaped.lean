/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Certify.EarlierDecision

/-!
# `certilean` on a join point whose body is a `cases` on an object parameter

`optJoin` compiles to a join point `block_4 (x_5 : u8)` whose body is `case x_1 : tobj of` on the
borrowed `Option` parameter, with no call. The theorem for this construct is general: for every
body that `Closing.joinShapedBodyCheck` accepts at a shape context that names each object
parameter's constructors, `Closing.Input.JoinShapedReady.shapedCallRefines` gives the shaped call
refinement at the inline-closure header; for every such body with call `let`s of functions of
`lean.h` with a header row and projection and unbox `let`s, whose `let`s `joinStepCheck` accepts
at the call table of the header targets,
`Closing.Input.CalleeEntryReady.joinShapedDataRefines_linked` gives it. This file
pins one example of each side of the checks:
* `optJoin` is certified on the join route with object `cases` on parameters: the candidate of the
  route (`JoinShaped.candidate?`) claims all the constructors of `Option` for `o`, the kernel
  evaluates `Closing.Input.joinShapedCheck` to `true` at that shape context
  (`optJoin.certified.ready`), and `optJoin.certified.refines` is its `ShapedCallRefines`; its typed
  claim `optJoin.certified.typed` (`TypedModuleCallRefines`) has the parameter types in place of
  the parameter shapes;
* `callJoin`, the same shape with a call `let` of `UInt64.add` (`n + 1`), a function of `lean.h`
  with a header row, is a candidate of the route with the same claims and is certified on the
  route with call `let`s: `callJoin.certified.refines` is its `ShapedCallRefines`, with the typed
  claim `callJoin.certified.typed`;
* `natJoin`, the same body on `Nat`, calls `Nat.add`, which has no header row and so no target in
  that call table; it is decided again without the routes of the inline-closure header and has the
  rejection of the callee route there (`certilean_before_passes`). The counted route, one of the
  last passes, certifies it.
-/

namespace CertiLean.Tactic.JoinShapedTests

open CertiLean.CompCert.V318.Concrete.Runtime (Contract.registry Contract.NatArith.family)

/-- `k` for `none` and `7` for `some`, where `k` is `3` or `5` by two flags. -/
def optJoin (o : @& Option Nat) (a b : Bool) : UInt8 :=
  let k : UInt8 := if a && b then 3 else 5
  match o with
  | none => k
  | some _ => 7

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean optJoin

/--
info: optJoin.certified.refines : CompCert.V318.Concrete.Runtime.ShapedCallRefines
  (optJoin.certified.input.headerProgram optJoin.certified.inline_closure)
  (optJoin.certified.input.headerRuntime optJoin.certified.inline_closure)
  CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims
  optJoin.certified.shapes optJoin.certified.input.function optJoin.certified.input.declaration
  optJoin.certified.input.code
-/
#guard_msgs in
#check @optJoin.certified.refines

example := (optJoin.certified.typed : CertiLean.CompCert.V318.Concrete.Runtime.TypedModuleCallRefines _ _ _ _ _ _ _ _ _)

open CertiLean.EndToEnd Lean Meta in
/-- Logs the claims of the candidate of the join route with object `cases` on parameters
(`JoinShaped.candidate?`) for `f` under `Config.lp64`: for each claimed parameter its type and the
constructors claimed; it throws when `f` is no candidate. -/
def candidateClaims (f : Name) : MetaM Unit := do
  let recording ← Certify.recordingFor #[f]
  let some claims ← Certify.JoinShaped.candidate? (some (evaluate Config.lp64 recording)) f
    | throwError "no claims"
  logInfo s!"claims: {claims.map fun claim => (claim.2.1, claim.2.2.map (·.name))}"

/-- info: claims: [(Option, [Option.none, Option.some])] -/
#guard_msgs in
#eval candidateClaims ``optJoin

/-- `k` for `none` and `7` for `some`, where `k` is `n + 1` (a call of `UInt64.add`) or `n` by two
flags. -/
def callJoin (o : @& Option Nat) (a b : Bool) (n : UInt64) : UInt64 :=
  let k := if a && b then n + 1 else n
  match o with
  | none => k
  | some _ => 7

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean callJoin

/--
info: callJoin.certified.refines : CompCert.V318.Concrete.Runtime.ShapedCallRefines
  (callJoin.certified.input.headerProgram callJoin.certified.inline_closure)
  (callJoin.certified.input.headerRuntime callJoin.certified.inline_closure)
  CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims
  callJoin.certified.shapes callJoin.certified.input.function callJoin.certified.input.declaration
  callJoin.certified.input.code
-/
#guard_msgs in
#check @callJoin.certified.refines

example := (callJoin.certified.typed : CertiLean.CompCert.V318.Concrete.Runtime.TypedModuleCallRefines _ _ _ _ _ _ _ _ _)

/-- info: claims: [(Option, [Option.none, Option.some])] -/
#guard_msgs in
#eval candidateClaims ``callJoin

/-- `callJoin` on `Nat`: `k` is `n + 1` (a call of `Nat.add`) or `n` by two flags. -/
def natJoin (o : @& Option Nat) (a b : Bool) (n : Nat) : Nat :=
  let k := if a && b then n + 1 else n
  match o with
  | none => k
  | some _ => 7

/--
error: certilean: S (selection): callee: the validator route takes the bodies of the fragment casesLine after increments, field projections, UInt32 unboxes, partial applications and constructors: join point _jp.5 is not a let, a cases block on a byte or a return
  line: join point _jp.5 is not a let, a cases block, an inc, a dec, a scalar set, a return or unreachable
-/
#guard_msgs (drop warning, all) in
certilean_before_passes natJoin

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean natJoin
example := (natJoin.certified.refines :
  CertiLean.EndToEnd.HeaderRouteModuleCallRefines _ _ _ _ _ _
    (asked := Contract.registry ++ Contract.NatArith.family.entries))

end CertiLean.Tactic.JoinShapedTests
