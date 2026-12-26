/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.Certify.EarlierDecision
import CertiLeanTest.Certify.Verdict

/-!
# `Array.push` on a shared array

In the array route the source step of `Array.push` (`Source.Claim.ArrayOp.Step`) is the branch of
`lean_array_push` that writes in place: an exclusive array (count one) with a free slot. A push on a
shared array, which the C runtime copies, has no source step there, so a claim of that route says
nothing about the runs that reach one. In the counted route a push on an array with any number of
references has a source step (`CertiLeanTest.Certify.CountedTables`).

`pushObj` pushes on its owned argument, and certify states its claim. `sharedLocal` increments the
array that it pushed before it pushes on it again. The array route takes the body, and its claim
holds for the in-place branch only.

`pushShared` returns its argument next to the pushed array, so the body increments the parameter
before the push (`inc xs; let ys := Array.push xs 1`). The body validator has no case for that
increment (`certilean_before_passes`). The counted route certifies the body, and its claim covers
the copy that the push makes, since the array has two references there.
-/

namespace CertiLeanTest.Certify.ArrayPushShared

/-- An owned array with one value pushed. -/
def pushObj (xs : Array String) (s : String) : Array String := xs.push s

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pushObj

/-- The array with `1` and `2` pushed, next to the array with `1` pushed. -/
def sharedLocal (xs : Array Nat) : Array Nat × Array Nat :=
  let ys := xs.push 1
  (ys.push 2, ys)

/--
info: array: the array route states no total; CertiLeanTest.Certify.ArrayPushShared.sharedLocal.certified.refines holds at the source model with the `Array` calls under the array tie and the counts (`EndToEnd.CountedArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``sharedLocal

/-- The array with `1` pushed, next to the array itself. -/
def pushShared (xs : Array Nat) : Array Nat × Array Nat := (xs.push 1, xs)

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Certify.ArrayPushShared.pushShared (witness value (hole)): inc xs.1; the search has no case for this node, and the search with node checks leaves a hole at it or above it; the residual CertiLeanTest.Certify.ArrayPushShared.pushShared.certified.residual is open: ∀ (hole : Lean.Compiler.LCNF.Code Lean.Compiler.LCNF.Purity.impure), hole ∈ pushShared.certified.holes → CertiLean.CompCert.V318.Concrete.Runtime.CalleeBodyReady pushShared.certified.input.programCertificate pushShared.certified.program (CertiLean.EndToEnd.dispatcher pushShared.certified.program) CertiLean.EndToEnd.dispatcherIds [pushShared.certified.declaration] (CertiLean.Source.Model.prims.withPartialApply (CertiLean.GlobalInfo.ofDecls [pushShared.certified.declaration])) pushShared.certified.input.functions (pushShared.certified.ready.callee pushShared.certified.program (CertiLean.EndToEnd.dispatcher pushShared.certified.program)) hole
-/
#guard_msgs (drop warning, all) in
certilean_before_passes pushShared

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (drop warning, all) in
certilean pushShared

example := (pushShared.certified.refines :
  ∀ gives, CertiLean.EndToEnd.HeaderRouteModuleCallRefines _ _ _ _ _ _ (.tables gives))

end CertiLeanTest.Certify.ArrayPushShared
