/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# The shaped candidate at field members, at the pass `Verdict.Last.fieldMembers`

`firstNil` passes the first field of its pair to `isNil`, a member of the same module, and
`bothNil` passes both fields to it. Each body starts with field reads of its parameter, passes no
parameter to a member and has no other candidate, so the decision before the last passes leaves
it to the residual at the projection and marks the pass `Verdict.Last.fieldMembers`
(`Shaped.candidate?` with `fieldMembersSeen?`). Decided again at that pass, the shaped route takes
the body with `isNil` as its shaped member (`Shaped.candidate?` at `fieldMembers`): `certilean`
states `ScalarShapedCallRefines` and the typed claim `ScalarTypedCallRefinesWith` over the
member's declaration. The claims are those of these two bodies; the candidate is the same for every
body with this shape. Without the pass both stay rejected, so these commands fail when the pass is
not marked.
-/

namespace CertiLeanTest.Certify.FieldMembersPass

open CertiLean.CompCert.V318.Concrete.Runtime

/-- Whether a list is empty, compiled apart from its callers. -/
@[noinline] def isNil (l : List Nat) : Bool :=
  match l with
  | [] => true
  | _ :: _ => false

/-- Whether the first component of a pair is empty: the member `isNil` at a field. -/
def firstNil (p : List Nat × List Nat) : Bool := isNil p.1

/-- Whether both components of a pair are empty: the member `isNil` at both fields. -/
def bothNil (p : List Nat × List Nat) : Bool := isNil p.1 && isNil p.2

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean isNil

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean firstNil

example := (firstNil.certified.refines : ScalarShapedCallRefines _ _ _ _ _ _ _ _ _ _)
example := (firstNil.certified.typed : ScalarTypedCallRefinesWith _ _ _ _ _ _ _ _ _ _ _)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean bothNil

example := (bothNil.certified.refines : ScalarShapedCallRefines _ _ _ _ _ _ _ _ _ _)
example := (bothNil.certified.typed : ScalarTypedCallRefinesWith _ _ _ _ _ _ _ _ _ _ _)

end CertiLeanTest.Certify.FieldMembersPass
