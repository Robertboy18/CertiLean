/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# The owned-big claim of a module with drops

`dropCall` returns `[]` when its number `a` is at most 5 and otherwise passes its list `l` to
`pushOver`; in the first arm it releases `l` (a `dec` that is not persistent). Its module
`[dropCall, pushOver]` is certified by the linked drops route, whose claim
`dropCall.certified.refines` asks a big number at every parameter that the body drops or passes, so at
the list `l` it holds only where `l` has no heap value. `dropCall.certified.owned_big` is the claim
`OwnedBigCallRefinesAtPrims` of the same body at the owned locals beside the big numbers: the big
number is only at `a`, and `l` is an owned local of any heap value. It is added by the front end
from `Closing.Input.CalleeEntryReady.countedDropsOwnedBigCallRefines_linked`, a theorem for every
program, at the premises of the linked drops claim and one kernel evaluation of its test; the test
is one example of that theorem.

`dropTwo` has the same body behind a member `dropTwo._redArg` that drops the list, and an unused
borrowed list: its module is certified by the linked drops route, and its body passes `l` to the
member `dropTwo._redArg`, which releases it. Its claim `dropTwo.certified.owned_big` is added by the
front end from `Closing.Input.CalleeEntryReady.ownersFieldsOwnedBigCallRefines_linked`, a theorem
for every program, with the owners `dropTwo` and `dropTwo._redArg` (the members that call
members), whose bodies the kernel checks; the claim is one example of that theorem.

`keepOrCons` returns `(l, l)` when `a` is at most 5, an increment of `l` (a count that is not
persistent), and otherwise the result of the member `pairCons` on `a`, `l` and `l`, a call before
its return. The claim at the room `0` does not hold of a body that increments, so its claim
`keepOrCons.certified.owned_big` is `OwnedBigCallRefinesFromAtPrims 1 0`: the same claim from every
caller world whose counts have room for one increment (`CountsReady 1`), a claim by compiler IR → C refinement
under that premise. It is added by the front end from
`Closing.Input.CalleeEntryReady.countedDropsOwnedBigCallRefinesFrom_linked`, a theorem for every
program, at the room `1` of the increments of the body; the call of `pairCons` runs from the room
left down to `0` (`BodyModule.ownedCallWithRoom_sound`). The claim is one example of that theorem.
`dupOrPush`, whose second arm builds a pair of the result of `pushOver` and `[]`, has no such
claim: a call before a constructor is outside the test of the body.
-/

namespace CertiLeanTest.Certify.OwnedBigDrops

open CertiLean CertiLean.EndToEnd CertiLean.CompCert.V318.Concrete.Runtime

@[noinline] def pushOver (a : Nat) (acc : List Nat) : List Nat := if a ≤ 5 then acc else a :: acc

def dropCall (a : Nat) (l : List Nat) : List Nat := if a ≤ 5 then [] else pushOver a l

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean dropCall

example : OwnedBigCallRefinesAtPrims Source.Model.prims
    (fun _ => dispatcher dropCall.certified.program) MpzGhost.withWord
    dropCall.certified.input.program dispatcherIds
    ([dropCall.certified.input,
        dropCall.certified.callee.CertiLeanTest.Certify.OwnedBigDrops.pushOver.input].map
      Closing.Input.declaration)
    dropCall.certified.input.function dropCall.certified.input.declaration [⟨.num `_uniq 6⟩]
    dropCall.certified.input.code :=
  dropCall.certified.owned_big

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms dropCall.certified.owned_big

def dropTwo (a : Nat) (l _m : List Nat) : List Nat := if a ≤ 5 then [] else pushOver a l

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean dropTwo

example : CountedDropsModuleCallRefines dropTwo.certified.program
    ([dropTwo.certified.input,
        dropTwo.certified.callee.CertiLeanTest.Certify.OwnedBigDrops.dropTwo._redArg.input,
        dropTwo.certified.callee.CertiLeanTest.Certify.OwnedBigDrops.pushOver.input].map
      Closing.Input.declaration)
    dropTwo.certified.function dropTwo.certified.declaration dropTwo.certified.code :=
  dropTwo.certified.refines

example : OwnedBigCallRefinesAtPrims Source.Model.prims
    (fun _ => dispatcher dropTwo.certified.program) MpzGhost.withWord
    dropTwo.certified.input.program dispatcherIds
    ([dropTwo.certified.input,
        dropTwo.certified.callee.CertiLeanTest.Certify.OwnedBigDrops.dropTwo._redArg.input,
        dropTwo.certified.callee.CertiLeanTest.Certify.OwnedBigDrops.pushOver.input].map
      Closing.Input.declaration)
    dropTwo.certified.input.function dropTwo.certified.input.declaration [⟨.num `_uniq 12⟩]
    dropTwo.certified.input.code :=
  dropTwo.certified.owned_big

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms dropTwo.certified.owned_big

@[noinline] def pairCons (a : Nat) (l m : List Nat) : List Nat × List Nat := (a :: l, m)

def keepOrCons (a : Nat) (l : List Nat) : List Nat × List Nat :=
  if a ≤ 5 then (l, l) else pairCons a l l

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean keepOrCons

example : OwnedBigCallRefinesFromAtPrims 1 0 Source.Model.prims
    (fun _ => dispatcher keepOrCons.certified.program) MpzGhost.withWord
    keepOrCons.certified.input.program dispatcherIds
    ([keepOrCons.certified.input,
        keepOrCons.certified.callee.CertiLeanTest.Certify.OwnedBigDrops.pairCons.input].map
      Closing.Input.declaration)
    keepOrCons.certified.input.function keepOrCons.certified.input.declaration [⟨.num `_uniq 6⟩]
    keepOrCons.certified.input.code :=
  keepOrCons.certified.owned_big

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms keepOrCons.certified.owned_big

def dupOrPush (a : Nat) (l : List Nat) : List Nat × List Nat :=
  if a ≤ 5 then (l, l) else (pushOver a l, [])

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean dupOrPush

/-- error: Unknown constant `CertiLeanTest.Certify.OwnedBigDrops.dupOrPush.certified.owned_big` -/
#guard_msgs in
#check @dupOrPush.certified.owned_big

end CertiLeanTest.Certify.OwnedBigDrops
