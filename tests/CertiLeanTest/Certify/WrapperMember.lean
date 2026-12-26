/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Certify.EarlierDecision

/-!
# The wrapper route over an object `cases` that calls a member with self tail calls

`getLast?` and `getLastD` (the bodies of `List.getLast?` and `List.getLastD`) are wrappers of
`getLast?._redArg` and `getLastD._redArg`, whose bodies are an object `cases` on the list: the
`nil` arm returns `none` or the fallback, the `cons` arm calls `getLast._redArg`, which calls
itself in tail position, on the list itself (then boxes its result in `some` for `getLast?`). The
claim of the callee is at the module of `getLast._redArg`
(`Closing.Input.countedShapedModuleCallRefines_of_validateCountedShapedMember` over the claim of
`getLast._redArg`), and the claim of the wrapper at the module of both
(`CountedShapedModuleCallRefines.wrapper_of_readyCallee_cons`).

`tailLast?` calls the member `getLast._redArg` on the tail of the list, an object field at a
recursive position of the tree shape of the member: the shape context of `tailLast?._redArg` claims
that shape for the list and for the tail (`Wrapper.MemberCandidate.fields`), and the witness of its
validator has the nodes of the `cases` on the tail (`Shaped.tailWitnessAt`). `last?` passes the tail
at the list parameter of the member `lastOf`, beside the head. `firstLast?` calls the member on the
head of a list of lists, an object field at a position that is not recursive, whose shape no context
claims: the route does not take it. The counted route (`Tactic.Certify.CountedRoute`), one of the last
passes, needs no shape and certifies it. These are examples; the claims hold for every program of the
shape.
-/

namespace CertiLeanTest.Certify.WrapperMember

open CertiLean.CompCert.V318.Concrete.Runtime

/-- The last element of a nonempty list. -/
def getLast : ∀ (as : List α), as ≠ [] → α
  | [],       h => absurd rfl h
  | [a],      _ => a
  | _::b::as, _ => getLast (b::as) (fun h => List.noConfusion rfl (heq_of_eq h))

/-- The last element of a list, or `none`. -/
def getLast? : List α → Option α
  | []    => none
  | a::as => some (getLast (a::as) (fun h => List.noConfusion rfl (heq_of_eq h)))

/-- The last element of a list, or the fallback. -/
def getLastD : (as : List α) → (fallback : α) → α
  | [],   a₀ => a₀
  | a::as, _ => getLast (a::as) (fun h => List.noConfusion rfl (heq_of_eq h))

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean getLast?

example := (getLast?.certified.refines : CountedShapedModuleCallRefines _ _ _ _ _ _ _ _ _)

/-- The claim of the callee `getLast?._redArg` at the module of `getLast._redArg`. -/
example :=
  (getLast?.certified.callee.CertiLeanTest.Certify.WrapperMember.getLast?._redArg.certified.refines :
    CountedShapedModuleCallRefines _ _ _ _ _ _ _ _ _)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean getLastD

example := (getLastD.certified.refines : CountedShapedModuleCallRefines _ _ _ _ _ _ _ _ _)

/-- The last element of the tail of a list, or `none`. -/
def tailLast? : List α → Option α
  | []           => none
  | [_]          => none
  | _ :: b :: bs => some (getLast (b :: bs) (List.cons_ne_nil _ _))

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean tailLast?

example := (tailLast?.certified.refines : CountedShapedModuleCallRefines _ _ _ _ _ _ _ _ _)

/-- The last of an element and the elements of a list after it. -/
def lastOf : α → List α → α
  | a, []      => a
  | _, b :: bs => lastOf b bs

/-- The last element of a list, or `none`, by `lastOf` on its head and its tail. -/
def last? : List α → Option α
  | []      => none
  | a :: as => some (lastOf a as)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean last?

example := (last?.certified.refines : CountedShapedModuleCallRefines _ _ _ _ _ _ _ _ _)

/-- The last element of the first list of a list of lists, or `none`. -/
def firstLast? : List (List α) → Option α
  | []             => none
  | [] :: _        => none
  | (a :: as) :: _ => some (getLast (a :: as) (List.cons_ne_nil _ _))

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Certify.WrapperMember.firstLast? (witness hole): let _x.13 := CertiLeanTest.Certify.WrapperMember.firstLast?._redArg x.12; the residual CertiLeanTest.Certify.WrapperMember.firstLast?.certified.residual is open: ∀ (hole : Lean.Compiler.LCNF.Code Lean.Compiler.LCNF.Purity.impure), hole ∈ firstLast?.certified.holes → CalleeBodyReady firstLast?.certified.input.programCertificate firstLast?.certified.program (CertiLean.EndToEnd.dispatcher firstLast?.certified.program) CertiLean.EndToEnd.dispatcherIds [firstLast?.certified.declaration] (CertiLean.Source.Model.prims.withPartialApply (CertiLean.GlobalInfo.ofDecls [firstLast?.certified.declaration])) firstLast?.certified.input.functions (firstLast?.certified.ready.callee firstLast?.certified.program (CertiLean.EndToEnd.dispatcher firstLast?.certified.program)) hole
-/
#guard_msgs (drop warning, all) in
certilean_before_passes firstLast?

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean firstLast?

example := (firstLast?.certified.refines :
  CertiLean.EndToEnd.HeaderRouteModuleCallRefines _ _ _ _ _ _ (asked := []))

end CertiLeanTest.Certify.WrapperMember
