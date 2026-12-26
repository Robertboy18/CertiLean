/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Certify.EarlierDecision

/-!
# `certilean` on a body that passes a parameter to a member with object `cases`

The shape of `Std.Http.Status.isClientError` and its siblings: `isClientError` binds the literal
`400`, calls `toCode` on its parameter, compares the result with `UInt16.decLe`, cases on the
`Bool` and compares again. `toCode` is an object `cases` on its parameter whose `other` arm reads
the scalar field of an object field; it takes the shaped route with field reads by itself. The
caller has no field read of its own, so `Wrapper.topCandidate?` does not take it, and before
`Wrapper.topCallsCandidate?` it was rejected in phase G: the body validator has no case for the
call of `toCode`. The route now certifies the caller in the place of the body of the wrapper's
callee (`Wrapper.Candidate.top`): its shape context claims, for the parameter passed to `toCode`,
the layouts of all the constructors of `Status`, as the shape context of `toCode` does, and the
claim `refines` is `ScalarShapedCallRefines` at the module of both, from one kernel evaluation of
the scalar shaped validator with the call of the member. The theorem holds for every body that the
validator accepts; the functions below are examples.

* `isError` combines two such tests with `∨`: the compiler gives it a join point. The join route
  with calls of members (`Wrapper.topJoinCallsCandidate?`) certifies it with the same shape
  context: its claim is `ScalarShapedCallRefines` at the module of both, from
  `Closing.Input.CalleeEntryReady.joinMembersRefines_header`, whose kernel `let` check takes the
  call of `toCode` (`JoinMemberCall.check`).
* `codeNamed` asks for the length of a `String` parameter. The counted route takes
  that operation beside the member calls.
-/

open CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLeanTest.Certify.WrapperTopCalls

/-- A custom status: a code and a reason. -/
structure Custom where
  code : UInt16
  reason : String

/-- A named status or a custom one (the shape of `Std.Http.Status`). -/
inductive Status where
  | ok
  | notFound
  | teapot
  | other (custom : Custom)

/-- The code of a status (the shape of `Std.Http.Status.toCode`). -/
def Status.toCode : Status → UInt16
  | .ok => 200
  | .notFound => 404
  | .teapot => 418
  | .other custom => custom.code

/-- Whether a status is a client error (the shape of `Std.Http.Status.isClientError`). -/
def isClientError (c : Status) : Bool :=
  400 ≤ c.toCode ∧ c.toCode < 500

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean isClientError

example := (isClientError.certified.refines : ScalarShapedCallRefines _ _ _ _ _ _ _ _ _ _)

/-- Whether a status is a client or a server error. -/
def isError (c : Status) : Bool :=
  (400 ≤ c.toCode ∧ c.toCode < 500) ∨ (500 ≤ c.toCode ∧ c.toCode < 600)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean isError

example := (isError.certified.refines : ScalarShapedCallRefines _ _ _ _ _ _ _ _ _ _)

/-- Whether a status is `404` with a reason of three characters. -/
def codeNamed (c : Status) (s : String) : Bool :=
  c.toCode == 404 && s.length == 3

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Certify.WrapperTopCalls.codeNamed (witness hole, without node checks): let _x.9 := CertiLeanTest.Certify.WrapperTopCalls.Status.toCode c.7; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certilean_before_passes codeNamed

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean codeNamed
example := (codeNamed.certified.refines :
  ∀ gives, CertiLean.EndToEnd.HeaderRouteModuleCallRefines
    { drops := false, closures := false, tags := true, scalars := true, arrays := true }
    _ _ _ _ _ (.tables gives) false Contract.registry)

end CertiLeanTest.Certify.WrapperTopCalls
