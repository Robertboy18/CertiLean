/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanCertify.Claim

/-!
# Object once reads whose initializers read object once cells

`instDur` is the default `⟨0, 0⟩` of a structure of two `Int` fields. The compiler extracts the
`Int` literal `0` into a closed term whose body is a small `Int` literal (`EndToEnd.intLiteral?`)
and the constructor application over it into another closed term; the body of `instDur` reads the
second through its object once cell (`lean_obj_once`), and the body of the second, built from a
constructor and the read of the first (`EndToEnd.constructorsCheck` over that cell), reads the
first through its own. certify states `refines_initial_nested`, the principal claim
(`EndToEnd.OnceObjectNestedRefines`): from the initial memory of the program, at every map of
names to stored values whose values at the two cells are objects of their IR types, the C body of
`instDur` refines its LCNF body at the runtime of depth 2 with no other premise. The examples check
its statement and the claim `object_runs` of the closed term read by the body. A closed term
whose body reads the closed term of a string gets no `refines_initial_nested`: `withString` in
`CertiLeanTest.Certify.OnceInitObject`.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EndToEnd

namespace CertiLeanTest.Certify.OnceObjectNested

/-- A structure of two `Int` fields. -/
structure Dur where
  /-- The seconds. -/
  s : Int
  /-- The nanoseconds. -/
  n : Int

/-- The default duration `⟨0, 0⟩`. -/
instance instDur : Inhabited Dur := ⟨⟨0, 0⟩⟩

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option maxHeartbeats 400000 in
certilean instDur

/- `refines_initial_nested` of `instDur` has no binder: its statement is
`OnceObjectNestedRefines` of the program at depth 2, and its premise on the stored values names
both cells. -/
run_meta do
  let info ← getConstInfo ``instDur.certified.refines_initial_nested
  let type := info.type.consumeMData
  unless type.isAppOfArity ``OnceObjectNestedRefines 9 do
    throwError "unexpected statement of refines_initial_nested: {type}"
  unless type.getArg! 1 == mkNatLit 2 do
    throwError "refines_initial_nested is not at depth 2: {type.getArg! 1}"
  let types ← Meta.whnfD (type.getArg! 2)
  let some (_, entries) := types.listLit? | throwError "no list of types: {types}"
  unless entries.length == 2 do throwError "the premise names {entries.length} cells"
  let env ← getEnv
  let some claim := CertiLeanCertify.claimForm? env type | throwError "unclassified nested claim"
  unless claim.premises == #["stored values at the declared once cells are objects of their IR types"] &&
      claim.scope.contains "at depth 2, from the initial memory" do
    throwError "incorrect nested once-object premises {claim.premises} or scope {claim.scope}"
  if (CertiLeanCertify.claimForm? env (.forallE `extra (mkConst ``False) type .default)).isSome then
    throwError "classified a nested claim with an undischarged hypothesis"

/- The closed term read by the body of `instDur` has its claim at depth 1 from cold or warm
worlds, at every map of stored values: `OnceCellsCallRefinesAt` after two binders. -/
run_meta do
  let env ← getEnv
  let some name := env.constants.fold (init := none) fun found name _ =>
      match name with
      | .str scope "object_runs" =>
          if (`CertiLeanTest.Certify.OnceObjectNested.instDur.certified.nested).isPrefixOf scope
          then some name else found
      | _ => found
    | throwError "no object_runs claim under instDur.certified.nested"
  Meta.forallTelescope (← getConstInfo name).type fun xs body => do
    unless xs.size == 2 && body.isAppOf ``OnceCellsCallRefinesAt do
      throwError "unexpected statement of {name}: {(← getConstInfo name).type}"

end CertiLeanTest.Certify.OnceObjectNested
