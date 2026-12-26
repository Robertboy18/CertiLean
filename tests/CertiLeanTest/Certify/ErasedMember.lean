/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Linked
import CertiLeanTest.Certify.ErasedMemberCaller

/-!
# Calls with erased arguments and the world token

A call of a function of another module passes `lean_box(0)` at a type parameter that the callee does
not use, and leaves out the world token, for which C has no parameter. One check of the counted
route takes such a call (`RouteWitness.memberCheck`): `pairIO` has both, `pair` only the erased
argument, and `pairTwice` both in calls between other steps. `kept` calls a function with two erased
arguments, a scalar one and closures, the form of the calls of `bindAsyncTask` in
`Std.Async.ContextAsync`.

The body validator takes variables only (`BodyModule.checkPresentCallAt`), and so does the counted
route for a program without the header with `lean_box`.
-/

namespace CertiLeanTest.Certify.ErasedMember

open Lean.Compiler.LCNF CertiLean.EndToEnd CertiLean.CompCert.V318.Concrete.Runtime

#guard_msgs (drop info, drop warning, error) in
certilean pair with_imports

#guard_msgs (drop info, drop warning, error) in
certilean pairIO with_imports

#guard_msgs (drop info, drop warning, error) in
certilean pairTwice with_imports

#guard_msgs (drop info, drop warning, error) in
certilean kept with_imports

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms pair.certified.refines pairIO.certified.refines pairTwice.certified.refines
  kept.certified.refines

/-- Whether the certified code calls the local function `callee` with erased arguments exactly where
`erased` says so. -/
def passes (recording : Recording) (callee : Lean.Name) (erased : List Bool) : Bool :=
  recording.internalized.declarations.any fun declaration =>
    recording.declarationNames.contains declaration.name && match declaration.value with
      | .code body => CertiLean.Tactic.Certify.CountedRoute.anyNode (fun
          | .let binding _ => match binding.value with
            | .fap function arguments =>
                Lean.privateToUserName function == `CertiLeanTest.Certify.ErasedMember ++ callee &&
                  arguments.toList.map (· matches .erased) == erased
            | _ => false
          | _ => false) body
      | .extern _ => false

-- The certified calls have these erased arguments: the types, and at the end the world token.
/-- info: [true, true, true, true] -/
#guard_msgs in
#eval [passes pair.certified.record `twice.go [true, false],
  passes pairIO.certified.record `twiceIO.go [true, false, true],
  passes pairTwice.certified.record `twiceIO.go [true, false, true],
  passes kept.certified.record `runWith.go [true, true, false, false, false, true]]

/-- The check of the body validator is the general one at variables. -/
example {program functions} (module : BodyModule program functions) :
    module.checkPresentCallAt = module.checkPresentCallUsing (·.all isVariableArgument) := rfl

/-- Without the header with `lean_box` the check of the counted route takes variables only. -/
example {program runtime projectionIds runtimeHeader primitives functions}
    (profile : RouteProfile program runtime projectionIds runtimeHeader primitives)
    (missing : profile.boxHeader = none) (module : BodyModule program functions)
    (P : List (Decl .impure)) (callee : JoinedCallee program runtime) (index : Nat)
    (declaration : LetDecl .impure) (next : Code .impure) :
    RouteWitness.memberCheck profile module P callee (.call index .leaf) declaration next =
      module.checkPresentCallAt P callee.directContext callee.lowered.function index declaration
        next := by
  simp [RouteWitness.memberCheck, BodyModule.checkPresentCallAt, missing]

end CertiLeanTest.Certify.ErasedMember
