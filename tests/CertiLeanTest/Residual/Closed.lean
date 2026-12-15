/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# A residual of the validator route closed by a tactic

`constOf` and `constOfAuto` are the same byte constant with an erased type parameter and an
object parameter of that type; the validator route takes both. `certilean constOfAuto`
certifies its body automatically. `certilean constOf by tac` states the residual
`constOf.certified.residual`, `∀ hole ∈ constOf.certified.holes, CalleeBodyReady … hole`, whose list
of holes is empty here, proves it with `tac`, and builds `constOf.certified.body_ready` from the
proof (`BodyModule.check_sound_of_holes`). Both `refines` theorems state `EndToEnd.CallRefines`
of the program, function, declaration and body of their declaration.

`certilean constOfAuto` states the same holes, `[]`, and residual as the tactic, so that
`lake exe certify`, which certifies `constOf` without the tactic, generates
`constOf.certified.holes` and `constOf.certified.residual` too and accepts them, and both functions
are certified.
-/

namespace CertiLean.Tactic.ResidualTests

/-- A byte constant with an erased type parameter and an object parameter of that type. -/
def constOf {α : Type} (_ : α) : UInt8 := 7

/-- The same constant, certified without a tactic. -/
def constOfAuto {α : Type} (_ : α) : UInt8 := 7

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (drop warning, all) in
certilean constOf by
  intro hole member
  simp [constOf.certified.holes] at member

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (drop warning, all) in
certilean constOfAuto

/-- The body validator leaves no hole in the body of `constOf`. -/
example : constOf.certified.holes = [] := rfl

/-- Without a tactic, the holes are stated too: there are none. -/
example : constOfAuto.certified.holes = [] := rfl

/-- The residual of `constOfAuto` is the same obligation over its holes. -/
example :
    constOfAuto.certified.residual =
      ∀ hole ∈ constOfAuto.certified.holes,
        CompCert.V318.Concrete.Runtime.CalleeBodyReady
          (EndToEnd.Closing.Input.programCertificate constOfAuto.certified.input)
          constOfAuto.certified.program (EndToEnd.dispatcher constOfAuto.certified.program)
          EndToEnd.dispatcherIds [constOfAuto.certified.declaration]
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls
            [constOfAuto.certified.declaration]))
          (EndToEnd.Closing.Input.functions constOfAuto.certified.input)
          (EndToEnd.Closing.Input.CalleeReady.callee constOfAuto.certified.ready
            constOfAuto.certified.program (EndToEnd.dispatcher constOfAuto.certified.program)
            (same := EndToEnd.Closing.Input.SameInput.refl _))
          hole :=
  rfl

/-- The residual is the obligation over the bodies under the holes. -/
example :
    constOf.certified.residual =
      ∀ hole ∈ constOf.certified.holes,
        CompCert.V318.Concrete.Runtime.CalleeBodyReady
          (EndToEnd.Closing.Input.programCertificate constOf.certified.input) constOf.certified.program
          (EndToEnd.dispatcher constOf.certified.program) EndToEnd.dispatcherIds
          [constOf.certified.declaration]
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls
            [constOf.certified.declaration]))
          (EndToEnd.Closing.Input.functions constOf.certified.input)
          (EndToEnd.Closing.Input.CalleeReady.callee constOf.certified.ready
            constOf.certified.program (EndToEnd.dispatcher constOf.certified.program)
            (same := EndToEnd.Closing.Input.SameInput.refl _))
          hole :=
  rfl

/-- The closed residual yields the statement of the automatic case. -/
example :
    EndToEnd.CallRefines constOf.certified.program constOf.certified.function
      constOf.certified.declaration constOf.certified.code :=
  constOf.certified.refines

/-- The automatic case. -/
example :
    EndToEnd.CallRefines constOfAuto.certified.program constOfAuto.certified.function
      constOfAuto.certified.declaration constOfAuto.certified.code :=
  constOfAuto.certified.refines

/-- The two `refines` theorems have the same statement up to the name of the declaration, and
both are `CalleeReady.callRefines` of the readiness of the route and the certified body. -/
example : True := by
  run_tac do
    let env ← Lean.getEnv
    let closedName := `CertiLean.Tactic.ResidualTests.constOf
    let autoName := `CertiLean.Tactic.ResidualTests.constOfAuto
    let some closed := env.find? (closedName ++ `certified.refines)
      | throwError "constOf.certified.refines is missing"
    let some auto := env.find? (autoName ++ `certified.refines)
      | throwError "constOfAuto.certified.refines is missing"
    let renamed := closed.type.replace fun
      | .const name levels => some (.const (name.replacePrefix closedName autoName) levels)
      | _ => none
    unless renamed == auto.type do
      throwError "the statements differ: {closed.type} and {auto.type}"
    for info in [closed, auto] do
      unless (info.value! (allowOpaque := true)).getAppFn.constName? ==
          some ``EndToEnd.Closing.Input.CalleeReady.callRefines do
        throwError "{info.name} is not CalleeReady.callRefines"
  trivial

end CertiLean.Tactic.ResidualTests
