/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Codegen.Certify

/-!
# A residual of the validator route closed by a tactic

`constOf` and `constOfAuto` are the same byte constant with an erased type parameter and an
object parameter of that type; the validator route takes both. `certify_codegen constOfAuto`
certifies its body automatically. `certify_codegen constOf by tac` states the residual
`constOf.codegen.residual`, `∀ hole ∈ constOf.codegen.holes, CalleeBodyReady … hole`, whose list
of holes is empty here, proves it with `tac`, and builds `constOf.codegen.body_ready` from the
proof (`BodyModule.check_sound_of_holes`). Both `refines` theorems state `EndToEnd.CallRefines`
of the program, function, declaration and body of their declaration.

`certify_codegen constOfAuto` states the same holes, `[]`, and residual as the tactic, so that
`lake exe certify`, which certifies `constOf` without the tactic, generates
`constOf.codegen.holes` and `constOf.codegen.residual` too and accepts them, and both functions
are certified.
-/

namespace LeanCodegen.Tactic.ResidualTests

/-- A byte constant with an erased type parameter and an object parameter of that type. -/
def constOf {α : Type} (_ : α) : UInt8 := 7

/-- The same constant, certified without a tactic. -/
def constOfAuto {α : Type} (_ : α) : UInt8 := 7

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (drop warning, all) in
certify_codegen constOf by
  intro hole member
  simp [constOf.codegen.holes] at member

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (drop warning, all) in
certify_codegen constOfAuto

/-- The body validator leaves no hole in the body of `constOf`. -/
example : constOf.codegen.holes = [] := rfl

/-- Without a tactic, the holes are stated too: there are none. -/
example : constOfAuto.codegen.holes = [] := rfl

/-- The residual of `constOfAuto` is the same obligation over its holes. -/
example :
    constOfAuto.codegen.residual =
      ∀ hole ∈ constOfAuto.codegen.holes,
        CompCert.V318.Concrete.Runtime.CalleeBodyReady
          (EndToEnd.Closing.Input.programCertificate constOfAuto.codegen.input)
          constOfAuto.codegen.program (EndToEnd.dispatcher constOfAuto.codegen.program)
          EndToEnd.dispatcherIds [constOfAuto.codegen.declaration]
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls
            [constOfAuto.codegen.declaration]))
          (EndToEnd.Closing.Input.functions constOfAuto.codegen.input)
          (EndToEnd.Closing.Input.CalleeReady.callee constOfAuto.codegen.ready
            constOfAuto.codegen.program (EndToEnd.dispatcher constOfAuto.codegen.program)
            (same := EndToEnd.Closing.Input.SameInput.refl _))
          hole :=
  rfl

/-- The residual is the obligation over the bodies under the holes. -/
example :
    constOf.codegen.residual =
      ∀ hole ∈ constOf.codegen.holes,
        CompCert.V318.Concrete.Runtime.CalleeBodyReady
          (EndToEnd.Closing.Input.programCertificate constOf.codegen.input) constOf.codegen.program
          (EndToEnd.dispatcher constOf.codegen.program) EndToEnd.dispatcherIds
          [constOf.codegen.declaration]
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls
            [constOf.codegen.declaration]))
          (EndToEnd.Closing.Input.functions constOf.codegen.input)
          (EndToEnd.Closing.Input.CalleeReady.callee constOf.codegen.ready
            constOf.codegen.program (EndToEnd.dispatcher constOf.codegen.program)
            (same := EndToEnd.Closing.Input.SameInput.refl _))
          hole :=
  rfl

/-- The closed residual yields the statement of the automatic case. -/
example :
    EndToEnd.CallRefines constOf.codegen.program constOf.codegen.function
      constOf.codegen.declaration constOf.codegen.code :=
  constOf.codegen.refines

/-- The automatic case. -/
example :
    EndToEnd.CallRefines constOfAuto.codegen.program constOfAuto.codegen.function
      constOfAuto.codegen.declaration constOfAuto.codegen.code :=
  constOfAuto.codegen.refines

/-- The two `refines` theorems have the same statement up to the name of the declaration, and
both are `CalleeReady.callRefines` of the readiness of the route and the certified body. -/
example : True := by
  run_tac do
    let env ← Lean.getEnv
    let closedName := `LeanCodegen.Tactic.ResidualTests.constOf
    let autoName := `LeanCodegen.Tactic.ResidualTests.constOfAuto
    let some closed := env.find? (closedName ++ `codegen.refines)
      | throwError "constOf.codegen.refines is missing"
    let some auto := env.find? (autoName ++ `codegen.refines)
      | throwError "constOfAuto.codegen.refines is missing"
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

end LeanCodegen.Tactic.ResidualTests
