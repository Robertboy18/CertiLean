/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Codegen.Certify

/-!
# Tests for the module route of `certify_codegen` on object parameters

`callWord` (a call of `someWord` on an `Option UInt32`) and `nestSome` (a call of
`nestSome._redArg`, the body without the type parameter) are bodies of the callee route whose
calls the module route takes (`Module.takesCalls`), so they go through the line route; `pickSome`
is not, since the body of `pickSome._redArg` decrements an object (phase G) with `lean_dec`, which
the run check does not take either. The bodies on scalar
parameters are in `LeanCodegenTest.Codegen.LineModule`.
-/

namespace LeanCodegen.Tactic.LineModuleTests

/-- `some` on an `Option UInt32`, a constructor application on an object parameter, on the line
route. -/
@[noinline]
def someWord (o : Option UInt32) : Option (Option UInt32) := some o

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen someWord

/-- A call of `someWord` on an object parameter: a body of the callee route whose call the module
route takes (`Module.takesCalls`), so it goes through the line route. -/
def callWord (o : Option UInt32) : Option (Option UInt32) := someWord o

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen callWord

/-- `callWord.codegen.refines` is `ModuleCallRefines` over the declarations of `callWord` and
`someWord`. -/
example :
    LeanCodegen.EndToEnd.ModuleCallRefines callWord.codegen.program
      ([callWord.codegen.input,
          callWord.codegen.callee.LeanCodegen.Tactic.LineModuleTests.someWord.input].map
        LeanCodegen.EndToEnd.Closing.Input.declaration)
      callWord.codegen.function callWord.codegen.declaration callWord.codegen.code :=
  callWord.codegen.refines

/-- Four `some`s on an object of a type parameter: the compiler moves the body to
`nestSome._redArg`, without the type parameter, and the body of `nestSome` calls it; the module
route takes the call. -/
def nestSome {α : Type} (o : α) : Option (Option (Option (Option α))) :=
  some (some (some (some o)))

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen nestSome

/-- `nestSome.codegen.refines` is `ModuleCallRefines` over the declarations of `nestSome` and
`nestSome._redArg`. -/
example :
    LeanCodegen.EndToEnd.ModuleCallRefines nestSome.codegen.program
      ([nestSome.codegen.input,
          nestSome.codegen.callee.LeanCodegen.Tactic.LineModuleTests.nestSome._redArg.input].map
        LeanCodegen.EndToEnd.Closing.Input.declaration)
      nestSome.codegen.function nestSome.codegen.declaration nestSome.codegen.code :=
  nestSome.codegen.refines

/-- `some` or `none` on an object of a type parameter: the body of `pickSome._redArg` decrements
the object in the `false` arm with `lean_dec` (`dec o 1 true false`, which tests for a scalar
first) and returns the scalar constructor `none`. The body validator certifies neither, so the
module route does not take the call of `pickSome._redArg` (phase G), and the run check, which has
no call, checked decrement or scalar constructor node, does not take the body of `pickSome`. -/
def pickSome {α : Type} (b : Bool) (o : α) : Option α := if b then some o else none

/--
error: certify_codegen: G (residual): callee: the body validator leaves 1 hole in the body of
LeanCodegen.Tactic.LineModuleTests.pickSome (witness hole): let _x.8 :=
LeanCodegen.Tactic.LineModuleTests.pickSome._redArg b.6 o.7; the residual
LeanCodegen.Tactic.LineModuleTests.pickSome.codegen.residual is open: ∀ (hole :
Lean.Compiler.LCNF.Code Lean.Compiler.LCNF.Purity.impure), hole ∈ pickSome.codegen.holes →
CompCert.V318.Concrete.Runtime.CalleeBodyReady pickSome.codegen.input.programCertificate
pickSome.codegen.program (EndToEnd.dispatcher pickSome.codegen.program) EndToEnd.dispatcherIds
[pickSome.codegen.declaration] (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls
[pickSome.codegen.declaration])) pickSome.codegen.input.functions (pickSome.codegen.ready.callee
pickSome.codegen.program (EndToEnd.dispatcher pickSome.codegen.program)) hole
-/
#guard_msgs (drop warning, all) in
certify_codegen pickSome

/-- A rejection adds nothing. -/
example : True := by
  run_tac do
    let env ← Lean.getEnv
    if env.contains (`LeanCodegen.Tactic.LineModuleTests.pickSome ++ `codegen.refines) then
      throwError "pickSome.codegen.refines was added"
  trivial

end LeanCodegen.Tactic.LineModuleTests
