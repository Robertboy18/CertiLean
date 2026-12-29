/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# Tests for the module route of `certilean` on object parameters

`callWord` (a call of `someWord` on an `Option UInt32`) and `nestSome` (a call of
`nestSome._redArg`, the body without the type parameter) are bodies of the callee route whose calls
the module route takes (`Module.takesCalls`), so they go through the line route; `pickSome` is not,
since the body of `pickSome._redArg` decrements an object with `lean_dec`. The covered route
(`Tactic.Certify.CoveredRoute`) takes that module: `refines` of `pickSome` is `CoveredEntryRefines`
at cost 0, one example of the route, which holds for every module whose bodies pass
`CoveredRoute.candidate`. The bodies on scalar parameters are in
`CertiLeanTest.Certify.LineModule`.
-/

namespace CertiLean.Tactic.LineModuleTests

/-- `some` on an `Option UInt32`, a constructor application on an object parameter, on the line
route. -/
@[noinline]
def someWord (o : Option UInt32) : Option (Option UInt32) := some o

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean someWord
#assert_axioms someWord.certified.refines
#assert_axioms someWord.certified.total

/-- A call of `someWord` on an object parameter: a body of the callee route whose call the module
route takes (`Module.takesCalls`), so it goes through the line route. -/
def callWord (o : Option UInt32) : Option (Option UInt32) := someWord o

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean callWord
#assert_axioms callWord.certified.refines callWord.certified.total

/-- `callWord.certified.refines` is `ModuleCallRefines` over the declarations of `callWord` and
`someWord`. -/
example :
    CertiLean.EndToEnd.ModuleCallRefines callWord.certified.program
      ([callWord.certified.input,
          callWord.certified.callee.CertiLean.Tactic.LineModuleTests.someWord.input].map
        CertiLean.EndToEnd.Closing.Input.declaration)
      callWord.certified.function callWord.certified.declaration callWord.certified.code :=
  callWord.certified.refines

/-- Four `some`s on an object of a type parameter: the compiler moves the body to
`nestSome._redArg`, without the type parameter, and the body of `nestSome` calls it; the module
route takes the call. -/
def nestSome {α : Type} (o : α) : Option (Option (Option (Option α))) :=
  some (some (some (some o)))

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean nestSome
#assert_axioms nestSome.certified.refines nestSome.certified.total

/-- `nestSome.certified.refines` is `ModuleCallRefines` over the declarations of `nestSome` and
`nestSome._redArg`. -/
example :
    CertiLean.EndToEnd.ModuleCallRefines nestSome.certified.program
      ([nestSome.certified.input,
          nestSome.certified.callee.CertiLean.Tactic.LineModuleTests.nestSome._redArg.input].map
        CertiLean.EndToEnd.Closing.Input.declaration)
      nestSome.certified.function nestSome.certified.declaration nestSome.certified.code :=
  nestSome.certified.refines

/-- `some` or `none` on an object of a type parameter: the body of `pickSome._redArg` decrements
the object in the `false` arm with `lean_dec` (`dec o 1 true false`, which tests for a scalar
first) and returns the scalar constructor `none`. The body validator certifies neither, so the
module route does not take the call of `pickSome._redArg`; the covered route takes the module, with
the checked decrement and the constructor nodes of its covered check. -/
def pickSome {α : Type} (b : Bool) (o : α) : Option α := if b then some o else none

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pickSome

/-- `refines` of `pickSome` is the covered claim `CoveredEntryRefines` at cost 0. -/
example : ∃ (primitives : Runtime.Primitives) (P : List (Lean.Compiler.LCNF.Decl .impure))
      (signature : CompCert.V318.Concrete.Runtime.CountedSignature
        pickSome.certified.input.programCertificate
        (pickSome.certified.input.headerProgram pickSome.certified.inline_closure)
        (pickSome.certified.input.headerRuntime pickSome.certified.inline_closure)),
    signature.cost = 0 ∧
      CompCert.V318.Concrete.Runtime.CoveredEntryRefines
        CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection primitives P
        pickSome.certified.input.declaration.name signature :=
  let ⟨signature, _, _, cost, refines⟩ := pickSome.certified.refines
  ⟨_, _, signature, cost, refines⟩

end CertiLean.Tactic.LineModuleTests
