/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify
import CertiLean.Tactic.Certify.Route.Everywhere
import CertiLean.Tactic.Certify.WholeModule
import CertiLeanTest.Certify.ModuleLiterals

/-!
# The C file of a module with literals, a once cell and an initializer

`certilean_module` adds the C file that Lean writes for `CertiLeanTest.Certify.ModuleLiterals`, and
`certilean_in_module` compares the certificates of four of its functions with it (`contains`):

* `onNumber`: the constant of its number is read from the string constant `100000000000000000000`;
* `onStatic`: its string is a static object;
* `onCell`: its array is in a once cell;
* `onConstant`: its array is a constant that the initializer of the module computes. The initializer
  also makes the reference `counter`, so it is another function than in the C file of the certificate.

`module_strings`: the C file of the module has the string constants of all its functions, also that of
`onText`, which no certificate has.

The source of the module has to be the one of its build: with a function less, or with one more, there
is no C file to compare with.
-/

namespace CertiLeanTest.Certify.WholeModuleLiterals

open CertiLean CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.EmitC.LP64ClightContext (sourceIdentifier)
open ModuleLiterals (onNumber onStatic onCell onConstant)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean onNumber

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean onStatic

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean onCell

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean onConstant

certilean_module CertiLeanTest.Certify.ModuleLiterals

certilean_in_module onNumber
certilean_in_module onStatic
certilean_in_module onCell
certilean_in_module onConstant

/-- The C file of the module. -/
noncomputable abbrev moduleInput : Closing.Input := CertiLeanTest.Certify.ModuleLiterals.module.input

/-- The names of the string constants of a C file. -/
noncomputable abbrev strings (input : Closing.Input) : List Clight.Ident :=
  input.evaluation.lowered.stringGlobals.map Prod.fst

/-- The certificate of `onNumber` has the digits of its number as a string constant. -/
theorem number_strings : strings onNumber.certified.input =
    [sourceIdentifier "__stringlit_100000000000000000000"] := by
  decide +kernel

/-- The C file of the module has the string constants of all its functions. -/
theorem module_strings : strings moduleInput =
    [sourceIdentifier "__stringlit_text",
      sourceIdentifier "__stringlit_100000000000000000000"] := by
  decide +kernel

/-- **The C file of the module contains the C files of the four certificates** up to the names of
local variables. -/
theorem contains :
    moduleInput.whole.ContainsUpToLocals onNumber.certified.input.whole ∧
      moduleInput.whole.ContainsUpToLocals onStatic.certified.input.whole ∧
        moduleInput.whole.ContainsUpToLocals onCell.certified.input.whole ∧
          moduleInput.whole.ContainsUpToLocals onConstant.certified.input.whole :=
  have file := .refl moduleInput.contains.nodup
  have names := CertiLeanTest.Certify.ModuleLiterals.module.no_local_names
  ⟨onNumber.certified.in_module file names, onStatic.certified.in_module file names,
    onCell.certified.in_module file names, onConstant.certified.in_module file names⟩

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms number_strings module_strings contains

/-! ## A source that is not the one of the build -/

/-- Records the module `ModuleLiterals` from its source with the text `before` replaced by `after`. -/
def recordChanged (before after : String) : Lean.Elab.Command.CommandElabM Unit := do
  let m := `CertiLeanTest.Certify.ModuleLiterals
  let some path ← Tactic.Certify.Imported.source? m | throwError "no source"
  let text ← IO.FS.readFile path
  unless (text.splitOn before).length == 2 do throwError "the source does not have {before} once"
  discard <| Lean.Elab.Command.liftCoreM <|
    Tactic.Certify.WholeModule.recordModuleFrom m "changed.lean" (text.replace before after) none

-- Without its last function, which no other one uses.
/--
error: certilean_module: the build of CertiLeanTest.Certify.ModuleLiterals has compiled declarations that changed.lean does not have: CertiLeanTest.Certify.ModuleLiterals.count, CertiLeanTest.Certify.ModuleLiterals.count._boxed
-/
#guard_msgs in
run_cmd
  recordChanged
    "/-- Reads the reference `counter`. -/\ndef count : BaseIO Nat := counter.get\n" ""

-- With one function more.
/--
error: certilean_module: CertiLeanTest.Certify.ModuleLiterals.next of changed.lean is not the CertiLeanTest.Certify.ModuleLiterals.next of CertiLeanTest.Certify.ModuleLiterals
-/
#guard_msgs in
run_cmd
  recordChanged "end CertiLeanTest.Certify.ModuleLiterals"
    "def next (n : Nat) : Nat := n + 1\n\nend CertiLeanTest.Certify.ModuleLiterals"

end CertiLeanTest.Certify.WholeModuleLiterals
