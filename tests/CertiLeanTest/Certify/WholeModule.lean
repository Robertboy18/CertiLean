/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify
import CertiLean.Tactic.Certify.Route.Everywhere
import CertiLean.Tactic.Certify.WholeModule

/-!
# The C file of a module of Lean contains the C file of a certificate

`certilean_module` adds the C file that Lean writes for `Init.Control.State`, with its 87 compiled
declarations, and `certilean_in_module` compares the certificate of `StateT.bind` with it.

* `contains`: this C file contains the one of the certificate up to the names of local variables. The
  premise of `StateT.bind.certified.worlds.in_module` on names holds for it
  (`Init.Control.State.module.no_local_names`);
* `refines`: so the claim of `StateT.bind` over all worlds of certified functions holds in the program
  of the whole module, from the certificate of `StateT.bind` alone.
-/

namespace CertiLeanTest.Certify.WholeModule

open CertiLean CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean StateT.bind

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean_everywhere StateT.bind

-- The toolchain comes without the C files of its modules, so the command says what it did not compare.
/--
info: certilean_module: no C file of the build of Init.Control.State was compared. The build has the same compiled declarations. Not compared: the order in which the C file of the build has its definitions, which closed terms it lays out as static objects, what the stored code of the compiler leaves out, and the C of `main` and of the function that initializes the module.
-/
#guard_msgs in
certilean_module Init.Control.State

certilean_in_module StateT.bind

/-- The C file of the module. -/
noncomputable abbrev moduleFile : Clight.ProgramInput := Init.Control.State.module.input.whole

/-- The C file of the certificate of `StateT.bind`. -/
noncomputable abbrev bindFile : Clight.ProgramInput := StateT.bind.certified.worlds.input.whole

/-- **The C file of `Init.Control.State` contains the C file of the certificate of `StateT.bind`** up to
the names of local variables. -/
theorem contains : moduleFile.ContainsUpToLocals bindFile :=
  StateT.bind.certified.worlds.in_module (.refl Init.Control.State.module.input.contains.nodup)
    Init.Control.State.module.no_local_names

/-- `StateT.bind` with the data of its claim. -/
noncomputable abbrev bindIn : RouteFunction := StateT.bind.certified.worlds.route_function

/-- The program of the whole module. -/
noncomputable abbrev moduleProgram : CheckedProgram := Init.Control.State.module.input.program

/-- The switches of the certificate. -/
abbrev need : RouteConfig :=
  ({ drops := true, closures := true, tags := false, scalars := false, arrays := false } : RouteNeeds)

/-- **The claim of `StateT.bind` over all worlds holds in the program of the whole module**: this program
has an initial memory, and over every base runtime with the layers of the route and at every tie with
the switches of the certificate, `StateT.bind` refines over all closed worlds of its certified
functions. -/
theorem refines :
    (∃ memory, Global.initialMemory moduleProgram.input = some memory) ∧
      ∀ base : MpzGhost → Runtime.Interface,
        RouteRuntime moduleProgram base bindIn.externs bindIn.contracts →
        ∀ more : RouteConfig, more.Extends need → bindIn.RefinesOverWorldsOf moduleProgram base more := by
  have starts := Init.Control.State.module.input.initialMemory_exists
  have same : moduleProgram.input = moduleFile := rfl
  have contains : moduleProgram.input.ContainsUpToLocals bindFile := same ▸ contains
  exact ⟨starts, fun _ runtime _ le =>
    StateT.bind.certified.worlds.refines_over_worlds.refines contains starts runtime le⟩

#assert_axioms Init.Control.State.module.input StateT.bind.certified.worlds.in_module contains refines

end CertiLeanTest.Certify.WholeModule
