/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.Certify.Forge
import CertiLeanCertify.Claim

/-!
# Names of the claims from the reached memories

The certification of a function `f` names each claim from the reached memories after its source
claim `n` as `n_reached` (`f.certified.refines_reached`, `f.certified.typed_reached`). These names are
reserved (`CertiLean.Tactic.Certify.certificateSuffixes`): a constant of one of them that
certify did not generate is named like a certificate of `f`
(`CertiLean.Tactic.Certify.certificateOwner?`), and the certification of `f` rejects in the
phase `R (record)` when one exists already. The report takes the reached claim of `f` only when
the certification added it (`CertiLeanCertify.claimTheorem` at
`CertiLeanCertify.addedTheorems`), never by its name alone:

* an ordinary definition with that suffix, used as a dependency of another definition;
* a theorem with that name that states a claim about another function;
* a namesake of the generated claim with an extra hypothesis.

The certification of `f` also adds certificates of the callees, the initializers and the nested
modules that it needs, below `f.certified` (`CertiLean.Tactic.Certify.certificateParts`), some with a
second `certified` in their names. All of them belong to `f`, the first function that has one of the
forms of a certificate; a whole certification is checked in `CertiLeanTest.Certify.FilledCells`.
-/

namespace CertiLean.Tactic.ReachedNamesTests

open Lean CertiLean.Tactic.Certify

/-- The successor on `UInt32`. -/
def bump (x : UInt32) : UInt32 := x + 1

/-- An ordinary definition named like the reached claim of `bump`. -/
def bump.certified.refines_reached : UInt32 := 7

/-- A definition that uses it as a dependency. -/
def seven : UInt32 := bump.certified.refines_reached

/-- The identity on `UInt32`. -/
def pass (x : UInt32) : UInt32 := x

/-- A theorem named like the reached claim of `pass` that states a fact about `bump`. -/
theorem pass.certified.refines_reached : ∀ x : UInt32, bump x = x + 1 := fun _ => rfl

/-- The identity on `UInt32` again. -/
def keep (x : UInt32) : UInt32 := x

/-- A namesake of the reached claim of `keep` with an extra hypothesis. -/
theorem keep.certified.typed_reached (_extra : keep 0 = 1) : ∀ x : UInt32, keep x = x :=
  fun _ => rfl

/-- A function whose table of statics has a namesake below. -/
def table (x : UInt32) : UInt32 := x

/-- An ordinary definition named like the table of statics that a module route adds. -/
def table.certified.module_statics : UInt32 := 7

-- The tables of a module route are named like certificates too.
#guard [`module_statics, `cells, `tables_statics, `tables_cells].all fun suffix =>
  certificateOwner? (``table ++ `certified ++ suffix) == some ``table

-- The certificates of the functions that the certification of `f` or `A` needs belong to `f` or `A`,
-- whatever their own names end in.
#guard [(`f.certified.input, some `f), (`f.certified.callee.input, some `f),
    (`f.certified.callee.g.input, some `f), (`f.certified.callee.g.certified.input, some `f),
    (`f.certified.initAt.c.certified.input, some `f), (`f.certified.nested.init.c.code_eq, some `f),
    (`A.certified.initAt.c.certified.callee.g.refines, some `A)].all fun (name, owner?) =>
  certificateOwner? name == owner?

-- Distinct hygienic initializers keep distinct certificate names below the caller,
-- even when they share a base name and one has the same scope as the caller.
#guard
  let owner := addMacroScope `M `f 1
  let child := fun i => CountedRoute.certificateChild (owner ++ `certified.initAt)
    (addMacroScope `M `c i) ++ `certified.input
  child 1 != child 2 && [1, 2].all fun i => certificateOwner? (child i) == some owner

#guard CountedRoute.certificateChild `f.certified.callee `g == `f.certified.callee.g

-- So do the claims over worlds, which `certilean_world f`, `certilean_everywhere f` and certify add,
-- but not the theorem of `certilean_in_module f`, which no report names.
#guard [(`f.certified.refines_world, some `f), (`f.certified.refines_over_every_world, some `f),
    (`f.certified.refines_world_graph, some `f), (`f.certified.callee.g.route_function, some `f),
    (`f.certified.worlds.input, some `f), (`f.certified.worlds.callee.g.certified_in, some `f),
    (`f.certified.localWorld.refines_world, some `f), (`f.certified.unlinked.refines, some `f),
    (`f.certified.in_module, none), (`f.certified.worlds.in_module, none)].all
  fun (name, owner?) => certificateOwner? name == owner?

-- No certificate: no function before `certified`, no name after it, a name directly below it that is
-- not reserved, and an auxiliary constant of the elaborator. A function whose name has the component
-- `certified` followed by no part of a certificate is the owner of its own certificates.
#guard [(`certified.input, none), (`A.certified, none), (`f.certified.mine, none),
    (`f.certified.callee.g.input._proof_1, none), (`f.certified.nested.value.eq_1, none),
    (`f.certified.nested.value.eq_def, none),
    (`f.certified.g.certified.input, some `f.certified.g)].all fun (name, owner?) =>
  certificateOwner? name == owner?

/--
error: certilean: R (record): CertiLean.Tactic.ReachedNamesTests.table.certified.module_statics exists already; certilean adds it
-/
#guard_msgs (drop warning, all) in
certilean table

/--
info: [some `CertiLean.Tactic.ReachedNamesTests.bump, some `CertiLean.Tactic.ReachedNamesTests.pass,
  some `CertiLean.Tactic.ReachedNamesTests.keep]
-/
#guard_msgs in
#eval [certificateOwner? ``bump.certified.refines_reached,
  certificateOwner? ``pass.certified.refines_reached, certificateOwner? ``keep.certified.typed_reached]

/--
error: certilean: R (record): CertiLean.Tactic.ReachedNamesTests.bump.certified.refines_reached exists already; certilean adds it
-/
#guard_msgs (drop warning, all) in
certilean bump

/--
error: certilean: R (record): CertiLean.Tactic.ReachedNamesTests.pass.certified.refines_reached exists already; certilean adds it
-/
#guard_msgs (drop warning, all) in
certilean pass

/--
error: certilean: R (record): CertiLean.Tactic.ReachedNamesTests.keep.certified.typed_reached exists already; certilean adds it
-/
#guard_msgs (drop warning, all) in
certilean keep

-- For each source claim: the claim that the report takes at the names that a certification
-- generated, none here, and the claim by its name alone, which a namesake answers.
/--
info: CertiLean.Tactic.ReachedNamesTests.bump.certified.refines CertiLean.Tactic.ReachedNamesTests.bump.certified.refines_reached
CertiLean.Tactic.ReachedNamesTests.bump.certified.typed CertiLean.Tactic.ReachedNamesTests.bump.certified.typed
CertiLean.Tactic.ReachedNamesTests.pass.certified.refines CertiLean.Tactic.ReachedNamesTests.pass.certified.refines_reached
CertiLean.Tactic.ReachedNamesTests.pass.certified.typed CertiLean.Tactic.ReachedNamesTests.pass.certified.typed
CertiLean.Tactic.ReachedNamesTests.keep.certified.refines CertiLean.Tactic.ReachedNamesTests.keep.certified.refines
CertiLean.Tactic.ReachedNamesTests.keep.certified.typed CertiLean.Tactic.ReachedNamesTests.keep.certified.typed_reached
-/
#guard_msgs in
#eval show CoreM Unit from do
  let env ← getEnv
  for f in [``bump, ``pass, ``keep] do
    for source in [f ++ `certified.refines, f ++ `certified.typed] do
      IO.println s!"{CertiLeanCertify.claimTheorem env source (some #[])} \
        {CertiLeanCertify.claimTheorem env source}"

run_cmd
  let env ← getEnv
  let source := ``pass ++ `certified.refines
  let reached := ``pass.certified.refines_reached
  let report := fun generated => CertiLeanCertify.claimReport env
    (CertiLeanCertify.claimTheorem env source (some generated))
  unless report #[] == (none, s!"no theorem {source}") do
    throwError "a namesake replaced a missing theorem"
  unless report #[reached] == (none, "unclassified statement Eq") do
    throwError "a theorem outside the claim language was reported as classified"

end CertiLean.Tactic.ReachedNamesTests
