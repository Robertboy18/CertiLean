/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Axioms

/-!
# Tests for `#assert_axioms`

A declaration that uses `propext` passes the default check and fails a check
narrowed by `only` to exclude `propext`; an `only` clause that names any other
axiom (`sorryAx`) is rejected, so a clause cannot widen the check. The prefix
form checks every declaration of this test namespace, the private one and the one with an internal name too. No test
introduces an axiom.
-/

set_option maxHeartbeats 400000

namespace CertiLean.Tactic.AxiomsTests

/-- Uses `propext`. -/
theorem eq_of_iff' (p q : Prop) (h : p ↔ q) : p = q := propext h

/-- Uses no axiom. -/
theorem two_eq : 1 + 1 = 2 := rfl

/-- A private declaration that uses `propext`: the prefix form has to check it too. -/
private theorem hidden_eq (p q : Prop) (h : p ↔ q) : p = q := propext h

/-- Uses `propext` and has a name that Lean takes for an internal one: the prefix form has to check it too. -/
theorem internal_eq._aux (p q : Prop) (h : p ↔ q) : p = q := propext h

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms eq_of_iff' two_eq

/-- info: #assert_axioms: checked 1, all within [] -/
#guard_msgs in
#assert_axioms two_eq only []

/--
error: #assert_axioms: axioms outside [Quot.sound]
  CertiLean.Tactic.AxiomsTests.eq_of_iff': [propext]
-/
#guard_msgs in
#assert_axioms eq_of_iff' only [Quot.sound]

/-- error: #assert_axioms: sorryAx is outside [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms two_eq only [sorryAx]

/-- error: #assert_axioms: sorryAx is outside [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms prefix CertiLean.Tactic.AxiomsTests only [propext, sorryAx]

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms prefix CertiLean.Tactic.AxiomsTests

-- The prefix form reports an axiom of a private declaration and of one with an internal name.
run_cmd Lean.Elab.Command.liftCoreM do
  for (pre, name) in [(`hidden_eq, ``hidden_eq), (`internal_eq, ``internal_eq._aux)] do
    let consts := Axioms.constantsUnder (← Lean.getEnv) (`CertiLean.Tactic.AxiomsTests ++ pre)
    let found ← Axioms.offenders consts []
    unless found == #[(name, #[``propext])] do
      throwError "incorrect report under {pre}: {found}"

/-- error: Unknown constant `missingDeclaration` -/
#guard_msgs in
#assert_axioms missingDeclaration

/-- error: #assert_axioms: no constant under CertiLean.Tactic.NoSuchNamespace -/
#guard_msgs in
#assert_axioms prefix CertiLean.Tactic.NoSuchNamespace

run_cmd Lean.Elab.Command.liftCoreM do
  let targets := #[``Classical.choice, ``eq_of_iff', ``two_eq, ``eq_of_iff']
  let (found, used) ← Axioms.audit targets [``Classical.choice]
  unless found == #[( ``eq_of_iff', #[``propext]), ( ``eq_of_iff', #[``propext])] &&
      used == #[``Classical.choice, ``propext] do
    throwError "incorrect axiom report: {found}, {used}"
  unless (← Axioms.audit #[] []) == (#[], #[]) do throwError "nonempty audit for no targets"

/-- error: axiom audit: no checked declaration definitelyMissingTarget -/
#guard_msgs in
run_cmd Lean.Elab.Command.liftCoreM do
  discard <| Axioms.audit #[``two_eq, `definitelyMissingTarget] Axioms.defaultAllowed

end CertiLean.Tactic.AxiomsTests
