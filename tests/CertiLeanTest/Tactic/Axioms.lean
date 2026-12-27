/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Axioms
import CertiLeanTest.Tactic.AxiomCycles

/-!
# Tests for `#assert_axioms`

A declaration that uses `propext` passes the default check and fails a check
narrowed by `only` to exclude `propext`; an `only` clause that names any other
axiom (`sorryAx`) is rejected, so a clause cannot widen the check. The prefix
form checks every declaration of this test namespace, the private one and the one with an internal name too.

Constants that name each other in a cycle all get the axioms of the cycle: those of the imported module
`AxiomCycles`, and here an inductive type and two unsafe definitions. An answer for a constant of the file
does not outlive its declaration.
-/

set_option maxHeartbeats 400000

namespace CertiLean.Tactic.AxiomsTests

open CertiLeanTest.Tactic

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

-- Every constant of `AxiomCycles` depends on its axiom and on no other one besides the three. Lean's table misses some.
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← Lean.getEnv
  let some index := env.getModuleIdx? `CertiLeanTest.Tactic.AxiomCycles | throwError "the module is not imported"
  let consts := env.header.moduleData[index.toNat]!.constNames
  let found ← Axioms.offenders consts Axioms.defaultAllowed
  unless consts.size > 50 && found == consts.map (·, #[``AxiomCycles.extra]) do
    throwError "missed: {consts.filter fun name => !found.contains (name, #[``AxiomCycles.extra])}"

/--
error: #assert_axioms: axioms outside [propext, Classical.choice, Quot.sound]
  CertiLeanTest.Tactic.AxiomCycles.right: [CertiLeanTest.Tactic.AxiomCycles.extra]
-/
#guard_msgs in
#assert_axioms two_eq AxiomCycles.right

/-- The type of the first constructor uses the axiom, and that of the second one names only the type. -/
inductive Chain where
  | cons (n : Fin AxiomCycles.extra) (c : Chain)
  | nil

mutual
/-- Reaches the axiom through `pong`. -/
unsafe def ping (n : Nat) : Nat := pong n
/-- Names the axiom in a type and calls `ping`. -/
unsafe def pong (n : Nat) : Nat := if n = 0 then n else have _ : AxiomCycles.extra = AxiomCycles.extra := rfl; ping (n - 1)
end

run_cmd Lean.Elab.Command.liftCoreM do
  for order in [[``Chain, ``Chain.nil, ``Chain.cons], [``Chain.cons, ``Chain, ``Chain.nil],
      [``Chain.nil, ``Chain.cons, ``Chain], [``ping, ``pong], [``pong, ``ping]] do
    for name in order do
      unless (← Axioms.of name).contains ``AxiomCycles.extra do throwError "missed: {name}"
    unless (← Axioms.offenders order.toArray Axioms.defaultAllowed).map (·.1) == order.toArray do
      throwError "missed one of {order}"

-- File-local declarations must be audited again after restoring the environment.
-- Exercise both a fresh name and one that has only compiler data in an import.
run_cmd Lean.Elab.Command.liftCoreM do
  let saved ← Lean.getEnv
  let some other := saved.header.moduleData.findSome? (fun m =>
      m.extraConstNames.find? fun n => !saved.contains n && (saved.getModuleIdxFor? n).isSome)
    | throwError "expected an imported compiler name without a kernel declaration"
  let zero := (Lean.mkNatLit 0, #[])
  let extra := (Lean.mkConst ``AxiomCycles.extra, #[``AxiomCycles.extra])
  for name in [`CertiLean.Tactic.AxiomsTests.twice, other] do
    for (value, axioms) in [zero, extra, zero] do
      Lean.addDecl <| .defnDecl {
        name, levelParams := [], type := Lean.mkConst ``Nat, value, hints := .abbrev, safety := .safe }
      let ok ← Axioms.standardOnly #[name]
      let found ← Axioms.of name
      unless found == axioms && ok == axioms.isEmpty do
        throwError "incorrect audit of {name} (accepted {ok}, found {found}, expected {axioms})"
      Lean.setEnv saved

end CertiLean.Tactic.AxiomsTests
