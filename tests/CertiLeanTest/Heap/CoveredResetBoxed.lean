/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# Reset blocks that bind a boxed scalar

Lean 4.35 compiles a state update that returns the unit value and reuses the cell of the state,
as `record` below (`.ok ⟨⟩ { s with messages := ... }` in `EStateM`), to a reset block of `s`
whose body binds the unit value (`ctor_0[PUnit.unit]`), then the new list of messages, then the
reuse join point, which returns `ctor_0[EStateM.Result.ok]` of the unit value and the reused cell.
The unit value is a constructor without runtime fields, which lowers to `lean_box(0)`.
`resetLets` takes that `let` when its type is an object type and its local is fresh (the
constructor `boxed` of `ResetLets`); the reset block's claim then reads the literal step of the
runtime (`ResetLiterals`).

certify takes `record` and `recordPair` (the same update returning `(⟨⟩, s')`) by the covered route
with reset blocks; these two declarations are examples of the route, which holds for every
program. `negate`, whose reset block boxes a `Bool` into a field before the reuse join point, is
not taken by `resetLets` (no field read and no `box`); certify takes it by the scalar joins check
with the tagged box step (`ResetHeldReady.taggedBox`), whose claim is
`Closing.Input.coveredScalarJoinsEntryRefinesWithAt` at `boxes = true`, for every program.
-/

namespace CertiLeanTest.Heap.CoveredResetBoxed

/-- A state with a counter, a list of messages and a second counter. -/
structure Log where
  /-- The first counter. -/
  first : Nat
  /-- The messages, the newest first. -/
  messages : List (Lean.Name × String)
  /-- The second counter. -/
  second : Nat

/-- Records the message `msg` of the class `cls` in the state and returns the unit value. -/
def record (cls : Lean.Name) (msg : String) : EStateM Unit Log PUnit := fun s =>
  .ok ⟨⟩ { s with messages := (cls, msg) :: s.messages }

/-- Records the message `msg` of the class `cls` in `s`, paired with the unit value. -/
def recordPair (cls : Lean.Name) (msg : String) (s : Log) : PUnit × Log :=
  (⟨⟩, { s with messages := (cls, msg) :: s.messages })

/-- The pair `l` with its flag negated. -/
def negate (l : Nat × Bool) : Nat × Bool := (l.1, !l.2)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean record

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean recordPair

-- `negate`: the reset block's body reads the first field and boxes the negated flag before the
-- reuse join point; the scalar joins check with the tagged box step (`checkScalarCasesOnAt true`)
-- takes both.
/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean negate

end CertiLeanTest.Heap.CoveredResetBoxed
