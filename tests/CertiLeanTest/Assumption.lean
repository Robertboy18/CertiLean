/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Assumption

/-!
# Tests of `@[certilean_assumption]`

A documented proposition with a proved instance is registered, also one whose definition unfolds to
a `∀` and one whose witness reaches it only after its statement is reduced at its head, and
`assumptionsIn` finds it in a statement that uses it, also inside the definitions that the statement
names: a claim predicate whose definition states it, a predicate that names that one, a structure
with a field that states it and a recursive predicate, and in no statement without it. Only the
modules that import the module of an assumption are followed (`importing`). A definition without a docstring, a witness
that proves something else, a definition that is not a proposition and witnesses with a hypothesis
or a data binder (the assumption itself, `False`, a binder over `Empty`, a binder behind a
definition), which prove a false assumption, are rejected.
-/

namespace CertiLeanTest.Assumption

open Lean

/-- Every natural number is at most its successor (a test assumption, proved at `0`). -/
def LeSucc (n : Nat) : Prop := n ≤ n + 1

theorem leSucc_zero : LeSucc 0 := Nat.le_succ 0

attribute [certilean_assumption leSucc_zero] LeSucc

theorem usesLeSucc (h : ∀ n, LeSucc n) : LeSucc 3 := h 3

/-- info: #[`CertiLeanTest.Assumption.LeSucc] -/
#guard_msgs in
#eval show CoreM (Array Name) from do
  let env ← getEnv
  return CertiLean.Assumption.assumptionsIn env [(env.find? ``usesLeSucc).get!.type]

/-- info: #[] -/
#guard_msgs in
#eval show CoreM (Array Name) from do
  let env ← getEnv
  return CertiLean.Assumption.assumptionsIn env [(env.find? ``leSucc_zero).get!.type.consumeMData.getAppArgs[0]!.consumeMData]

/-- A claim predicate that states the assumption `LeSucc` in its definition. -/
def LeSuccClaim (n : Nat) : Prop := (∀ m, LeSucc m) → n ≤ n + 1

/-- A predicate that names `LeSuccClaim`. -/
def LeSuccClaims : Prop := LeSuccClaim 3 ∧ LeSuccClaim 4

/-- A structure with a field that states `LeSucc`. -/
structure LeSuccFields : Prop where
  le : ∀ n, LeSucc n

/-- A recursive predicate that reaches `LeSucc` at `0`. -/
def LeSuccBelow : Nat → Prop
  | 0 => LeSucc 0
  | n + 1 => LeSuccBelow n

/-- The registered assumptions of the statement of `name` (`assumptionsIn`). -/
def assumptionsOf (name : Name) : CoreM (Array Name) := do
  let env ← getEnv
  return CertiLean.Assumption.assumptionsIn env [(← getConstInfo name).type]

theorem usesLeSuccClaim : LeSuccClaim 3 := fun _ => Nat.le_succ 3

theorem usesLeSuccClaims : LeSuccClaims := ⟨fun _ => Nat.le_succ 3, fun _ => Nat.le_succ 4⟩

theorem usesLeSuccFields (_ : LeSuccFields) : True := trivial

theorem usesLeSuccBelow (_ : LeSuccBelow 2) : True := trivial

theorem usesNoAssumption : (3 : Nat) ≤ 3 + 1 := Nat.le_succ 3

/--
info: #[#[`CertiLeanTest.Assumption.LeSucc], #[`CertiLeanTest.Assumption.LeSucc], #[`CertiLeanTest.Assumption.LeSucc],
  #[`CertiLeanTest.Assumption.LeSucc], #[]]
-/
#guard_msgs in
#eval [``usesLeSuccClaim, ``usesLeSuccClaims, ``usesLeSuccFields, ``usesLeSuccBelow,
  ``usesNoAssumption].toArray.mapM assumptionsOf

-- The module of a declaration is followed when it imports the module of an assumption: here
-- `CertiLean.Assumption` itself, not `Init.Prelude`.
/-- info: (true, false) -/
#guard_msgs in
#eval show CoreM (Bool × Bool) from do
  let env ← getEnv
  let follow := CertiLean.Assumption.importing env #[``CertiLean.Assumption.Entry]
  let followed (module : Name) := (env.getModuleIdx? module).any (follow[·.toNat]!)
  return (followed `CertiLean.Assumption, followed `Init.Prelude)

/-- Every natural number from `n` on is at least `n` (a test assumption whose definition unfolds to
a `∀`, proved at `0`). -/
def AllLe (n : Nat) : Prop := ∀ m, n ≤ m → n ≤ m

theorem allLe_zero : AllLe 0 := fun _ le => le

-- The witness check stops at the head of the assumption: it does not unfold `AllLe` to its `∀`.
attribute [certilean_assumption allLe_zero] AllLe

/-- info: true -/
#guard_msgs in
#eval show CoreM Bool from do
  return (CertiLean.Assumption.entries (← getEnv)).any (·.name == ``AllLe)

-- Several statements have one walk through the definitions. The assumptions are in the order of the
-- statements, and each is there once.
#eval show CoreM Unit from do
  let env ← getEnv
  let statements ← [``allLe_zero, ``usesNoAssumption, ``usesLeSuccClaims, ``usesLeSuccClaim].mapM
    fun name => return (← getConstInfo name).type
  for (statements, expected) in [(statements, #[``AllLe, ``LeSucc]),
      (statements.reverse, #[``LeSucc, ``AllLe]), ([], #[])] do
    let found := CertiLean.Assumption.assumptionsIn env statements
    unless found == expected do throwError "expected {expected}, found {found}"

/-- Every natural number is at most its successor (a test assumption whose witness reaches it only
after its statement is reduced). -/
def LeSuccAt (n : Nat) : Prop := n ≤ n + 1

theorem leSuccAt_zero : (fun n => LeSuccAt n) 0 := Nat.le_succ 0

-- The statement of the witness is a beta-redex: the check reduces it at its head.
/-- info: true -/
#guard_msgs in
#eval show CoreM Bool from do
  return (← getConstInfo ``leSuccAt_zero).type.consumeMData.isHeadBetaTarget

attribute [certilean_assumption leSuccAt_zero] LeSuccAt

/-- info: true -/
#guard_msgs in
#eval show CoreM Bool from do
  return (CertiLean.Assumption.entries (← getEnv)).any (·.name == ``LeSuccAt)

def NoDoc (n : Nat) : Prop := n = n

theorem noDoc_zero : NoDoc 0 := rfl

/-- error: the assumption CertiLeanTest.Assumption.NoDoc has no docstring -/
#guard_msgs in
attribute [certilean_assumption noDoc_zero] NoDoc

/-- A documented test proposition whose witness proves something else. -/
def Other (n : Nat) : Prop := n = n

theorem unrelated : (0 : Nat) = 0 := rfl

/--
error: the witness CertiLeanTest.Assumption.unrelated does not prove an instance of CertiLeanTest.Assumption.Other: its statement is not an application of CertiLeanTest.Assumption.Other
-/
#guard_msgs in
attribute [certilean_assumption unrelated] Other

/-- A documented definition that is not a proposition. -/
def NotProp : Nat := 0

theorem notProp_eq : NotProp = 0 := rfl

/--
error: the assumption CertiLeanTest.Assumption.NotProp is not a proposition or a family of propositions
-/
#guard_msgs in
attribute [certilean_assumption notProp_eq] NotProp

/-- A documented test proposition that is false. -/
def Bad (_ : Nat) : Prop := False

theorem bad_self : ∀ _ : Bad 0, Bad 0 := fun h => h

/--
error: the witness CertiLeanTest.Assumption.bad_self of CertiLeanTest.Assumption.Bad has a hypothesis or a binder: its statement must be CertiLeanTest.Assumption.Bad at closed arguments
-/
#guard_msgs in
attribute [certilean_assumption bad_self] Bad

theorem bad_ofFalse : False → Bad 0 := False.elim

/--
error: the witness CertiLeanTest.Assumption.bad_ofFalse of CertiLeanTest.Assumption.Bad has a hypothesis or a binder: its statement must be CertiLeanTest.Assumption.Bad at closed arguments
-/
#guard_msgs in
attribute [certilean_assumption bad_ofFalse] Bad

theorem bad_ofEmpty : ∀ _ : Empty, Bad 0 := fun empty => nomatch empty

/--
error: the witness CertiLeanTest.Assumption.bad_ofEmpty of CertiLeanTest.Assumption.Bad has a hypothesis or a binder: its statement must be CertiLeanTest.Assumption.Bad at closed arguments
-/
#guard_msgs in
attribute [certilean_assumption bad_ofEmpty] Bad

/-- `Bad 0` under its own hypothesis, behind a definition. -/
def BadOfBad : Prop := ∀ _ : Bad 0, Bad 0

theorem bad_ofBad : BadOfBad := fun h => h

/--
error: the witness CertiLeanTest.Assumption.bad_ofBad of CertiLeanTest.Assumption.Bad has a hypothesis or a binder: its statement must be CertiLeanTest.Assumption.Bad at closed arguments
-/
#guard_msgs in
attribute [certilean_assumption bad_ofBad] Bad

/-- info: false -/
#guard_msgs in
#eval show CoreM Bool from do
  return (CertiLean.Assumption.entries (← getEnv)).any (·.name == ``Bad)

end CertiLeanTest.Assumption
