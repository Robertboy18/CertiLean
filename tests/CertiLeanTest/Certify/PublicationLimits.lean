/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

import CertiLean.Tactic.Certify.Linked

/-!
# When a publication chain is refused

A chain through a global runs the initializer of the constant and stores its result. The module
initializer does so for `plain`, and not for `table`, whose value comes from its `initialize`
action: `readsPlain` has a chain and `readsTable` has none.

The complete chain fits at 32000 heartbeats. At 8000 the chain is dropped but the
single-stage proof and the claims checked after it must still be available. The verdict names the
chain as the one that a limit stopped, and no claim that the certificate has.
-/

namespace CertiLean.Tactic.PublicationLimitsTests

open Lean

/-- Four bytes, published by a once cell. -/
def bytes : Array UInt8 := Array.replicate 4 7

/-- An object with a scalar field. -/
structure Table where
  bytes : Array UInt8
  port : UInt16

instance : Inhabited Table := ⟨⟨bytes, 1⟩⟩

/-- The module initializer stores the result of the `initialize` action in this global. -/
initialize table : Table ← pure ⟨bytes, 80⟩

/-- The module initializer stores the result of `_init_l_plain` in this global. -/
def plain : Table := ⟨bytes, 80⟩

/-- Reads the global of an `initialize` declaration. -/
def readsTable : Table := table

/-- Reads the global of an ordinary constant. -/
def readsPlain : Table := plain

/-- Packs the global in a closed term. -/
def packs : Table × Nat := (plain, 3)

/-- `packs`, certified under a smaller limit. -/
def packsLimited : Table × Nat := (plain, 4)

/-- Which of the claims `names` certify stated for `f`. -/
def claims (f : Name) (names : List Name) : CoreM (List Bool) := do
  let env ← getEnv
  return names.map fun n => env.contains (f ++ `certified ++ n)

#guard_msgs (drop warning, drop info) in
certilean readsTable

/-- info: [true, false] -/
#guard_msgs in
#eval claims ``readsTable [`refines, `refines_published_chain]

#guard_msgs (drop warning, drop info) in
certilean readsPlain

/-- info: [true, true] -/
#guard_msgs in
#eval claims ``readsPlain [`refines, `refines_published_chain]

set_option maxHeartbeats 32000 in
#guard_msgs (drop warning, drop info) in
certilean packs

#assert_axioms packs.certified.refines_published_chain

/-- info: [true, true, true, true] -/
#guard_msgs in
#eval claims ``packs [`refines, `refines_packed, `refines_published_chain, `refines_published]

/-- The steps of the second decision, for further counted claims. -/
def countedSteps : List String := ["filled cells", "refines_reached", "counted claims"]

/-- `certilean f`, then the steps that its costs name as not added, except `countedSteps`, and the named steps, these
included, that the certificate has all the same. -/
elab "certilean_missing " id:ident : command => do
  let certified ← Certify.certifyCommand (← `(certilean $id))
  let certificate := (← Elab.Command.liftCoreM <| realizeGlobalConstNoOverload id) ++ `certified
  let steps := certified.costs.toList.filterMap fun cost => cost.notAdded?.map (·.1)
  let env ← getEnv
  logInfo m!"not added: {steps.filter (!countedSteps.contains ·)}, named although added: \
    {steps.filter (Certify.hasStep env certificate)}"

-- The second decision does not fit either. How far it comes depends on what its steps cost.
/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: not added: [refines_published_chain], named although added: []
-/
#guard_msgs (drop warning, all) in
set_option maxHeartbeats 8000 in
certilean_missing packsLimited

/-- info: [true, true, false, true] -/
#guard_msgs in
#eval claims ``packsLimited
  [`refines, `refines_packed, `refines_published_chain, `refines_published]

end CertiLean.Tactic.PublicationLimitsTests
