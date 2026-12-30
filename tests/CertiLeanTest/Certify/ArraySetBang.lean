/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Axioms
import CertiLean.Tactic.Certify.Certify
import CertiLean.Tactic.Certify.Route.Owned

/-! # Successful checked stores and the two failure checks in lean_array_set -/

open CertiLean.Runtime
open CertiLean.Source.Model (ArrayOp OwnedOp)
open CertiLean.Tactic.Certify

namespace CertiLeanTest.Certify.ArraySetBang

/-- Erasing any proof of the bounds gives exactly the checked store. This
covers both the in-place update and copying a shared array. -/
theorem erase {α x proof r : Value} {a : Address} {i : Nat} {s t : State} :
    ArrayOp.CountedStep .set [α, .heap a, .tagged i, x, proof] s t r ↔
      OwnedOp.SetBang [α, .heap a, .tagged i, x] s t r := by
  constructor
  · intro step
    exact ⟨_, _, _, _, rfl, ArrayOp.countedSet_iff.mpr (ArrayOp.countedSet_iff.mp step)⟩
  · rintro ⟨_, _, _, _, same, step⟩
    cases same
    exact ArrayOp.countedSet_iff.mpr (ArrayOp.countedSet_iff.mp step)

/-- A non-scalar index cannot be passed off as a successful checked store. -/
theorem heapIndex {α x r : Value} {a b : Address} {s t : State} :
    ¬ OwnedOp.SetBang [α, .heap a, .heap b, x] s t r := by
  rintro ⟨_, _, _, _, same, -⟩
  cases same

/-- Copying a shared array cannot make an out-of-bounds index admissible. -/
theorem outOfBounds {α x r : Value} {a : Address} {s t : State} {i n c : Nat} {o xs}
    (read : s.heap a = some o) (payload : o.payload = .array n c xs) (past : n ≤ i) :
    ¬ OwnedOp.SetBang [α, .heap a, .tagged i, x] s t r := by
  intro step
  obtain ⟨_, _, _, _, found, held, below⟩ := step.below
  cases Option.some.inj (read.symm.trans found)
  cases payload.symm.trans held
  exact Nat.not_lt_of_ge past below

#assert_axioms erase heapIndex outOfBounds OwnedOp.preserves OwnedOp.call_iff
  OwnedOp.extension_iff OwnedOp.unchanged OwnedOp.setBang_iff OwnedOp.lookup_setBang
  OwnedOp.lookup_unchanged OwnedOp.Step.unique
#assert_axioms OwnedCall.within OwnedCall.refines CertiLean.EndToEnd.ownedTables
  CertiLean.EndToEnd.Closing.Input.checkedArrayModuleCallRefinesOver
  CertiLean.CompCert.V318.Concrete.Runtime.Contract.arraySetBangEntry_below
  CertiLean.CompCert.V318.Concrete.Runtime.Contract.arraySetBangEntry_of_inPlace

/-- The second store uses the array produced by the first. -/
def twice (xs : Array Nat) (i j x y : Nat) := (xs.set! i x).set! j y

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean twice

section Tables

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation CertiLean.EndToEnd

variable {gives : CertiLean.Source.Model.ForeignAnswers} {need : RouteConfig}
    {base : MpzGhost → Runtime.Interface} {input : Closing.Input}
    {members : List Closing.Input} {excluded : List Lean.Name}

/-- Neither omitting the ownership family nor lifting to a new application
depth enables array stores if the module lacks the write capability. -/
theorem disabled (off : need.hasArrayCall .set = false) :
    ¬ StoreTables true gives need base input members excluded := by
  rintro ⟨_, on, _⟩
  exact Bool.false_ne_true (off.symm.trans on)

/-- Even a single runtime instance without the store contract excludes the
checked variant. -/
theorem noContract (ghost : MpzGhost)
    (missing : ¬ ContractLayer.IncludesOf OwnedCall.entries (base ghost) ghost) :
    ¬ StoreTables true gives need base input members excluded := by
  rintro ⟨_, _, contracts⟩
  exact missing (contracts ghost)

#assert_axioms disabled noContract StoreTables.lift
  Closing.Input.routeCheckedTablesModuleCallRefinesOver
  Closing.Input.routeCheckedTablesModuleCallRefinesOverFields
  Closing.Input.routeCheckedBuiltModuleCallRefines
  Closing.Input.routeCheckedClosuresModuleCallRefines
  Closing.Input.routeCheckedDirectModuleCallRefines

end Tables

/-- The stored value is read from initialized data. -/
def saveLabel (xs : Array String) (i : Nat) := xs.set! i "ready"

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean saveLabel

/-- A closure computes the element of the array. -/
def saveResult (xs : Array Nat) (i x : Nat) (f : Nat → Nat) := xs.set! i (f x)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean saveResult

def addConstant (x y : Nat) : Nat := x + y

/-- The new element itself is a closure. -/
def saveClosure (xs : Array (Nat → Nat)) (i x : Nat) := xs.set! i (addConstant x)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean saveClosure

/-- Both a closure and an initialized constant are needed before the store. -/
def saveApplied (xs : Array String) (i : Nat) (f : String → String) := xs.set! i (f "ready")

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean saveApplied

#assert_axioms saveLabel.certified.refines_initial_statics saveResult.certified.refines_reached
  saveClosure.certified.refines_reached saveApplied.certified.refines_initial_statics
  saveResult.certified.refines_direct_built saveApplied.certified.refines_direct_built

end CertiLeanTest.Certify.ArraySetBang
