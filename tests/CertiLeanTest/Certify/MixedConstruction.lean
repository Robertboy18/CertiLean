/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.Certify

/-! # Object results with unboxed arguments in the entry signature -/

namespace CertiLeanTest.Certify.MixedConstruction

/-- The entry still receives the flag, even though the worker only uses
the object argument. Both fields refer to that same argument. -/
def duplicate (_ : Bool) (x : @& Nat) : Option (Nat × Nat) :=
  some (x, x)

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean duplicate
#assert_axioms duplicate.certified.refines duplicate.certified.total

structure Pair (α : Type u) where
  first : α
  flag : Bool
  second : α

/-- The Boolean between the two source fields takes a scalar byte.
The object projections still read consecutive slots. -/
def swap? {α : Type u} (x : @& Pair α) : Option (α × α) := some (x.second, x.first)

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean swap?
#assert_axioms swap?.certified.refines swap?.certified.total

open Lean Lean.Compiler.LCNF CertiLean.Source.Claim

private def arg : FVarId := ⟨`argument⟩
private def param : Param .impure := ⟨arg, `argument, .const `lcObj [], true⟩

/-- A view of the header and its children cannot stand in for an image
of the complete value. -/
theorem noRecordReturn (info : CtorInfo) (xs : List Image) :
    FieldLayout.direct 1 [param] [.record info xs] (.return arg) = none := by
  rfl

/-- The symbolic traversal cannot use a scalar argument as an object. -/
theorem noScalarReturn :
    FieldLayout.direct 1 [param] [.hidden] (.return arg) = none := by
  rfl

#assert_axioms noRecordReturn noScalarReturn
end CertiLeanTest.Certify.MixedConstruction
