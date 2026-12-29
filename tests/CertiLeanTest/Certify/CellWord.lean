/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Certify.Certify
import CertiLean.Tactic.Certify.Report.Claim.Report

/-! # Initializers that use the target word size -/

namespace CertiLeanTest.Certify.CellWord

open Lean CertiLean.EndToEnd CertiLean.Runtime CertiLeanCertify
open CertiLean.Source.Model CellReplay

#assert_axioms SizeWord.call_sound SizeWord.step_eq SizeWord.replay_sound SizeWord.builders_sound
#assert_axioms CertiLean.EmitC.ToClight.staticPosition?_eq_byName
  CertiLean.EmitC.ToClight.staticPositionOf?_eq_byName

-- The index fits the full word on LP64. A 32-bit target cannot use this row.
example (bits : System.Platform.numBits = 32) (x : UInt64) :
    rowCall? ``UInt64.toUSize [.scalar (.uint64 x)] = none := by
  change ((if System.Platform.numBits = 64 then some x.toUSize.toUInt64 else none).map
    (fun z => Value.scalar (.usize z))) = _
  rw [ite_eq_right (by omega)]
  rfl

-- A read of a cached value has priority even for a recognized name.
example : SizeWord.step false (fun _ => some (.tagged 0)) ``UInt64.toUSize
    [.scalar (.uint64 12)] State.empty = none := by rfl

-- An unknown operation and a mismatched argument cannot use the binary rule.
example : SizeWord.call ``Nat.add [.scalar (.usize 1), .scalar (.usize 2)] = none := by rfl
example : SizeWord.call ``USize.add [.tagged 1, .scalar (.usize 2)] = none := by rfl

-- The word arithmetic wraps at the full width.
example : SizeWord.call ``USize.sub [.scalar (.usize 0), .scalar (.usize 1)] =
    some (.scalar (.usize 0xffffffffffffffff)) := by decide +kernel

/-- A callback that increments its argument. -/
@[noinline] def bump (x : Nat) : Nat := x + 3

/-- A callback is stored in the initializer, but this branch does not call it. -/
@[noinline, nospecialize] def mask (f : Nat → Nat) (x : UInt64) : Nat :=
  if x == 0 then f 0 else (x.toUSize &&& 31).toNat

/-- Compute the index at initialization. -/
@[noinline] def index : Nat := mask bump 257

/-- A reader without a target-dependent signature. -/
def lookup (n : Nat) : Nat := n + index

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean lookup

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms lookup.certified.refines lookup.certified.refines_initial_cells_lp64

-- Keep the original principal and report a separate, checked LP64 run.
run_meta do
  let env ← getEnv
  let general := ``lookup.certified.refines
  let target := ``lookup.certified.refines_initial_cells_lp64
  let generated := #[general, target]
  unless reportedTheorem env general generated == general do
    throwError "the target-specific theorem replaced the general claim"
  unless (besideClaims general.getPrefix general general generated).contains ("initialCellsLP64", target) do
    throwError "the report omitted the target theorem"
  unless (claimReport env target).1 == some #["System.Platform.numBits = 64"] &&
      (initializersRun env target).isEmpty && fromFilledCells env target do
    throwError "the report should require just the platform width"

-- A valid comparison returns one byte. Neither a mismatched operand nor a 32-bit
-- target can supply the checked source row.
example :
    SizeWord.call ``USize.decLt [.scalar (.usize 0), .scalar (.usize 0xffffffffffffffff)] =
      some (.scalar (.uint8 1)) ∧
    SizeWord.call ``USize.decLe [.scalar (.usize 0xffffffffffffffff), .scalar (.usize 0)] =
      some (.scalar (.uint8 0)) ∧
    SizeWord.call ``USize.decEq [.scalar (.usize 3), .scalar (.usize 3)] =
      some (.scalar (.uint8 1)) := by
  decide +kernel

example : SizeWord.call ``USize.decLt [.scalar (.usize 1), .tagged 2] = none := rfl

example (bits : System.Platform.numBits = 32) (x y : UInt64) :
    rowCall? ``USize.decLt [.scalar (.usize x), .scalar (.usize y)] = none := by
  change ((if System.Platform.numBits = 64 then some (decide (x.toUSize < y.toUSize)).toUInt8
    else none).map (fun z => Value.scalar (.uint8 z))) = _
  rw [ite_eq_right (by omega)]
  rfl

/-- The only platform-dependent operation of this initializer is a comparison. -/
@[noinline] def smaller (x y : USize) : Nat := if x < y then 1 else 0

@[noinline] def flag : Nat := smaller 0 40

def readFlag (n : Nat) : Nat := n + flag

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean readFlag

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms readFlag.certified.refines readFlag.certified.refines_initial_cells_lp64

run_meta do
  let env ← getEnv
  let general := ``readFlag.certified.refines
  let target := ``readFlag.certified.refines_initial_cells_lp64
  unless reportedTheorem env general #[general, target] == general &&
      (claimReport env target).1 == some #["System.Platform.numBits = 64"] &&
      (initializersRun env target).isEmpty do
    throwError "expected a separate LP64 proof with only the word width as premise"

end CertiLeanTest.Certify.CellWord
