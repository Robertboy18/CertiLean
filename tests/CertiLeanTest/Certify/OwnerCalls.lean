/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Certify.Certify

/-! # The domain of a counted ownership test -/

open CertiLean.Runtime
open CertiLean.Source.Model (OwnerOp)

namespace CertiLeanTest.Certify.OwnerCalls

/-- Immediate objects need no memory access, whatever their payload. -/
example (t : Value) (s : State) (n : Nat) :
    OwnerOp.Step .exclusive [t, .tagged n] s s (.scalar (.uint8 1)) :=
  ⟨_, _, rfl, rfl, .inl ⟨n, rfl, rfl⟩⟩

/-- The test can never report an absent or shared object as exclusive. Even
the single-reference count of a multithreaded object is excluded. -/
example (t : Value) (s : State) (a : Address) :
    OwnerOp.Step .exclusive [t, .heap a] s s (.scalar (.uint8 1)) ↔
      ∃ o, s.heap a = some o ∧ o.header.references = .singleThreaded 1 := by
  have one (r : RefCount) : r.exclusive.toUInt8 = 1 ↔ r = .singleThreaded 1 := by
    cases r with
    | singleThreaded n =>
      match n with
      | 0 | 1 | _ + 2 => simp [RefCount.exclusive] <;> decide
    | _ => simp [RefCount.exclusive] <;> decide
  constructor
  · rintro ⟨_, _, args, -, step⟩
    cases args
    rcases step with ⟨_, eq, -⟩ | ⟨_, o, eq, found, result⟩ <;> cases eq
    exact ⟨o, found, (one _).mp (by simpa using result.symm)⟩
  · rintro ⟨o, found, single⟩
    exact ⟨_, _, rfl, rfl, .inr ⟨_, o, rfl, found, by rw [single]; rfl⟩⟩

-- A stock continuation receives the result of a borrowed ownership test.
/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean withIsExclusiveUnsafe

end CertiLeanTest.Certify.OwnerCalls
