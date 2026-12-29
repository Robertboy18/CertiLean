/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.Certify

/-! # Fields prepared before a scalar store -/

namespace CertiLeanTest.Certify.WrittenPrefix

structure Record where
  context : Option Nat
  count : UInt32
  label : Nat

/-- A nullary tag is stored next to a scalar and a retained argument. -/
def noContext (n : UInt32) (s : Nat) : Record := ⟨none, n, s⟩

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean noContext
#assert_axioms noContext.certified.refines noContext.certified.total

/-- The inner allocation must remain readable after the outer store. -/
def withContext (c : Nat) (n : UInt32) (s : Nat) : Record := ⟨some c, n, s⟩

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean withContext
#assert_axioms withContext.certified.refines withContext.certified.total

inductive Level where
  | low
  | normal
  | high

structure Log where
  level : Level
  message : String

/-- The byte stored for the enumeration is a scalar literal. -/
def important (s : String) : Log := ⟨.high, s⟩

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean important
#assert_axioms important.certified.refines important.certified.total

open CertiLean.Source.Claim CertiLean.EndToEnd.Written

/-- The object arguments and the entry world of the generated theorem
can be constructed. Every completed call reads back the expected bytes,
including after the nested allocation. -/
theorem reaches :
    let input := withContext.certified.input
    let machine := clightMemorySystem input.program (CertiLean.EndToEnd.dispatcher input.program)
      input.function
    ∃ x y, machine.Run x y ∧ Bytes 2 (Slot.u32.bytes 0x12345678) y.2 y.1 := by
  have h := withContext.certified.total 7 0x12345678 11
    (ObjectArgument.immediate 7 (by decide)) (ObjectArgument.immediate 11 (by decide))
  have run {X Y Q : Type} {s : StepSystem X Q Y} {i : Inputs Unit X} (h : Terminates s i) :
      ∃ x y, i.Rep () x ∧ s.Run x y := by
    obtain ⟨x, hx⟩ := i.covers ()
    obtain ⟨y, hy⟩ := (h () x hx).ends
    exact ⟨x, y, hx, hy⟩
  obtain ⟨x, y, represented, done⟩ := run h.1
  obtain ⟨_, _, _, z, _, _, bytes, eq⟩ := (h.2 x represented y done _).mpr rfl
  have count : z = 0x12345678 := congrArg Record.count eq
  subst z
  exact ⟨x, y, done, bytes⟩

/-- Wrong stored bytes cannot be recovered by changing the object fields. -/
theorem wrongCount {m v} (read : Bytes 2 (Slot.u32.bytes 0x12345678) m v) :
    ¬ Bytes 2 (Slot.u32.bytes 0x78563412) m v :=
  fun wrong => absurd (Bytes.unique read wrong) (by decide)

#assert_axioms reaches wrongCount
#assert_axioms callWith Chain.exec totalChain

end CertiLeanTest.Certify.WrittenPrefix
