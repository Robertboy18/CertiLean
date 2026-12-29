/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.Certify

/-! # Tables of joint constructor observations -/

namespace CertiLeanTest.Certify.PatternTests

inductive Flag where
  | keep (enabled : Bool)
  | skip

def agrees : Flag → Flag → Bool
  | .keep b, .keep c => if c then b else !b
  | .skip, .skip => true
  | _, _ => false

inductive Item where
  | owner (name : String)
  | next (count : Nat)
  | pair (l r : String)

def same : Item → Item → Bool
  | .owner _, .owner _ => true
  | .next _, .next _ => true
  | .pair .., .pair .. => true
  | _, _ => false

inductive Command where
  | run
  | stop
  | pause

def active : Option Command → Command → Option Command → Bool
  | _, .stop, _ => false
  | some .run, _, some .pause => true
  | some .pause, .run, _ => true
  | _, _, _ => false

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean agrees

example := agrees.certified.total

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean same

example := same.certified.total

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean active

example := active.certified.total

open Lean Compiler.LCNF
open CertiLean.EndToEnd Pattern
open CertiLean.Runtime (Heap)
open CertiLean.CompCert.V318.Concrete.Runtime (SourceValue)

private def bare : CtorInfo := ⟨.anonymous, 0, 0, 0, 0⟩
private def stored : CtorInfo := ⟨.anonymous, 1, 0, 0, 1⟩
private def slot : CtorInfo := ⟨.anonymous, 2, 1, 0, 0⟩

/-- The image constructed for all three arguments realizes every observation. -/
example :
    let fs := [Fact.root (.stored true stored 0 1), .scalar (.uint8 2),
      .root (.project true slot 0 (.byte 3))]
    let (image, roots) := sample fs
    observed image.source.heap fs roots = true := rfl

/-- Complete layouts imply the observations in the same heap, independently
of the specific witness chosen by the coverage proof. -/
example {heap : Heap} {v w : SourceValue}
    (first : ProjectTest.Complete heap (.stored true stored 0 1) v)
    (last : ProjectTest.Complete heap (.project true slot 0 (.byte 3)) w) :
    Matches heap [.root (.stored true stored 0 1), .scalar (.uint8 2),
      .root (.project true slot 0 (.byte 3))] [v, .scalar (.uint8 2), w] :=
  ⟨⟨first.reads, rfl⟩, rfl, ⟨last.reads, rfl⟩, trivial⟩

/-- A discriminant that would wrap in the C switch is rejected. -/
example (heap : Heap) :
    ¬ Holds heap (.root (.last { bare with cidx := 2 ^ 32 })) (.tagged (2 ^ 32)) := by
  intro h
  have : false = true := h.2
  contradiction

/-- A boxed byte is observed before conversion, including the range. -/
example (heap : Heap) :
    ¬ Holds heap (.root (.byte 0)) (.tagged 256) := by
  intro h
  have : false = true := h.1
  contradiction

/-- The right argument cannot borrow the tag from the left one. -/
example (heap : Heap) :
    ¬ Matches heap [.root (.last bare), .root (.last stored)] [.tagged 0, .tagged 0] := by
  intro h
  have : false = true := h.2.1.1
  contradiction

/-- A shared cell cannot justify opposite byte observations. -/
example (heap : Heap) (v : SourceValue) :
    ¬ Matches heap [.root (.stored true stored 0 0), .root (.stored true stored 0 1)] [v, v] := by
  rintro ⟨⟨a, _⟩, ⟨b, _⟩, _⟩
  simp only [ProjectTest.reads, Bool.and_eq_true, beq_iff_eq] at a b
  have : some (0 : UInt8) = some 1 := a.2.symm.trans b.2
  contradiction

/-- A read at offset one lies outside one byte of storage. -/
example :
    let fs := [Fact.root (.stored true stored 1 0)]
    let (image, roots) := sample fs
    observed image.source.heap fs roots = false := rfl

/-- The value of a local is replaced even when the old fact was an object. -/
example (x : FVarId) :
    ¬ check (.uint8 1) 1 (set (fun _ => some (.root (.last bare))) x (.scalar (.uint8 0)))
      (.return x) := by
  simp [check, Pattern.set]

end CertiLeanTest.Certify.PatternTests
