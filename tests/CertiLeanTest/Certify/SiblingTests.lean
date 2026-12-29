/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.Certify

/-! # Several fields of one parent tested in execution order -/

namespace CertiLeanTest.Certify.SiblingTests

inductive Mark where
  | ready
  | data (n : Nat)

inductive Tree (α : Type) where
  | empty
  | node (left : Tree α) (value : α) (right : Tree α)

def single {α : Type} : Tree α → Bool
  | .node .empty _ .empty => true
  | _ => false

structure Packet where
  prefixByte : Bool
  left : Option String
  right : Mark
  finalByte : Bool

def emitted (p : Packet) : Bool :=
  match p.right with
  | .ready => p.finalByte
  | .data _ => true

def accepted (p : Packet) : Bool :=
  match p.right, p.left with
  | .ready, some _ => true
  | _, _ => false

def hasBit (p : Packet) : Bool :=
  p.prefixByte || p.finalByte

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean single

example := @single.certified.total

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean emitted

example := emitted.certified.total

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean accepted

example := accepted.certified.total

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean hasBit

example := hasBit.certified.total

open Lean Compiler.LCNF
open CertiLean.EndToEnd ProjectTest
open CertiLean.Runtime (Heap)
open CertiLean.CompCert.V318.Concrete.Runtime (SourceValue)

private def parentInfo : CtorInfo := ⟨.anonymous, 0, 2, 0, 1⟩
private def emptyInfo : CtorInfo := ⟨.anonymous, 0, 0, 0, 0⟩
private def fullInfo : CtorInfo := ⟨.anonymous, 1, 1, 0, 0⟩

/-- The example has a heap child, an immediate child and a byte in the same parent. -/
example : valid (.siblings true parentInfo
    [.tag 1 fullInfo, .byte 0 1, .tag 0 emptyInfo]) = true := rfl

/-- A missing sibling cannot be supplied by a different field. -/
example : valid (.siblings true parentInfo [.tag 2 emptyInfo, .byte 0 1]) = false := rfl

/-- A repeated read of one byte cannot justify two different values. -/
example (heap : Heap) (v : SourceValue) (b b' : UInt8) (different : b ≠ b') :
    ¬ reads heap (.siblings false parentInfo [.byte 0 b, .byte 0 b']) v = true := by
  simp only [reads, Sibling.reads, List.all_cons, Bool.and_eq_true, beq_iff_eq]
  rintro ⟨_, h, h', _⟩
  exact different (Option.some.inj (h.symm.trans h'))

/-- A projection that overwrites its parent cannot justify reading
a later sibling through that variable. -/
example {x : FVarId} {slot code body rest info saved result}
    (overwrite : TagImage.next? x slot code = some (x, body)) :
    ¬ Sibling.check info result x (.tag slot fullInfo :: rest) saved code := by
  intro ok
  unfold Sibling.check at ok
  simp only [overwrite] at ok
  split at ok <;> try contradiction
  have distinct := ok.1
  simp at distinct

end CertiLeanTest.Certify.SiblingTests
