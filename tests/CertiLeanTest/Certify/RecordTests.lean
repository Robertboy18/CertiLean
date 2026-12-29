/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.Certify

/-! # Object results chosen using actual scalar fields -/

namespace CertiLeanTest.Certify.RecordTests

inductive Entry where
  | missing
  | named (name : String) (hidden : Bool)
  | number (n : Nat)

def visible : Entry → Bool → Option String
  | .named name true, true => some name
  | .named name false, _ => some name
  | _, _ => none

structure Record where
  left : String
  first : Bool
  second : Bool
  right : String

def pick (r : Record) : Option String :=
  if r.second then some r.left else some r.right

def enabled (r : Record) : Option String :=
  if r.first then some r.right else none

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean visible

example := visible.certified.total

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pick

example := pick.certified.total

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean enabled

example := enabled.certified.total

open Lean Compiler.LCNF
open CertiLean.EndToEnd RecordTest
open CertiLean.Runtime (State)
open CertiLean.Source.Claim (Image)
open CertiLean.CompCert.V318.Concrete.Runtime (SourceValue)

/-- Out-of-range offsets cannot give a caller witness. -/
example (r : Root) {off : Nat} {b : UInt8} (chosen : r.byte = some (off, b)) :
    ¬ r.info.ssize ≤ off := by
  have fits := r.bound
  simp [chosen] at fits
  exact Nat.not_le.mpr fits

/-- A read must use the selected field and the actual number of header words. -/
example (r : Root) (l : LetDecl .impure) (x : FVarId) (words pos off : Nat) (b : UInt8)
    (load : l.value = .sproj words off x) (chosen : r.byte = some (pos, b))
    (wrong : off ≠ pos ∨ words ≠ r.info.size + r.info.usize) :
    next? r (fun _ => some .root) l = none := by
  rcases wrong with h | h <;> simp [RecordTest.next?, load, chosen, h]

/-- Two incompatible observations cannot hold on a shared root. -/
example {a b : Root} {s : State} {v : SourceValue} {off : Nat}
    (x : a.byte = some (off, 0)) (y : b.byte = some (off, 1))
    (left : Seen a s v) (right : Seen b s v) : False := by
  cases left with
  | immediate empty =>
    have fits := a.bound
    simp [x] at fits
    simp [Root.empty] at empty
    omega
  | allocated first _ fields _ _ _ read _ =>
    cases right with
    | allocated second _ payload _ _ _ seen _ =>
      cases first.symm.trans second
      cases fields.symm.trans payload
      have : some (0 : UInt8) = some 1 := (read _ _ x).symm.trans (seen _ _ y)
      contradiction

/-- A partial root or unboxed byte never becomes a returned object. -/
example (x : FVarId) : finish (fun _ => some .root) 1 (.return x) = none := rfl

example (x : FVarId) : finish (fun _ => some (.byte 1)) 1 (.return x) = none := rfl

/-- An unchecked retain rejects an immediate child. -/
example (x : FVarId) : finish (fun _ => some (.child (.tagged 0))) 2
    (.inc x 1 false false (.return x)) = none := rfl

/-- The checked variant can retain the same immediate child. -/
example (x : FVarId) : finish (fun _ => some (.child (.tagged 0))) 2
    (.inc x 1 true false (.return x)) = some (.tagged 0) := rfl

end CertiLeanTest.Certify.RecordTests
