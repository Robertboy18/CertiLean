/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.Certify

/-! # Constructor tests mixed with loaded bytes -/

namespace CertiLeanTest.Certify.ShapedFields

structure Details where
  label : String
  flag : Bool

inductive Message (α : Type) where
  | accept (data : α)
  | retry (data : α) (reason : Details)

def flagged {α : Type} (m : Message α) : Bool :=
  match m with
  | .accept _ => false
  | .retry _ d => d.flag

inductive Shade where
  | light
  | dark

inductive Tree (α : Type) where
  | tip
  | node (shade : Shade) (value : α) (left right : Tree α)

def isDark {α : Type} (t : Tree α) : Bool :=
  match t with
  | .node .dark _ _ _ => true
  | _ => false

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean flagged

example := @flagged.certified.total

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean isDark

example := @isDark.certified.total

open CertiLean.EndToEnd.ProjectTest

private def loaded (tag : Nat) (b : UInt8) : Path :=
  .stored true ⟨.anonymous, tag, 0, 0, 1⟩ 0 b

/-- Changing just the observed byte invalidates the same caller. -/
example :
    let (image, root) := sample (loaded 1 1)
    reads image.source.heap (loaded 1 0) root.source = false := rfl

/-- Changing just the selected constructor invalidates the same caller. -/
example :
    let (image, root) := sample (loaded 1 1)
    reads image.source.heap (loaded 0 1) root.source = false := rfl

/-- A one-byte load at the end of a one-byte area has no valid witness. -/
example : valid (.stored false ⟨.anonymous, 0, 0, 0, 1⟩ 1 0) = false := rfl

end CertiLeanTest.Certify.ShapedFields
