/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Certify.Certify

/-! # Compiled calls of the cell table and the forced thunk read -/

namespace CertiLeanTest.Certify.CellCalls

def delayed {α : Type} (c : Unit → α) := Thunk.mk c
def forced {α : Type} (v : α) := Thunk.pure v
def finished {α : Type} (v : α) := Task.pure v
def read {α : Type} (t : Thunk α) := t.get
def ref {α : Type} (v : α) := ST.Prim.mkRef (σ := IO.RealWorld) v
def get {α : Type} (p : ST.Ref IO.RealWorld α) := ST.Prim.Ref.get p

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean delayed

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean forced

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean finished

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean read

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean ref

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean get

end CertiLeanTest.Certify.CellCalls
