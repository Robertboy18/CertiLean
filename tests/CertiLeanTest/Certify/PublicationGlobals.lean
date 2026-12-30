/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

import CertiLean.Tactic.Certify.Linked

/-!
# Publication chains through the globals of a module initializer

The global of `bytes` is no static object: its value comes from the once cell of
`Array.replicate 4 0`, and the module initializer assigns it by `_init_l_bytes()` and
`lean_mark_persistent`. `host` packs that global with a scalar field, `pair` reads two globals and
`hostInst` returns the global of `host`. For each, `refines_published_chain` runs the initializers
from the initial memory (`Closing.Pack.ChainReturns` for the getter of one cell, otherwise
`Closing.Pack.ReadReturns`) with no premise on statics or cells. Each claim is of the one function;
the stages (`Prefix.replicate`, `Prefix.pack`, `Prefix.global`, `Prefix.reads`) hold for every
program.
-/

namespace CertiLean.Tactic.PublicationGlobalsTests

open CertiLean.EndToEnd.Closing.Pack

/-- Four bytes, published by a once cell. -/
def bytes : Array UInt8 := Array.replicate 4 0

/-- An object with a scalar field. -/
structure Host where
  bytes : Array UInt8
  port : UInt16

/-- Reads the global of `bytes`. -/
def host : Host := ⟨bytes, 80⟩

/-- Returns the global of `host`. -/
instance hostInst : Inhabited Host := ⟨host⟩

/-- Reads the globals of `bytes` and `host`. -/
def pair : Array UInt8 × Host := (bytes, host)

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean bytes

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms bytes.certified.refines bytes.certified.total

example : ∃ read path, ChainReturns bytes.certified.input read path :=
  ⟨_, _, bytes.certified.refines_published_chain ⟨fun _ _ => none⟩⟩

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms bytes.certified.refines_published_chain

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean host

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms host.certified.refines host.certified.total

example : ∃ read path, ChainReturns host.certified.input read path :=
  ⟨_, _, host.certified.refines_published_chain ⟨fun _ _ => none⟩⟩

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms host.certified.refines_published_chain

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean hostInst

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms hostInst.certified.refines hostInst.certified.total

/-- The claim of a reader of a global replaces the premise that the global is placed. -/
example : ∃ members pointers table path,
    ReadReturns hostInst.certified.input members pointers table path :=
  ⟨_, _, _, _, hostInst.certified.refines_published_chain ⟨fun _ _ => none⟩⟩

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms hostInst.certified.refines_published_chain

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pair

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms pair.certified.refines pair.certified.total

example : ∃ read path, ChainReturns pair.certified.input read path :=
  ⟨_, _, pair.certified.refines_published_chain ⟨fun _ _ => none⟩⟩

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms pair.certified.refines_published_chain

end CertiLean.Tactic.PublicationGlobalsTests
