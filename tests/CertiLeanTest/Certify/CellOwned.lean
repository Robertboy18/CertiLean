/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.EndToEnd.Closing.Route.RunCells
import CertiLean.EndToEnd.Closing.Route.CellState
import CertiLean.Program.Ground.Name
import CertiLean.Tactic.Axioms

/-! # Ownership checks while filling cached arrays -/

namespace CertiLeanTest.Certify.CellOwned

open CertiLean.Runtime CertiLean.Source.Model CertiLean.EndToEnd.CellReplay
open CertiLean.EmitC.ToClight

#assert_axioms copyFrozen arrayAt_sound decNames_sound primitiveAt_sound
#assert_axioms knownName_eq readTable_eq

open CertiLean.EndToEnd
#assert_axioms StaticPlan.replayState_eq

-- The final address lies beyond a complete block of entries. A duplicate
-- target selects its first position, an absent target the allocation frontier.
private def layout : StaticPlan where
  positions := List.replicate 16 0 ++ [16, 16]
  table := List.replicate 16 none ++ [some (.array [.static 16, .static 32])]

example : (layout.replayState.heap 17).map (·.payload) =
    some (.array 2 2 [.heap 16, .heap 18]) := by rfl
example : layout.replayState.heap 18 = none := by rfl

-- A full bucket of matching suffixes still distinguishes the enclosing names.
example : knownName (List.replicate 8 `A.c) `B.c = false := by decide +kernel
example : knownName (List.replicate 8 `A.c) `A.c = true := by decide +kernel

private def shared := (arrayObject 1 [.tagged 0]).withReferences .uncounted

-- An update of a persistent array preserves the old object and returns a private copy.
example : (arrayAt ``Array.uset [.tagged 0, .heap 0, .scalar (.usize 0), .tagged 1, .tagged 0]
    (State.empty.allocate shared).1).map (fun (s, v) => (s.heap 0, s.heap 1, v)) =
    some (some shared, some (arrayObject 1 [.tagged 1]), .heap 1) := by rfl

-- Overwriting an owned slot releases its final reference.
private def own := ((State.empty.allocate (.initialString "!")).1.allocate
  (arrayObject 1 [.heap 0])).1

example : (arrayAt ``Array.set [.tagged 0, .heap 1, .tagged 0, .tagged 0, .tagged 0]
    own).map (fun (s, v) => (s.heap 0, s.heap 1, v)) =
    some (none, some (arrayObject 1 [.tagged 0]), .heap 1) := by rfl

-- Even if the proof argument has been erased the index must be in bounds.
example : arrayAt ``Array.getInternal [.tagged 0, .heap 1, .tagged 1, .tagged 0] own = none := by rfl

-- Reading the same address twice is insufficient for name equality.
-- Every node must carry the hash of the reconstructed name.
private def named (w : UInt64) :=
  (State.empty.allocate (nameObject 2 [.tagged 0, .tagged 3] w)).1

example : (decNames (named (nameHash (.num .anonymous 3))) (.heap 0) (.heap 0)).map Prod.snd =
    some (.scalar (.uint8 1)) := by decide +kernel

example : decNames (named 0) (.heap 0) (.heap 0) = none := by rfl

end CertiLeanTest.Certify.CellOwned
