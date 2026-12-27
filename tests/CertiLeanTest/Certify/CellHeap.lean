import CertiLean.EndToEnd.Closing.Route.CellBuilder
import CertiLean.EndToEnd.Closing.Route.CellFrames
import CertiLean.EndToEnd.Closing.Route.CellSmall
import CertiLean.EndToEnd.Closing.Route.RunCells
import CertiLean.Tactic.Axioms

/-! # The representations of the source state in the replay of initializers -/

namespace CertiLeanTest.Certify.CellHeap

open CertiLean.EndToEnd.CellBuilder (keeps)
open CertiLean.EndToEnd.CellReplay CertiLean.Runtime CertiLean.Source

/-- info: #assert_axioms: checked 25, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms Tree.allBelow_iff CertiLean.EndToEnd.CellBuilder.keeps_eq
  CertiLean.EndToEnd.CellBuilder.cachedUsing_eq smallSteps_eq
  Tree.find_set Tree.find_setAll Cached.view_adopt Cached.view_write Cached.force_eq Local.prim
  table_local unaryCall_local appendText_local pushText_local copyPush_local copyByte_local externalCall_local
  primitive_local evalLet?_local release_sound pathIn_sound invokeAt_sound run_sound hashText_sound mixCall_sound

-- The kernel evaluates reads and writes of the tree on every side of the root.
example : (((Tree.leaf.set 'a' 0).set 'b' 5).set 'c' 6).find 5 = some 'b' := rfl
example : (((Tree.leaf.set 'a' 0).set 'b' 5).set 'c' 5).find 5 = some 'c' := rfl
example : (((Tree.leaf.set 'a' 0).set 'b' 5).set 'c' 6).find 2 = none := rfl

private def text : HeapObject := .initialString "a"

/-- One object at address `0`, with two free addresses above it. -/
private def start : State := { State.empty with heap := fun a => if a = 0 then some text else none, next := 1 }

-- A new object, a freed one and an old one, read through the tree and through the heap below it.
private noncomputable def later : Cached :=
  Stored.adopt (Cached.ofState start) [] (start.allocate (.initialString "b")).1

example : later.view.heap 1 = some (.initialString "b") := rfl
example : later.view.heap 0 = some text := rfl
example : (eraseAt later 0).view.heap 0 = none := rfl
example : (eraseAt later 0).view.heap 1 = some (.initialString "b") := rfl
example : later.next = 2 := rfl

/-- A published base object, before and after a changed location shadows it. -/
private def published : Cached :=
  .ofState (start.replaceObject 0 (text.withReferences .uncounted))

-- Check both subtrees, including an object exactly at the bound.
example : (((Tree.leaf.set true 0).set true 5).set false 6).allBelow id 6 = true := rfl
example : (((Tree.leaf.set true 0).set true 5).set false 6).allBelow id 7 = false := rfl
example : (((Tree.leaf.set true 0).set false 5).set true 6).allBelow id 6 = false := rfl

-- The original addresses must still be present and uncounted.
example : keeps published 1 = true := rfl
example : keeps (eraseAt published 0) 1 = false := rfl
example : keeps (eraseAt published 1) 1 = true := rfl
example : keeps (replaceAt published 0 text) 1 = false := rfl

-- A counted base entry can be made persistent by an update.
example : keeps later 1 = false := rfl
example : keeps (replaceAt later 0 (text.withReferences .uncounted)) 1 = true := rfl

/-- Observe a primitive step with an empty cell table, or a table that shadows the name. -/
private def scalarStep (f : Lean.Name) (vs : List Value) (cell : Option Value := none) :
    Option Value :=
  (smallSteps primitiveAt true (fun _ => cell) f vs State.empty).map Prod.snd

-- Tagged arithmetic saturates subtraction and falls back to a heap allocation on overflow.
example : scalarStep ``Nat.add [.tagged 8, .tagged 9] = some (.tagged 17) := rfl
example : scalarStep ``Nat.sub [.tagged 2, .tagged 4] = some (.tagged 0) := rfl
example : scalarStep ``Nat.add [.tagged (Model.bound - 1), .tagged 1] = some (.heap 0) := rfl

-- A shadowed name is still a nullary read. An invalid input cannot reach a small result.
example : scalarStep ``Nat.add [.tagged 8, .tagged 9] (some (.tagged 1)) = none := rfl
example : scalarStep ``Nat.add [] (some (.tagged 1)) = some (.tagged 1) := rfl
example : scalarStep ``USize.ofNat [.tagged Model.bound] = none := rfl

-- Comparisons return a byte. Check both outcomes and the two scalar widths.
example : scalarStep ``Nat.decLt [.tagged 4, .tagged 4] = some (.scalar (.uint8 0)) := rfl
example : scalarStep ``UInt8.decLe [.scalar (.uint8 8), .scalar (.uint8 8)] =
    some (.scalar (.uint8 1)) := rfl
example : scalarStep ``UInt32.decEq [.scalar (.uint32 3), .scalar (.uint32 4)] =
    some (.scalar (.uint8 0)) := rfl

-- The last write of a local wins, and a new frame has no local.
example (s : Cached) (x : Lean.FVarId) (v w : Value) :
    ((s.write x v).write x w).view.read x = some w := by
  rw [Cached.view_write, State.read_write]
  simp
example (s : Cached) (x : Lean.FVarId) : (Stored.view (Stored.enter s)).read x = none := rfl

-- A step that changes an old object is not local without its address, so the tree cannot miss the change.
example : ¬ Local [] start (start.eraseObject 0) := by
  intro step
  have same := step.same 0 List.not_mem_nil (.inl Nat.one_pos)
  simp [start, State.eraseObject, Heap.erase] at same

example : Local [0] start (start.eraseObject 0) := (Local.refl ..).eraseObject List.mem_cons_self

-- Both representations run a release to the same heap.
example : (release 1 [.heap 0] (Cached.ofState start)).map (fun s => s.view.heap 0) =
    (release 1 [.heap 0] start).map fun s => s.heap 0 := rfl

end CertiLeanTest.Certify.CellHeap
