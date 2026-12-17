/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Heap.TypeTable

/-!
# The typed shape at three levels

Three types stand for `structure Outer where mid : Mid`, `structure Mid where inner : Inner` and an
inductive `Inner` with a constructor `leaf` without fields and a constructor `node` with one
object field that is not a value of the family. `table` is their type table: type `0` is `Outer`,
whose field `0` has type `1`; type `1` is `Mid`, whose field `0` has type `2`; type `2` is `Inner`.

* `read_twice`: two field reads below the typed shape of `Outer` give the typed shape of `Inner`
  (`fieldShape`, kernel evaluation), so the shape is known two levels down, which no `tree`,
  `treeAt` or `fields` shape states.
* `covers`: the table covers the typed shape of `Outer` at type `0` (`TypeTable.CoversShape`, its
  tags are below `UInt32.size`).
* `outer_typed`: in a heap with a `node` object at address `0`, a `Mid` object at address `1`
  whose field is address `0` and an `Outer` object at address `2` whose field is address `1`,
  address `2` has the typed shape of `Outer` (`TypeTable.Holds.shape` from `TypeTable.Holds`).
* `inner_constructor`: a value of the typed shape of `Inner` has the constructor shape of the
  layouts of `Inner` (`ObjectShape.Holds.mono`).

These are one example of the general statements of `Heap/Shape.lean` and `Heap/TypeTable.lean`,
which hold for every type table and heap.
-/

namespace CertiLeanTest.Heap.TypedShape

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.Simulation.Concrete.Heap

/-- The constructor of `Outer` and of `Mid`: one object field. -/
def wrapInfo : CtorInfo := { name := `Wrap.mk, cidx := 0, size := 1, usize := 0, ssize := 0 }

/-- `Inner.leaf`: no field. -/
def leafInfo : CtorInfo := { name := `Inner.leaf, cidx := 0, size := 0, usize := 0, ssize := 0 }

/-- `Inner.node`: one object field outside the family. -/
def nodeInfo : CtorInfo := { name := `Inner.node, cidx := 1, size := 1, usize := 0, ssize := 0 }

/-- The type table of `Outer`, `Mid` and `Inner`. -/
def table : TypeTable :=
  [[(.ofInfo wrapInfo, [(0, 1)])], [(.ofInfo wrapInfo, [(0, 2)])],
    [(.ofInfo leafInfo, []), (.ofInfo nodeInfo, [])]]

/-- Two reads below the typed shape of `Outer` have the typed shape of `Inner`. -/
theorem read_twice :
    fieldShape (fieldShape (some (.typed table 0)) 0) 0 = some (.typed table 2) := by
  decide +kernel

/-- The table covers the typed shape of `Outer` at its type. -/
theorem covers : table.CoversShape 0 (.typed table 0) = true := by decide +kernel

/-- A `node` object whose field is a tagged payload. -/
def nodeObject : CertiLean.Runtime.HeapObject := .initialConstructor nodeInfo [.tagged 5]

/-- A `Mid` object whose field is address `0`. -/
def midObject : CertiLean.Runtime.HeapObject := .initialConstructor wrapInfo [.heap 0]

/-- An `Outer` object whose field is address `1`. -/
def outerObject : CertiLean.Runtime.HeapObject := .initialConstructor wrapInfo [.heap 1]

/-- The three objects at the addresses `0`, `1` and `2`. -/
def state : CertiLean.Runtime.State :=
  (((CertiLean.Runtime.State.empty.allocate nodeObject).1.allocate midObject).1.allocate
    outerObject).1

/-- Address `0` is a value of `Inner`. -/
theorem inner_holds : table.Holds state.heap 2 (.heap 0) :=
  .heap 2 0 nodeObject rfl (.ofInfo nodeInfo) [] (by simp [table, TypeTable.entries])
    ⟨rfl, _, _, _, rfl, rfl, rfl, rfl⟩ fun _ _ _ _ _ _ _ member _ => nomatch member

/-- Address `1` is a value of `Mid`. -/
theorem mid_holds : table.Holds state.heap 1 (.heap 1) := by
  refine .heap 1 1 midObject rfl (.ofInfo wrapInfo) [(0, 2)] (by simp [table, TypeTable.entries])
    ⟨rfl, _, _, _, rfl, rfl, rfl, rfl⟩ ?_
  intro objectFields _ _ payload index child field member found
  simp only [midObject, CertiLean.Runtime.HeapObject.initialConstructor,
    CertiLean.Runtime.Payload.constructor.injEq] at payload
  obtain ⟨rfl, -, -⟩ := payload
  simp only [List.mem_singleton, Prod.mk.injEq] at member
  obtain ⟨rfl, rfl⟩ := member
  simp only [List.getElem?_cons_zero, Option.some.injEq] at found
  subst found
  exact inner_holds

/-- Address `2` is a value of `Outer`. -/
theorem outer_holds : table.Holds state.heap 0 (.heap 2) := by
  refine .heap 0 2 outerObject rfl (.ofInfo wrapInfo) [(0, 1)] (by simp [table, TypeTable.entries])
    ⟨rfl, _, _, _, rfl, rfl, rfl, rfl⟩ ?_
  intro objectFields _ _ payload index child field member found
  simp only [outerObject, CertiLean.Runtime.HeapObject.initialConstructor,
    CertiLean.Runtime.Payload.constructor.injEq] at payload
  obtain ⟨rfl, -, -⟩ := payload
  simp only [List.mem_singleton, Prod.mk.injEq] at member
  obtain ⟨rfl, rfl⟩ := member
  simp only [List.getElem?_cons_zero, Option.some.injEq] at found
  subst found
  exact mid_holds

/-- **Address `2` has the typed shape of `Outer`.** -/
theorem outer_typed : (ObjectShape.typed table 0).Holds state.heap (.heap 2) :=
  outer_holds.shape covers

/-- A value of the typed shape of `Inner` has the constructor shape of the layouts of `Inner`. -/
theorem inner_constructor {heap : CertiLean.Runtime.Heap} {value : CertiLean.Runtime.Value}
    (holds : (ObjectShape.typed table 2).Holds heap value) :
    (ObjectShape.constructor [.ofInfo leafInfo, .ofInfo nodeInfo]).Holds heap value :=
  holds.mono (by decide +kernel)

end CertiLeanTest.Heap.TypedShape
