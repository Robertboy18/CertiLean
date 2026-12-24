/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Ownership.ResetReuseTyped
import CertiLeanTest.Ownership.ForgetCell
import CertiLeanTest.Ownership.RenameLaws
import CertiLeanTest.Ownership.ResetMasked

/-!
# Tests of the reuse arm of the `isShared` switch

`Decrements.exclusiveArm_edges_next` at `maskOneState` of
`CertiLeanTest.Ownership.ResetMasked` (cell 0 at the count 1 with the fields `.heap 1` and
`.tagged 0`), when the fast arm drops both fields.

`Tracks.reuse_slow_moved` at `movedBefore` of `CertiLeanTest.Ownership.RenameLaws` (`x` reads
the cell 0 at the count 1, its token in the frame): the logical run allocates `movedNew` at
address 1 and binds `r` to it (`movedLeft`, `movedLeft_eq`), the counted run stores the tag 1
into the cell (`moved_stores`), and `Tracks` holds at the moved state, where `r` owns the cell.
`CellStores.withLocals` at `moved_stores` with no locals. `Tracks.reuse_slow_moved_of_args`
with that store and no arguments.

`Decrements.exclusiveArm_presentExcept` at `maskOneState`;
`ChildrenPresentExcept.allocateConstructor_write` at the allocation of `movedLeft` from
`movedBefore`; `State.RenamedOn.reuseMoved_present` at `movedLeft` with the live local `r`,
which reads `.heap 1`, present outside the cell 0; and `Tracks.consumeArgs_not_cell` at
`movedLeft` for `movedOrigin` of the RenameLaws test, when the checker consumes `r`.

`Descends.supportIn_presentOutside` at `maskOneState` with the absent cell 2: the field `.heap 1`
of cell 0 descends from `.heap 0`. `Backed.supportIn_presentOutside` at `sharedLeft`
(`movedLeft` where `q` reads `.heap 1` as well) with the cell 0 for `movedShared` (`r` owns one
token, `q` borrows from `r` with none, `x` holds none): `movedShared_backed`, `shared_cell` (the
cell is counted), `shared_base` (only `r` holds a token), and the alive `q` reads an address
present outside the cell.

`Tracks.alive_presentOutside` and `Tracks.base_presentOutside` at `movedLeft` for `movedOrigin`
with the token of the cell 0 in front of the frame: the alive `r` reads `.heap 1`.
`Tracks.reuse_slow_present` at `movedOrigin` for the allocation `let a := ctor C[◾]` of the slow
arm (`slowState` of the ForgetCell test): the field `◾` is present and the checker state after
the allocation is `Backed`. `Tracks.renamedOn_reuseMoved` at `movedLeft` with the live `r`
and the unbound `q`. `Exec.reuseSwitch_slow_present` on the reuse switch `reuseCases` of the
ReuseBody test, accepted at `reuseChecked` of the ReuseCheck test, on `logicalEntry` in both runs
with the token of the exclusive cell 0 in the frame (`reuseChecked_tracks`, `reuseChecked_backed`,
`logicalEntry_children`) and the logical run `logicalEntry_exec`: after the allocation of
`D[.heap 1]` at 2, the children outside cell 0 are present, no edge points into cell 0, cell 0
still holds `oldCell`, and, as `t` is the only token, no record claims a fact about cell 0.
`Exec.resetSwitch_mixed_slow_present` at the join point `j` of `reuseDecl`
of the ResetReuse test from `ctorChecked` on `taggedCell` (cell 0 at the count 1), with the
logical run `releaseCode_logical_exec`: after the allocation of `C[◾]` at 1, cell 0 still holds
`oldCell` with no edge into it, the move renames the unbound parameter of `r`, and no record
claims a fact about cell 0. `Exec.resetSwitch_mixed_moved_tracks` there: `Tracks` at the moved
state and the counted state after the stores into cell 0. `Exec.resetSwitch_mixed_moved_entry`
there, with the target `r`: both states bind its parameter `q` to `.heap 0` and `Tracks` holds
for its entry state. `Exec.resetSwitch_mixed_moved_run` there: the body `.unreach` of `r` runs
from the moved state to the renamed result. `RelRenamedOutside.agreesOn_reuseMoved` there: the
counted state after the stores agrees with the moved locals outside the names of the switch.
`Exec.resetSwitch_mixed_moved_counted` there: the counted run of `unreach` from the moved locals
gives a counted run of `releaseCode` from `taggedCell`. `Exec.resetSwitch_mixed_moved_parts`
there gives the acceptance of `unreach` and the counted run at the same states, and every
premise of `Exec.resetSwitch_mixed_moved_lift` holds there. `Tracks.frame_tail` at the states
after the allocation of `movedLeft`, without the token of the cell 0 in the frame.
`Backed.reuseMoved` at `movedLeft` for `movedOrigin`: the allocation of `movedNew` at 1 moves
to the cell 0. `backer_alive_of_checkCodeWithFuel_jump` at a jump from `borrowState`, where
`b` borrows from `p`, to a join point with the same entry state. `Backed.reuseMoved_entry` at
the entry state `movedOrigin` of a join point `k (r)` reached by `jmp k q` from `movedSite`.
`CellStores.reuseMoved_heap` without stores at `movedBefore`.
`paramKind_of_checkCodeWithFuel_jump` at the same jump. `Backed.reuseMoved_jump` at `jmp k r`
from `movedOrigin` to a join point `k (s)`. These are examples; the laws hold
for every state.
-/

namespace CertiLeanTest.Ownership.ResetReuseLift

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.Runtime CertiLean.Source.Ownership
open CertiLean.Source.Ownership.Invariant
open CertiLeanTest.Ownership.ResetMasked CertiLeanTest.Ownership.RenameLaws

/-- The decrement of `.heap 1` frees cell 1, so the children of cell 0 are no longer present,
yet no object outside cell 0 has an edge into `next`. -/
theorem maskOneState_dropAll_edges_next :
    ∃ final, Decrements [.heap 1, .tagged 0] maskOneState final ∧
      final.heapOwnedCountExcept [0] final.next = 0 := by
  have hcovers : maskOneState.CoversExcept [] [.heap 0] [] :=
    maskOneState_entry.covers.coversExcept []
  have hnil : maskOneState.CellsOwnedBy [] [] := fun _ h => by cases h
  have hperm : ([.heap 1, .tagged 0] : List Runtime.Value).Perm ([.heap 1, .tagged 0] ++ []) :=
    List.Perm.of_eq (List.append_nil _).symm
  obtain ⟨final, hdecrements⟩ := Decrements.exists_exclusiveArm (cell := 0) (object := maskOne)
    hcovers maskOneState_entry.below hnil rfl rfl rfl hperm (by simp) maskOneState_children
  exact ⟨final, hdecrements, Decrements.exclusiveArm_edges_next hcovers
    maskOneState_entry.below maskOneState_children rfl rfl rfl hperm hdecrements⟩

/-- The three writes of the switch (`c`, `t` and `f`) change only locals, so the edge count into
`next` is the one after the decrements. -/
example {final : Runtime.State} {cells : List Address} {check token flag : Lean.FVarId}
    (h : final.heapOwnedCountExcept cells final.next = 0) :
    let C0 := ((final.write check (.scalar (.uint8 1))).write token .erased).write flag
      (.scalar (.uint8 1))
    C0.heapOwnedCountExcept cells C0.next = 0 := h

/-- The constructor of `movedNew`: index 1, no fields. -/
def movedInfo : CtorInfo := { name := `D, cidx := 1, size := 0, usize := 0, ssize := 0 }

/-- `movedLeft` is `movedBefore` after the allocation of `movedInfo` with no fields at its next
address 1, bound to `r`. -/
theorem movedLeft_eq :
    (movedBefore.allocateConstructor movedInfo []).1.write movedR (.heap movedBefore.next) =
      movedLeft := by
  have hlocals : ((movedBefore.allocateConstructor movedInfo []).1.write movedR
      (.heap movedBefore.next)).locals = movedLeft.locals := by
    funext y
    simp only [State.write, State.allocateConstructor, State.allocate, movedBefore, movedLeft]
    by_cases hr : y.name = movedR.name <;> simp [hr]
  have hheap : ((movedBefore.allocateConstructor movedInfo []).1.write movedR
      (.heap movedBefore.next)).heap = movedLeft.heap := by
    funext address
    simp only [State.write, State.allocateConstructor, State.allocate, Heap.insert, movedBefore,
      movedLeft]
    by_cases h1 : address = 1
    · subst h1
      rfl
    · by_cases h0 : address = 0
      · subst h0
        rfl
      · simp [h0, h1]
  have hnext : ((movedBefore.allocateConstructor movedInfo []).1.write movedR
      (.heap movedBefore.next)).next = movedLeft.next := rfl
  generalize (movedBefore.allocateConstructor movedInfo []).1.write movedR
    (.heap movedBefore.next) = state at hlocals hheap hnext
  cases state
  cases hlocals
  cases hheap
  cases hnext
  rfl

/-- `Holds` at `movedBefore`, related to itself, with no checker variable and the token of the
reuse cell 0 in the frame. -/
theorem movedBefore_holds : Holds [] [.heap 0] [0] movedBefore movedBefore := by
  have hedges : movedBefore.heapOwnedCountExcept [0] 0 = 0 := by
    simp [State.heapOwnedCountExcept, Heap.ownedCountUpToExcept, movedBefore, movedOld]
  refine ⟨.refl _, moved_below.heap, fun address object references h hcount => ?_,
    fun address hmem => ?_, by simp⟩
  · simp only [movedBefore] at h
    split at h
    · next ha =>
        subst ha
        cases h
        cases hcount
        rw [hedges]
        decide
    · cases h
  · simp [tokensOf] at hmem
    subst hmem
    rfl

/-- `Tracks` at the states after the allocation (`movedLeft`, `moved_holds`, `moved_values`). -/
theorem movedAlloc_tracks : Tracks .little movedOwned [.heap 0] [0]
    ((movedBefore.allocateConstructor movedInfo []).1.write movedR (.heap movedBefore.next))
    ((movedBefore.allocateConstructor movedInfo []).1.write movedR (.heap movedBefore.next)) := by
  rw [movedLeft_eq]
  exact ⟨moved_holds, moved_values⟩

/-- The record of `r` claims no fact. -/
theorem movedAlloc_factsOff : FactsOff movedOwned
    ((movedBefore.allocateConstructor movedInfo []).1.write movedR (.heap movedBefore.next)) 0 := by
  intro entry hmem _ _
  simp only [movedOwned, List.mem_singleton] at hmem
  subst hmem
  exact ⟨fun _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩

/-- `Tracks.reuse_slow_moved`: `Tracks` at the moved state of `movedLeft` and the counted state
after the store of the tag 1, with no frame and no reuse cells. -/
theorem movedAlloc_moved : Tracks .little movedOwned [] []
    (((movedBefore.allocateConstructor movedInfo []).1.write movedR
      (.heap movedBefore.next)).reuseMoved 0 movedBefore.next)
    { movedBefore.replaceObject 0 (movedOld.withTag 1) with
      locals := (((movedBefore.allocateConstructor movedInfo []).1.write movedR
        (.heap movedBefore.next)).reuseMoved 0 movedBefore.next).locals } :=
  Tracks.reuse_slow_moved (dead := [`r]) (old := movedOld) (reused := movedOld.withTag 1)
    movedBefore_holds movedAlloc_tracks movedAlloc_factsOff moved_below (by simp [movedR])
    (by simp [movedBefore]) rfl moved_stores
    (Heap.insert_self movedBefore.heap 0 _) rfl (fun _ h => by cases h)

/-- `Tracks.reuse_slow_moved_of_args`: the state of `movedAlloc_moved`, with the store of the tag
1 run from `movedBefore` without locals, and the empty argument list of `movedInfo`. -/
example (primitives logicalPrimitives : Runtime.Primitives) : Tracks .little movedOwned [] []
    (((movedBefore.allocateConstructor movedInfo []).1.write movedR
      (.heap movedBefore.next)).reuseMoved 0 movedBefore.next)
    { movedBefore.replaceObject 0 (movedOld.withTag 1) with
      locals := (((movedBefore.allocateConstructor movedInfo []).1.write movedR
        (.heap movedBefore.next)).reuseMoved 0 movedBefore.next).locals } :=
  Tracks.reuse_slow_moved_of_args (dead := [`r]) (old := movedOld) (reused := movedOld.withTag 1)
    (primitives := primitives) (logicalPrimitives := logicalPrimitives) (args := [])
    (values := []) (atJump := { movedBefore with locals := fun _ => none })
    (stored := { movedBefore.replaceObject 0 (movedOld.withTag 1) with locals := fun _ => none })
    movedBefore_holds movedAlloc_tracks movedAlloc_factsOff moved_below
    (by simp [movedR]) (by simp [movedBefore]) rfl rfl rfl (moved_stores.withLocals fun _ => none)
    (Heap.insert_self movedBefore.heap 0 _) .nil .nil rfl (fun _ h => by cases h)


/-- `Decrements.exclusiveArm_presentExcept`: after the decrements of both fields of cell 0, every
object outside cell 0 keeps present children and none has an edge into cell 0. -/
theorem maskOneState_dropAll_presentExcept :
    ∃ final, Decrements [.heap 1, .tagged 0] maskOneState final ∧
      ChildrenPresentExcept final 0 ∧ final.heapOwnedCountExcept [0] 0 = 0 := by
  have hcovers : maskOneState.CoversExcept [] [.heap 0] [] :=
    maskOneState_entry.covers.coversExcept []
  have hnil : maskOneState.CellsOwnedBy [] [] := fun _ h => by cases h
  have hperm : ([.heap 1, .tagged 0] : List Runtime.Value).Perm ([.heap 1, .tagged 0] ++ []) :=
    List.Perm.of_eq (List.append_nil _).symm
  obtain ⟨final, hdecrements⟩ := Decrements.exists_exclusiveArm (cell := 0) (object := maskOne)
    hcovers maskOneState_entry.below hnil rfl rfl rfl hperm (by simp) maskOneState_children
  exact ⟨final, hdecrements, Decrements.exclusiveArm_presentExcept hcovers
    maskOneState_entry.below maskOneState_children rfl rfl rfl hperm hdecrements⟩

/-- The one object of `movedBefore` is the cell 0, and nothing has an edge into it. -/
theorem movedBefore_presentExcept : ChildrenPresentExcept movedBefore 0 ∧
    movedBefore.heapOwnedCountExcept [0] 0 = 0 := by
  refine ⟨fun address object hne hlookup => ?_, ?_⟩
  · simp [movedBefore, hne] at hlookup
  · simp [State.heapOwnedCountExcept, Heap.ownedCountUpToExcept, movedBefore, movedOld]

/-- `ChildrenPresentExcept.allocateConstructor_write`: the allocation of `movedInfo` with no
fields at address 1 and the binding of `r` give `movedLeft`, whose objects outside cell 0 have
present children, with no edge into cell 0. -/
theorem movedLeft_presentExcept : ChildrenPresentExcept movedLeft 0 ∧
    movedLeft.heapOwnedCountExcept [0] 0 = 0 := by
  have h := ChildrenPresentExcept.allocateConstructor_write (fields := [])
    movedBefore_presentExcept.1 movedBefore_presentExcept.2 (by decide) (fun _ h => by cases h)
    (by simp) movedInfo movedR (.heap movedBefore.next)
  rwa [movedLeft_eq] at h

/-- `State.RenamedOn.reuseMoved_present`: moving address 1 to the cell 0 renames `movedLeft` on
the addresses present outside cell 0 and the live local `r`. -/
theorem moved_pair_present : State.RenamedOn (reuseRename 0 1) (PresentOutside movedLeft 0)
    (· = movedR) movedLeft (movedLeft.reuseMoved 0 1) :=
  State.RenamedOn.reuseMoved_present (by decide) rfl (.refl _) moved_holds.below
    movedLeft_presentExcept.1 movedLeft_presentExcept.2 fun y value hy hvalue => by
      subst hy
      simp [movedLeft, movedR, State.read] at hvalue
      subst hvalue
      exact Value.supportIn_heap ⟨by decide, rfl⟩

/-- `Tracks.consumeArgs_not_cell` at `movedLeft` for `movedOrigin`, whose frame holds the token
of cell 0: the checker consumes the token of `r`, whose value is not the cell. -/
example (primitives : Runtime.Primitives) : Runtime.Value.heap 0 ∉ [Runtime.Value.heap 1] := by
  have hread : movedLeft.read movedR = some (.heap 1) := by simp [movedLeft, State.read]
  have hargs : EvalArgs (Runtime.model primitives) movedLeft [.fvar movedR] [.heap 1] :=
    .cons (.fvar hread) .nil
  exact Tracks.consumeArgs_not_cell (byteOrder := .little) (frame := []) (object := movedOld)
    (middle := [(movedR, { kind := .owned 0 }), (movedX, { kind := .owned 0 })])
    ⟨moved_origin_holds, moved_origin_values⟩ (by simp [movedLeft]) rfl rfl hargs

/-- `Descends.supportIn_presentOutside` at `maskOneState` with the absent cell 2: the field
`.heap 1` of cell 0 is present outside the cell, as `.heap 0` is. -/
example : (Runtime.Value.heap 1).SupportIn (PresentOutside maskOneState 2) := by
  have hdescends : Descends maskOneState (.heap 0) (.heap 1) := by
    refine .child .refl (by decide) fun object hlookup => ?_
    simp only [maskOneState, ↓reduceIte, Option.some.injEq] at hlookup
    subst hlookup
    exact ⟨[.heap 1, .tagged 0], rfl, by simp⟩
  have hedges : maskOneState.heapOwnedCountExcept [2] 2 = 0 := by
    simp [State.heapOwnedCountExcept, Heap.ownedCountUpToExcept, Heap.ownedContribution,
      HeapObject.synchronousOwnedCount, Payload.synchronousChildren?, maskOneState, maskOne,
      CertiLeanTest.Ownership.Invariant.cell]
  exact hdescends.supportIn_presentOutside (maskOneState_children.except 2)
    maskOneState_entry.below hedges (Value.supportIn_heap ⟨by decide, rfl⟩)

/-- The local `q`. -/
def movedQ : FVarId := ⟨`q⟩

/-- `movedLeft` where `q` reads `.heap 1` as well. -/
def sharedLeft : Runtime.State where
  locals := fun y => if y.name = movedQ.name then some (.heap 1) else movedLeft.locals y
  heap := movedLeft.heap
  next := movedLeft.next

/-- `r` owns one token, `q` borrows from `r` with none, `x` holds none. -/
def movedShared : Source.Ownership.State :=
  [(movedR, { kind := .owned 1 }), (movedQ, { kind := .borrowed [movedR] 0 }),
    (movedX, { kind := .owned 0 })]

/-- `Backed` for `movedShared` on `sharedLeft`: `q`'s value is `r`'s. -/
theorem movedShared_backed : Backed movedShared [] sharedLeft sharedLeft := by
  intro entry hmem value hread
  simp only [movedShared, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl
  · trivial
  · refine .inr ⟨movedR, List.mem_singleton_self _, by simp [movedShared], value, ?_, .refl⟩
    simpa [sharedLeft, movedLeft, movedQ, movedR, State.read] using hread
  · trivial

/-- The object at the cell 0 of `sharedLeft` is counted. -/
theorem shared_cell : ∀ object, sharedLeft.heap 0 = some object →
    object.header.references ≠ .uncounted := by
  intro object h
  change movedLeft.heap 0 = some object at h
  simp [movedLeft] at h
  subst h
  simp [movedOld]

/-- Of `movedShared`, only `r` holds a token, and it reads `.heap 1`, present outside cell 0. -/
theorem shared_base : ∀ y var value, movedShared.get? y = some var →
    (0 < var.kind.tokens ∨ var.kind = .scalar ∨ var.kind = .persistent) →
    sharedLeft.read y = some value → value.SupportIn (PresentOutside sharedLeft 0) := by
  intro y var value hget hkind hread
  have hmem := mem_of_get? hget
  simp only [movedShared, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [sharedLeft, movedLeft, movedQ, movedR, State.read] at hread
    subst hread
    exact Value.supportIn_heap ⟨by decide, rfl⟩
  · simp [Kind.tokens] at hkind
  · simp [Kind.tokens] at hkind

/-- `Backed.supportIn_presentOutside` at `sharedLeft` with the cell 0: the alive `q`, which holds
no token and borrows from `r`, reads `.heap 1`, present outside the cell. -/
example : (Runtime.Value.heap 1).SupportIn (PresentOutside sharedLeft 0) :=
  Backed.supportIn_presentOutside movedShared_backed (.refl _) movedLeft_presentExcept.1
    moved_holds.below (movedLeft_edges [0] 0) (fun _ h => by cases h) shared_cell shared_base
    (movedShared.length + 1) movedQ (by decide) _
    (by simp [sharedLeft, movedQ, State.read])

/-- `Backed` for `movedOrigin` on `movedLeft` with the empty frame: both records are owned. -/
theorem movedOrigin_backedRest : Backed movedOrigin [] movedLeft movedLeft := by
  intro entry hmem value _
  simp only [movedOrigin, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl <;> trivial

/-- `Tracks.alive_presentOutside` at `movedLeft` for `movedOrigin`, whose frame holds the token
of the exclusive cell 0: the alive `r` reads `.heap 1`, present outside the cell (`x`, which
reads the cell, is not alive). -/
example : (Runtime.Value.heap 1).SupportIn (PresentOutside movedLeft 0) :=
  Tracks.alive_presentOutside (byteOrder := .little) (frame := []) (object := movedOld)
    ⟨moved_origin_holds, moved_origin_values⟩ movedOrigin_backedRest movedLeft_presentExcept.1
    movedLeft_presentExcept.2 (by simp [movedLeft]) rfl movedR (by decide) _
    (by simp [movedLeft, movedR, State.read])

/-- `Tracks.base_presentOutside` at `movedLeft` for `movedOrigin`: `r` holds a token. -/
example : (Runtime.Value.heap 1).SupportIn (PresentOutside movedLeft 0) :=
  Tracks.base_presentOutside (byteOrder := .little) (frame := []) (object := movedOld)
    ⟨moved_origin_holds, moved_origin_values⟩ (by simp [movedLeft]) rfl movedR
    { kind := .owned 1 } _ rfl (.inl (by decide))
    (by simp [movedLeft, movedR, State.read])

/-- `Tracks.reuse_slow_present` at `movedOrigin` for the allocation `let a := ctor C[◾]` of the
slow arm, with `r` as the reset variable: the field `◾` is present, and `slowState` of the
ForgetCell test is `Backed` after the allocation at the address 2. -/
example (primitives : Runtime.Primitives) (ctx : Ctx) :
    PresentValue movedLeft Runtime.Value.erased ∧
      Backed ForgetCell.slowState []
        ((movedLeft.allocateConstructor ReuseCheck.oldCtor [.erased]).1.write
          ResetReuse.allocLet.fvarId (.heap movedLeft.next))
        ((movedLeft.allocateConstructor ReuseCheck.oldCtor [.erased]).1.write
          ResetReuse.allocLet.fvarId (.heap movedLeft.next)) := by
  have h := Tracks.reuse_slow_present (primitives := primitives) (ctx := ctx)
    (object := movedOld) (t := movedR) (var := { kind := .owned 1 })
    (decl := ResetReuse.allocLet) (info := ReuseCheck.oldCtor) (args := #[.erased])
    (fields := [.erased]) ForgetCell.movedOrigin_tracks movedOrigin_backedRest
    movedLeft_presentExcept.1 movedLeft_presentExcept.2 (by simp [movedLeft]) rfl rfl rfl
    (ForgetCell.slowState_letValue ctx)
    (by simp [movedOrigin, movedR, movedX, ResetReuse.allocLet]) (.cons .erased .nil)
    (fun x hx => by simp at hx)
  exact ⟨h.1 _ (List.mem_singleton_self _), h.2.2.2.2.1⟩

/-- `Tracks.renamedOn_reuseMoved` at `movedLeft` for `movedOrigin` with the live locals `r`
(alive) and `q` (unbound). -/
example : State.RenamedOn (reuseRename 0 1) (PresentOutside movedLeft 0)
    (· ∈ [movedR, movedQ]) movedLeft (movedLeft.reuseMoved 0 1) :=
  Tracks.renamedOn_reuseMoved (byteOrder := .little) (frame := []) (object := movedOld)
    ⟨moved_origin_holds, moved_origin_values⟩ movedOrigin_backedRest movedLeft_presentExcept.1
    movedLeft_presentExcept.2 (by simp [movedLeft]) rfl (by decide) rfl fun y value hy hread => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact .inl (by decide)
      · simp [movedLeft, movedQ, movedR, movedX, State.read] at hread

/-- `CellStores.withLocals` at `moved_stores`: the store of the tag 1 into the cell 0 of
`movedBefore` runs the same with no locals. -/
example : CellStores 0 { movedBefore with locals := fun _ => none }
    { movedBefore.replaceObject 0 (movedOld.withTag 1) with locals := fun _ => none } :=
  moved_stores.withLocals _

/-- `Tracks.frame_tail` at `movedAlloc_tracks`: `Tracks` without the token of the cell 0 in the
frame. -/
example : Tracks .little movedOwned [] [0]
    ((movedBefore.allocateConstructor movedInfo []).1.write movedR (.heap movedBefore.next))
    ((movedBefore.allocateConstructor movedInfo []).1.write movedR (.heap movedBefore.next)) :=
  movedAlloc_tracks.frame_tail

/-- `Backed.reuseMoved` at `movedLeft` for `movedOrigin` with the empty frame: the allocation of
`movedNew` at 1, with no fields, moves to the cell 0, and `Backed` holds at the moved state. -/
example : Backed movedOrigin [] (movedLeft.reuseMoved 0 1) (movedLeft.reuseMoved 0 1) :=
  Backed.reuseMoved (allocated := movedNew) (fields := []) movedOrigin_backedRest
    movedLeft_presentExcept.1 moved_holds.below movedLeft_presentExcept.2 rfl (by decide)
    (by simp [movedLeft]) rfl (by simp [movedNew]) (fun _ h => by cases h)
    (fun object h => by
      simp [movedLeft] at h
      subst h
      simp [movedOld])
    (fun object' h => by
      simp [State.reuseMoved, reuseUnrename, movedLeft] at h
      subst h
      rfl)
    (fun address hne hlt => absurd (Nat.lt_one_iff.mp hlt) hne) rfl
    (fun address object h0 h1 h => by simp [movedLeft, h0, h1] at h)
    (fun _ h => by cases h)
    (fun entry hmem backers tokens hk => by
      simp only [movedOrigin, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl <;> cases hk)

/-- `p` (`uniqFVarId 1`) owns one token and `b` (`uniqFVarId 2`) borrows from `p` without one. -/
def borrowState : CertiLean.Source.Ownership.State :=
  [(uniqFVarId 2, { kind := .borrowed [uniqFVarId 1] 0 }), (uniqFVarId 1, { kind := .owned 1 })]

/-- A join point without parameters whose domain is `b` and `p` and whose entry state is
`borrowState`. -/
def borrowDomainJoin : Join where
  params := []
  domain := [uniqFVarId 2, uniqFVarId 1]
  entry := borrowState

/-- `backer_alive_of_checkCodeWithFuel_jump` for `jmp k` in check mode from `borrowState` to
`k := borrowDomainJoin`, for every context: the backer `p` of the borrowed entry record of `b` is
alive. -/
example (ctx : Ctx) : CertiLean.Source.Ownership.State.alive borrowState (uniqFVarId 1) = true :=
  backer_alive_of_checkCodeWithFuel_jump (fuel := 0)
    (ctx := { ctx with joins := [(uniqFVarId 6, borrowDomainJoin)], search := false })
    (target := uniqFVarId 6) (args := #[]) (out := {}) (join := borrowDomainJoin)
    (x := uniqFVarId 2) (entry := { kind := .borrowed [uniqFVarId 1] 0 }) rfl rfl rfl
    (by simp [borrowState]) (by simp [borrowState])
    (by first | rfl | simp [borrowDomainJoin])
    (by first | rfl | simp [borrowDomainJoin, borrowState]) rfl (by simp)

/-- The owned parameter `r` of the join point `movedJoin`. -/
def movedParam : Param .impure :=
  { CertiLeanTest.Ownership.Invariant.ownedParam with fvarId := movedR }

/-- A join point `k (r)` with the domain `x` whose entry state is `movedOrigin`. -/
def movedJoin : Join where
  params := [movedParam]
  domain := [movedX]
  entry := movedOrigin

/-- The jump site: `q` owns one token, `x` none. -/
def movedSite : CertiLean.Source.Ownership.State :=
  [(movedQ, { kind := .owned 1 }), (movedX, { kind := .owned 0 })]

/-- `Backed.reuseMoved_entry` for `jmp k q` in check mode from `movedSite` to `k := movedJoin`,
for every context: `Backed` at the entry state `movedOrigin` for `movedLeft`, the state after the
allocation of `movedNew` at 1 bound to `r`, holds after the move of the allocation to the cell 0
(the alive `q` reads nothing in the logical state before the write of `r`). -/
example (ctx : Ctx) : Backed movedOrigin []
    (((movedBefore.allocateConstructor movedInfo []).1.write movedR (.heap 1)).reuseMoved 0 1)
    (movedLeft.reuseMoved 0 1) := by
  have hbacked : Backed movedOrigin []
      ((movedBefore.allocateConstructor movedInfo []).1.write movedR (.heap movedBefore.next))
      movedLeft := by
    rw [movedLeft_eq]
    exact movedOrigin_backedRest
  exact Backed.reuseMoved_entry (fuel := 0)
    (ctx := { ctx with joins := [(uniqFVarId 6, movedJoin)], search := false })
    (state := movedSite) (target := uniqFVarId 6) (args := #[.fvar movedQ]) (out := {})
    (join := movedJoin) (param := movedParam) (counted := movedLeft) (allocated := movedNew)
    (fields := []) hbacked rfl rfl rfl rfl
    (by first | decide | simp [movedSite, movedQ, movedX])
    (by first | decide | simp [movedSite, movedParam, movedQ, movedX, movedR])
    (by first | decide | simp [movedJoin, movedOrigin, movedR, movedX])
    (by first | decide | simp [movedJoin, movedOrigin, movedParam, movedR, movedX])
    (by first | decide | simp [movedJoin, movedSite, movedQ, movedX]) rfl
    (fun var h backers tokens hk => by
      rw [show movedJoin.entry.lookup movedParam.fvarId = some { kind := .owned 1 } from rfl] at h
      cases h
      cases hk)
    (fun y halive value hread => by
      by_cases hy : y.name = movedX.name
      · have hyx : y = movedX := by
          cases y
          cases hy
          rfl
        subst hyx
        rw [show movedSite.alive movedX = false from rfl] at halive
        cases halive
      · simp [State.read, State.allocateConstructor, State.allocate, movedBefore, hy] at hread)
    movedLeft_presentExcept.1 moved_holds.below movedLeft_presentExcept.2 rfl (by decide)
    (by simp [movedLeft]) rfl (by simp [movedNew]) (fun _ h => by cases h)
    (fun object h => by
      simp [movedLeft] at h
      subst h
      simp [movedOld])
    (fun object' h => by
      simp [State.reuseMoved, reuseUnrename, movedLeft] at h
      subst h
      rfl)
    (fun address hne hlt => absurd (Nat.lt_one_iff.mp hlt) hne) rfl
    (fun address object h0 h1 h => by simp [movedLeft, h0, h1] at h)
    (fun _ h => by cases h)

/-- `CellStores.reuseMoved_heap` without stores at `movedBefore`: below its next address 1 and
outside the cell 0, the state with no locals and `r` bound to `.heap 0` holds the objects of the
state after the allocation of `movedInfo` at 1 and the writes of `r` and `q`. -/
example : ∀ address, address ≠ 0 → address < movedBefore.next →
    ({ movedBefore with locals := fun _ => none }.write movedR (.heap 0)).heap address =
      (((movedBefore.allocateConstructor movedInfo []).1.write movedR (.heap 1)).write movedQ
        (.heap 1)).heap address :=
  (CellStores.reuseMoved_heap (slow := movedBefore) (info := movedInfo) (fields := [])
    (x := movedR) (y := movedQ) (z := movedR) (v := .heap 1) (w := .heap 1) (u := .heap 0)
    (locals := fun _ => none) (CellStores.nil movedBefore) rfl rfl).1

/-- `paramKind_of_checkCodeWithFuel_jump` for `jmp k q` in check mode from `movedSite` to
`k := movedJoin`, for every context: `q` owns one token and is outside the domain `x`, so the
entry record of the parameter `r` is not borrowed. -/
example (ctx : Ctx) : ∀ var, movedJoin.entry.lookup movedParam.fvarId = some var →
    ∀ backers tokens, var.kind ≠ .borrowed backers tokens :=
  paramKind_of_checkCodeWithFuel_jump (fuel := 0)
    (ctx := { ctx with joins := [(uniqFVarId 6, movedJoin)], search := false })
    (state := movedSite) (target := uniqFVarId 6) (args := #[.fvar movedQ]) (out := {})
    (var := { kind := .owned 1 }) (n := 0) rfl rfl rfl rfl rfl
    (by first | decide | simp [movedSite, movedQ, movedX]) (List.mem_cons_self ..) rfl
    (by first | decide | rfl | simp [movedJoin, movedQ, movedX])

/-- The local `s`. -/
def movedS : FVarId := ⟨`s⟩

/-- The owned parameter `s` of the join point `movedJoinS`. -/
def movedParamS : Param .impure :=
  { CertiLeanTest.Ownership.Invariant.ownedParam with fvarId := movedS }

/-- A join point `k (s)` with the domain `x`: `s` owns one token, `x` none. -/
def movedJoinS : Join where
  params := [movedParamS]
  domain := [movedX]
  entry := [(movedS, { kind := .owned 1 }), (movedX, { kind := .owned 0 })]

/-- `Backed.reuseMoved_jump` for `jmp k r` in check mode from `movedOrigin` to `k := movedJoinS`,
for every context: `r` owns the allocation of `movedNew` at 1 in `movedLeft`, outside the domain
`x`, and the move to the cell 0 keeps `Backed` at the entry state with `s` bound. -/
example (ctx : Ctx) : Backed movedJoinS.entry []
    ((movedLeft.write movedS (.heap 1)).reuseMoved 0 1) (movedLeft.reuseMoved 0 1) :=
  Backed.reuseMoved_jump (fuel := 0)
    (ctx := { ctx with joins := [(uniqFVarId 7, movedJoinS)], search := false })
    (target := uniqFVarId 7) (args := #[.fvar movedR]) (out := {}) (join := movedJoinS)
    (param := movedParamS) (var := { kind := .owned 1 }) (n := 0) (allocated := movedNew)
    (fields := [])
    (Tracks.frame_tail ⟨moved_origin_holds, moved_origin_values⟩) movedOrigin_backedRest
    rfl rfl rfl rfl rfl (by first | decide | rfl) (List.mem_cons_self ..) rfl
    (by first | decide | rfl) (by simp [State.read, movedLeft])
    (by first | decide | simp [movedOrigin, movedS, movedR, movedX])
    (by first | decide | simp [movedJoinS, movedS, movedX])
    (by first | decide | simp [movedJoinS, movedParamS, movedS, movedX])
    (by first | decide | simp [movedJoinS, movedS, movedX])
    (by first | decide | simp [movedJoinS, movedOrigin, movedR, movedX]) rfl
    (fun y halive value hread => by
      by_cases hx : y.name = movedX.name
      · have hyx : y = movedX := by
          cases y
          cases hx
          rfl
        subst hyx
        rw [show movedOrigin.alive movedX = false from rfl] at halive
        cases halive
      · by_cases hr : y.name = movedR.name
        · simp [State.read, movedLeft, hr] at hread
          subst hread
          exact Value.supportIn_heap ⟨by decide, rfl⟩
        · simp [State.read, movedLeft, hr, hx] at hread)
    movedLeft_presentExcept.1 movedLeft_presentExcept.2 rfl (by decide) rfl rfl
    (by simp [movedNew]) (fun _ h => by cases h)
    (fun object h => by
      simp [movedLeft] at h
      subst h
      simp [movedOld])
    (fun object' h => by
      simp [State.reuseMoved, reuseUnrename, movedLeft] at h
      subst h
      rfl)
    (fun address hne hlt => absurd (Nat.lt_one_iff.mp hlt) hne) rfl
    (fun address object h0 h1 h => by simp [movedLeft, h0, h1] at h)
    (fun _ h => by cases h)

end CertiLeanTest.Ownership.ResetReuseLift

namespace CertiLeanTest.Ownership.ResetReuseLift.Slow

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.Runtime CertiLean.Source.Ownership
open CertiLean.Source.Ownership.Invariant
open CertiLeanTest.Ownership.ReuseBody CertiLeanTest.Ownership.ReuseCheck

/-- `logicalEntry` of the `ReuseBody` test is related to itself with the tokens `.heap 1` and
`.heap 0`: each cell has count 1 and no heap edge points to it. -/
theorem logicalEntry_entry : Entry [.heap 1, .heap 0] logicalEntry logicalEntry := by
  refine Entry.refl (fun address object hlookup => ?_)
    (fun address object references hlookup hreferences => ?_) (fun address hmem => ?_)
  · by_cases h0 : address = 0
    · subst h0; decide
    · by_cases h1 : address = 1
      · subst h1; decide
      · simp [logicalEntry, entryHeap, h0, h1] at hlookup
  · by_cases h0 : address = 0
    · subst h0
      simp [logicalEntry, entryHeap] at hlookup
      subst hlookup
      cases hreferences
      decide
    · by_cases h1 : address = 1
      · subst h1
        simp [logicalEntry, entryHeap] at hlookup
        subst hlookup
        cases hreferences
        decide
      · simp [logicalEntry, entryHeap, h0, h1] at hlookup
  · simp only [List.mem_cons, Runtime.Value.heap.injEq, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> decide

/-- `Tracks` for `reuseChecked` on `logicalEntry` with the token of the exclusive cell 0 in the
frame and the reuse cell 0: `y` holds the token of cell 1, `t` reads `◾`, and `x` points to a
cell with the layout of `C`. -/
theorem reuseChecked_tracks {byteOrder : ByteOrder} :
    Tracks byteOrder reuseChecked [.heap 0] [0] logicalEntry logicalEntry := by
  have htokens : tokensOf logicalEntry reuseChecked ++ [.heap 0] = [.heap 1, .heap 0] := by
    simp [reuseChecked, tokensOf, varTokens, logicalEntry, State.read, tId, fId, yId, xId,
      uniqFVarId, CertiLean.Source.Ownership.Kind.tokens]
  have h := Holds.of_entry (htokens ▸ logicalEntry_entry)
    (by simp [reuseChecked, tId, fId, yId, xId, uniqFVarId])
  refine ⟨⟨h.rel, h.below, h.covers.covers_of_nil.coversExcept [0], h.live, h.nodup⟩, ?_⟩
  intro entry hmem value hread
  simp only [reuseChecked, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact ⟨by simp, by simp, by simp, by simp⟩
  · exact ⟨by simp, by simp, by simp, by simp⟩
  · exact ⟨by simp, by simp, by simp, by simp⟩
  · have hx : logicalEntry.read xId = some (.heap 0) := rfl
    rw [hx] at hread
    cases hread
    refine ⟨by simp, by simp, fun info hinfo _ => ?_, by simp⟩
    cases hinfo
    refine ⟨0, rfl, by decide, fun object hobject => ?_⟩
    have hcell : logicalEntry.heap 0 = some oldCell := rfl
    rw [hcell] at hobject
    cases hobject
    exact ⟨rfl, [.tagged 0], [], [], rfl, rfl, rfl, rfl⟩

/-- `reuseChecked` is `Backed` on `logicalEntry` with no frame: it has no borrowed variable, `t`
reads `◾` and `f` reads `1`. -/
theorem reuseChecked_backed : Backed reuseChecked [] logicalEntry logicalEntry := by
  intro entry hmem value hread
  simp only [reuseChecked, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · have ht : logicalEntry.read tId = some .erased := rfl
    rw [ht] at hread
    cases hread
    exact Backs.persistent fun _ h => by cases h
  · have hf : logicalEntry.read fId = some (.scalar (.uint8 1)) := rfl
    rw [hf] at hread
    cases hread
    exact Backs.persistent fun _ h => by cases h
  · trivial
  · trivial

/-- Every child of an object of `logicalEntry` is present: cell 0 has the field `◾` and cell 1
no field. -/
theorem logicalEntry_children : ChildrenPresent logicalEntry := by
  intro address object hlookup
  change entryHeap address = some object at hlookup
  unfold entryHeap at hlookup
  split at hlookup
  · cases hlookup
    exact ⟨[.tagged 0], rfl, by simp [PresentValue]⟩
  · split at hlookup
    · cases hlookup
      exact ⟨[], rfl, by simp⟩
    · cases hlookup

/-- `t` is the only token of `reuseChecked`: no variable is the origin of another token. -/
theorem reuseChecked_noPending (x : FVarId) : ¬ PendingOrigin reuseChecked tId x := by
  rintro ⟨entry, hmem, hne, flag, size, hkind⟩
  simp only [reuseChecked, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact hne rfl
  all_goals cases hkind

/-- `Exec.reuseSwitch_slow_present` on the reuse switch `reuseCases` accepted at `reuseChecked`,
with the logical run `logicalEntry_exec` and the token of the exclusive cell 0 in the frame: both
runs allocate `D[.heap 1]` at 2 and bind `a` to it; afterwards the children outside cell 0 are
present, no edge points into cell 0, and cell 0 still holds `oldCell`; as `t` is the only token
(`reuseChecked_noPending`), no record of the checker state after the allocation claims a fact
about cell 0. -/
theorem reuseChecked_slow_present (primitives : Runtime.Primitives) :
    ∃ (fields : List Runtime.Value) (slow : Source.Ownership.State),
      ChildrenPresentExcept ((logicalEntry.allocateConstructor ReuseBody.ctorD fields).1.write
        ReuseBody.aId (.heap 2)) 0 ∧
      ((logicalEntry.allocateConstructor ReuseBody.ctorD fields).1.write ReuseBody.aId
        (.heap 2)).heapOwnedCountExcept [0] 0 = 0 ∧
      ((logicalEntry.allocateConstructor ReuseBody.ctorD fields).1.write ReuseBody.aId
        (.heap 2)).heap 0 = some oldCell ∧
      slow.map (·.1) = ReuseBody.aId :: reuseChecked.map (·.1) ∧
      FactsOff slow ((logicalEntry.allocateConstructor ReuseBody.ctorD fields).1.write
        ReuseBody.aId (.heap 2)) 0 := by
  obtain ⟨out, hcheck⟩ := reuseChecked_accepts
  obtain ⟨fields, -, -, slow, -, -, -, -, hkeys, -, -, -, -, -, -, -, hchildren, hedges, hlookup,
      hfactsOff, -⟩ :=
    Exec.reuseSwitch_slow_present (byteOrder := .little) (primitives := primitives)
      (joins := joins) (frame := []) (object := oldCell) hcheck rfl reuseCases_switch
      reuseChecked_tracks reuseChecked_backed (logicalEntry_children.except 0) (by decide)
      (by decide) rfl rfl rfl rfl rfl rfl rfl
      (by simp [reuseChecked, tId, fId, aId, yId, xId, allocDecl, uniqFVarId])
      (by
        intro y hy
        simp only [List.mem_singleton, Arg.fvar.injEq] at hy
        subst hy
        exact ⟨.heap 1, rfl, trivial⟩)
      (logicalEntry_exec primitives)
  exact ⟨fields, slow, hchildren, hedges, hlookup, hkeys,
    hfactsOff fun x hx => absurd hx (reuseChecked_noPending x)⟩

end CertiLeanTest.Ownership.ResetReuseLift.Slow

namespace CertiLeanTest.Ownership.ResetReuseLift.Mixed

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.Runtime CertiLean.Source.Ownership
open CertiLean.Source.Ownership.Invariant
open CertiLeanTest.Ownership.ReuseRun CertiLeanTest.Ownership.ResetEntry
open CertiLeanTest.Ownership.ResetReuse

/-- No variable of the entry state of `j` in the witness of `reuseDecl` has the name of the
allocated `a`. -/
theorem joinEntry_allocFresh {entry : Source.Ownership.State}
    (hentry : reuseDeclCtx.entries.lookup joinId = some entry) :
    ∀ x ∈ entry.map (·.1), x.name ≠ allocLet.fvarId.name := by
  have hall : (reuseDeclCtx.entries.lookup joinId).map (fun entry => entry.all fun pair =>
      decide (pair.1.name ≠ allocLet.fvarId.name)) = some true := by
    decide +kernel
  rw [hentry] at hall
  intro x hx
  obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp hx
  exact of_decide_eq_true (List.all_eq_true.mp (Option.some.inj hall) pair hpair)

/-- `t` is the only token of the entry state of `j` in the witness of `reuseDecl`: no variable
is the origin of another token. -/
theorem joinEntry_noPending {entry : Source.Ownership.State}
    (hentry : reuseDeclCtx.entries.lookup joinId = some entry) (x : FVarId) :
    ¬ PendingOrigin entry tokenId x := by
  have hall : (reuseDeclCtx.entries.lookup joinId).map (fun entry => entry.all fun pair =>
      decide (pair.1.name = tokenId.name) || match pair.2.kind with
        | .token .. => false
        | _ => true) = some true := by
    decide +kernel
  rw [hentry] at hall
  rintro ⟨pair, hpair, hne, flag, size, hkind⟩
  have hname : pair.1.name ≠ tokenId.name := fun h => hne (congrArg FVarId.mk h)
  have hpairAll := List.all_eq_true.mp (Option.some.inj hall) pair hpair
  simp [hname, hkind] at hpairAll

/-- `Exec.resetSwitch_mixed_slow_present` at the join point `j` of `reuseDecl` from
`ctorChecked` on `taggedCell` (cell 0 at the count 1 with the field `.tagged 0`), with the logical
run `releaseCode_logical_exec`. The decrement of the released field `.tagged 0` leaves the heap as
it is, so the counted state with the logical locals is `taggedLogicalEntry`. After the allocation
of `C[◾]` at 1 there, cell 0 still holds `oldCell` with no edge into it, and the move of the
allocation to cell 0 renames the parameter `q` of `r`, which that state does not bind; as `t` is
the only token of the entry state (`joinEntry_noPending`), no record of the checker state after
the allocation claims a fact about cell 0. -/
theorem reuseDecl_mixed_slow_present {byteOrder : ByteOrder} (primitives : Runtime.Primitives)
    (joins : JoinEnv) : ∃ (fields : List Runtime.Value) (slow : Source.Ownership.State),
      ((taggedLogicalEntry.allocateConstructor ReuseCheck.oldCtor fields).1.write
        allocLet.fvarId (.heap 1)).heap 0 = some ReuseBody.oldCell ∧
      ((taggedLogicalEntry.allocateConstructor ReuseCheck.oldCtor fields).1.write
        allocLet.fvarId (.heap 1)).heapOwnedCountExcept [0] 0 = 0 ∧
      State.RenamedOn (reuseRename 0 1) (PresentOutside
          ((taggedLogicalEntry.allocateConstructor ReuseCheck.oldCtor fields).1.write
            allocLet.fvarId (.heap 1)) 0) (fun y => y = targetParam.fvarId)
        ((taggedLogicalEntry.allocateConstructor ReuseCheck.oldCtor fields).1.write
          allocLet.fvarId (.heap 1))
        (((taggedLogicalEntry.allocateConstructor ReuseCheck.oldCtor fields).1.write
          allocLet.fvarId (.heap 1)).reuseMoved 0 1) ∧
      FactsOff slow ((taggedLogicalEntry.allocateConstructor ReuseCheck.oldCtor fields).1.write
        allocLet.fvarId (.heap 1)) 0 := by
  obtain ⟨out, entry, hcheck, hentry, horigins, hunique⟩ := reuseDecl_join
  obtain ⟨rEntry, fields, args, join, slow, slowOut, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      hedges, hlookup, hfactsOff, -, hrenamed⟩ :=
    Exec.resetSwitch_mixed_slow_present (byteOrder := byteOrder) (fuel := 2)
      (sw := ResetReuse.releaseSwitch) (rsw := flagSwitch) (object := ReuseBody.oldCell)
      (kept := []) (dropped := [.tagged 0]) (final := taggedCell) (logicalJoins := joins)
      (logicalPrimitives := primitives)
      hcheck rfl rfl hentry taggedCell_tracks (ctorChecked_backed [] taggedCell taggedCell)
      taggedCell_children (releaseCode_logical_exec primitives joins) rfl rfl rfl rfl rfl
      (List.Perm.refl _) (.cons (.taggedChecked 0 1 rfl taggedCell) (.nil taggedCell))
      (fun z hz => by simp [ResetReuse.releaseSwitch] at hz) (by decide) (by decide)
      (entryOrigins_of_all horigins) rfl rfl hunique rfl rfl rfl rfl
      (joinEntry_allocFresh hentry) (fun y hy => by simp [flagSwitch] at hy)
  refine ⟨fields, slow, hlookup, hedges, hrenamed _ fun y value hy hread => ?_,
    hfactsOff fun x hx => absurd hx (joinEntry_noPending hentry x)⟩
  subst hy
  exfalso
  simp [State.read, State.write, State.allocateConstructor, State.allocate, taggedCell,
    ResetReuse.releaseSwitch, flagSwitch, allocLet, targetParam, checkId, tokenId, flagId] at hread

/-- `Exec.resetSwitch_mixed_moved_tracks` at the join point `j` of `reuseDecl` from `ctorChecked`
on `taggedCell`, with the logical run `releaseCode_logical_exec`: the counted run stores into
cell 0, and `Tracks` holds between the logical state after the allocation of `C[◾]`, moved to
cell 0, and the counted state after the stores, with no frame and no reuse cells. -/
theorem reuseDecl_moved_tracks {byteOrder : ByteOrder} (primitives : Runtime.Primitives)
    (joins : JoinEnv) :
    ∃ (atJump stored : Runtime.State) (fields : List Runtime.Value)
      (slow : Source.Ownership.State),
      CellStores 0 ((atJump.write tokenId (.heap 0)).write flagId (.scalar (.uint8 0))) stored ∧
      Tracks byteOrder slow [] []
        (((taggedLogicalEntry.allocateConstructor ReuseCheck.oldCtor fields).1.write
          allocLet.fvarId (.heap atJump.next)).reuseMoved 0 atJump.next)
        { stored with
          locals := (((taggedLogicalEntry.allocateConstructor ReuseCheck.oldCtor fields).1.write
            allocLet.fvarId (.heap atJump.next)).reuseMoved 0 atJump.next).locals } := by
  obtain ⟨out, entry, hcheck, hentry, horigins, hunique⟩ := reuseDecl_join
  obtain ⟨atJump, stored, -, -, -, -, -, fields, -, -, slow, -, -, hstores, -, -, -, -, -, -, -,
      -, -, -, -, -, hmoved, -, -⟩ :=
    Exec.resetSwitch_mixed_moved_tracks (byteOrder := byteOrder) (fuel := 2)
      (sw := ResetReuse.releaseSwitch) (rsw := flagSwitch) (object := ReuseBody.oldCell)
      (kept := []) (dropped := [.tagged 0]) (logicalJoins := joins)
      (logicalPrimitives := primitives) (primitives := primitives) (joins := joins)
      hcheck rfl rfl hentry taggedCell_tracks (ctorChecked_backed [] taggedCell taggedCell)
      taggedCell_children taggedCell_belowNext (releaseCode_logical_exec primitives joins) rfl rfl
      rfl rfl rfl (List.Perm.refl _) (fun z hz => by simp [ResetReuse.releaseSwitch] at hz)
      (by decide) (by decide) (entryOrigins_of_all horigins) rfl rfl hunique rfl rfl rfl rfl rfl
      ⟨rfl, rfl⟩ rfl (joinEntry_allocFresh hentry) (fun y hy => by simp [flagSwitch] at hy)
      (fun y hy => by simp [flagSwitch] at hy) rfl
      (fun x hx => absurd hx (joinEntry_noPending hentry x))
  exact ⟨atJump, stored, fields, slow, hstores, hmoved⟩

/-- `Exec.resetSwitch_mixed_moved_entry` at the join point `j` of `reuseDecl`, with the premises
of `reuseDecl_moved_tracks` and the target `r` of `reuseDecl_shared_target`: the parameter `q`
of `r` is bound to `.heap 0`, the reused cell, in both states after the move, and `Tracks`
holds there for the entry state `rEntry` of `r`, from which the checker accepts its body. -/
theorem reuseDecl_moved_entry {byteOrder : ByteOrder} (primitives : Runtime.Primitives)
    (joins : JoinEnv) :
    ∃ (atJump stored : Runtime.State) (fields : List Runtime.Value)
      (rEntry : Source.Ownership.State) (rOut : Out),
      reuseDeclCtx.entries.lookup (uniqFVarId 50) = some rEntry ∧
      CellStores 0 ((atJump.write tokenId (.heap 0)).write flagId (.scalar (.uint8 0))) stored ∧
      checkCodeWithFuel 3 reuseDeclCtx rEntry (.unreach obj) = .ok rOut ∧
      Tracks byteOrder rEntry [] []
        ((((taggedLogicalEntry.allocateConstructor ReuseCheck.oldCtor fields).1.write
          allocLet.fvarId (.heap atJump.next)).reuseMoved 0 atJump.next).write targetParam.fvarId
          (.heap 0))
        ({ stored with
          locals := (((taggedLogicalEntry.allocateConstructor ReuseCheck.oldCtor fields).1.write
            allocLet.fvarId (.heap atJump.next)).reuseMoved 0 atJump.next).locals }.write
          targetParam.fvarId (.heap 0)) := by
  obtain ⟨out, entry, hcheck, hentry, horigins, hunique⟩ := reuseDecl_join
  obtain ⟨rEntry, hrEntry⟩ := Option.isSome_iff_exists.mp
    (show (reuseDeclCtx.entries.lookup (uniqFVarId 50)).isSome = true by decide +kernel)
  have hrorigins : rEntry.all (fun pair =>
      (pair.2.field?.all fun field => (entry.map (·.1)).contains field.1) &&
        pair.2.slot?.all fun slot => (entry.map (·.1)).contains slot.1) = true := by
    have : (reuseDeclCtx.entries.lookup joinId).map (fun entry =>
        (reuseDeclCtx.entries.lookup (uniqFVarId 50)).map fun rEntry => rEntry.all (fun pair =>
          (pair.2.field?.all fun field => (entry.map (·.1)).contains field.1) &&
            pair.2.slot?.all fun slot => (entry.map (·.1)).contains slot.1)) =
        some (some true) := by
      decide +kernel
    rw [hentry, hrEntry] at this
    exact Option.some.inj (Option.some.inj this)
  have hrnames : (reuseDeclCtx.entries.lookup joinId).map (fun entry =>
      (uniqFVarId 52 :: entry.map (·.1)).all fun x => x.name != (uniqFVarId 51).name) =
      some true := by
    decide +kernel
  rw [hentry] at hrnames
  have hrfresh : ∀ x ∈ uniqFVarId 52 :: entry.map (·.1), ∀ param ∈ targetJoin.params.toList,
      x.name ≠ param.fvarId.name := by
    intro x hx param hparam
    have hparam : param ∈ [targetParam] := hparam
    rw [List.mem_singleton] at hparam
    subst hparam
    have h := List.all_eq_true.mp (Option.some.inj hrnames) x hx
    exact (by simpa using h : x.name ≠ (uniqFVarId 51).name)
  obtain ⟨atJump, stored, fields, param, rOut, -, hstores, hparams, hcheckR, htracksR⟩ :=
    Exec.resetSwitch_mixed_moved_entry (byteOrder := byteOrder) (fuel := 2)
      (sw := ResetReuse.releaseSwitch) (rsw := flagSwitch) (object := ReuseBody.oldCell)
      (kept := []) (dropped := [.tagged 0]) (logicalJoins := joins)
      (logicalPrimitives := primitives) (primitives := primitives) (joins := joins)
      hcheck rfl rfl hentry taggedCell_tracks (ctorChecked_backed [] taggedCell taggedCell)
      taggedCell_children taggedCell_belowNext (releaseCode_logical_exec primitives joins) rfl rfl
      rfl rfl rfl (List.Perm.refl _) (fun z hz => by simp [ResetReuse.releaseSwitch] at hz)
      (by decide) (by decide) (entryOrigins_of_all horigins) rfl rfl hunique rfl rfl rfl rfl rfl
      ⟨rfl, rfl⟩ rfl (joinEntry_allocFresh hentry) (fun y hy => by simp [flagSwitch] at hy)
      (fun y hy => by simp [flagSwitch] at hy) rfl
      (fun x hx => absurd hx (joinEntry_noPending hentry x)) rfl hrEntry (by decide) hrfresh
      (entryOrigins_of_all hrorigins)
  have hparams : [targetParam] = [param] := hparams
  obtain ⟨rfl, -⟩ := List.cons.inj hparams
  exact ⟨atJump, stored, fields, rEntry, rOut, hrEntry, hstores, hcheckR, htracksR⟩

/-- `Exec.resetSwitch_mixed_moved_run` at the join point `j` of `reuseDecl`, with the premises
of `reuseDecl_moved_tracks`, the target `r` and the let primitives of the modeled externs
(`Source.Model.prims_letRenaming`): with no other live local, the body `unreach` of `r` runs
from the moved state with `q` bound to `.heap 0` to the renaming of the logical result. -/
theorem reuseDecl_moved_run {byteOrder : ByteOrder} (joins : JoinEnv) :
    ∃ (atJump : Runtime.State) (fields : List Runtime.Value) (movedResult : ExecResult
      (logicalModel Source.Model.prims)),
      Exec (logicalModel Source.Model.prims) ((joins.insert reuseJoin).insert targetJoin)
        ((((taggedLogicalEntry.allocateConstructor ReuseCheck.oldCtor fields).1.write
          allocLet.fvarId (.heap atJump.next)).reuseMoved 0 atJump.next).write targetParam.fvarId
          (.heap 0))
        (.unreach obj) movedResult ∧
      ExecResult.RenamedOn (reuseRename 0 atJump.next)
        (fun y => y.name = targetParam.fvarId.name ∨ False)
        (.unreachable taggedLogicalStored) movedResult := by
  obtain ⟨out, entry, hcheck, hentry, horigins, hunique⟩ := reuseDecl_join
  obtain ⟨atJump, _, fields, param, _, -, -, hparams, hrun⟩ :=
    Exec.resetSwitch_mixed_moved_run (byteOrder := byteOrder) (fuel := 2)
      (sw := ResetReuse.releaseSwitch) (rsw := flagSwitch) (object := ReuseBody.oldCell)
      (kept := []) (dropped := [.tagged 0]) (logicalJoins := joins)
      (logicalPrimitives := Source.Model.prims) (primitives := Source.Model.prims)
      (joins := joins) Source.Model.prims_letRenaming
      hcheck rfl rfl hentry taggedCell_tracks (ctorChecked_backed [] taggedCell taggedCell)
      taggedCell_children taggedCell_belowNext (releaseCode_logical_exec Source.Model.prims joins)
      rfl rfl rfl rfl rfl (List.Perm.refl _)
      (fun z hz => by simp [ResetReuse.releaseSwitch] at hz)
      (by decide) (by decide) (entryOrigins_of_all horigins) rfl rfl hunique rfl rfl rfl rfl rfl
      ⟨rfl, rfl⟩ rfl (joinEntry_allocFresh hentry) (fun y hy => by simp [flagSwitch] at hy)
      (fun y hy => by simp [flagSwitch] at hy) rfl
      (fun x hx => absurd hx (joinEntry_noPending hentry x)) rfl
  have hparams : [targetParam] = [param] := hparams
  obtain ⟨rfl, -⟩ := List.cons.inj hparams
  obtain ⟨movedResult, hmoved, hrenamed⟩ :=
    hrun (fun _ => False) (fun _ _ h => h.elim) .unreachable
  exact ⟨atJump, fields, movedResult, hmoved, hrenamed⟩

/-- `RelRenamedOutside.agreesOn_reuseMoved` at the join point `j` of `reuseDecl`, with the
renaming and the allocation of `Exec.resetSwitch_mixed_moved_tracks` (the premises of
`reuseDecl_moved_tracks`): once both bind the parameter of the target to `.heap 0`, the counted
state after the stores and the same state with the moved logical locals agree outside the names of
the switch. -/
theorem reuseDecl_moved_agree {byteOrder : ByteOrder} (primitives : Runtime.Primitives)
    (joins : JoinEnv) :
    ∃ (stored : Runtime.State) (r : Param .impure) (fields : List Runtime.Value),
      State.AgreesOn (fun y => y.name ∉ flagSwitch.alloc.fvarId.name ::
          ResetReuse.releaseSwitch.flag.name :: ResetReuse.releaseSwitch.token.name ::
          ResetReuse.releaseSwitch.check.name ::
          ResetReuse.releaseSwitch.released.map (·.1.name))
        ({ stored with
            locals := (((taggedLogicalEntry.allocateConstructor ReuseCheck.oldCtor fields).1.write
              allocLet.fvarId (.heap taggedCell.next)).reuseMoved 0 taggedCell.next).locals }.write
          r.fvarId (.heap 0))
        (stored.write r.fvarId (.heap 0)) := by
  obtain ⟨out, entry, hcheck, hentry, horigins, hunique⟩ := reuseDecl_join
  obtain ⟨_, stored, _, _, _, r, _, fields, _, _, _, _, -, -, halloc, -, -, -, hrel, -, -, -, -, -,
      -, -, -, -, -⟩ :=
    Exec.resetSwitch_mixed_moved_tracks (byteOrder := byteOrder) (fuel := 2)
      (sw := ResetReuse.releaseSwitch) (rsw := flagSwitch) (object := ReuseBody.oldCell)
      (kept := []) (dropped := [.tagged 0]) (logicalJoins := joins)
      (logicalPrimitives := primitives) (primitives := primitives) (joins := joins)
      hcheck rfl rfl hentry taggedCell_tracks (ctorChecked_backed [] taggedCell taggedCell)
      taggedCell_children taggedCell_belowNext (releaseCode_logical_exec primitives joins) rfl rfl
      rfl rfl rfl (List.Perm.refl _) (fun z hz => by simp [ResetReuse.releaseSwitch] at hz)
      (by decide) (by decide) (entryOrigins_of_all horigins) rfl rfl hunique rfl rfl rfl rfl rfl
      ⟨rfl, rfl⟩ rfl (joinEntry_allocFresh hentry) (fun y hy => by simp [flagSwitch] at hy)
      (fun y hy => by simp [flagSwitch] at hy) rfl
      (fun x hx => absurd hx (joinEntry_noPending hentry x))
  exact ⟨stored, r, fields, RelRenamedOutside.agreesOn_reuseMoved hrel halloc
    (List.mem_cons_self ..)⟩

/-- `Exec.resetSwitch_mixed_moved_counted` at the join point `j` of `reuseDecl`, with the
premises of `reuseDecl_moved_tracks`, the target `r` and the let primitives of the modeled externs
(`Source.Model.prims_letObservation`): the body `unreach` of `r` reads no local, and its counted
run from the moved locals gives a counted run of `releaseCode` from `taggedCell`. -/
theorem reuseDecl_moved_counted {byteOrder : ByteOrder} (joins : JoinEnv) :
    ∃ resultC : ExecResult (Runtime.model Source.Model.prims.withConcreteReferenceEffects),
      Exec (Runtime.model Source.Model.prims.withConcreteReferenceEffects)
        (joins.insert reuseJoin) taggedCell releaseCode resultC := by
  obtain ⟨out, entry, hcheck, hentry, horigins, hunique⟩ := reuseDecl_join
  obtain ⟨_, _, _, _, -, -, -, hrun⟩ :=
    Exec.resetSwitch_mixed_moved_counted (byteOrder := byteOrder) (fuel := 2)
      (sw := ResetReuse.releaseSwitch) (rsw := flagSwitch) (object := ReuseBody.oldCell)
      (kept := []) (dropped := [.tagged 0]) (logicalJoins := joins)
      (logicalPrimitives := Source.Model.prims) (primitives := Source.Model.prims)
      (joins := joins) Source.Model.prims_letObservation
      hcheck rfl rfl hentry taggedCell_tracks (ctorChecked_backed [] taggedCell taggedCell)
      taggedCell_children taggedCell_belowNext (releaseCode_logical_exec Source.Model.prims joins)
      rfl rfl rfl rfl rfl (List.Perm.refl _)
      (fun z hz => by simp [ResetReuse.releaseSwitch] at hz)
      (by decide) (by decide) (entryOrigins_of_all horigins) rfl rfl hunique rfl rfl rfl rfl rfl
      ⟨rfl, rfl⟩ rfl (joinEntry_allocFresh hentry) (fun y hy => by simp [flagSwitch] at hy)
      (fun y hy => by simp [flagSwitch] at hy) rfl
      (fun x hx => absurd hx (joinEntry_noPending hentry x)) rfl
  obtain ⟨resultC, hrunC, -⟩ := hrun _ .unreachable .unreachable
  exact ⟨resultC, hrunC⟩

/-- `Exec.resetSwitch_mixed_moved_parts` at the join point `j` of `reuseDecl`, with the premises
of `reuseDecl_moved_entry` and the let primitives of the modeled externs: the checker accepts the
body `unreach` of `r` from its entry state, and the counted run of `unreach` from the moved locals
gives a counted run of `releaseCode` from `taggedCell`. -/
theorem reuseDecl_moved_parts {byteOrder : ByteOrder} (joins : JoinEnv) :
    ∃ (rEntry : Source.Ownership.State) (rOut : Out)
      (resultC : ExecResult (Runtime.model Source.Model.prims.withConcreteReferenceEffects)),
      reuseDeclCtx.entries.lookup (uniqFVarId 50) = some rEntry ∧
      checkCodeWithFuel 3 reuseDeclCtx rEntry (.unreach obj) = .ok rOut ∧
      Exec (Runtime.model Source.Model.prims.withConcreteReferenceEffects)
        (joins.insert reuseJoin) taggedCell releaseCode resultC := by
  obtain ⟨out, entry, hcheck, hentry, horigins, hunique⟩ := reuseDecl_join
  obtain ⟨rEntry, hrEntry⟩ := Option.isSome_iff_exists.mp
    (show (reuseDeclCtx.entries.lookup (uniqFVarId 50)).isSome = true by decide +kernel)
  have hrorigins : rEntry.all (fun pair =>
      (pair.2.field?.all fun field => (entry.map (·.1)).contains field.1) &&
        pair.2.slot?.all fun slot => (entry.map (·.1)).contains slot.1) = true := by
    have : (reuseDeclCtx.entries.lookup joinId).map (fun entry =>
        (reuseDeclCtx.entries.lookup (uniqFVarId 50)).map fun rEntry => rEntry.all (fun pair =>
          (pair.2.field?.all fun field => (entry.map (·.1)).contains field.1) &&
            pair.2.slot?.all fun slot => (entry.map (·.1)).contains slot.1)) =
        some (some true) := by
      decide +kernel
    rw [hentry, hrEntry] at this
    exact Option.some.inj (Option.some.inj this)
  have hrnames : (reuseDeclCtx.entries.lookup joinId).map (fun entry =>
      (uniqFVarId 52 :: entry.map (·.1)).all fun x => x.name != (uniqFVarId 51).name) =
      some true := by
    decide +kernel
  rw [hentry] at hrnames
  have hrfresh : ∀ x ∈ uniqFVarId 52 :: entry.map (·.1), ∀ param ∈ targetJoin.params.toList,
      x.name ≠ param.fvarId.name := by
    intro x hx param hparam
    have hparam : param ∈ [targetParam] := hparam
    rw [List.mem_singleton] at hparam
    subst hparam
    have h := List.all_eq_true.mp (Option.some.inj hrnames) x hx
    exact (by simpa using h : x.name ≠ (uniqFVarId 51).name)
  obtain ⟨_, _, _, _, rOut, -, -, -, -, hcheckR, -, -, -, -, hrun⟩ :=
    Exec.resetSwitch_mixed_moved_parts (byteOrder := byteOrder) (fuel := 2)
      (sw := ResetReuse.releaseSwitch) (rsw := flagSwitch) (object := ReuseBody.oldCell)
      (kept := []) (dropped := [.tagged 0]) (logicalJoins := joins)
      (logicalPrimitives := Source.Model.prims) (primitives := Source.Model.prims)
      (joins := joins) Source.Model.prims_letRenaming Source.Model.prims_letObservation
      hcheck rfl rfl hentry taggedCell_tracks (ctorChecked_backed [] taggedCell taggedCell)
      taggedCell_children taggedCell_belowNext (releaseCode_logical_exec Source.Model.prims joins)
      rfl rfl rfl rfl rfl (List.Perm.refl _)
      (fun z hz => by simp [ResetReuse.releaseSwitch] at hz)
      (by decide) (by decide) (entryOrigins_of_all horigins) rfl rfl hunique rfl rfl rfl rfl rfl
      ⟨rfl, rfl⟩ rfl (joinEntry_allocFresh hentry) (fun y hy => by simp [flagSwitch] at hy)
      (fun y hy => by simp [flagSwitch] at hy) rfl
      (fun x hx => absurd hx (joinEntry_noPending hentry x)) rfl hrEntry (by decide) hrfresh
      (entryOrigins_of_all hrorigins)
  obtain ⟨resultC, hrunC, -⟩ := hrun _ .unreachable .unreachable
  exact ⟨rEntry, rOut, resultC, hrEntry, hcheckR, hrunC⟩

/-- The premise `entryBackers` of the `Backed` conjunct of `Exec.resetSwitch_mixed_moved_parts`
holds at the join point `r` of `reuseDecl` (computed by the kernel), so that conjunct gives `Backed`
at the moved entry state of `r`, with the premises of `reuseDecl_moved_parts`. -/
example {byteOrder : ByteOrder} (joins : JoinEnv) : True := by
  obtain ⟨out, entry, hcheck, hentry, horigins, hunique⟩ := reuseDecl_join
  obtain ⟨rEntry, hrEntry⟩ := Option.isSome_iff_exists.mp
    (show (reuseDeclCtx.entries.lookup (uniqFVarId 50)).isSome = true by decide +kernel)
  have hrorigins : rEntry.all (fun pair =>
      (pair.2.field?.all fun field => (entry.map (·.1)).contains field.1) &&
        pair.2.slot?.all fun slot => (entry.map (·.1)).contains slot.1) = true := by
    have : (reuseDeclCtx.entries.lookup joinId).map (fun entry =>
        (reuseDeclCtx.entries.lookup (uniqFVarId 50)).map fun rEntry => rEntry.all (fun pair =>
          (pair.2.field?.all fun field => (entry.map (·.1)).contains field.1) &&
            pair.2.slot?.all fun slot => (entry.map (·.1)).contains slot.1)) =
        some (some true) := by
      decide +kernel
    rw [hentry, hrEntry] at this
    exact Option.some.inj (Option.some.inj this)
  have hrnames : (reuseDeclCtx.entries.lookup joinId).map (fun entry =>
      (uniqFVarId 52 :: entry.map (·.1)).all fun x => x.name != (uniqFVarId 51).name) =
      some true := by
    decide +kernel
  rw [hentry] at hrnames
  have hrfresh : ∀ x ∈ uniqFVarId 52 :: entry.map (·.1), ∀ param ∈ targetJoin.params.toList,
      x.name ≠ param.fvarId.name := by
    intro x hx param hparam
    have hparam : param ∈ [targetParam] := hparam
    rw [List.mem_singleton] at hparam
    subst hparam
    have h := List.all_eq_true.mp (Option.some.inj hrnames) x hx
    exact (by simpa using h : x.name ≠ (uniqFVarId 51).name)
  have hbackers : (reuseDeclCtx.entries.lookup joinId).map (fun entry =>
      (reuseDeclCtx.entries.lookup (uniqFVarId 50)).map fun rEntry =>
        entryBackers ⟨targetJoin.params.toList, entry.map (·.1), rEntry⟩) =
      some (some true) := by
    decide +kernel
  rw [hentry, hrEntry] at hbackers
  obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, hbacked, -, -⟩ :=
    Exec.resetSwitch_mixed_moved_parts (byteOrder := byteOrder) (fuel := 2)
      (sw := ResetReuse.releaseSwitch) (rsw := flagSwitch) (object := ReuseBody.oldCell)
      (kept := []) (dropped := [.tagged 0]) (logicalJoins := joins)
      (logicalPrimitives := Source.Model.prims) (primitives := Source.Model.prims)
      (joins := joins) Source.Model.prims_letRenaming Source.Model.prims_letObservation
      hcheck rfl rfl hentry taggedCell_tracks (ctorChecked_backed [] taggedCell taggedCell)
      taggedCell_children taggedCell_belowNext (releaseCode_logical_exec Source.Model.prims joins)
      rfl rfl rfl rfl rfl (List.Perm.refl _)
      (fun z hz => by simp [ResetReuse.releaseSwitch] at hz)
      (by decide) (by decide) (entryOrigins_of_all horigins) rfl rfl hunique rfl rfl rfl rfl rfl
      ⟨rfl, rfl⟩ rfl (joinEntry_allocFresh hentry) (fun y hy => by simp [flagSwitch] at hy)
      (fun y hy => by simp [flagSwitch] at hy) rfl
      (fun x hx => absurd hx (joinEntry_noPending hentry x)) rfl hrEntry (by decide) hrfresh
      (entryOrigins_of_all hrorigins)
  have _ := hbacked (Option.some.inj (Option.some.inj hbackers))
  trivial

/-- `Exec.resetSwitch_mixed_reuse_lift_logical`, and through it
`Exec.resetSwitch_mixed_moved_lift_reads_of_body` and `Exec.resetSwitch_mixed_moved_lift_of_body`,
at the join point `j` of `reuseDecl`, with the premises of `reuseDecl_moved_parts`, the `FinalTree`
`unreachable` as the body of `r`, no signatures, the names of the entry state of `r`, which has
`NoSwitch` (computed by the kernel), the join points `j` and `r`, whose bodies have no
`isShared`, the read check at no local, which the body `unreach` of `r` passes, the backers of
the entry state of `r` (computed by the kernel), no typed variables, the object fields of
`taggedCell` (the field `.tagged 0` of cell 0) and `CasesFit` of `unreach`: every premise of the
lift from the logical state holds here. With the same facts, `sharedTaggedCell` (count 2 of cell
0, not exclusive) and the allocation `C[◾]`, which reads no variable, every premise of
`Exec.resetSwitch_shared_reuse_lift_logical` holds too. This is one example; the two theorems
are the statements for every program. -/
example : True := by
  obtain ⟨out, entry, hcheck, hentry, horigins, hunique⟩ := reuseDecl_join
  obtain ⟨rEntry, hrEntry⟩ := Option.isSome_iff_exists.mp
    (show (reuseDeclCtx.entries.lookup (uniqFVarId 50)).isSome = true by decide +kernel)
  have hrorigins : rEntry.all (fun pair =>
      (pair.2.field?.all fun field => (entry.map (·.1)).contains field.1) &&
        pair.2.slot?.all fun slot => (entry.map (·.1)).contains slot.1) = true := by
    have : (reuseDeclCtx.entries.lookup joinId).map (fun entry =>
        (reuseDeclCtx.entries.lookup (uniqFVarId 50)).map fun rEntry => rEntry.all (fun pair =>
          (pair.2.field?.all fun field => (entry.map (·.1)).contains field.1) &&
            pair.2.slot?.all fun slot => (entry.map (·.1)).contains slot.1)) =
        some (some true) := by
      decide +kernel
    rw [hentry, hrEntry] at this
    exact Option.some.inj (Option.some.inj this)
  have hrnames : (reuseDeclCtx.entries.lookup joinId).map (fun entry =>
      (uniqFVarId 52 :: entry.map (·.1)).all fun x => x.name != (uniqFVarId 51).name) =
      some true := by
    decide +kernel
  rw [hentry] at hrnames
  have hrfresh : ∀ x ∈ uniqFVarId 52 :: entry.map (·.1), ∀ param ∈ targetJoin.params.toList,
      x.name ≠ param.fvarId.name := by
    intro x hx param hparam
    have hparam : param ∈ [targetParam] := hparam
    rw [List.mem_singleton] at hparam
    subst hparam
    have h := List.all_eq_true.mp (Option.some.inj hrnames) x hx
    exact (by simpa using h : x.name ≠ (uniqFVarId 51).name)
  have hjoins : ∀ ⦃fvarId : FVarId⦄ ⦃decl : FunDecl .impure⦄,
      ((JoinEnv.empty.insert reuseJoin).insert targetJoin) fvarId = some decl →
      LetsHold (fun decl => ∀ x, decl.value ≠ .isShared x) decl.value := by
    intro fvarId decl hlookup
    simp only [JoinEnv.insert] at hlookup
    split at hlookup
    · cases hlookup
      exact trivial
    · split at hlookup
      · cases hlookup
        show LetsHold _ (.jp targetJoin (.cases flagCases))
        simp [targetJoin, flagCases, falseAlt, trueAlt, allocLet, LetsHold, FunLetsHold,
          CasesLetsHold, AltsLetsHold, AltListLetsHold, AltLetsHold]
      · cases hlookup
  have hswitch : (reuseDeclCtx.entries.lookup (uniqFVarId 50)).map (fun rEntry =>
      rEntry.all fun pair => !(pair.2.kind == .flag) || (State.tokenOf? rEntry pair.1).isNone) =
      some true := by
    decide +kernel
  rw [hrEntry] at hswitch
  have hnoSwitch : NoSwitch rEntry := fun pair hpair hflag => by
    have h := List.all_eq_true.mp (Option.some.inj hswitch) pair hpair
    simpa [hflag] using h
  have hbackers : (reuseDeclCtx.entries.lookup joinId).map (fun entry =>
      (reuseDeclCtx.entries.lookup (uniqFVarId 50)).map fun rEntry =>
        entryBackers ⟨targetJoin.params.toList, entry.map (·.1), rEntry⟩) =
      some (some true) := by
    decide +kernel
  rw [hentry, hrEntry] at hbackers
  have hfields : FieldsObjects taggedCell := by
    intro address object objectFields usizeFields scalarBytes hlookup hpayload
    simp only [taggedCell] at hlookup
    split at hlookup
    · cases hlookup
      cases hpayload
      intro value hvalue
      rw [List.mem_singleton] at hvalue
      subst hvalue
      trivial
    · cases hlookup
  obtain ⟨_, _, _, _, _, -, -, -, -, -⟩ :=
    Exec.resetSwitch_mixed_reuse_lift_logical (fuel := 2)
      (sw := ResetReuse.releaseSwitch) (rsw := flagSwitch) (object := ReuseBody.oldCell)
      (kept := []) (dropped := [.tagged 0])
      (logicalPrimitives := Source.Model.prims) (primitives := Source.Model.prims)
      (joins := JoinEnv.empty)
      (signs := fun _ => none) (names := rEntry.map (·.1.name)) (vars := []) (varsR := [])
      (jumps := fun _ _ _ => True)
      Source.Model.prims_letRenaming Source.Model.prims_letObservation
      hcheck rfl rfl hentry taggedCell_tracks (ctorChecked_backed [] taggedCell taggedCell)
      taggedCell_children taggedCell_belowNext
      (releaseCode_logical_exec Source.Model.prims JoinEnv.empty)
      rfl rfl rfl rfl rfl (List.Perm.refl _)
      (fun z hz => by simp [ResetReuse.releaseSwitch] at hz)
      (by decide) (by decide) (entryOrigins_of_all horigins) rfl rfl hunique rfl rfl rfl rfl rfl
      ⟨rfl, rfl⟩ rfl (joinEntry_allocFresh hentry) (fun y hy => by simp [flagSwitch] at hy)
      (fun y hy => by simp [flagSwitch] at hy)
      (fun x hx => absurd hx (joinEntry_noPending hentry x)) rfl hrEntry (by decide) hrfresh
      (entryOrigins_of_all hrorigins)
      (.final (.unreach [] obj) (by simp)) (fun _ _ h => by cases h) trivial trivial hjoins
      (fun pair h => List.mem_map.mpr ⟨pair, h, rfl⟩) hnoSwitch (fun _ h => by cases h)
      (fun _ => false) rfl (fun _ h => by cases h)
      (Option.some.inj (Option.some.inj hbackers)) (fun _ h => by cases h)
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) (FieldsObjects.ofHeap hfields rfl)
      (fun _ _ _ => trivial)
  obtain ⟨_, -, -⟩ :=
    Exec.resetSwitch_shared_reuse_lift_logical (fuel := 2)
      (sw := ResetReuse.releaseSwitch) (rsw := flagSwitch) (object := sharedOldCell)
      (logicalPrimitives := Source.Model.prims) (primitives := Source.Model.prims)
      (joins := JoinEnv.empty)
      (signs := fun _ => none) (names := rEntry.map (·.1.name)) (vars := []) (varsR := [])
      (jumps := fun _ _ _ => True)
      hcheck rfl rfl hentry sharedTaggedCell_tracks taggedCell_children
      taggedCell_belowNext.heap (releaseCode_logical_exec Source.Model.prims JoinEnv.empty)
      rfl rfl rfl sharedTaggedCell_children (by decide) (by decide)
      (entryOrigins_of_all horigins) rfl rfl hunique rfl rfl rfl rfl
      (joinEntry_allocFresh hentry) rfl hrEntry (by decide) hrfresh
      (entryOrigins_of_all hrorigins)
      (.final (.unreach [] obj) (by simp)) (fun _ _ h => by cases h) trivial trivial hjoins
      (ctorChecked_backed _ _ _) (fun y hy => by simp [flagSwitch] at hy)
      (Option.some.inj (Option.some.inj hbackers))
      (fun pair h => List.mem_map.mpr ⟨pair, h, rfl⟩) hnoSwitch (fun _ h => by cases h)
      (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
      (FieldsObjects.ofHeap hfields rfl) (fun _ _ _ => trivial)
  trivial

/-- `readsObject_reuseMoved` from the state where one variable reads the tagged value `5`, for
every constructor, fields, bound variables and addresses: that variable reads an object after the
allocation, the move and the binding of the parameter. -/
example (info : CtorInfo) (fields : List Value) (alloc param : FVarId) (cell next : Address) :
    ∃ value, (((((Runtime.State.empty.write (uniqFVarId 60) (.tagged 5)).allocateConstructor
        info fields).1.write alloc (.heap next)).reuseMoved cell next).write param
        (.heap cell)).read (uniqFVarId 60) = some value ∧ value.IsObject ∧
      ∀ payload, value = .tagged payload → True :=
  readsObject_reuseMoved
    ⟨.tagged 5, by simp [Runtime.State.read_write], trivial, fun _ _ => trivial⟩

/-- `VarsTyped.reuseMoved` from the state where one variable of type `tobj` reads the tagged value
`5`, for every constructor, fields, bound variables and addresses: the variable stays typed after
the allocation, the move and the binding of the parameter. -/
example (info : CtorInfo) (fields : List Value) (alloc param : FVarId) (cell next : Address) :
    VarsTyped [(uniqFVarId 60, .const `tobj [])]
      (((((Runtime.State.empty.write (uniqFVarId 60) (.tagged 5)).allocateConstructor info
        fields).1.write alloc (.heap next)).reuseMoved cell next).write param (.heap cell)) :=
  VarsTyped.reuseMoved
    (fun x ty hmem => by
      simp only [List.mem_singleton, Prod.mk.injEq] at hmem
      obtain ⟨rfl, rfl⟩ := hmem
      exact ⟨.tagged 5, by simp [Runtime.State.read_write], by simp [refType, Value.IsObject]⟩)
    (fun x ty hmem hty => by
      simp only [List.mem_singleton, Prod.mk.injEq] at hmem
      obtain ⟨rfl, rfl⟩ := hmem
      simp [refType] at hty)

/-- `FieldsObjects.reuseMoved_entry` from the empty state at no object fields, for every
constructor, bound variables and addresses. -/
example (info : CtorInfo) (alloc param : FVarId) (cell next : Address) :
    FieldsObjects ((((Runtime.State.empty.allocateConstructor info []).1.write alloc
      (.heap next)).reuseMoved cell next).write param (.heap cell)) :=
  FieldsObjects.reuseMoved_entry
    (fun _ _ _ _ _ h => by simp [Runtime.State.empty, Runtime.Heap.empty] at h)
    (fun _ h => by cases h)

/-- `EvalArgs.allObjectValues_logical` for the erased argument and one variable that reads the
tagged value `5`, for every primitive set: both values are objects. -/
example (logicalPrimitives : Runtime.Primitives) :
    allObjectValues [Value.erased, .tagged 5] :=
  EvalArgs.allObjectValues_logical (logicalPrimitives := logicalPrimitives)
    (state := Runtime.State.empty.write (uniqFVarId 60) (.tagged 5))
    (args := [.erased, .fvar (uniqFVarId 60)])
    (.cons .erased (.cons (.fvar (show Runtime.State.read
      (Runtime.State.empty.write (uniqFVarId 60) (.tagged 5)) (uniqFVarId 60) = some (.tagged 5)
      by simp [Runtime.State.read_write])) .nil))
    (fun y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with h | h
      · cases h
      · cases h
        exact ⟨.tagged 5, by simp [Runtime.State.read_write], trivial⟩)

/-- `VarsTyped.writeHeap` twice, for every address: the variable at `UInt8` that reads the scalar
`5` stays typed after writes of a heap reference to two variables of other names. -/
example (address : Address) :
    VarsTyped [(uniqFVarId 60, .const ``UInt8 [])]
      (((Runtime.State.empty.write (uniqFVarId 60) (.scalar (.uint8 5))).write (uniqFVarId 61)
        (.heap address)).write (uniqFVarId 62) (.heap address)) := by
  refine VarsTyped.writeHeap (VarsTyped.writeHeap ?_ ?_) ?_
  · intro y ty hmem
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    obtain ⟨rfl, rfl⟩ := hmem
    exact ⟨.scalar (.uint8 5), by simp [Runtime.State.read_write], fun _ h => by cases h⟩
  · intro y ty hmem _
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    obtain ⟨rfl, rfl⟩ := hmem
    decide
  · intro y ty hmem _
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    obtain ⟨rfl, rfl⟩ := hmem
    decide

/-- `readsObject_writeHeap`, for every address: the variable that reads the heap reference `3`
reads an object that is not tagged after a write of a heap reference to another variable. -/
example (address : Address) :
    ∃ value, ((Runtime.State.empty.write (uniqFVarId 60) (.heap 3)).write (uniqFVarId 61)
        (.heap address)).read (uniqFVarId 60) = some value ∧ value.IsObject ∧
      ∀ payload, value = .tagged payload → False :=
  readsObject_writeHeap
    ⟨.heap 3, by simp [Runtime.State.read_write], trivial, fun _ h => by cases h⟩

end CertiLeanTest.Ownership.ResetReuseLift.Mixed
