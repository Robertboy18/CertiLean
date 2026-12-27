/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Ownership.DeleteCheck
public import CertiLean.Source.Ownership.ResetEntry

/-!
# The deletion of the token in the body of a `resetjp`

Lean puts `del t` in the body of the join point `j (t f)` of an `isShared` switch
(`resetSwitchOf?`) in place of a `dec` of the token `t`. This module connects the entry state of
`j` to that deletion, for every program:

* `Exec.resetSwitch_mixed_delete`: with count 1, when the body of `j` is `del t; body`, the runs
  of `Exec.resetSwitch_mixed_entry` go on through the deletion (`Exec.delete_checked`): the
  counted run enters `j` with `t` bound to the cell of `x`, which still holds the constructor of
  count 1 (`DeleteLive t`), and frees it; the logical deletion of `◾` is ghost. The checker
  accepts `body` with `t` owned, and both runs continue with `body` from states where `Values`
  and the relation outside the names of the switch hold.
* `Exec.resetSwitch_mixed_delete_logical`: the same with no counted run, from present counted
  children (`Exec.resetSwitch_mixed_entry_logical`, `Exec.delete_checked_logical`): the logical
  run continues with `body`, and every counted run of `body` from the state after the counted
  deletion is a counted run of the code after the `resetjp`.
* `Tracks.deleteCell`: erasing a reuse cell of count 1 whose token is in the frame keeps
  `Tracks`, with the deleted variable owned without tokens, no reuse cells and without that
  token (`State.CoversExcept.eraseCell`, `State.CoversExcept.cell_sole_root`, `Holds.eraseCell`).
* `Tracks.resetEntry_fast_delete`: `Tracks.resetEntry_fast` followed by `Tracks.deleteCell` at
  the token `t`: with count 1, `Tracks` holds after `del t` for the entry state of `j` with `t`
  owned, with the frame before the switch and no reuse cells, at the logical entry state of the
  slow arm and at the counted state after the decrements with `cell` erased.
* `ChildrenPresent.eraseObject`: erasing an object that no other object points to gives present
  children when every other object has them.
* `Decrements.children_outside`: every run of the counted decrements of front roots keeps the
  synchronous children of every object outside the reuse cells present.
* `ChildrenPresent.exclusiveArm_eraseObject`: after every run of the decrements of the fast arm
  of the `isShared` switch at count 1, erasing the cell gives `ChildrenPresent`.
* `Backed.resetEntry_fast_delete`: `Backed.resetEntry` at the counted state after the fast arm
  and the `del t` at count 1, with `t` owned.
* `Exec.delete_tracks`: an accepted `del x; next`, where `x` does not read a heap value in the
  counted state, leaves both states unchanged and keeps `Tracks`, with `x` owned.
* `Exec.resetSwitch_lockstep_delete`: at a count that is not exclusive, when the body of `j` is
  `del t; body`, the runs of `Exec.resetSwitch_lockstep_entry` enter `j` with `t` bound to `◾`
  and go on through the deletion (`Exec.delete_tracks`): the checker accepts `body` with `t`
  owned, and `Tracks` holds for that checker state at the states from which both runs continue.
-/

@[expose] public section

namespace CertiLean.Runtime

/-- Erasing the object at `cell` removes exactly the edges that excepting `cell` removes. -/
theorem Heap.ownedCountUpToExcept_erase (heap : Heap) (cells : List Address)
    (cell target : Address) : ∀ bound,
    (heap.erase cell).ownedCountUpToExcept cells bound target =
      heap.ownedCountUpToExcept (cell :: cells) bound target
  | 0 => rfl
  | bound + 1 => by
      simp only [Heap.ownedCountUpToExcept,
        Heap.ownedCountUpToExcept_erase heap cells cell target bound]
      by_cases hbound : bound = cell
      · subst hbound
        simp [Heap.ownedContribution]
      · simp [hbound, Heap.ownedContribution, Heap.erase_other heap cell bound hbound]

/-- Erasing a reuse cell keeps the bound of every other object: the cell leaves the reuse cells,
and its edges, which were not counted, leave the heap. -/
theorem State.CoversExcept.eraseCell {state : State} {cells : List Address}
    {roots worklist : List Value} {cell : Address}
    (hcovers : state.CoversExcept (cell :: cells) roots worklist) :
    (state.eraseObject cell).CoversExcept cells roots worklist := by
  intro address object references hlookup hreferences
  by_cases haddress : address = cell
  · subst haddress
    simp [State.eraseObject] at hlookup
  · have hlookup' : state.heap address = some object := by
      simpa [State.eraseObject, Heap.erase_other state.heap cell address haddress] using hlookup
    have hsame : (state.eraseObject cell).heapOwnedCountExcept cells address =
        state.heapOwnedCountExcept (cell :: cells) address :=
      Heap.ownedCountUpToExcept_erase state.heap cells cell address state.next
    rw [hsame]
    exact hcovers address object references hlookup' hreferences

/-- An object of count 1 at `cell` whose token `.heap cell` is a root: no other root and no edge
from an object outside the reuse cells points to `cell`. -/
theorem State.CoversExcept.cell_sole_root {state : State} {cells : List Address}
    {roots worklist : List Value} {cell : Address} {object : HeapObject}
    (hcovers : state.CoversExcept cells (.heap cell :: roots) worklist)
    (hlookup : state.heap cell = some object)
    (hcount : object.header.references.count? = some 1) :
    ownedAddressCount cell roots = 0 ∧ state.heapOwnedCountExcept cells cell = 0 := by
  have h := hcovers cell object 1 hlookup hcount
  have hone : (Value.heap cell).ownedAddressCount cell = 1 := by
    simp [Value.ownedAddressCount]
  rw [ownedAddressCount_cons, hone] at h
  omega

end CertiLean.Runtime

namespace CertiLean.Source.Ownership.Invariant

open Lean Lean.Compiler.LCNF
open CertiLean.Runtime

/-- Erasing the reuse cell `cell` (count 1) whose token `.heap cell` is in the frame: `Holds`
holds with no reuse cells and without that token at the counted state with `cell` erased. -/
theorem Holds.eraseCell {state : Ownership.State} {frame : List Runtime.Value} {cell : Address}
    {logical counted : Runtime.State} {object : HeapObject}
    (h : Holds state (.heap cell :: frame) [cell] logical counted)
    (hlookup : counted.heap cell = some object)
    (hcount : object.header.references.count? = some 1) :
    Holds state frame [] logical (counted.eraseObject cell) := by
  have hperm : (tokensOf logical state ++ .heap cell :: frame).Perm
      (.heap cell :: (tokensOf logical state ++ frame)) := List.perm_middle
  have hcovers := h.covers.perm hperm
  obtain ⟨hsole, -⟩ := hcovers.cell_sole_root hlookup hcount
  refine ⟨⟨(State.CountErasure.eraseObject counted cell).trans h.rel.erasure, h.rel.next⟩,
    State.eraseObject_heapBelowNext counted cell h.below,
    hcovers.eraseCell.of_count fun address => by rw [ownedAddressCount_cons]; omega,
    fun address hmem => ?_, h.nodup⟩
  have hne : address ≠ cell := by
    rintro rfl
    have := ownedAddressCount_pos_of_mem hmem
    omega
  have hlive := h.live address (hperm.mem_iff.mpr (List.mem_cons_of_mem _ hmem))
  simpa [State.eraseObject, Heap.erase_other counted.heap cell address hne] using hlive

/-- `del x` of the token of a reuse cell, as a step of the counted heap: from `Tracks` with the
reuse cell `cell` (count 1) and its token `.heap cell` in the frame, `Tracks` holds with `x`
owned without tokens, with no reuse cells and without that token, at the counted state with
`cell` erased. The state `Tracks.resetEntry_fast` gives at the entry of a `resetjp` has this
form. -/
theorem Tracks.deleteCell {byteOrder : ByteOrder} {state : Ownership.State}
    {frame : List Runtime.Value} {cell : Address} {logical counted : Runtime.State}
    {object : HeapObject} {x : FVarId} {var : Var}
    (htracks : Tracks byteOrder state (.heap cell :: frame) [cell] logical counted)
    (hget : state.get? x = some var) (hlookup : counted.heap cell = some object)
    (hcount : object.header.references.count? = some 1) :
    Tracks byteOrder (state.set x { var with kind := .owned 0 }) frame [] logical
      (counted.eraseObject cell) := by
  have hcounted : object.header.references ≠ .uncounted := by
    intro h
    rw [h] at hcount
    cases hcount
  exact ⟨(htracks.toHolds.set hget (by simp [Kind.tokens])).eraseCell hlookup hcount,
    (htracks.values.retains (State.retains_eraseObject hlookup hcounted)).setKind hget rfl⟩

/-- `Tracks.resetEntry_fast` followed by `Tracks.deleteCell` at the token: with count 1, after the
counted decrements of the released fields `dropped`, the object at `cell` is unchanged
(`State.CoversExcept.exclusiveArm`), so `del t` at the entry state `entry` of `decl` erases a
reuse cell of count 1. Then `Tracks` holds for `entry` with `t` owned without tokens, with the
frame before the switch and no reuse cells, at the logical entry state of the slow arm and at the
counted state after the decrements with `cell` erased. -/
theorem Tracks.resetEntry_fast_delete {byteOrder : ByteOrder} {fuel : Nat} {ctx : Ctx}
    {checked : Ownership.State} {decl : FunDecl .impure} {next : Code .impure} {out : Out}
    {sw : ResetSwitch} {entry : Source.Ownership.Entry} {frame : List Runtime.Value}
    {logical counted final : Runtime.State} {cell : Address} {object : HeapObject}
    {objectFields : List Runtime.Value} {usizeFields : List UInt64} {scalarBytes : List UInt8}
    {dropped kept : List Runtime.Value} {var : Var}
    (hcheck : checkCodeWithFuel (fuel + 1) ctx checked (.jp decl next) = .ok out)
    (hsearch : ctx.search = false) (hswitch : resetSwitchOf? fuel decl next = some sw)
    (hentry : ctx.entries.lookup decl.fvarId = some entry)
    (htracks : Tracks byteOrder checked frame [] logical counted)
    (hchildren : ChildrenPresent counted)
    (hx : counted.read sw.origin = some (.heap cell)) (hlookup : counted.heap cell = some object)
    (hpayload : object.payload = .constructor objectFields usizeFields scalarBytes)
    (hexclusive : object.header.references = .singleThreaded 1)
    (hdropped : sw.released.map (fun p => objectFields[p.2]?) = dropped.map some)
    (hfields : objectFields.Perm (dropped ++ kept))
    (hdecrements : Decrements dropped counted final)
    (hbound : ∀ z ∈ sw.masked, (logical.read z).isSome)
    (hnodup : (decl.params.toList.map (·.fvarId.name)).Nodup)
    (hfresh : ∀ x ∈ checked.map (·.1), ∀ param ∈ decl.params.toList,
      x.name ≠ param.fvarId.name)
    (horigins : EntryOrigins ⟨decl.params.toList, checked.map (·.1), entry⟩)
    (hget : entry.get? sw.token = some var) :
    Tracks byteOrder (entry.set sw.token { var with kind := .owned 0 }) frame []
      (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
        (.scalar (.uint8 1)))
      ((((final.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
        (.scalar (.uint8 1))).eraseObject cell) := by
  obtain ⟨entry', -, -, -, -, hreset⟩ := checkCodeWithFuel_resetJoin_entry hswitch hsearch hcheck
  obtain ⟨varOrigin, hgetOrigin, htokensOrigin⟩ := resetSwitch_origin_tokens hreset
  have hxl : logical.read sw.origin = some (.heap cell) := (htracks.rel.read _).symm.trans hx
  obtain ⟨others, -, hcovers, -⟩ :=
    htracks.toHolds.coversExcept_token hgetOrigin htokensOrigin hxl
  have hnil : counted.CellsOwnedBy [] others := fun _ h => by cases h
  have hsync : object.payload.synchronousChildren? = some objectFields := by
    rw [hpayload]
    rfl
  have hnotin : cell ∉ ([] : List Address) := by simp
  obtain ⟨-, -, hfinal, -, -⟩ :=
    hcovers.exclusiveArm htracks.below hnil hlookup hexclusive hsync hfields hnotin hdecrements
  have hcount : object.header.references.count? = some 1 := by
    rw [hexclusive]
    rfl
  exact (Tracks.resetEntry_fast hcheck hsearch hswitch hentry htracks hchildren hx hlookup hpayload
    hexclusive hdropped hfields hdecrements hbound hnodup hfresh horigins).deleteCell hget hfinal
    hcount

/-- Erasing the object at `cell`, when every other object has present synchronous children and
no object outside `[cell]` has an edge into `cell`, gives `ChildrenPresent`: the children of every
other object are tagged values or objects other than `cell`. The object at `cell` itself may have
children that are no longer present, as after the release of the fields of a reuse cell. -/
theorem ChildrenPresent.eraseObject {state : Runtime.State} {cell : Address}
    (hchildren : ∀ address object, address ≠ cell → state.heap address = some object →
      ∃ children, object.payload.synchronousChildren? = some children ∧
        ∀ value ∈ children, PresentValue state value)
    (hbelow : state.HeapBelowNext) (hzero : state.heapOwnedCountExcept [cell] cell = 0) :
    ChildrenPresent (state.eraseObject cell) := by
  intro address object hlookup
  have haddress : address ≠ cell := by
    intro h
    rw [h] at hlookup
    simp [State.eraseObject] at hlookup
  have hlookup' : state.heap address = some object := by
    simpa [State.eraseObject, Heap.erase_other state.heap cell address haddress] using hlookup
  obtain ⟨children, hsync, hpresent⟩ := hchildren address object haddress hlookup'
  refine ⟨children, hsync, fun value hmem => ?_⟩
  have hp := hpresent value hmem
  cases value with
  | tagged => trivial
  | scalar => exact hp
  | heap target =>
      have htarget : target ≠ cell := by
        intro h
        rw [h] at hmem
        have hsplit := Heap.ownedCountUpToExcept_cons state.heap [cell] address state.next cell
          (hbelow address object hlookup') (by simpa using haddress)
        have hpos : 0 < state.heap.ownedContribution address cell := by
          simp only [Heap.ownedContribution, hlookup', HeapObject.synchronousOwnedCount, hsync]
          exact ownedAddressCount_pos_of_mem hmem
        simp only [State.heapOwnedCountExcept] at hzero
        omega
      have hp' : (state.heap target).isSome = true := hp
      show ((state.eraseObject cell).heap target).isSome
      simpa [State.eraseObject, Heap.erase_other state.heap cell target htarget] using hp'

/-- Every run of the counted decrements of the front `values` of the roots, from a state whose
objects lie below `next`, that covers `values ++ roots` outside the reuse cells `cells`, whose
other roots own every reuse cell, whose objects outside `cells` have present synchronous children
and in which every entry of `values` is a tagged value or a present object, keeps the synchronous
children of every object outside `cells` present: unlike `Decrements.exists_of_coversExcept`,
for every such run. -/
theorem Decrements.children_outside {values : List Runtime.Value} {state final : Runtime.State}
    {cells : List Address} {roots : List Runtime.Value}
    (hdecrements : Decrements values state final) (hbelow : state.HeapBelowNext)
    (hcovers : state.CoversExcept cells (values ++ roots) [])
    (hcells : state.CellsOwnedBy cells roots)
    (hchildren : ∀ address object, address ∉ cells → state.heap address = some object →
      ∃ children, object.payload.synchronousChildren? = some children ∧
        ∀ value ∈ children, PresentValue state value)
    (hvalues : ∀ value ∈ values, PresentValue state value) :
    ∀ address object, address ∉ cells → final.heap address = some object →
      ∃ children, object.payload.synchronousChildren? = some children ∧
        ∀ value ∈ children, PresentValue final value := by
  induction hdecrements with
  | nil => exact hchildren
  | @cons value rest state middle final hfirst _ ih =>
      have hcells' : state.CellsOwnedBy cells (rest ++ roots) :=
        hcells.of_count fun address => by
          rw [ownedAddressCount_append]
          omega
      obtain ⟨hcovers', hsame, hbelow', -⟩ :=
        State.CoversExcept.referenceDecrement hfirst hbelow hcovers hcells'
      refine ih hbelow' hcovers' (hcells.congr hsame) ?_ ?_
      · cases hfirst with
        | taggedChecked => exact hchildren
        | genericHeap _ hrelease =>
            have hready : ReleasableExcept state cells (rest ++ roots) [_] :=
              ⟨hbelow, hcovers.queue, hcells', hchildren, fun value' hmem => by
                rw [List.mem_singleton.mp hmem]
                exact hvalues _ List.mem_cons_self⟩
            exact (hready.release hrelease).children
      · intro value' hmem
        cases hfirst with
        | taggedChecked => exact hvalues value' (List.mem_cons_of_mem _ hmem)
        | genericHeap _ hrelease =>
            exact SynchronousRelease.present_of_root hrelease hbelow hcovers.queue hcells'
              (List.mem_append_left _ hmem) (hvalues value' (List.mem_cons_of_mem _ hmem))

/-- The fast arm of the `isShared` switch on `.heap cell` at count 1, from a state whose objects
have present synchronous children: after every run of the decrements of the fields `dropped` of
`cell`, erasing `cell` gives `ChildrenPresent`. The other objects keep present children
(`Decrements.children_outside` with the reuse cell `cell`), and no object outside `cell` points
to it (`State.CoversExcept.cell_sole_root`). -/
theorem ChildrenPresent.exclusiveArm_eraseObject {state final : Runtime.State}
    {roots fields kept dropped : List Runtime.Value} {cell : Address} {object : HeapObject}
    (hcovers : state.CoversExcept [] (.heap cell :: roots) [])
    (hbelow : state.HeapBelowNext) (hchildren : ChildrenPresent state)
    (hlookup : state.heap cell = some object)
    (hexclusive : object.header.references = .singleThreaded 1)
    (hsync : object.payload.synchronousChildren? = some fields)
    (hfields : fields.Perm (dropped ++ kept))
    (hdecrements : Decrements dropped state final) :
    ChildrenPresent (final.eraseObject cell) := by
  have hnil : state.CellsOwnedBy [] roots := fun _ h => by cases h
  have hnotin : cell ∉ ([] : List Address) := by simp
  obtain ⟨hmoved, hcells'⟩ :=
    hcovers.toReuseCell hbelow hnil hlookup hexclusive hsync hfields hnotin
  obtain ⟨hcoversFinal, -, hfinal, hbelowFinal, -⟩ :=
    hcovers.exclusiveArm hbelow hnil hlookup hexclusive hsync hfields hnotin hdecrements
  obtain ⟨children, hsync', hpresent⟩ := hchildren cell object hlookup
  rw [hsync] at hsync'
  obtain rfl := Option.some.inj hsync'
  have hdropped : ∀ value ∈ dropped, PresentValue state value := fun value hmem =>
    hpresent value (hfields.mem_iff.mpr (List.mem_append_left _ hmem))
  have hout := Decrements.children_outside hdecrements hbelow hmoved hcells'
    (fun address object _ => hchildren address object) hdropped
  have hcount : object.header.references.count? = some 1 := by
    rw [hexclusive]
    rfl
  obtain ⟨-, hzero⟩ := (hcoversFinal.perm List.perm_middle).cell_sole_root hfinal hcount
  exact ChildrenPresent.eraseObject
    (fun address object hne => hout address object (by simpa using hne)) hbelowFinal hzero

/-- `Backed.resetEntry` after the fast arm and the `del t` at count 1: from `Backed` before the
`resetjp`, the entry state of `j` with `t` owned with no tokens is `Backed` at the logical entry
state of the slow arm and at the counted state after the decrements `Decrements dropped counted
final`, the three writes of the switch and the erase of `cell`. -/
theorem Backed.resetEntry_fast_delete {fuel : Nat} {ctx : Ctx} {checked : Ownership.State}
    {decl : FunDecl .impure} {next : Code .impure} {out : Out} {sw : ResetSwitch}
    {entry : Source.Ownership.Entry} {frame : List Runtime.Value}
    {logical counted final : Runtime.State} {dropped : List Runtime.Value} {cell : Address}
    {object : HeapObject} {var : Var}
    (hcheck : checkCodeWithFuel (fuel + 1) ctx checked (.jp decl next) = .ok out)
    (hsearch : ctx.search = false) (hswitch : resetSwitchOf? fuel decl next = some sw)
    (hentry : ctx.entries.lookup decl.fvarId = some entry)
    (hbacked : Backed checked frame logical counted)
    (hdecrements : Decrements dropped counted final) (hlookup : final.heap cell = some object)
    (hcounted : object.header.references ≠ .uncounted)
    (hnodupState : (checked.map (·.1)).Nodup)
    (hnodup : (decl.params.toList.map (·.fvarId.name)).Nodup)
    (hfresh : ∀ x ∈ checked.map (·.1), ∀ param ∈ decl.params.toList,
      x.name ≠ param.fvarId.name)
    (hget : entry.get? sw.token = some var) :
    Backed (entry.set sw.token { var with kind := .owned 0 }) frame
      (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
        (.scalar (.uint8 1)))
      ((((final.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
        (.scalar (.uint8 1))).eraseObject cell) := by
  obtain ⟨entry', hentry', hdomain, -, -, -⟩ :=
    checkCodeWithFuel_resetJoin_entry hswitch hsearch hcheck
  rw [hentry] at hentry'
  cases hentry'
  have hwrites : Keeps final (((final.write sw.check (.scalar (.uint8 1))).write sw.token
      .erased).write sw.flag (.scalar (.uint8 1))) := Keeps.of_heap rfl rfl
  have hkeep : Keeps counted ((((final.write sw.check (.scalar (.uint8 1))).write sw.token
      .erased).write sw.flag (.scalar (.uint8 1))).eraseObject cell) :=
    (Keeps.retains hdecrements.retains).trans
      (hwrites.trans (Keeps.retains (State.retains_eraseObject hlookup hcounted)))
  exact (Backed.resetEntry hcheck hsearch hswitch hentry hbacked hkeep hnodupState hnodup
    hfresh).set (nodup_of_entryDomain hdomain hnodupState hnodup hfresh) hget fun _ _ => trivial

end CertiLean.Source.Ownership.Invariant

namespace CertiLean

open Lean Lean.Compiler.LCNF Source.Ownership Source.Ownership.Invariant CertiLean.Runtime

/-- At the counted entry of `decl` after the fast arm of the `isShared` switch `sw`, with `t f`
bound to `.heap cell` and `0`, `t` reads the cell, and while the cell holds a constructor of
count 1, `DeleteLive t` holds. -/
private theorem resetEntry_token_live {fuel : Nat} {decl : FunDecl .impure} {next : Code .impure}
    {sw : ResetSwitch} {atJump : Runtime.State} {cell : Address} {object : HeapObject}
    {objectFields : List Value} {usizeFields : List UInt64} {scalarBytes : List UInt8}
    (hswitch : resetSwitchOf? fuel decl next = some sw)
    (hnodup : (decl.params.toList.map (·.fvarId.name)).Nodup)
    (hcell : atJump.heap cell = some object)
    (hpayload : object.payload = .constructor objectFields usizeFields scalarBytes)
    (hexclusive : object.header.references = .singleThreaded 1) :
    ((atJump.write sw.token (.heap cell)).write sw.flag (.scalar (.uint8 0))).read sw.token =
        some (.heap cell) ∧
      DeleteLive sw.token
        ((atJump.write sw.token (.heap cell)).write sw.flag (.scalar (.uint8 0))) := by
  obtain ⟨t, f, _, _, _, _, hparams, -, -, -, -, -, -, -, -, -, htoken, hflag⟩ :=
    resetSwitchOf?_eq_some hswitch
  have htf : sw.token.name ≠ sw.flag.name := by
    rw [hparams] at hnodup
    rw [htoken, hflag]
    simpa using hnodup
  have hreadToken : ((atJump.write sw.token (.heap cell)).write sw.flag
      (.scalar (.uint8 0))).read sw.token = some (.heap cell) := by
    rw [State.read_write_of_name_ne _ _ _ _ htf]
    simp [State.read_write]
  refine ⟨hreadToken, ?_⟩
  intro address object' hread hlookup'
  rw [hreadToken] at hread
  cases hread
  change atJump.heap cell = some object' at hlookup'
  obtain rfl := Option.some.inj (hcell.symm.trans hlookup')
  refine ⟨fun h => ?_, _, _, _, hpayload⟩
  rw [hexclusive] at h
  cases h

/-- `Exec.resetSwitch_mixed_entry` followed by `Exec.delete_checked`, when the body of the
`resetjp` `decl` is `del t; body`, the deletion of the token `t` of `sw`. With count 1 the counted
run takes the fast arm of the `isShared` switch and enters `decl` with `t` bound to `.heap cell`,
where the constructor of count 1 is unchanged, so `DeleteLive t` holds and the deletion frees it;
the logical run takes the slow arm, binds `t` to `◾`, and its deletion is ghost. The checker
accepts `body` from the entry state `entry` of `decl` with `t` owned, and both runs continue with
`body` from states where `Values` of that checker state and `RelOutside` the names of the switch
hold. The premises are those of `Exec.resetSwitch_mixed_entry`. -/
theorem Exec.resetSwitch_mixed_delete {primitives logicalPrimitives : Runtime.Primitives}
    {byteOrder : ByteOrder} {joins logicalJoins : JoinEnv} {fuel : Nat} {decl : FunDecl .impure}
    {next body : Code .impure} {sw : ResetSwitch} {logical counted : Runtime.State}
    {result : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)}
    {logicalResult : ExecResult (logicalModel logicalPrimitives)}
    {frame kept dropped : List Value} {cell : Address} {object : HeapObject}
    {objectFields : List Value} {usizeFields : List UInt64} {scalarBytes : List UInt8}
    {ctx : Ctx} {checked : Source.Ownership.State} {out : Out} {entry : Source.Ownership.Entry}
    (hcheck : checkCodeWithFuel (fuel + 2) ctx checked (.jp decl next) = .ok out)
    (hsearch : ctx.search = false) (hswitch : resetSwitchOf? (fuel + 1) decl next = some sw)
    (hentry : ctx.entries.lookup decl.fvarId = some entry)
    (htracks : Tracks byteOrder checked frame [] logical counted)
    (hexec : Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl)
      counted next result)
    (hlogical : Exec (logicalModel logicalPrimitives) (logicalJoins.insert decl) logical next
      logicalResult)
    (hx : counted.read sw.origin = some (.heap cell)) (hlookup : counted.heap cell = some object)
    (hpayload : object.payload = .constructor objectFields usizeFields scalarBytes)
    (hexclusive : object.header.references = .singleThreaded 1)
    (hdropped : sw.released.map (fun p => objectFields[p.2]?) = dropped.map some)
    (hfields : objectFields.Perm (dropped ++ kept))
    (hnodupState : (checked.map (·.1)).Nodup)
    (hnodup : (decl.params.toList.map (·.fvarId.name)).Nodup)
    (hfresh : ∀ x ∈ checked.map (·.1), ∀ param ∈ decl.params.toList,
      x.name ≠ param.fvarId.name)
    (horigins : EntryOrigins ⟨decl.params.toList, checked.map (·.1), entry⟩)
    (hvalue : decl.value = .del sw.token body) :
    ∃ (var : Var) (outBody : Out) (counted' : Runtime.State),
      Source.Ownership.State.get? entry sw.token = some var ∧
      checkCodeWithFuel fuel ctx
        (Source.Ownership.State.set entry sw.token { var with kind := .owned 0 }) body =
          .ok outBody ∧
      Values byteOrder (Source.Ownership.State.set entry sw.token { var with kind := .owned 0 })
        (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1))) counted' ∧
      RelOutside (sw.flag.name :: sw.token.name :: sw.check.name :: sw.released.map (·.1.name))
        (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1))) counted' ∧
      Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl) counted'
        body result ∧
      Exec (logicalModel logicalPrimitives) (logicalJoins.insert decl)
        (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1))) body logicalResult := by
  obtain ⟨atJump, hbody, hlogicalBody, hrel, ⟨outBody, hcheckBody⟩, hvalues, hcell⟩ :=
    Exec.resetSwitch_mixed_entry hcheck hsearch hswitch hentry htracks hexec hlogical hx hlookup
      hpayload hexclusive hdropped hfields hnodupState hnodup hfresh horigins
  rw [hvalue] at hcheckBody hbody hlogicalBody
  -- The counted entry still holds the constructor of count 1 at `cell`.
  obtain ⟨-, hlive⟩ := resetEntry_token_live hswitch hnodup hcell hpayload hexclusive
  obtain ⟨var, counted', hget, hnext, hvalues', hrel', hrun, hlogicalRun⟩ :=
    Exec.delete_checked hcheckBody hvalues hrel hlive hbody hlogicalBody
  exact ⟨var, outBody, counted', hget, hnext, hvalues', hrel', hrun, hlogicalRun⟩

/-- `Exec.resetSwitch_mixed_delete` with no counted run: `Exec.resetSwitch_mixed_entry_logical`
followed by `Exec.delete_checked_logical`, when the body of the `resetjp` `decl` is
`del t; body`. With count 1 the logical run takes the slow arm of the `isShared` switch, binds `t`
to `◾`, deletes it as a ghost and continues with `body`; the counted state at the entry of `decl`
binds `t` to `.heap cell`, where the constructor of count 1 is unchanged, and the counted deletion
frees it. The checker accepts `body` from the entry state `entry` of `decl` with `t` owned,
`Values` of that checker state and `RelOutside` the names of the switch hold at the logical state
and the counted state after the deletion, and every counted run of `body` from the latter is a
counted run of `next` from `counted`. The premises are those of `Exec.resetSwitch_mixed_delete`
without its counted run and without the duplicate-free checker state, and present children in the
counted state. -/
theorem Exec.resetSwitch_mixed_delete_logical {primitives logicalPrimitives : Runtime.Primitives}
    {byteOrder : ByteOrder} {joins logicalJoins : JoinEnv} {fuel : Nat} {decl : FunDecl .impure}
    {next body : Code .impure} {sw : ResetSwitch} {logical counted : Runtime.State}
    {logicalResult : ExecResult (logicalModel logicalPrimitives)}
    {frame kept dropped : List Value} {cell : Address} {object : HeapObject}
    {objectFields : List Value} {usizeFields : List UInt64} {scalarBytes : List UInt8}
    {ctx : Ctx} {checked : Source.Ownership.State} {out : Out} {entry : Source.Ownership.Entry}
    (hcheck : checkCodeWithFuel (fuel + 2) ctx checked (.jp decl next) = .ok out)
    (hsearch : ctx.search = false) (hswitch : resetSwitchOf? (fuel + 1) decl next = some sw)
    (hentry : ctx.entries.lookup decl.fvarId = some entry)
    (htracks : Tracks byteOrder checked frame [] logical counted)
    (hchildren : ChildrenPresent counted)
    (hlogical : Exec (logicalModel logicalPrimitives) (logicalJoins.insert decl) logical next
      logicalResult)
    (hx : counted.read sw.origin = some (.heap cell)) (hlookup : counted.heap cell = some object)
    (hpayload : object.payload = .constructor objectFields usizeFields scalarBytes)
    (hexclusive : object.header.references = .singleThreaded 1)
    (hdropped : sw.released.map (fun p => objectFields[p.2]?) = dropped.map some)
    (hfields : objectFields.Perm (dropped ++ kept))
    (hnodup : (decl.params.toList.map (·.fvarId.name)).Nodup)
    (hfresh : ∀ x ∈ checked.map (·.1), ∀ param ∈ decl.params.toList,
      x.name ≠ param.fvarId.name)
    (horigins : EntryOrigins ⟨decl.params.toList, checked.map (·.1), entry⟩)
    (hvalue : decl.value = .del sw.token body) :
    ∃ (var : Var) (outBody : Out) (counted' : Runtime.State),
      Source.Ownership.State.get? entry sw.token = some var ∧
      checkCodeWithFuel fuel ctx
        (Source.Ownership.State.set entry sw.token { var with kind := .owned 0 }) body =
          .ok outBody ∧
      Values byteOrder (Source.Ownership.State.set entry sw.token { var with kind := .owned 0 })
        (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1))) counted' ∧
      RelOutside (sw.flag.name :: sw.token.name :: sw.check.name :: sw.released.map (·.1.name))
        (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1))) counted' ∧
      Exec (logicalModel logicalPrimitives) (logicalJoins.insert decl)
        (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1))) body logicalResult ∧
      ∀ {result : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)},
        Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl) counted'
          body result →
        Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl) counted
          next result := by
  obtain ⟨atJump, -, hlogicalBody, hrel, ⟨outBody, hcheckBody⟩, hvalues, hcell, hrun⟩ :=
    Exec.resetSwitch_mixed_entry_logical (primitives := primitives) (joins := joins) hcheck
      hsearch hswitch hentry htracks hchildren hlogical hx hlookup hpayload hexclusive hdropped
      hfields hnodup hfresh horigins
  rw [hvalue] at hcheckBody hlogicalBody
  obtain ⟨hreadToken, hlive⟩ := resetEntry_token_live hswitch hnodup hcell hpayload hexclusive
  obtain ⟨var, hget, hnext, hvalues', hrel', hlogicalRun, hrunNext⟩ :=
    Exec.delete_checked_logical (primitives := primitives) (joins := joins.insert decl)
      hcheckBody hvalues hrel hlive hreadToken (.heap hcell) hlogicalBody
  refine ⟨var, outBody, _, hget, hnext, hvalues', hrel', hlogicalRun, fun hexec => hrun ?_⟩
  rw [hvalue]
  exact hrunNext hexec

/-- `del x; next` accepted by the checker (`checkCodeWithFuel`), for every program, from a
checker state that `Tracks` the states, when `x` does not read a heap value in the counted state
(as the token `◾` of the slow arm of an `isShared` switch): the counted deletion, `DeleteObject`
of a tagged or scalar value, and the ghost logical one leave both states unchanged, and the
checker accepts `next` with `x` owned without tokens from a checker state that `Tracks` the same
states (`Holds.set`, `Values.setKind`). -/
theorem Exec.delete_tracks {primitives logicalPrimitives : Primitives} {byteOrder : ByteOrder}
    {ctx : Ctx} {checked : Source.Ownership.State} {out : Out} {joins logicalJoins : JoinEnv}
    {fuel : Nat} {x : FVarId} {next : Code .impure} {frame : List Value} {cells : List Address}
    {logical counted : Runtime.State}
    {result : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)}
    {logicalResult : ExecResult (logicalModel logicalPrimitives)}
    (hcheck : checkCodeWithFuel (fuel + 1) ctx checked (.del x next) = .ok out)
    (htracks : Tracks byteOrder checked frame cells logical counted)
    (hunboxed : ∀ address, counted.read x ≠ some (.heap address))
    (hexec : Exec (Runtime.model primitives.withConcreteReferenceEffects) joins counted
      (.del x next) result)
    (hlogical : Exec (logicalModel logicalPrimitives) logicalJoins logical (.del x next)
      logicalResult) :
    ∃ var : Var, Source.Ownership.State.get? checked x = some var ∧
      checkCodeWithFuel fuel ctx
        (Source.Ownership.State.set checked x { var with kind := .owned 0 }) next = .ok out ∧
      Tracks byteOrder (Source.Ownership.State.set checked x { var with kind := .owned 0 }) frame
        cells logical counted ∧
      Exec (Runtime.model primitives.withConcreteReferenceEffects) joins counted next result ∧
      Exec (logicalModel logicalPrimitives) logicalJoins logical next logicalResult := by
  obtain ⟨var, hget, hnext⟩ := checkCodeWithFuel_delete hcheck
  obtain ⟨value, counted', hread, hdelete, hrun⟩ := (Exec.delete_iff _ _ _ _ _ _).mp hexec
  obtain ⟨_, logical', _, hghost, hlogicalNext⟩ := (Exec.delete_iff _ _ _ _ _ _).mp hlogical
  change logical' = logical at hghost
  subst hghost
  have hdelete' : DeleteObject value counted counted' := hdelete
  have hsame : counted' = counted := by
    cases hdelete' with
    | tagged => rfl
    | scalar => rfl
    | heap => exact absurd hread (hunboxed _)
  subst hsame
  exact ⟨var, hget, hnext, ⟨htracks.toHolds.set hget (Nat.zero_le _),
    htracks.values.setKind hget rfl⟩, hrun, hlogicalNext⟩

/-- `Exec.resetSwitch_lockstep_entry` followed by `Exec.delete_tracks`, when the body of the
`resetjp` `decl` is `del t; body`, the deletion of the token `t` of `sw`. At a count that is not
exclusive both runs take the slow arm of the `isShared` switch and enter `decl` with `t` bound to
`◾`, so both deletions leave the states unchanged: the checker accepts `body` from the entry state
`entry` of `decl` with `t` owned, and `Tracks` holds for that checker state, with the frame
`frame` and no reuse cells, at the states from which both runs continue with `body`. The premises
are those of `Exec.resetSwitch_lockstep_entry`. -/
theorem Exec.resetSwitch_lockstep_delete {primitives logicalPrimitives : Runtime.Primitives}
    {byteOrder : ByteOrder} {joins logicalJoins : JoinEnv} {fuel : Nat} {decl : FunDecl .impure}
    {next body : Code .impure} {sw : ResetSwitch} {logical counted : Runtime.State}
    {result : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)}
    {logicalResult : ExecResult (logicalModel logicalPrimitives)}
    {frame : List Value} {cell : Address} {object : HeapObject}
    {ctx : Ctx} {checked : Source.Ownership.State} {out : Out} {entry : Source.Ownership.Entry}
    (hcheck : checkCodeWithFuel (fuel + 2) ctx checked (.jp decl next) = .ok out)
    (hsearch : ctx.search = false) (hswitch : resetSwitchOf? (fuel + 1) decl next = some sw)
    (hentry : ctx.entries.lookup decl.fvarId = some entry)
    (htracks : Tracks byteOrder checked frame [] logical counted)
    (hexec : Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl)
      counted next result)
    (hlogical : Exec (logicalModel logicalPrimitives) (logicalJoins.insert decl) logical next
      logicalResult)
    (hx : counted.read sw.origin = some (.heap cell)) (hlookup : counted.heap cell = some object)
    (hshared : object.header.references.isExclusive = false)
    (hnodup : (decl.params.toList.map (·.fvarId.name)).Nodup)
    (hfresh : ∀ x ∈ checked.map (·.1), ∀ param ∈ decl.params.toList,
      x.name ≠ param.fvarId.name)
    (horigins : EntryOrigins ⟨decl.params.toList, checked.map (·.1), entry⟩)
    (hvalue : decl.value = .del sw.token body) :
    ∃ (final : Runtime.State) (var : Var) (outBody : Out),
      Source.Ownership.State.get? entry sw.token = some var ∧
      checkCodeWithFuel fuel ctx
        (Source.Ownership.State.set entry sw.token { var with kind := .owned 0 }) body =
          .ok outBody ∧
      Tracks byteOrder (Source.Ownership.State.set entry sw.token { var with kind := .owned 0 })
        frame []
        (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1)))
        ((final.write sw.token .erased).write sw.flag (.scalar (.uint8 1))) ∧
      Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl)
        ((final.write sw.token .erased).write sw.flag (.scalar (.uint8 1))) body result ∧
      Exec (logicalModel logicalPrimitives) (logicalJoins.insert decl)
        (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1))) body logicalResult := by
  obtain ⟨final, hbody, hlogicalBody, -, ⟨outBody, hcheckBody⟩, htracksEntry, -, -⟩ :=
    Exec.resetSwitch_lockstep_entry hcheck hsearch hswitch hentry htracks hexec hlogical hx
      hlookup hshared hnodup hfresh horigins
  rw [hvalue] at hcheckBody hbody hlogicalBody
  obtain ⟨t, f, _, _, _, _, hparams, -, -, -, -, -, -, -, -, -, htoken, hflag⟩ :=
    resetSwitchOf?_eq_some hswitch
  have htf : sw.token.name ≠ sw.flag.name := by
    rw [hparams] at hnodup
    rw [htoken, hflag]
    simpa using hnodup
  have hunboxed : ∀ address, ((final.write sw.token .erased).write sw.flag
      (.scalar (.uint8 1))).read sw.token ≠ some (.heap address) := by
    intro address
    rw [State.read_write_of_name_ne _ _ _ _ htf]
    simp [State.read_write, Value.erased]
  obtain ⟨var, hget, hnext, htracks', hrun, hlogicalRun⟩ :=
    Exec.delete_tracks hcheckBody htracksEntry hunboxed hbody hlogicalBody
  exact ⟨final, var, outBody, hget, hnext, htracks', hrun, hlogicalRun⟩

end CertiLean
