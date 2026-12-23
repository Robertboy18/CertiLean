/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.KeepOpt.Source
import CertiLean.Runtime.ReuseCells
import CertiLean.Source.Ownership.Holds
import CertiLean.Source.Ownership.Initial
import CertiLean.Source.Ownership.Invariant
import CertiLean.Source.Ownership.Values

/-!
# Instances of the ownership invariant

* `oneCell_entry`: `Source.Ownership.Invariant.Entry.refl` on a counted state with one
  constructor cell of count 1 at address 0, read by the parameter `p` of `keepOpt`, with the
  token held by the caller (no token in the frame).
* `keepOpt_lift`: every logical run of the recorded `keepOpt` body `inc p; return p`
  (`EndToEnd.KeepOpt.code`) under `ghostRC` lifts, from every `Entry` in which `p` is an object
  present in the counted state or a tagged value, to a counted run with the same returned value
  that ends in `Entry` with one more token, for the returned value.
* `keepOpt_lift_oneCell`: the lift from `oneCell_entry`, applied to the logical run of
  `keepOpt` from that state.
* `oneCell_present`, `keepOpt_fragment`: `Present` holds for `oneCell` and the `keepOpt` body is
  in `Fragment`.
* `keepOpt_lifted_oneCell`: `Entry.lift` applied to the logical run of `keepOpt` from `oneCell`,
  with no join points.
* `oneCell_releasable`, `oneCell_release`: `ReleasableExcept` with no reuse cells holds for
  `oneCell` with the worklist `[.heap 0]`, and `ReleasableExcept.exists_release` gives its release.
* `oneCell_token_entry`, `oneCell_decrement`: `oneCell` with the token `.heap 0` in the frame,
  and the counted `dec` of that token from `Entry.exists_decrement`, with `Entry` after it.
* `decReturn_final`, `decReturn_lifted_oneCell`: `dec[ref] p; return p` is `Final [p]`, and
  `Entry.lift_final` lifts its logical run from `oneCell` with the token `.heap 0`: the counted
  run frees cell 0 and returns `.heap 0`, with `Entry` for no token at the end.
* `incDecReturn_fragmentFinal`, `incDecReturn_lifted_oneCell`: `inc p; dec p; return p` is
  `FragmentFinal [p]`, and `Entry.lift_fragmentFinal` lifts its logical run from `oneCell` with
  the token `.heap 0`, with no join points; `incDecReturn_lifted_oneCell_closeCalls` is the same
  lift under the closed model of a module (`Entry.lift_fragmentFinal_closeCalls`).
* `twoCell_entry`, `twoCell_present`, `twoCell_children`, `projectThenDec_fragmentFinal`,
  `projectThenDec_lifted_twoCell`: the body `let z := oproj[0] p; inc z; dec[ref] p; return z`
  of the declaration `projectThenDec` that the checker accepts is `FragmentFinal [p]`, and
  `Entry.lift_fragmentFinal` lifts its logical run from a state where `p` points to a cell whose
  field owns a second cell: the counted run frees the first cell and returns the second.
* `twoCell_coversExcept_ownedField`, `twoCell_not_covers_ownedField`: the case of `twoCell`, an
  edge from cell 0 to cell 1 with count 1 at cell 1. With cell 0 a reuse cell,
  the owned projection `.heap 1` of its field is covered as a root next to the token `.heap 0`
  (`State.Covers.coversExcept_ownedField`); `State.Covers`, which also counts the edge, fails
  for the same roots.
* `oneCell_holds`: `Source.Ownership.Invariant.Holds` for the checker state in which `p` has kind
  `owned 1` (its initial state as an owned parameter), with no frame and no reuse cells, from
  `oneCell_token_entry`.
* `oneCell_holds_increment`: `Holds.increment` on `oneCell_holds`: after the counted `inc p`,
  `Holds` holds with `p` of kind `owned 2`.
* `oneCell_holds_return`: `Holds.return` on `oneCell_holds`: `return p` after `consume` leaves
  the checker state with `noTokens`, and the frame takes the token `.heap 0`.
* `argTokens_wrapP`, `oneCell_holds_constructor`: `Holds.check_constructor` on `oneCell_holds`
  for `let z := C[p]` of type `obj`, accepted by the checker in every context: `consumeArgs`
  takes the token `.heap 0` of `p`, and `Holds` holds after the allocation of the cell of `C`
  with the field `.heap 0` at `oneCell.next`.
* `oneCell_holds_box`: `Holds.check_box` on `oneCell_holds` for `let z := N` of a constructor
  without fields, followed by `return p`, accepted by the checker in every context.
* `singleCell_unshared`, `singleCell_twice_shared`: `ImageUnshared` for an image of one cell
  passed once, and its failure for the same cell passed twice.
* `ownedP_values`: `Source.Ownership.Invariant.Values` (`Source/Ownership/Values.lean`) for
  `ownedP` on every pair of states.
* `twoCell_below`, `twoCell_values_projection`: `Values.objectProjection` for
  `let z := oproj[0] p` on `twoCell`: `z` is recorded as the field 0 of `p`, and `Values` holds
  after both states write `.heap 1`, the object field 0 of `outerCell`, to `z`.
* `slotState_below`, `slotState_ctorAt`: `slotState` has `slotCell`, a cell with no object
  field, the `USize` field 7 and the scalar byte 5, at address 0; it has the layout of
  `slotInfo` (`CtorAt`) and not that of `slotInfo` without its `USize` field.
* `slotState_values_cases`: `Values.cases` for `cases p` in the alternative of `slotInfo`
  records `p` as a cell of `slotInfo`.
* `slotState_values_usizeProjection`, `slotState_values_scalarProjection`:
  `Values.usizeProjection` for `let w := uproj[0] p` and `Values.scalarProjection` for
  `let b := sproj[1, 0] p` of type `UInt8`, in every byte order: `w` is recorded as the slot
  `usize 0` of `p` and `b` as the slot `scalar 1 0 UInt8`, and `Values` holds after both states
  write the value read, 7 and 5, to them.
* `slotState_values_usizeSet`, `slotState_values_scalarSet`: `Values.usizeSet` for
  `uset p[0] := w` (writing 9) after the `uproj`, and `Values.scalarSet` for
  `sset p[1, 0] : UInt8 := b` after the `sproj`: `Values` holds for the checker state with every
  slot forgotten after the counted store.
* `oneCell_values_constructor`: `Values.constructor` for `let z := C[p]` on `oneCell`: `z`
  points to the new cell of `C` (`CtorAt`).
* `twoCell_altValue`, `twoCell_values_cases`: the value `.heap 0` of `p` has the
  representation of the alternative of `C` (`AltValue`), and `Values.cases` gives `Values` for
  `refineAlt`, which records `p` as a cell of `C`.
* `oneCell_values_increment`: the counted `inc p` from `oneCell` retains the objects
  (`Increment.retains`), and `Values.increment` gives `Values` with `p` of kind `owned 2`.
* `oneCell_values_scalar`, `oneCell_values_box`: `Values.letScalar` for `let w := 5` of type
  `UInt8` and `Values.box` for `let z := N`, both on `oneCell`.
* `oneCell_values_decrement`: the counted `dec p` from `oneCell`, which frees cell 0, retains
  the objects (`ReferenceDecrement.retains`), and `Values.decrement` gives `Values` with `p` of
  kind `owned 0`.
* `oneCell_tracks`, `oneCell_tracks_constructor`: `Tracks` (`Holds` with `Values`) for `ownedP`
  on `oneCell`, and `Tracks.check_constructor` for `let z := C[p]` on it, with no premise on the
  object fields of the new cell.
* `singleCell_tracks_initial`: `Tracks.initial` (`Source/Ownership/Initial.lean`) for an owned
  `tobj` parameter `p` called with a reference to an image of one cell without fields: the
  checker's initial state tracks the source state of the image with `p` bound to `.heap 0`.
* `persistentOne_tracks`, `persistentOne_tracks_decrement`: `Tracks` for `p` of kind
  `persistent` pointing to an object without a count, and `Tracks.check_decrement_persistent` for
  `dec p; return p` without the persistent flag, whose counted decrement (a synchronous release)
  keeps the state.
* `oneCell_tracks_jumpSite`: `Tracks.jumpSite` (`Source/Ownership/Values.lean`, with
  `Holds.jumpSite`) on `oneCell_tracks` for a jump with the argument `p` to a parameter of entry
  kind `owned 1`: `transfer` moves the token `.heap 0` of `p` to the frame, and `p` has kind
  `owned 0` after `normalize`.
* `joinParam`, `oneJoin`, `jumpCtx`, `oneCell_holds_check_jump`: `Holds.check_jump` on
  `oneCell_holds` for `jmp k p` in check mode to a join point `k (q)` with the domain `p`,
  accepted by the checker: `Holds` holds for `p` of kind `owned 0` with the token `.heap 0` in
  the frame.
* `oneCell_holds_bindParams`: `Holds.bindParams` after `oneCell_holds_check_jump`, binding the
  parameter `q` of `oneJoin` to `.heap 0` with its entry kind `owned 1`: `Holds` holds for the
  entry state of `oneJoin`.
* `oneCell_holds_boundTokens`: `Holds.boundTokens` (`Source/Ownership/Values.lean`) after
  `oneCell_holds_check_jump`: the token `.heap 0` that `jmp k p` moves is the token
  `boundTokens [owned 1] [.heap 0]` of the parameter `q` of `oneJoin`, with the premise on the
  arguments from `Tracks.persistent_of_transfer` and the premise on the records from
  `entryParams_kind` (`Source/Ownership/Values.lean`).
* `oneCell_tracks_check_jump_params`: `Tracks.check_jump_params` (`Source/Ownership/Values.lean`)
  on `oneCell_tracks` for `jmp k p`: the same `Holds` in one step from the checker's acceptance.
* `oneCell_tracks_check_jump_bindParams`: `Tracks.check_jump_bindParams` on `oneCell_tracks` for
  `jmp k p`, binding `q` to `.heap 0`: `Holds` holds for the entry state of `oneJoin`.
* `oneCell_tracks_call`: `Tracks.call` on `oneCell_tracks` for a call with `p` at an owned
  position: `p` has kind `owned 0`, and its token `.heap 0` goes to the frame.
* `callCtx`, `callP`, `oneCell_holds_check_call`: `Holds.check_call` on `oneCell_holds` for
  `let z := f p` of an imported `f` with one owned parameter, accepted by the checker.
* `persistentOne_holds_append`: `Holds.append_persistent` (`Source/Ownership/Values.lean`) on
  `persistentOne_tracks`: the frame holds the persistent value `.heap 0` twice.
* `boxOne`, `boxP`, `boxOne_tracks`, `boxJoin`, `boxJumpCtx`, `boxOne_holds_check_jump`:
  `Tracks.check_jump` (`Source/Ownership/Values.lean`) for `jmp k` in check mode from a
  `box(cidx)` `p` with the value `.tagged 1` to a join point whose entry state gives `p` the kind
  `owned 1`, accepted by the checker: `Holds` holds for `p` of kind `owned 1`.
-/

namespace CertiLeanTest.Ownership.Invariant

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.Runtime CertiLean.Source CertiLean.Source.Ownership.Invariant
open CertiLean.EndToEnd

variable {byteOrder : ByteOrder}

/-- A constructor cell with tag 0, no fields and count 1. -/
def cell : HeapObject where
  header := { references := .singleThreaded 1, tag := 0, other := 0 }
  payload := .constructor [] [] []

/-- The parameter `p` of `keepOpt` read as `.heap 0`, and `cell` at address 0. -/
def oneCell : Runtime.State where
  locals := fun fvarId => if fvarId.name = (uniqFVarId 1).name then some (.heap 0) else none
  heap := fun address => if address = 0 then some cell else none
  next := 1

/-- `oneCell` is related to itself with no token in the frame. -/
theorem oneCell_entry : Entry [] oneCell oneCell := by
  refine Entry.refl (fun address object hlookup => ?_)
    (fun address object references hlookup hreferences => ?_) (fun _ hmem => by cases hmem)
  · by_cases haddress : address = 0
    · subst haddress; decide
    · simp [oneCell, haddress] at hlookup
  · by_cases haddress : address = 0
    · subst haddress
      simp only [oneCell, ↓reduceIte, Option.some.injEq] at hlookup
      subst hlookup
      cases hreferences
      decide
    · simp [oneCell, haddress] at hlookup

/-- Every logical run of the `keepOpt` body `inc p; return p` lifts to a counted run with the
same returned value that ends in `Entry` with one more token, for the returned value. -/
theorem keepOpt_lift {primitives primitives' : Primitives} {tokens : List Runtime.Value}
    {logical counted : Runtime.State} {joins : JoinEnv}
    {result : ExecResult (ghostRC (model primitives))}
    (hentry : Entry tokens logical counted)
    (hexec : Exec (ghostRC (model primitives)) joins logical KeepOpt.code result)
    (hvalue : ∀ value, logical.read (uniqFVarId 1) = some value →
      (∃ address, value = .heap address ∧ (counted.heap address).isSome) ∨
        ∃ payload, value = .tagged payload) :
    ∃ value counted', result = .returned value logical ∧
      Exec (model primitives') joins counted KeepOpt.code (.returned value counted') ∧
      Entry (value :: tokens) logical counted' := by
  obtain ⟨value, counted', hread, hentry', hnext, hlift⟩ :=
    hentry.exec_increment (primitives' := primitives') hexec (fun value h =>
      (hvalue value h).imp id (fun ⟨payload, hpayload⟩ => ⟨payload, hpayload, rfl⟩))
  obtain ⟨value', hread', rfl, hreturn⟩ := hentry'.exec_return (primitives' := primitives') hnext
  cases (hread.symm.trans hread')
  exact ⟨value, counted', rfl, hlift _ hreturn, hentry'⟩

/-- The lift of the logical run of `keepOpt` from `oneCell`: the counted run returns `.heap 0`
and ends in `Entry` with the returned token. -/
theorem keepOpt_lift_oneCell (primitives primitives' : Primitives) :
    ∃ counted', Exec (model primitives') JoinEnv.empty oneCell KeepOpt.code
        (.returned (.heap 0) counted') ∧
      Entry [.heap 0] oneCell counted' := by
  have hread : oneCell.read (uniqFVarId 1) = some (.heap 0) := by simp [oneCell, State.read]
  have hexec : Exec (ghostRC (model primitives)) JoinEnv.empty oneCell KeepOpt.code
      (.returned (.heap 0) oneCell) :=
    .increment hread rfl (.return hread)
  obtain ⟨value, counted', hresult, hrun, hentry⟩ :=
    keepOpt_lift (primitives' := primitives') oneCell_entry hexec (fun value h => by
      rw [hread] at h
      cases h
      exact .inl ⟨0, rfl, rfl⟩)
  cases hresult
  exact ⟨counted', hrun, hentry⟩

/-- In `oneCell` the local `p` points to the present cell, which has no fields. -/
theorem oneCell_present : Present oneCell := by
  refine ⟨fun fvarId value hread => ?_, fun address object fields usizeFields scalarBytes hlookup
    hpayload value hmem => ?_⟩
  · simp only [oneCell, State.read] at hread
    split at hread
    · cases hread
      show (oneCell.heap 0).isSome
      decide
    · cases hread
  · by_cases haddress : address = 0
    · subst haddress
      simp only [oneCell, ↓reduceIte, Option.some.injEq] at hlookup
      subst hlookup
      simp only [cell, Payload.constructor.injEq] at hpayload
      obtain ⟨rfl, -, -⟩ := hpayload
      cases hmem
    · simp [oneCell, haddress] at hlookup

/-- The `keepOpt` body `inc p; return p` is in `Fragment`. -/
theorem keepOpt_fragment : Fragment KeepOpt.code :=
  .increment (.return _)

/-- `Entry.lift` from `oneCell_entry`: the counted run of the `keepOpt` body returns `.heap 0`,
and `Entry` holds at the end. -/
theorem keepOpt_lifted_oneCell (primitives primitives' : Primitives)
    (small : primitives'.smallTags = true → primitives.smallTags = true) :
    ∃ resultC, Exec (model primitives') JoinEnv.empty oneCell KeepOpt.code resultC ∧
      Lifted (primitives := primitives) [] (.returned (.heap 0) oneCell) resultC := by
  have hread : oneCell.read (uniqFVarId 1) = some (.heap 0) := by simp [oneCell, State.read]
  have hexec : Exec (ghostRC (model primitives)) JoinEnv.empty oneCell KeepOpt.code
      (.returned (.heap 0) oneCell) :=
    .increment hread rfl (.return hread)
  exact Entry.lift small hexec keepOpt_fragment (fun _ _ hjoin => by cases hjoin) oneCell_entry
    oneCell_present

/-- Every object of `oneCell` has synchronous children, all present: `cell` has none. -/
theorem oneCell_children : ∀ address object, oneCell.heap address = some object →
    ∃ children, object.payload.synchronousChildren? = some children ∧
      ∀ value ∈ children, PresentValue oneCell value := by
  intro address object hlookup
  by_cases haddress : address = 0
  · subst haddress
    simp only [oneCell, ↓reduceIte, Option.some.injEq] at hlookup
    subst hlookup
    exact ⟨[], rfl, fun _ hmem => by cases hmem⟩
  · simp [oneCell, haddress] at hlookup

/-- `oneCell` covers the worklist `[.heap 0]`, so its release can run. -/
theorem oneCell_releasable : ReleasableExcept oneCell [] [] [.heap 0] := by
  refine .of_covers oneCell_entry.below (fun address object references hlookup hreferences => ?_)
    oneCell_children fun value hmem => ?_
  · by_cases haddress : address = 0
    · subst haddress
      simp only [oneCell, ↓reduceIte, Option.some.injEq] at hlookup
      subst hlookup
      cases hreferences
      decide
    · simp [oneCell, haddress] at hlookup
  · rw [List.mem_singleton.mp hmem]
    show (oneCell.heap 0).isSome
    decide

/-- The release of `[.heap 0]` from `oneCell` reaches the empty worklist. -/
theorem oneCell_release : ∃ released, SynchronousRelease [.heap 0] oneCell [] released :=
  oneCell_releasable.exists_release.imp fun _ h => h.1

/-- `oneCell` is related to itself with the token `.heap 0` in the frame. -/
theorem oneCell_token_entry : Entry [.heap 0] oneCell oneCell := by
  refine Entry.refl oneCell_entry.below (fun address object references hlookup hreferences => ?_)
    (fun address hmem => ?_)
  · by_cases haddress : address = 0
    · subst haddress
      simp only [oneCell, ↓reduceIte, Option.some.injEq] at hlookup
      subst hlookup
      cases hreferences
      decide
    · simp [oneCell, haddress] at hlookup
  · cases List.mem_singleton.mp hmem
    decide

/-- The counted `dec` of the token `.heap 0` from `oneCell` exists, and `Entry` holds after it
with no token. -/
theorem oneCell_decrement :
    ∃ counted', ReferenceDecrement (.heap 0) 1 true false none oneCell counted' ∧
      Entry [] oneCell counted' := by
  obtain ⟨counted', hdecrement, -⟩ := oneCell_token_entry.exists_decrement (check := true)
    oneCell_children (show Runtime.Value.IsObject (.heap 0) from trivial) (fun _ h => by cases h)
  exact ⟨counted', hdecrement, oneCell_token_entry.decrement hdecrement⟩

/-- `dec[ref] p; return p` with `p` the parameter of `keepOpt`: an unchecked `dec` by one. -/
def decReturn : Code .impure :=
  .dec (uniqFVarId 1) 1 false false none (.return (uniqFVarId 1))

/-- `decReturn` releases `p`, the first variable of `[p]`, and returns. -/
theorem decReturn_final : Final [uniqFVarId 1] decReturn :=
  .decrement (.return [] (uniqFVarId 1))

/-- `Entry.lift_final` from `oneCell_token_entry`: the counted run of `decReturn` under the
concrete `dec` frees cell 0, returns `.heap 0`, and `Entry` holds at the end for no token. -/
theorem decReturn_lifted_oneCell (primitives primitives' : Primitives) :
    ∃ resultC, Exec (model primitives'.withConcreteReferenceEffects) JoinEnv.empty oneCell
        decReturn resultC ∧
      Lifted (primitives := primitives) [] (.returned (.heap 0) oneCell) resultC := by
  have hread : oneCell.read (uniqFVarId 1) = some (.heap 0) := by simp [oneCell, State.read]
  have hexec : Exec (ghostRC (model primitives)) JoinEnv.empty oneCell decReturn
      (.returned (.heap 0) oneCell) :=
    .decrement hread rfl (.return hread)
  refine Entry.lift_final decReturn_final hexec oneCell_token_entry (fun fvarId hmem => ?_)
    (by simp [hread, -uniqFVarId]) oneCell_children
  rw [List.mem_singleton.mp hmem]
  exact ⟨0, hread⟩

/-- `inc p; dec p; return p` with `p` the parameter of `keepOpt`: a checked `inc` by one, then a
checked `dec` by one. -/
def incDecReturn : Code .impure :=
  .inc (uniqFVarId 1) 1 true false (.dec (uniqFVarId 1) 1 true false none (.return (uniqFVarId 1)))

/-- `incDecReturn` is a fragment `inc` followed by the `dec` of `p`, the first variable of
`[p]`, and `return`. -/
theorem incDecReturn_fragmentFinal : FragmentFinal [uniqFVarId 1] incDecReturn :=
  .increment (.final (.decrement (.return [] (uniqFVarId 1))))

/-- `Entry.lift_fragmentFinal` from `oneCell_token_entry`: the counted run of `incDecReturn`
under the concrete `dec` raises the count of cell 0 to 2, releases one reference, returns
`.heap 0`, and `Entry` holds at the end for some tokens. -/
theorem incDecReturn_lifted_oneCell (primitives primitives' : Primitives) :
    ∃ resultC, Exec (model primitives'.withConcreteReferenceEffects) JoinEnv.empty oneCell
        incDecReturn resultC ∧
      Lifted (primitives := primitives) [] (.returned (.heap 0) oneCell) resultC := by
  have hread : oneCell.read (uniqFVarId 1) = some (.heap 0) := by simp [oneCell, State.read]
  have hexec : Exec (ghostRC (model primitives)) JoinEnv.empty oneCell incDecReturn
      (.returned (.heap 0) oneCell) :=
    .increment hread rfl (.decrement hread rfl (.return hread))
  refine Entry.lift_fragmentFinal hexec incDecReturn_fragmentFinal (fun _ _ hjoin => by
    cases hjoin) oneCell_token_entry oneCell_present (fun fvarId hmem => ?_)
    (by simp [hread, -uniqFVarId]) oneCell_children
  rw [List.mem_singleton.mp hmem]
  exact ⟨0, hread⟩

/-- `Entry.lift_fragmentFinal_closeCalls` from `oneCell_token_entry`: the counted run of
`incDecReturn` under the closed model of any module, with the concrete `dec`, returns `.heap 0`. -/
theorem incDecReturn_lifted_oneCell_closeCalls (primitives primitives' : Primitives)
    (P : List (Decl .impure)) :
    ∃ resultC, Exec (model ((primitives'.withConcreteReferenceEffects).closeCalls P))
        JoinEnv.empty oneCell incDecReturn resultC ∧
      Lifted (primitives := primitives) [] (.returned (.heap 0) oneCell) resultC := by
  have hread : oneCell.read (uniqFVarId 1) = some (.heap 0) := by simp [oneCell, State.read]
  have hexec : Exec (ghostRC (model primitives)) JoinEnv.empty oneCell incDecReturn
      (.returned (.heap 0) oneCell) :=
    .increment hread rfl (.decrement hread rfl (.return hread))
  refine Entry.lift_fragmentFinal_closeCalls P hexec incDecReturn_fragmentFinal
    (fun _ _ hjoin => by cases hjoin) oneCell_token_entry oneCell_present (fun fvarId hmem => ?_)
    (by simp [hread, -uniqFVarId]) oneCell_children
  rw [List.mem_singleton.mp hmem]
  exact ⟨0, hread⟩

/-- A constructor cell with tag 0, the object field `.heap 1` and count 1. -/
def outerCell : HeapObject where
  header := { references := .singleThreaded 1, tag := 0, other := 0 }
  payload := .constructor [.heap 1] [] []

/-- The parameter `p` of `keepOpt` read as `.heap 0`, `outerCell` at address 0 and `cell` at
address 1, owned by the field of `outerCell`. -/
def twoCell : Runtime.State where
  locals := fun fvarId => if fvarId.name = (uniqFVarId 1).name then some (.heap 0) else none
  heap := fun address => if address = 0 then some outerCell else
    if address = 1 then some cell else none
  next := 2

/-- `let z := oproj[0] p` with `z = _uniq.2`. -/
def projection : LetDecl .impure :=
  { fvarId := uniqFVarId 2, binderName := `z, type := .const `tobj [],
    value := .oproj 0 (uniqFVarId 1) }

/-- `let z := oproj[0] p; inc z; dec[ref] p; return z`, the body of the declaration
`projectThenDec` that the checker accepts (`tests/CertiLeanTest/Ownership/Check.lean`). -/
def projectThenDec : Code .impure :=
  .let projection (.inc (uniqFVarId 2) 1 true false
    (.dec (uniqFVarId 1) 1 false false none (.return (uniqFVarId 2))))

/-- `projectThenDec` is `FragmentFinal [p]`: `z` is not `p`. -/
theorem projectThenDec_fragmentFinal : FragmentFinal [uniqFVarId 1] projectThenDec :=
  .objectProjection rfl (fun fvarId hmem => by
    rw [List.mem_singleton.mp hmem]
    decide) (.increment (.final (.decrement (.return [] _))))

/-- `twoCell` with the token `.heap 0` in the frame: cell 0 is owned by the token and cell 1 by
the field of cell 0. -/
theorem twoCell_entry : Entry [.heap 0] twoCell twoCell := by
  refine Entry.refl (fun address object hlookup => ?_)
    (fun address object references hlookup hreferences => ?_) (fun address hmem => ?_)
  · by_cases h0 : address = 0
    · subst h0; decide
    · by_cases h1 : address = 1
      · subst h1; decide
      · simp [twoCell, h0, h1] at hlookup
  · by_cases h0 : address = 0
    · subst h0
      simp only [twoCell, ↓reduceIte, Option.some.injEq] at hlookup
      subst hlookup
      cases hreferences
      decide
    · by_cases h1 : address = 1
      · subst h1
        simp only [twoCell, h0, ↓reduceIte, Option.some.injEq] at hlookup
        subst hlookup
        cases hreferences
        decide
      · simp [twoCell, h0, h1] at hlookup
  · cases List.mem_singleton.mp hmem
    decide

/-- In `twoCell` the local `p` points to cell 0, and its field to cell 1. -/
theorem twoCell_present : Present twoCell := by
  refine ⟨fun fvarId value hread => ?_, fun address object fields usizeFields scalarBytes hlookup
    hpayload value hmem => ?_⟩
  · simp only [twoCell, State.read] at hread
    split at hread
    · cases hread
      show (twoCell.heap 0).isSome
      decide
    · cases hread
  · by_cases h0 : address = 0
    · subst h0
      simp only [twoCell, ↓reduceIte, Option.some.injEq] at hlookup
      subst hlookup
      simp only [outerCell, Payload.constructor.injEq] at hpayload
      obtain ⟨rfl, -, -⟩ := hpayload
      cases List.mem_singleton.mp hmem
      show (twoCell.heap 1).isSome
      decide
    · by_cases h1 : address = 1
      · subst h1
        simp only [twoCell, h0, ↓reduceIte, Option.some.injEq] at hlookup
        subst hlookup
        simp only [cell, Payload.constructor.injEq] at hpayload
        obtain ⟨rfl, -, -⟩ := hpayload
        cases hmem
      · simp [twoCell, h0, h1] at hlookup

/-- The synchronous children of the objects of `twoCell` are present: `[.heap 1]` for cell 0 and
none for cell 1. -/
theorem twoCell_children : ChildrenPresent twoCell := by
  intro address object hlookup
  by_cases h0 : address = 0
  · subst h0
    simp only [twoCell, ↓reduceIte, Option.some.injEq] at hlookup
    subst hlookup
    refine ⟨[.heap 1], rfl, fun value hmem => ?_⟩
    cases List.mem_singleton.mp hmem
    show (twoCell.heap 1).isSome
    decide
  · by_cases h1 : address = 1
    · subst h1
      simp only [twoCell, h0, ↓reduceIte, Option.some.injEq] at hlookup
      subst hlookup
      exact ⟨[], rfl, fun _ hmem => by cases hmem⟩
    · simp [twoCell, h0, h1] at hlookup

/-- `Entry.lift_fragmentFinal` from `twoCell_entry`: the counted run of `projectThenDec` under
the concrete `dec` projects `.heap 1`, raises its count to 2, releases `p` (which frees cell 0
and drops the count of cell 1 back to 1), and returns `.heap 1`. -/
theorem projectThenDec_lifted_twoCell (primitives primitives' : Primitives) :
    ∃ resultC, Exec (model primitives'.withConcreteReferenceEffects) JoinEnv.empty twoCell
        projectThenDec resultC ∧
      Lifted (primitives := primitives) []
        (.returned (.heap 1) (twoCell.write (uniqFVarId 2) (.heap 1))) resultC := by
  have hread : twoCell.read (uniqFVarId 1) = some (.heap 0) := by simp [twoCell, State.read]
  have hreadP : (twoCell.write (uniqFVarId 2) (.heap 1)).read (uniqFVarId 1) = some (.heap 0) := by
    simp [twoCell, State.read, State.write]
  have hreadZ : (twoCell.write (uniqFVarId 2) (.heap 1)).read (uniqFVarId 2) = some (.heap 1) := by
    simp [State.read, State.write]
  have hlet : EvalLet (ghostRC (model primitives)) twoCell projection.type projection.value twoCell
      (.heap 1) :=
    (EvalLet.objectProjection_iff _ _ _ _ _ _ _).mpr ⟨.heap 0, hread,
      .constructor (show twoCell.heap 0 = some outerCell by simp [twoCell]) rfl rfl⟩
  have hexec : Exec (ghostRC (model primitives)) JoinEnv.empty twoCell projectThenDec
      (.returned (.heap 1) (twoCell.write (uniqFVarId 2) (.heap 1))) :=
    .letStep hlet (.increment hreadZ rfl (.decrement hreadP rfl (.return hreadZ)))
  refine Entry.lift_fragmentFinal hexec projectThenDec_fragmentFinal (fun _ _ hjoin => by
    cases hjoin) twoCell_entry twoCell_present (fun fvarId hmem => ?_)
    (by simp [hread, -uniqFVarId]) twoCell_children
  rw [List.mem_singleton.mp hmem]
  exact ⟨0, hread⟩

/-- On `twoCell`, once cell 0 is a reuse cell, the owned projection
`.heap 1` of its field is covered as a root next to the token `.heap 0`, although the count at
cell 1 is 1. -/
theorem twoCell_coversExcept_ownedField : twoCell.CoversExcept [0] [.heap 1, .heap 0] [] :=
  twoCell_entry.covers.coversExcept_ownedField (cell := 0) (object := outerCell) rfl rfl
    (List.mem_singleton_self _) (by decide)

/-- Counting the edge from cell 0 as well, the roots `[.heap 1, .heap 0]` are not covered: cell 1
has count 1 and two owners. -/
theorem twoCell_not_covers_ownedField : ¬ twoCell.Covers [.heap 1, .heap 0] [] := by
  intro hcovers
  have hcount := hcovers 1 cell 1 rfl rfl
  revert hcount
  decide

/-- The checker state of `keepOpt` at entry: `p` is an owned parameter with one token. -/
def ownedP : Ownership.State := [(uniqFVarId 1, { kind := .owned 1 })]

/-- `Holds` for `ownedP` on `oneCell` with no frame and no reuse cells: the token of `p` is
`.heap 0`, the count of cell 0. -/
theorem oneCell_holds : Holds ownedP [] [] oneCell oneCell := by
  have htokens : tokensOf oneCell ownedP ++ [] = [.heap 0] := by
    simp [ownedP, tokensOf, varTokens, oneCell, State.read, Ownership.Kind.tokens]
  exact Holds.of_entry (htokens ▸ oneCell_token_entry) (by simp [ownedP])

/-- `p` has kind `owned 1` in `ownedP`. -/
theorem ownedP_get : Ownership.State.get? ownedP (uniqFVarId 1) = some { kind := .owned 1 } := by
  simp [ownedP, get?_cons]

/-- After the counted `inc p` (count 1, checked) from `oneCell`, `Holds` holds with `p` of kind
`owned 2`. -/
theorem oneCell_holds_increment :
    ∃ counted', Holds (Ownership.State.set ownedP (uniqFVarId 1) { kind := .owned 2 }) [] []
      oneCell counted' := by
  obtain ⟨counted', hincrement⟩ :=
    Increment.exists_of_heap_isSome (state := oneCell) (address := 0) rfl 1 true
  exact ⟨counted', oneCell_holds.increment ownedP_get rfl
    (by simp [oneCell, State.read]) hincrement⟩

/-- `return p` from `ownedP`: `consume` gives `p` the kind `owned 0`, which has `noTokens`, and
`Holds.return` moves the token `.heap 0` of `p` to the frame. -/
theorem oneCell_holds_return :
    ∃ added, added.Sublist [.heap 0] ∧ Holds [] (added ++ []) [] oneCell oneCell := by
  have hconsume : Ownership.consume ownedP (uniqFVarId 1) =
      .ok (Ownership.State.set ownedP (uniqFVarId 1) { kind := .owned 0 }) := by
    simp [-uniqFVarId, Ownership.consume, Ownership.lookup, ownedP_get, bind, Except.bind, pure,
      Except.pure]
  have hno : Ownership.noTokens
      (Ownership.State.set ownedP (uniqFVarId 1) { kind := .owned 0 }) = true := by
    simp [ownedP, Ownership.State.set, Ownership.noTokens]
  obtain ⟨added, hsublist, hholds⟩ := oneCell_holds.return hconsume hno
  have hread : oneCell.read (uniqFVarId 1) = some (.heap 0) := by simp [oneCell, State.read]
  rw [hread] at hsublist
  exact ⟨added, hsublist, hholds⟩

/-- The constructor `C` with one object field. -/
def wrapInfo : CtorInfo := { name := `C, cidx := 0, size := 1, usize := 0, ssize := 0 }

/-- `let z := C[p]` of type `obj`. -/
def wrapP : LetDecl .impure :=
  { fvarId := uniqFVarId 2, binderName := `z, type := .const `obj [],
    value := .ctor wrapInfo #[.fvar (uniqFVarId 1)] }

/-- `consumeArgs` takes the token `.heap 0` of `p` from `ownedP` for the arguments of `wrapP`. -/
theorem argTokens_wrapP : argTokens oneCell ownedP [.fvar (uniqFVarId 1)] = [.heap 0] := by
  simp [-uniqFVarId, argTokens, takesTokenAt, ownedP_get, takesToken, oneCell, State.read]

/-- `let z := C[p]; unreachable` from `ownedP` in any context: the checker accepts it with fuel 2,
and `Holds.check_constructor` gives `Holds` for the state after the `let`, with no frame, after
both copies of `oneCell` allocate the cell of `C` with the field `.heap 0` and write it to `z`. -/
theorem oneCell_holds_constructor (ctx : Ownership.Ctx) :
    ∃ state', Ownership.checkCodeWithFuel 1 ctx state' (.unreach (.const `obj [])) = .ok {} ∧
      Holds state' [] []
        ((oneCell.allocateConstructor wrapInfo [.heap 0]).1.write (uniqFVarId 2)
          (.heap oneCell.next))
        ((oneCell.allocateConstructor wrapInfo [.heap 0]).1.write (uniqFVarId 2)
          (.heap oneCell.next)) := by
  have hcheck : Ownership.checkCodeWithFuel 2 ctx ownedP
      (.let wrapP (.unreach (.const `obj []))) = .ok {} := rfl
  have hfresh : ∀ entry ∈ ownedP, entry.1.name ≠ wrapP.fvarId.name := by
    simp [ownedP, wrapP, uniqFVarId]
  obtain ⟨state', hnext, hholds⟩ :=
    oneCell_holds.check_constructor (decl := wrapP) rfl rfl hcheck hfresh
  refine ⟨state', hnext, hholds [.heap 0] (fun address _ _ _ _ => ?_) (fun address hmem => ?_)
    (by simp) (ChildrenPresent.heapOwnedCountExcept_next oneCell_children oneCell_holds.below [])⟩
  · show _ ≤ ownedAddressCount address (argTokens oneCell ownedP [.fvar (uniqFVarId 1)])
    rw [argTokens_wrapP]
    exact Nat.le_refl _
  · cases List.mem_singleton.mp hmem
    rfl

/-- The constructor `N` without fields. -/
def noneInfo : CtorInfo := { name := `N, cidx := 0, size := 0, usize := 0, ssize := 0 }

/-- `let z := N` of type `obj`: `box(0)`. -/
def boxNone : LetDecl .impure :=
  { fvarId := uniqFVarId 2, binderName := `z, type := .const `obj [],
    value := .ctor noneInfo #[] }

/-- `let z := N; return p` from `ownedP` in any context: the checker accepts it with fuel 2, and
`Holds.check_box` gives `Holds` for the state after the `let`, with no frame, after both copies
of `oneCell` write `box(0)` to `z`. -/
theorem oneCell_holds_box (ctx : Ownership.Ctx) :
    ∃ state', Ownership.checkCodeWithFuel 1 ctx state' (.return (uniqFVarId 1)) = .ok {} ∧
      Holds state' [] [] (oneCell.write (uniqFVarId 2) (.tagged 0))
        (oneCell.write (uniqFVarId 2) (.tagged 0)) := by
  have hcheck : Ownership.checkCodeWithFuel 2 ctx ownedP
      (.let boxNone (.return (uniqFVarId 1))) = .ok {} := rfl
  have hfresh : ∀ entry ∈ ownedP, entry.1.name ≠ boxNone.fvarId.name := by
    simp [ownedP, boxNone, uniqFVarId]
  exact oneCell_holds.check_box (decl := boxNone) rfl rfl hcheck hfresh (.tagged 0)

/-- An image of one cell without fields, passed once to an owned parameter, shares no cell. -/
theorem singleCell_unshared :
    ImageUnshared [⟨0, [], [], []⟩] [.ref 0] := by
  unfold ImageUnshared
  decide

/-- The same cell passed to two owned parameters is shared. -/
theorem singleCell_twice_shared :
    ¬ ImageUnshared [⟨0, [], [], []⟩] [.ref 0, .ref 0] := by
  unfold ImageUnshared
  decide

/-- `Values` for `ownedP` on every pair of states: `p` has kind `owned 1` and records no field and
no constructor. -/
theorem ownedP_values (logical counted : Runtime.State) :
    Values byteOrder ownedP logical counted := by
  intro entry hmem value _
  simp only [ownedP, List.mem_singleton] at hmem
  subst hmem
  exact ⟨fun hk => (by rcases hk with hk | hk <;> cases hk), fun _ _ hf => (by cases hf),
    fun _ hc => (by cases hc), fun _ _ hs => (by cases hs)⟩

/-- Every object of `twoCell` lies below `next`. -/
theorem twoCell_below : twoCell.HeapBelowNext := by
  intro address object h
  simp only [twoCell] at h
  split at h
  · subst_vars
    decide
  · split at h
    · subst_vars
      decide
    · cases h

/-- `let z := oproj[0] p` from `ownedP` on `twoCell`, where `p` points to `outerCell`, whose
object field 0 is `.heap 1`: `Values.objectProjection` gives `Values` for the checker state after
the `let`, in which `z` is recorded as the field 0 of `p`, after both states write `.heap 1` to
`z`. -/
theorem twoCell_values_projection (ctx : Ownership.Ctx) :
    ∃ state', Ownership.letValue ctx ownedP projection = .ok state' ∧
      Values byteOrder state' (twoCell.write (uniqFVarId 2) (.heap 1))
        (twoCell.write (uniqFVarId 2) (.heap 1)) := by
  have hfresh : ∀ entry ∈ ownedP, entry.1.name ≠ projection.fvarId.name := by
    simp [ownedP, projection, uniqFVarId]
  have hread : twoCell.read (uniqFVarId 1) = some (.heap 0) := by simp [twoCell, State.read]
  have hprojection : ObjectProjection 0 (.heap 0) twoCell twoCell (.heap 1) :=
    .constructor (object := outerCell) (by simp [twoCell]) rfl rfl
  refine ⟨_, rfl, ?_⟩
  exact (ownedP_values twoCell twoCell).objectProjection twoCell_below (ctx := ctx)
    (index := 0) (object := uniqFVarId 1) (definite := false) rfl rfl rfl hfresh hread
    hprojection

/-- A cell with no object field, the `USize` field 7 and the scalar byte 5. -/
def slotCell : HeapObject where
  header := { references := .singleThreaded 1, tag := 0, other := 0 }
  payload := .constructor [] [7] [5]

/-- The constructor `S` with no object field, one `USize` field and one byte of scalar area. -/
def slotInfo : CtorInfo := { name := `S, cidx := 0, size := 0, usize := 1, ssize := 1 }

/-- The parameter `p` of `keepOpt` read as `.heap 0`, and `slotCell` at address 0. -/
def slotState : Runtime.State where
  locals := fun fvarId => if fvarId.name = (uniqFVarId 1).name then some (.heap 0) else none
  heap := fun address => if address = 0 then some slotCell else none
  next := 1

/-- `let w := uproj[0] p` of type `USize`. -/
def usizeRead : LetDecl .impure :=
  { fvarId := uniqFVarId 3, binderName := `w, type := .const `USize [],
    value := .uproj 0 (uniqFVarId 1) }

/-- `let b := sproj[1, 0] p` of type `UInt8`. -/
def scalarRead : LetDecl .impure :=
  { fvarId := uniqFVarId 4, binderName := `b, type := .const `UInt8 [],
    value := .sproj 1 0 (uniqFVarId 1) }

/-- Every object of `slotState` lies below `next`. -/
theorem slotState_below : slotState.HeapBelowNext := by
  intro address object h
  simp only [slotState] at h
  split at h
  · subst_vars
    decide
  · cases h

/-- `p` points to a cell with the layout of `slotInfo` in `slotState`, and not to a cell with the
layout of `slotInfo` without its `USize` field. -/
theorem slotState_ctorAt :
    CtorAt slotState slotInfo (.heap 0) ∧
      ¬ CtorAt slotState { slotInfo with usize := 0 } (.heap 0) := by
  refine ⟨⟨0, rfl, by decide, fun object h => ?_⟩, fun ⟨address, haddress, _, hobject⟩ => ?_⟩
  · simp [slotState] at h
    subst h
    exact ⟨rfl, _, _, _, rfl, rfl, rfl, rfl⟩
  · cases haddress
    obtain ⟨_, objectFields, usizeFields, scalarBytes, hpayload, _, husize, _⟩ :=
      hobject slotCell (by simp [slotState])
    simp only [slotCell, Payload.constructor.injEq] at hpayload
    obtain ⟨rfl, rfl, rfl⟩ := hpayload
    simp at husize

/-- `cases p` in the alternative of `slotInfo` from `ownedP` on `slotState`: `Values.cases` gives
`Values` for `refineAlt`, which records `p` as a cell of `slotInfo`. -/
theorem slotState_values_cases (code : Code .impure) :
    Values byteOrder (Ownership.refineAlt ownedP (uniqFVarId 1) (.ctorAlt slotInfo code)) slotState
      slotState :=
  (ownedP_values slotState slotState).cases (uniqFVarId 1) _ fun value hread => by
    have hp : slotState.read (uniqFVarId 1) = some (.heap 0) := by simp [slotState, State.read]
    obtain rfl : Runtime.Value.heap 0 = value := Option.some.inj (hp.symm.trans hread)
    exact slotState_ctorAt.1

/-- `let w := uproj[0] p` from `ownedP` on `slotState`: `Values.usizeProjection` gives `Values`
after both states write the `USize` field 7 of `slotCell` to `w`, which is recorded as the slot
`usize 0` of `p`. -/
theorem slotState_values_usizeProjection (ctx : Ownership.Ctx) :
    ∃ state', Ownership.letValue ctx ownedP usizeRead = .ok state' ∧
      state'.get? (uniqFVarId 3) =
        some { kind := .scalar, slot? := some (uniqFVarId 1, .usize 0) } ∧
      Values byteOrder state' (slotState.write (uniqFVarId 3) (.scalar (.usize 7)))
        (slotState.write (uniqFVarId 3) (.scalar (.usize 7))) := by
  have hfresh : ∀ entry ∈ ownedP, entry.1.name ≠ usizeRead.fvarId.name := by
    simp [ownedP, usizeRead, uniqFVarId]
  have hread : slotState.read (uniqFVarId 1) = some (.heap 0) := by simp [slotState, State.read]
  have hprojection : USizeProjection 0 (.heap 0) slotState slotState (.scalar (.usize 7)) :=
    .constructor (object := slotCell) (by simp [slotState]) rfl (Nat.le_refl 0) rfl
  refine ⟨_, rfl, rfl, ?_⟩
  exact (ownedP_values slotState slotState).usizeProjection slotState_below (ctx := ctx)
    (index := 0) (object := uniqFVarId 1) rfl rfl hfresh hread hprojection

/-- `let b := sproj[1, 0] p` of type `UInt8` from `ownedP` on `slotState`, in every byte order:
`Values.scalarProjection` gives `Values` after both states write the scalar byte 5 of `slotCell`
to `b`, which is recorded as the slot `scalar 1 0 UInt8` of `p`. -/
theorem slotState_values_scalarProjection (ctx : Ownership.Ctx) :
    ∃ state', Ownership.letValue ctx ownedP scalarRead = .ok state' ∧
      state'.get? (uniqFVarId 4) =
        some { kind := .scalar, slot? := some (uniqFVarId 1, .scalar 1 0 `UInt8) } ∧
      Values byteOrder state' (slotState.write (uniqFVarId 4) (.scalar (.uint8 5)))
        (slotState.write (uniqFVarId 4) (.scalar (.uint8 5))) := by
  have hfresh : ∀ entry ∈ ownedP, entry.1.name ≠ scalarRead.fvarId.name := by
    simp [ownedP, scalarRead, uniqFVarId]
  have hread : slotState.read (uniqFVarId 1) = some (.heap 0) := by simp [slotState, State.read]
  have hprojection : ScalarProjection byteOrder 1 0 scalarRead.type (.heap 0) slotState slotState
      (.scalar (.uint8 5)) :=
    .constructor (object := slotCell) (bytes := [5]) (by simp [slotState]) rfl rfl rfl
      (by cases byteOrder <;> decide) (by decide) rfl
  refine ⟨_, rfl, rfl, ?_⟩
  exact (ownedP_values slotState slotState).scalarProjection slotState_below (ctx := ctx)
    (index := 1) (offset := 0) (object := uniqFVarId 1) rfl rfl hfresh hread hprojection

/-- `uset p[0] := w`, writing 9, after `let w := uproj[0] p` on `slotState`: `Values.usizeSet`
gives `Values` for the checker state with every slot forgotten after the counted store. -/
theorem slotState_values_usizeSet (ctx : Ownership.Ctx) :
    ∃ state', Ownership.letValue ctx ownedP usizeRead = .ok state' ∧
      Values byteOrder (Ownership.State.forgetSlots state')
        (slotState.write (uniqFVarId 3) (.scalar (.usize 7)))
        ((slotState.write (uniqFVarId 3) (.scalar (.usize 7))).replaceObject 0
          (slotCell.withUSizeField 0 9)) := by
  obtain ⟨state', hcheck, _, h⟩ := slotState_values_usizeProjection (byteOrder := byteOrder) ctx
  have hset : USizeSet (.heap 0) 0 (.scalar (.usize 9))
      (slotState.write (uniqFVarId 3) (.scalar (.usize 7)))
      ((slotState.write (uniqFVarId 3) (.scalar (.usize 7))).replaceObject 0
        (slotCell.withUSizeField 0 9)) :=
    .constructor (object := slotCell) (by simp [slotState, State.write]) rfl (Nat.le_refl 0)
      (by decide)
  exact ⟨state', hcheck, h.usizeSet (fun _ => rfl) hset⟩

/-- `sset p[1, 0] : UInt8 := b` after `let b := sproj[1, 0] p` on `slotState`, in every byte
order: the counted store writes the byte 5 back, and `Values.scalarSet` gives `Values` for the
checker state with every slot forgotten. -/
theorem slotState_values_scalarSet (ctx : Ownership.Ctx) :
    ∃ state', Ownership.letValue ctx ownedP scalarRead = .ok state' ∧
      Values byteOrder (Ownership.State.forgetSlots state')
        (slotState.write (uniqFVarId 4) (.scalar (.uint8 5)))
        ((slotState.write (uniqFVarId 4) (.scalar (.uint8 5))).replaceObject 0
          (slotCell.withScalarBytes 0 [5])) := by
  obtain ⟨state', hcheck, _, h⟩ := slotState_values_scalarProjection (byteOrder := byteOrder) ctx
  have hset : ScalarSet byteOrder (.heap 0) 1 0 (.scalar (.uint8 5)) (.const `UInt8 [])
      (slotState.write (uniqFVarId 4) (.scalar (.uint8 5)))
      ((slotState.write (uniqFVarId 4) (.scalar (.uint8 5))).replaceObject 0
        (slotCell.withScalarBytes 0 [5])) :=
    .constructor (object := slotCell) (by simp [slotState, State.write]) rfl rfl rfl
      (by cases byteOrder <;> decide) (by decide)
  exact ⟨state', hcheck, h.scalarSet (fun _ => rfl) hset⟩

/-- `let z := C[p]` from `ownedP` on `oneCell`, accepted by the checker: `Values.constructor`
gives `Values` after both states allocate the cell of `C` with the field `.heap 0` and write a
pointer to it to `z`. -/
theorem oneCell_values_constructor (ctx : Ownership.Ctx) :
    ∃ state', Ownership.letValue ctx ownedP wrapP = .ok state' ∧
      Values byteOrder state'
        ((oneCell.allocateConstructor wrapInfo [.heap 0]).1.write (uniqFVarId 2)
          (.heap oneCell.next))
        ((oneCell.allocateConstructor wrapInfo [.heap 0]).1.write (uniqFVarId 2)
          (.heap oneCell.next)) := by
  have hfresh : ∀ entry ∈ ownedP, entry.1.name ≠ wrapP.fvarId.name := by
    simp [ownedP, wrapP, uniqFVarId]
  refine ⟨_, rfl, ?_⟩
  exact (ownedP_values oneCell oneCell).constructor oneCell_holds.below (ctx := ctx)
    (decl := wrapP) (fields := [.heap 0]) rfl rfl rfl rfl hfresh rfl

/-- The value `.heap 0` of `p` in `twoCell` has the representation of the alternative of `C`:
`outerCell` has tag 0 and one object field. -/
theorem twoCell_altValue (code : Code .impure) :
    AltValue twoCell (.ctorAlt wrapInfo code) (.heap 0) := by
  show CtorAt twoCell wrapInfo (.heap 0)
  refine ⟨0, rfl, by decide, fun object h => ?_⟩
  simp [twoCell] at h
  subst h
  exact ⟨rfl, _, _, _, rfl, rfl, rfl, rfl⟩

/-- `cases p` in the alternative of `C` from `ownedP` on `twoCell`: `Values.cases` gives
`Values` for `refineAlt`, which records `p` as a cell of `C`. -/
theorem twoCell_values_cases (code : Code .impure) :
    Values byteOrder (Ownership.refineAlt ownedP (uniqFVarId 1) (.ctorAlt wrapInfo code)) twoCell
      twoCell :=
  (ownedP_values twoCell twoCell).cases (uniqFVarId 1) _ fun value hread => by
    have hp : twoCell.read (uniqFVarId 1) = some (.heap 0) := by simp [twoCell, State.read]
    obtain rfl : Runtime.Value.heap 0 = value := Option.some.inj (hp.symm.trans hread)
    exact twoCell_altValue code

/-- The counted `inc p` from `oneCell` retains the objects, and `Values.increment` gives
`Values` with `p` of kind `owned 2`. -/
theorem oneCell_values_increment :
    ∃ counted', oneCell.Retains counted' ∧
      Values byteOrder (Ownership.State.set ownedP (uniqFVarId 1) { kind := .owned 2 }) oneCell
        counted' := by
  obtain ⟨counted', hincrement⟩ :=
    Increment.exists_of_heap_isSome (state := oneCell) (address := 0) rfl 1 true
  exact ⟨counted', hincrement.retains,
    (ownedP_values oneCell oneCell).increment (kind := .owned 2) ownedP_get rfl hincrement⟩

/-- `let w := 5` of type `UInt8`: a literal bound at a scalar type. -/
def scalarFive : LetDecl .impure :=
  { fvarId := uniqFVarId 3, binderName := `w, type := .const `UInt8 [],
    value := .lit (.uint8 5) }

/-- `let w := 5` from `ownedP` on `oneCell`: `Values.letScalar` gives `Values` for the checker
state after the `let`, in which `w` has kind `scalar`, after both states write the scalar `5` to
`w`. -/
theorem oneCell_values_scalar (ctx : Ownership.Ctx) :
    ∃ state', Ownership.letValue ctx ownedP scalarFive = .ok state' ∧
      Values byteOrder state' (oneCell.write (uniqFVarId 3) (.scalar (.uint8 5)))
        (oneCell.write (uniqFVarId 3) (.scalar (.uint8 5))) := by
  have hfresh : ∀ entry ∈ ownedP, entry.1.name ≠ scalarFive.fvarId.name := by
    simp [ownedP, scalarFive, uniqFVarId]
  refine ⟨_, rfl, ?_⟩
  exact (ownedP_values oneCell oneCell).letScalar oneCell_holds.below (ctx := ctx)
    (decl := scalarFive) (.inl ⟨_, rfl⟩) rfl rfl hfresh (fun _ h => by cases h)

/-- `let z := N` from `ownedP` on `oneCell`: `Values.box` gives `Values` for the checker state
after the `let`, in which `z` has kind `scalar`, after both states write `box(0)` to `z`. -/
theorem oneCell_values_box (ctx : Ownership.Ctx) :
    ∃ state', Ownership.letValue ctx ownedP boxNone = .ok state' ∧
      Values byteOrder state' (oneCell.write (uniqFVarId 2) (.tagged 0))
        (oneCell.write (uniqFVarId 2) (.tagged 0)) := by
  have hfresh : ∀ entry ∈ ownedP, entry.1.name ≠ boxNone.fvarId.name := by
    simp [ownedP, boxNone, uniqFVarId]
  refine ⟨_, rfl, ?_⟩
  exact (ownedP_values oneCell oneCell).box oneCell_holds.below (ctx := ctx)
    (decl := boxNone) rfl rfl rfl hfresh (fun _ h => by cases h)

/-- The counted `dec p` from `oneCell` (`oneCell_decrement`, which frees cell 0) retains the
objects, and `Values.decrement` gives `Values` with `p` of kind `owned 0`. -/
theorem oneCell_values_decrement :
    ∃ counted', oneCell.Retains counted' ∧
      Values byteOrder (Ownership.State.set ownedP (uniqFVarId 1) { kind := .owned 0 }) oneCell
        counted' := by
  obtain ⟨counted', hdecrement, -⟩ := oneCell_decrement
  exact ⟨counted', hdecrement.retains,
    (ownedP_values oneCell oneCell).decrement (kind := .owned 0) ownedP_get rfl hdecrement⟩

/-- `Tracks` for `ownedP` on `oneCell`: `oneCell_holds` with `ownedP_values`. -/
theorem oneCell_tracks : Tracks byteOrder ownedP [] [] oneCell oneCell :=
  ⟨oneCell_holds, ownedP_values oneCell oneCell⟩

/-- `let z := C[p]; unreachable` from `ownedP` in any context: `Tracks.check_constructor` on
`oneCell_tracks` gives `Tracks` for the state after the `let`, with no frame, after both copies of
`oneCell` allocate the cell of `C` with the field `.heap 0` (the value of `p`) and write it to `z`.
-/
theorem oneCell_tracks_constructor (primitives : Primitives) (ctx : Ownership.Ctx) :
    ∃ state', Ownership.checkCodeWithFuel 1 ctx state' (.unreach (.const `obj [])) = .ok {} ∧
      Tracks byteOrder state' [] []
        ((oneCell.allocateConstructor wrapInfo [.heap 0]).1.write (uniqFVarId 2)
          (.heap oneCell.next))
        ((oneCell.allocateConstructor wrapInfo [.heap 0]).1.write (uniqFVarId 2)
          (.heap oneCell.next)) := by
  have hcheck : Ownership.checkCodeWithFuel 2 ctx ownedP
      (.let wrapP (.unreach (.const `obj []))) = .ok {} := rfl
  have hfresh : ∀ entry ∈ ownedP, entry.1.name ≠ wrapP.fvarId.name := by
    simp [ownedP, wrapP, uniqFVarId]
  have hread : oneCell.read (uniqFVarId 1) = some (.heap 0) := by simp [oneCell, State.read]
  have hargs : EvalArgs (Runtime.model primitives) oneCell [.fvar (uniqFVarId 1)] [Value.heap 0] :=
    .cons (.fvar hread) .nil
  exact oneCell_tracks.check_constructor (decl := wrapP) rfl rfl rfl rfl hcheck hfresh hargs
    List.not_mem_nil
    (ChildrenPresent.heapOwnedCountExcept_next oneCell_children oneCell_holds.below [])

open CertiLean.CompCert.V318.Concrete.Runtime (HeapImage ImageValue ImageArguments) in
/-- One cell with tag 0 and no fields, passed by reference. -/
def singleCellArguments : ImageArguments where
  image := [⟨0, [], [], []⟩]
  values := [.ref 0]
  wellFormed := by
    simp [HeapImage.WellFormed, HeapImage.WellFormedFrom,
      CertiLean.CompCert.V318.Concrete.Runtime.ConstructorImage.WellFormed,
      CertiLean.RuntimeLimits.lean64]
  valuesWellFormed := by simp [ImageValue.WellFormed]

/-- The parameter `p` of `keepOpt` of type `tobj`, owned instead of borrowed. -/
def ownedParam : Param .impure := { KeepOpt.parameter `p with borrow := false }

open CertiLean.CompCert.V318.Concrete.Runtime (HeapImage) in
/-- `Tracks.initial` for `ownedParam` called with `singleCellArguments`: the checker's initial
state `Ownership.paramState [ownedParam]`, in which `p` holds one token, tracks the source state of
the image with `p` bound to `.heap 0`, with no frame and no reuse cells. -/
theorem singleCell_tracks_initial (primitives : Primitives) :
    Tracks byteOrder (Ownership.paramState [ownedParam]) [] []
      ((HeapImage.source singleCellArguments.image).write (uniqFVarId 1) (.heap 0))
      ((HeapImage.source singleCellArguments.image).write (uniqFVarId 1) (.heap 0)) := by
  refine Tracks.initial (primitives := primitives) singleCellArguments (by simp) rfl ?_ ?_
  · show ImageUnshared [⟨0, [], [], []⟩] [.ref 0]
    exact singleCell_unshared
  · intro param value hmem hnone
    simp only [singleCellArguments, List.zip_cons_cons, List.zip_nil_right, List.mem_singleton,
      Prod.mk.injEq] at hmem
    obtain ⟨rfl, rfl⟩ := hmem
    exact absurd hnone (by decide)

/-- A constructor cell with tag 0, no fields and no count. -/
def persistentCell : HeapObject where
  header := { references := .uncounted, tag := 0, other := 0 }
  payload := .constructor [] [] []

/-- The parameter `p` of `keepOpt` read as `.heap 0`, and `persistentCell` at address 0. -/
def persistentOne : Runtime.State where
  locals := fun fvarId => if fvarId.name = (uniqFVarId 1).name then some (.heap 0) else none
  heap := fun address => if address = 0 then some persistentCell else none
  next := 1

/-- `p` of kind `persistent`. -/
def persistentP : Ownership.State := [(uniqFVarId 1, { kind := .persistent })]

/-- `Tracks` for `persistentP` on `persistentOne` with no frame and no reuse cells: `p` holds no
token, and its value `.heap 0` points to an object without a count. -/
theorem persistentOne_tracks : Tracks byteOrder persistentP [] [] persistentOne persistentOne := by
  have hentry : Entry [] persistentOne persistentOne := by
    refine Entry.refl (fun address object hlookup => ?_)
      (fun address object references hlookup hreferences => ?_) (fun _ hmem => by cases hmem)
    · by_cases haddress : address = 0
      · subst haddress; decide
      · simp [persistentOne, haddress] at hlookup
    · by_cases haddress : address = 0
      · subst haddress
        simp only [persistentOne, ↓reduceIte, Option.some.injEq] at hlookup
        subst hlookup
        cases hreferences
      · simp [persistentOne, haddress] at hlookup
  have htokens : tokensOf persistentOne persistentP ++ [] = [] := by
    simp [persistentP, tokensOf, varTokens, persistentOne, State.read, Ownership.Kind.tokens]
  refine ⟨Holds.of_entry (htokens ▸ hentry) (by simp [persistentP]), ?_⟩
  intro entry hmem value hvalue
  simp only [persistentP, List.mem_singleton] at hmem
  subst hmem
  have hzero : value = .heap 0 := by simpa [persistentOne, State.read] using hvalue.symm
  subst hzero
  refine ⟨fun _ address hheap => ?_, fun _ _ hf => (by cases hf), fun _ hc => (by cases hc),
    fun _ _ hs => (by cases hs)⟩
  cases hheap
  exact ⟨persistentCell, rfl, rfl⟩

/-- `dec p; return p` with `p` of kind `persistent` and without the persistent flag, from
`persistentP` in any context: the checker accepts it with fuel 2, and
`Tracks.check_decrement_persistent`, applied to the counted decrement of `.heap 0` (a synchronous
release that meets an object without a count), gives that the checker accepts `return p` with
fuel 1 from the same state, for which `Tracks` holds after the decrement. -/
theorem persistentOne_tracks_decrement (ctx : Ownership.Ctx) :
    Ownership.checkCodeWithFuel 1 ctx persistentP (.return (uniqFVarId 1)) = .ok {} ∧
      Tracks byteOrder persistentP [] [] persistentOne persistentOne := by
  have hcheck : Ownership.checkCodeWithFuel 2 ctx persistentP
      (.dec (uniqFVarId 1) 1 true false none (.return (uniqFVarId 1))) = .ok {} := rfl
  have hrelease : SynchronousRelease [.heap 0] persistentOne [] persistentOne :=
    .tail (.uncounted (object := persistentCell) rfl rfl) (.refl _ _)
  have hread : persistentOne.read (uniqFVarId 1) = some (.heap 0) := by
    simp [persistentOne, State.read]
  exact persistentOne_tracks.check_decrement_persistent hcheck rfl rfl hread
    (.genericHeap rfl hrelease)

/-- A jump `jmp k p` to a join point whose one parameter has entry kind `owned 1`, from `ownedP`
on `oneCell`: `transfer` accepts the argument `p`, and `Tracks.jumpSite` gives `Tracks` for the
normalized state, in which `p` has kind `owned 0`, with the token `.heap 0` of `p` in the frame. -/
theorem oneCell_tracks_jumpSite :
    Tracks byteOrder [(uniqFVarId 1, { kind := .owned 0 })] [.heap 0] [] oneCell oneCell := by
  have htransfer : Ownership.transfer ownedP [({ kind := .owned 1 }, .fvar (uniqFVarId 1))] =
      .ok [(uniqFVarId 1, { kind := .owned 0 })] := rfl
  have h := (oneCell_tracks (byteOrder := byteOrder)).jumpSite htransfer
  have hargs : transferArgs [({ kind := .owned 1 }, .fvar (uniqFVarId 1))] =
      [.fvar (uniqFVarId 1)] :=
    rfl
  rw [hargs, argTokens_wrapP] at h
  exact h

/-- The owned parameter `q` of the join point `oneJoin`. -/
def joinParam : Param .impure := { ownedParam with fvarId := uniqFVarId 5 }

/-- A join point `k (q)` with the domain `p`, whose entry state gives `q` the kind `owned 1` and
`p` the kind `owned 0`. -/
def oneJoin : Ownership.Join where
  params := [joinParam]
  domain := [uniqFVarId 1]
  entry := [(uniqFVarId 5, { kind := .owned 1 }), (uniqFVarId 1, { kind := .owned 0 })]

/-- `ctx` in check mode with the only join point `k := oneJoin`. -/
def jumpCtx (ctx : Ownership.Ctx) : Ownership.Ctx :=
  { ctx with joins := [(uniqFVarId 6, oneJoin)], search := false }

/-- `jmp k p` from `ownedP` on `oneCell` in check mode, in any context whose only join point is
`k := oneJoin` (`jumpCtx ctx`): the checker accepts it with fuel 1, and `Holds.check_jump` gives
`Holds` for the variables of the site in the domain of `oneJoin`, `p` with kind `owned 0`, with
the token `.heap 0` of `p` in the frame. -/
theorem oneCell_holds_check_jump (ctx : Ownership.Ctx) :
    Holds [(uniqFVarId 1, { kind := .owned 0 })] [.heap 0] [] oneCell oneCell := by
  have hcheck : Ownership.checkCodeWithFuel 1 (jumpCtx ctx) ownedP
      (.jmp (uniqFVarId 6) #[.fvar (uniqFVarId 1)]) = .ok {} := rfl
  obtain ⟨join, state', hjoin, htransfer, h⟩ := oneCell_holds.check_jump hcheck rfl
  cases hjoin
  have hstate : state' = [(uniqFVarId 1, { kind := .owned 0 })] := by
    have hrun : Ownership.transfer ownedP
        ((entryParams oneJoin [.fvar (uniqFVarId 1)]).zip [.fvar (uniqFVarId 1)]) =
          .ok [(uniqFVarId 1, { kind := .owned 0 })] := rfl
    rw [show (#[Arg.fvar (uniqFVarId 1)] : Array (Arg .impure)).toList = [.fvar (uniqFVarId 1)]
        from rfl,
      hrun] at htransfer
    cases htransfer
    rfl
  subst hstate
  have hargs : transferArgs ((entryParams oneJoin [.fvar (uniqFVarId 1)]).zip
      [.fvar (uniqFVarId 1)]) =
      [.fvar (uniqFVarId 1)] := rfl
  rw [show (#[Arg.fvar (uniqFVarId 1)] : Array (Arg .impure)).toList =
      [.fvar (uniqFVarId 1)] from rfl,
    hargs, argTokens_wrapP] at h
  exact h

/-- Binding the parameter `q` of `oneJoin` to `.heap 0` after `jmp k p`
(`oneCell_holds_check_jump`), with the record `owned 1` of `q` in the entry state of `oneJoin`,
for every two primitive sets: `Holds.bindParams` takes the token `.heap 0` of `q` from the frame,
the counted state binds `q` as well, and `Holds` holds for the entry state of `oneJoin`. -/
theorem oneCell_holds_bindParams (ctx : Ownership.Ctx) (primitives primitives' : Primitives) :
    ∃ counted, CertiLean.bindParams (model primitives') [joinParam] [.heap 0] oneCell =
        some counted ∧
      Holds oneJoin.entry [] [] (oneCell.write (uniqFVarId 5) (.heap 0)) counted := by
  have h : Holds [(uniqFVarId 1, { kind := .owned 0 })]
      (boundTokens [{ kind := .owned 1 }] [.heap 0] ++ []) [] oneCell oneCell :=
    oneCell_holds_check_jump ctx
  have hfresh : ∀ entry ∈ [(uniqFVarId 1, ({ kind := .owned 0 } : Ownership.Var))],
      ∀ param ∈ [joinParam], entry.1.name ≠ param.fvarId.name := by
    simp [joinParam, uniqFVarId]
  exact Holds.bindParams (primitives := primitives) h rfl hfresh (by simp) rfl

/-- The token that `jmp k p` moves (`oneCell_holds_check_jump`) as the token of the parameter `q`
of `oneJoin`, for every primitive set: with the record `owned 1` of `q` and the value `.heap 0`
of `p` under `ghostRC (model primitives)`, `Holds.boundTokens` gives `Holds` with
`boundTokens [owned 1] [.heap 0]` in the frame. Its premise on the arguments that take no token
is `Tracks.persistent_of_transfer` on `oneCell_tracks`, and its premise on the records is
`entryParams_kind` for the entry kind `owned 1` of `q`. -/
theorem oneCell_holds_boundTokens (ctx : Ownership.Ctx) (primitives : Primitives) :
    Holds [(uniqFVarId 1, { kind := .owned 0 })] (boundTokens [{ kind := .owned 1 }] [.heap 0])
      [] oneCell oneCell := by
  have htransfer : transferArgs ([({ kind := .owned 1 } : Ownership.Var)].zip
      [Arg.fvar (uniqFVarId 1)]) = [.fvar (uniqFVarId 1)] := rfl
  have h : Holds [(uniqFVarId 1, { kind := .owned 0 })]
      (argTokens oneCell ownedP (transferArgs ([({ kind := .owned 1 } : Ownership.Var)].zip
        [Arg.fvar (uniqFVarId 1)])) ++ []) [] oneCell oneCell := by
    rw [htransfer, argTokens_wrapP]
    exact oneCell_holds_check_jump ctx
  have hargs : EvalArgs (ghostRC (model primitives)) oneCell [.fvar (uniqFVarId 1)] [.heap 0] :=
    .cons (.fvar (show oneCell.read (uniqFVarId 1) = some (.heap 0) by simp [oneCell, State.read]))
      .nil
  have hrun : Ownership.transfer ownedP ([({ kind := .owned 1 } : Ownership.Var)].zip
      [Arg.fvar (uniqFVarId 1)]) = .ok [(uniqFVarId 1, { kind := .owned 0 })] := rfl
  have hbound := Holds.boundTokens h hargs rfl
    (entryParams_kind (join := oneJoin) (args := [.fvar (uniqFVarId 1)]) rfl)
    ((oneCell_tracks (byteOrder := .little)).persistent_of_transfer hrun)
  rwa [List.append_nil] at hbound

/-- `Tracks.check_jump_params` on `oneCell_tracks` for `jmp k p` in check mode to `k := oneJoin`
(`jumpCtx ctx`), for every primitive set, with the value `.heap 0` of `p` under
`ghostRC (model primitives)`: `Holds` holds for `p` of kind `owned 0` with the token
`boundTokens [owned 1] [.heap 0]` of the parameter `q` of `oneJoin` in the frame. -/
theorem oneCell_tracks_check_jump_params (ctx : Ownership.Ctx) (primitives : Primitives) :
    Holds [(uniqFVarId 1, { kind := .owned 0 })] (boundTokens [{ kind := .owned 1 }] [.heap 0])
      [] oneCell oneCell := by
  have hcheck : Ownership.checkCodeWithFuel 1 (jumpCtx ctx) ownedP
      (.jmp (uniqFVarId 6) #[.fvar (uniqFVarId 1)]) = .ok {} := rfl
  have hargs : EvalArgs (ghostRC (model primitives)) oneCell [.fvar (uniqFVarId 1)] [.heap 0] :=
    .cons (.fvar (show oneCell.read (uniqFVarId 1) = some (.heap 0) by simp [oneCell, State.read]))
      .nil
  obtain ⟨join, state', hjoin, htransfer, h⟩ :=
    (oneCell_tracks (byteOrder := .little)).check_jump_params hcheck rfl
    (fun join hjoin => by cases hjoin; rfl) hargs
  cases hjoin
  have hstate : state' = [(uniqFVarId 1, { kind := .owned 0 })] := by
    have hrun : Ownership.transfer ownedP
        ((entryParams oneJoin [.fvar (uniqFVarId 1)]).zip [.fvar (uniqFVarId 1)]) =
          .ok [(uniqFVarId 1, { kind := .owned 0 })] := rfl
    rw [show (#[Arg.fvar (uniqFVarId 1)] : Array (Arg .impure)).toList = [.fvar (uniqFVarId 1)]
        from rfl,
      hrun] at htransfer
    cases htransfer
    rfl
  subst hstate
  rw [List.append_nil] at h
  exact h

/-- `Tracks.check_jump_bindParams` on `oneCell_tracks` for `jmp k p` in check mode to
`k := oneJoin` (`jumpCtx ctx`), binding the parameter `q` of `oneJoin` to the value `.heap 0` of
`p`, for every two primitive sets: the counted state binds `q` as well, and `Holds` holds for the
entry state of `oneJoin`. -/
theorem oneCell_tracks_check_jump_bindParams (ctx : Ownership.Ctx)
    (primitives primitives' : Primitives) :
    ∃ counted, CertiLean.bindParams (model primitives') [joinParam] [.heap 0] oneCell =
        some counted ∧
      Holds oneJoin.entry [] [] (oneCell.write (uniqFVarId 5) (.heap 0)) counted := by
  have hcheck : Ownership.checkCodeWithFuel 1 (jumpCtx ctx) ownedP
      (.jmp (uniqFVarId 6) #[.fvar (uniqFVarId 1)]) = .ok {} := rfl
  have hargs : EvalArgs (ghostRC (model primitives)) oneCell [.fvar (uniqFVarId 1)] [.heap 0] :=
    .cons (.fvar (show oneCell.read (uniqFVarId 1) = some (.heap 0) by simp [oneCell, State.read]))
      .nil
  obtain ⟨state', counted, htransfer, hcounted, h⟩ :=
    (oneCell_tracks (byteOrder := .little)).check_jump_bindParams (primitives' := primitives')
      (join := oneJoin) hcheck rfl
      rfl rfl hargs (by simp [ownedP, oneJoin, joinParam, uniqFVarId])
      (by simp [oneJoin]) rfl
  have hstate : state' = [(uniqFVarId 1, { kind := .owned 0 })] := by
    have hrun : Ownership.transfer ownedP
        ((entryParams oneJoin [.fvar (uniqFVarId 1)]).zip [.fvar (uniqFVarId 1)]) =
          .ok [(uniqFVarId 1, { kind := .owned 0 })] := rfl
    rw [show (#[Arg.fvar (uniqFVarId 1)] : Array (Arg .impure)).toList = [.fvar (uniqFVarId 1)]
        from rfl,
      hrun] at htransfer
    cases htransfer
    rfl
  subst hstate
  exact ⟨counted, hcounted, h⟩

/-- A call `f p` with `p` at an owned position, from `ownedP` on `oneCell`: `call` accepts it,
and `Tracks.call` gives `Tracks` for the state in which `p` has kind `owned 0`, with the token
`.heap 0` of `p` in the frame. -/
theorem oneCell_tracks_call :
    Tracks byteOrder [(uniqFVarId 1, { kind := .owned 0 })] [.heap 0] [] oneCell oneCell := by
  have hcall : Ownership.call ownedP [false] [.fvar (uniqFVarId 1)] =
      .ok [(uniqFVarId 1, { kind := .owned 0 })] := rfl
  have h := (oneCell_tracks (byteOrder := byteOrder)).call hcall
  have hargs : callOwnedArgs [false] [.fvar (uniqFVarId 1)] = [.fvar (uniqFVarId 1)] := rfl
  rw [hargs, argTokens_wrapP] at h
  exact h

/-- `ctx` with no declarations in the program, the imported function `f` with one owned
parameter, and no constructor assumed of the parameters of a callee. -/
def callCtx (ctx : Ownership.Ctx) : Ownership.Ctx :=
  { ctx with program := { decls := [], prims := [] },
             witness := { ctx.witness with imports := [(`f, [false])] }, calls := [] }

/-- `let z := f p` of type `obj`, a call of `f`. -/
def callP : LetDecl .impure :=
  { fvarId := uniqFVarId 3, binderName := `z, type := .const `obj [],
    value := .fap `f #[.fvar (uniqFVarId 1)] }

/-- `let z := f p; unreachable` from `ownedP` on `oneCell` in the context `callCtx ctx`: the
checker accepts it with fuel 2, and `Holds.check_call` gives `Holds` for the state after `call`,
in which `p` has kind `owned 0`, with the token `.heap 0` of `p` in the frame. -/
theorem oneCell_holds_check_call (ctx : Ownership.Ctx) :
    Holds [(uniqFVarId 1, { kind := .owned 0 })] [.heap 0] [] oneCell oneCell := by
  have hcheck : Ownership.checkCodeWithFuel 2 (callCtx ctx) ownedP
      (.let callP (.unreach (.const `obj []))) = .ok {} := rfl
  obtain ⟨flags, state', hsig, hcall, -, h⟩ := oneCell_holds.check_call hcheck rfl rfl rfl
  have hflags : flags = [false] := by
    have hrun : Ownership.signature (callCtx ctx) `f = some [false] := rfl
    rw [hrun] at hsig
    cases hsig
    rfl
  subst hflags
  have hrun : Ownership.call ownedP [false] [.fvar (uniqFVarId 1)] =
      .ok [(uniqFVarId 1, { kind := .owned 0 })] := rfl
  rw [show (#[Arg.fvar (uniqFVarId 1)] : Array (Arg .impure)).toList =
      [.fvar (uniqFVarId 1)] from rfl,
    hrun] at hcall
  cases hcall
  have hargs : callOwnedArgs [false] [.fvar (uniqFVarId 1)] = [.fvar (uniqFVarId 1)] := rfl
  rw [show (#[Arg.fvar (uniqFVarId 1)] : Array (Arg .impure)).toList =
      [.fvar (uniqFVarId 1)] from rfl,
    hargs, argTokens_wrapP] at h
  exact h

/-- `Holds.append_persistent` on `persistentOne_tracks`: the frame can hold the persistent value
`.heap 0`, which points to an object without a count, any number of times (here twice). -/
theorem persistentOne_holds_append :
    Holds persistentP [.heap 0, .heap 0] [] persistentOne persistentOne := by
  refine (persistentOne_tracks (byteOrder := .little)).toHolds.append_persistent
    (extra := [.heap 0, .heap 0]) ?_
  intro value hvalue address haddress
  have hzero : value = .heap 0 := by simpa using hvalue
  subst hzero
  cases haddress
  exact ⟨persistentCell, rfl, rfl⟩

/-- The parameter `p` of `keepOpt` read as the tagged value `.tagged 1`, and an empty heap. -/
def boxOne : Runtime.State where
  locals := fun fvarId => if fvarId.name = (uniqFVarId 1).name then some (.tagged 1) else none
  heap := fun _ => none
  next := 0

/-- `p` of kind `scalar`, a `box(cidx)` of the constructor `noneInfo` without fields. -/
def boxP : Ownership.State := [(uniqFVarId 1, { kind := .scalar, ctor? := some noneInfo })]

/-- `Tracks` for `boxP` on `boxOne` with no frame and no reuse cells: `p` holds no token, and its
value `.tagged 1` is persistent. -/
theorem boxOne_tracks : Tracks byteOrder boxP [] [] boxOne boxOne := by
  have hentry : Entry [] boxOne boxOne := by
    refine Entry.refl (fun address object hlookup => ?_)
      (fun address object references hlookup _ => ?_) (fun _ hmem => by cases hmem)
    · simp [boxOne] at hlookup
    · simp [boxOne] at hlookup
  have htokens : tokensOf boxOne boxP ++ [] = [] := by
    simp [boxP, tokensOf, varTokens, boxOne, State.read, Ownership.Kind.tokens]
  refine ⟨Holds.of_entry (htokens ▸ hentry) (by simp [boxP]), ?_⟩
  intro entry hmem value hvalue
  simp only [boxP, List.mem_singleton] at hmem
  subst hmem
  have hone : value = .tagged 1 := by simpa [boxOne, State.read] using hvalue.symm
  subst hone
  refine ⟨fun _ address hheap => ?_, fun _ _ hf => (by cases hf), fun info hc href => ?_,
    fun _ _ hs => (by cases hs)⟩
  · cases hheap
  · cases hc
    exact absurd href (by decide)

/-- A join point `k ()` without parameters with the domain `p`, whose entry state gives `p` the
kind `owned 1`. -/
def boxJoin : Ownership.Join where
  params := []
  domain := [uniqFVarId 1]
  entry := [(uniqFVarId 1, { kind := .owned 1 })]

/-- `ctx` in check mode with the only join point `k := boxJoin`. -/
def boxJumpCtx (ctx : Ownership.Ctx) : Ownership.Ctx :=
  { ctx with joins := [(uniqFVarId 6, boxJoin)], search := false }

/-- `jmp k` from `boxP` on `boxOne` in check mode, in any context whose only join point is
`k := boxJoin` (`boxJumpCtx ctx`): the checker accepts it with fuel 1 (the `box(cidx)` `p`
satisfies the entry kind `owned 1`), and `Tracks.check_jump` gives `Holds` for `p` with its entry
kind `owned 1`, whose token is the persistent value `.tagged 1`. -/
theorem boxOne_holds_check_jump (ctx : Ownership.Ctx) :
    Holds [(uniqFVarId 1, { kind := .owned 1 })] [] [] boxOne boxOne := by
  have hcheck : Ownership.checkCodeWithFuel 1 (boxJumpCtx ctx) boxP (.jmp (uniqFVarId 6) #[]) =
      .ok {} := rfl
  obtain ⟨join, state', hjoin, htransfer, h⟩ :=
    (boxOne_tracks (byteOrder := .little)).check_jump hcheck rfl
  cases hjoin
  have hrun : Ownership.transfer boxP ((entryParams boxJoin []).zip []) = .ok boxP := rfl
  rw [show (#[] : Array (Arg .impure)).toList = [] from rfl, hrun] at htransfer
  cases htransfer
  exact h

end CertiLeanTest.Ownership.Invariant
