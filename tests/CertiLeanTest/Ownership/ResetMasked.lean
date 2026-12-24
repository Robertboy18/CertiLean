/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Ownership.ResetDelete
import CertiLeanTest.Ownership.ResetEntry

/-!
# An `isShared` switch whose slow arm increments a projection

`maskDecl p := let y := oproj[0] p; jp j (t f) := del t; return y; maskCode`, where `maskCode` is
`let c := isShared p; cases c | false => let u := oproj[1] p; dec u; jmp j p c | true => inc y;
dec p; jmp j ◾ c`. The checker accepts `maskDecl` (`maskDecl_accepted`), and `resetSwitchOf?` reads
the switch `maskSwitch`, which releases the field 1 of `p` in the fast arm and masks the borrowed
projection `y` in the slow arm (`maskSwitch_eq`).

`maskCode_slow_steps` applies `Exec.resetSwitch_slow_steps` at that switch from `maskChecked` (`p`
owned, `y` borrowed from `p` as its field 0) with the frame `[.heap 0]` on `maskState`, where cell 0
holds `maskOuter` (count 2, the fields `.heap 1` and `.tagged 0`) and cell 1 an object with count 1
and no fields, with no counted run: the increment of `y`, which reads `.heap 1`, and the decrement
of cell 0 exist, and every counted run of the body of `j` from the state after them is a counted
run of `maskCode`. The premise that `y` reads a present value comes from
`Tracks.resetMasked_present` (`maskState_tracks`, `maskState_children`), and the premise that `y`
is bound from `Exec.resetSwitch_logical_bound` at the logical run `maskCode_logical`.

`maskCode_fast_entry` applies `Tracks.resetEntry_fast` at the same switch from `maskChecked` with
no frame on `maskOneState`, where cell 0 holds `maskOne` (`maskOuter` with count 1), so the
counted run takes the fast arm: it releases the tagged field 1, which changes no state, and keeps
the field 0 that `y` reads. Then `Tracks` holds for the witness's entry state of `j` with the frame
`[.heap 0]` and the reuse cell 0 at `maskOneEntry` (`maskOneState` with `c t f` bound to `1`, `◾`
and `1`) as both states. `maskCode_fast_steps` applies `Exec.resetSwitch_fast_entry` there, with
the logical run `maskCode_logical_of` from `maskOneState`: `Tracks` at the counted state after the
decrements, which has the heap of the counted state at the jump of the fast arm, and the lift of
every counted run of the body of `j` from that jump to a counted run of `maskCode`.
-/

namespace CertiLeanTest.Ownership.ResetMasked

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.Runtime CertiLean.Source.Ownership CertiLean.Tactic.Ownership
open CertiLean.Source.Ownership.Invariant
open CertiLeanTest.Ownership CertiLeanTest.Ownership.ReuseRun
open CertiLeanTest.Ownership.ResetEntry
open CertiLeanTest.Ownership.Invariant (cell)

/-- The projection `y = _uniq.60` of field 0 of `p`, which the slow arm increments. -/
def maskId : FVarId := uniqFVarId 60

/-- The projection `u = _uniq.61` of field 1 of `p`, which the fast arm releases. -/
def dropId : FVarId := uniqFVarId 61

/-- `let c := isShared p; cases c | false => let u := oproj[1] p; dec u; jmp j p c | true =>
inc y; dec p; jmp j ◾ c`. -/
def maskCode : Code .impure :=
  .let (.mk checkId `c (.const `UInt8 []) (.isShared (uniqFVarId 1)))
    (.cases (.mk ``Bool (.const `obj []) checkId
      #[.ctorAlt (boolInfo 0)
          (.let { fvarId := dropId, binderName := `u, type := obj,
                  value := .oproj 1 (uniqFVarId 1) }
            (.dec dropId 1 true false none
              (.jmp joinId #[.fvar (uniqFVarId 1), .fvar checkId]))),
        .ctorAlt (boolInfo 1)
          (.inc maskId 1 true false
            (.dec (uniqFVarId 1) 1 true false none (.jmp joinId #[.erased, .fvar checkId])))]))

/-- `jp j (t f) := del t; return y`. -/
def maskJoin : FunDecl .impure :=
  .mk joinId `j #[tokenParam, flagParam] (.const `obj []) (.del tokenId (.return maskId))

/-- `let y := oproj[0] p`. -/
def maskLet : LetDecl .impure :=
  { fvarId := maskId, binderName := `y, type := obj, value := .oproj 0 (uniqFVarId 1) }

/-- `maskDecl p := let y := oproj[0] p; jp j (t f) := del t; return y; maskCode`. -/
def maskDecl : Decl .impure :=
  decl `maskDecl [pParam] (.let maskLet (.jp maskJoin maskCode))

/-- The checker accepts `maskDecl` with the searched witness. -/
theorem maskDecl_accepted : ruleOfDecl maskDecl = none := by decide +kernel

/-- The program of `maskDecl`. -/
def maskProgram : Source.Program := { decls := [maskDecl], prims := [] }

/-- The check-mode context of `maskDecl` with the searched witness. -/
def maskCtx : Ctx :=
  { program := maskProgram, witness := search maskProgram [] [],
    entries := ((search maskProgram [] []).joins.lookup `maskDecl).getD [] }

/-- A checker state at `jp j` in `maskDecl`: `y` borrowed from `p` and recorded as its field 0, and
`p` owned with one token. -/
def maskChecked : Source.Ownership.State :=
  [(maskId,
      { kind := .borrowed [uniqFVarId 1] 0, definite := true, field? := some (uniqFVarId 1, 0) }),
   (uniqFVarId 1, { kind := .owned 1, definite := true })]

/-- The reset switch of `maskCode`: origin `p`, check `c`, the released field `u` at 1 and the
masked `y`. -/
def maskSwitch : ResetSwitch :=
  { token := tokenId, flag := flagId, check := checkId, origin := uniqFVarId 1,
    released := [(dropId, 1)], masked := [maskId] }

/-- `resetSwitchOf?` reads `maskSwitch` off `maskCode` before `maskJoin`. -/
theorem maskSwitch_eq : resetSwitchOf? 4 maskJoin maskCode = some maskSwitch := rfl

/-- A cell with count 2 and the object fields `.heap 1` and `.tagged 0`. -/
def maskOuter : HeapObject where
  header := { references := .singleThreaded 2, tag := 0, other := 0 }
  payload := .constructor [.heap 1, .tagged 0] [] []

/-- `p` reads `.heap 0` and `y` reads `.heap 1`; `maskOuter` at address 0 and `cell` at address 1,
owned by the field 0 of `maskOuter`. -/
def maskState : Runtime.State where
  locals := fun fvarId =>
    if fvarId.name = (uniqFVarId 1).name then some (.heap 0)
    else if fvarId.name = maskId.name then some (.heap 1) else none
  heap := fun address => if address = 0 then some maskOuter else
    if address = 1 then some cell else none
  next := 2

/-- `maskState` is related to itself and covers the tokens `[.heap 0, .heap 0]`: cell 0 has count 2,
and cell 1 count 1 for the one field that points to it. -/
theorem maskState_entry : Entry [.heap 0, .heap 0] maskState maskState := by
  refine Entry.refl (fun address object hlookup => ?_)
    (fun address object references hlookup hreferences => ?_) (fun address hmem => ?_)
  · by_cases h0 : address = 0
    · subst h0; decide
    · by_cases h1 : address = 1
      · subst h1; decide
      · simp [maskState, h0, h1] at hlookup
  · by_cases h0 : address = 0
    · subst h0
      simp only [maskState, ↓reduceIte, Option.some.injEq] at hlookup
      subst hlookup
      cases hreferences
      decide
    · by_cases h1 : address = 1
      · subst h1
        simp only [maskState, h0, ↓reduceIte, Option.some.injEq] at hlookup
        subst hlookup
        cases hreferences
        decide
      · simp [maskState, h0, h1] at hlookup
  · simp only [List.mem_cons, Runtime.Value.heap.injEq, List.not_mem_nil, or_false,
      or_self] at hmem
    subst hmem
    decide

/-- `Tracks` for `maskChecked` with the frame `[.heap 0]` on `maskState`: `p` and the frame hold one
token each on cell 0, and `y` reads the field 0 of cell 0. -/
theorem maskState_tracks {byteOrder : ByteOrder} :
    Tracks byteOrder maskChecked [.heap 0] [] maskState maskState := by
  have htokens : tokensOf maskState maskChecked ++ [.heap 0] = [.heap 0, .heap 0] := by
    simp [maskChecked, tokensOf, varTokens, maskState, State.read, maskId,
      CertiLean.Source.Ownership.Kind.tokens]
  refine ⟨Holds.of_entry (htokens ▸ maskState_entry) (by simp [maskChecked, maskId]), ?_⟩
  intro entry hmem value hread
  simp only [maskChecked, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · have hy : maskState.read maskId = some (.heap 1) := rfl
    rw [hy] at hread
    cases hread
    refine ⟨fun h => ?_, fun origin index h => ?_, fun _ h => ?_, fun _ _ h => ?_⟩
    · rcases h with h | h <;> cases h
    · cases h
      refine ⟨by simp [maskChecked], 0, rfl, by decide, fun object hobject => ?_⟩
      have hcell : maskState.heap 0 = some maskOuter := rfl
      rw [hcell] at hobject
      cases hobject
      exact ⟨[.heap 1, .tagged 0], [], [], rfl, rfl⟩
    · cases h
    · cases h
  · exact varHolds_owned 1 true

/-- Every child of an object of `maskState` is present: the fields of cell 0 are `.heap 1` and
`.tagged 0`, and cell 1 has none. -/
theorem maskState_children : ChildrenPresent maskState := by
  intro address object hlookup
  change (if address = 0 then some maskOuter else
    if address = 1 then some cell else none) = some object at hlookup
  split at hlookup
  · cases hlookup
    refine ⟨[.heap 1, .tagged 0], rfl, fun value hmem => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact rfl
    · trivial
  · split at hlookup
    · cases hlookup
      exact ⟨[], rfl, fun value hmem => by cases hmem⟩
    · cases hlookup

/-- The logical entry of `j`: `maskState` with `c` bound to `1`, `t` to `◾` and `f` to `1`. -/
def maskEntry : Runtime.State :=
  ((maskState.write checkId (.scalar (.uint8 1))).write tokenId .erased).write flagId
    (.scalar (.uint8 1))

/-- The logical run of `maskCode` from a state where `p` reads `.heap 0`, a present cell, and `y`
reads `.heap 1` takes the slow arm, enters `j` with `[◾, 1]` at that state with `c t f` bound to
`1`, `◾` and `1`, and returns `.heap 1`, the value of `y`. -/
theorem maskCode_logical_of (primitives : Runtime.Primitives) (joins : JoinEnv)
    {state : Runtime.State} {object : HeapObject}
    (hp : state.read (uniqFVarId 1) = some (.heap 0)) (hobject : state.heap 0 = some object)
    (hy : state.read maskId = some (.heap 1)) :
    Exec (logicalModel primitives) (joins.insert maskJoin) state maskCode
      (.returned (.heap 1) (((state.write checkId (.scalar (.uint8 1))).write tokenId
        .erased).write flagId (.scalar (.uint8 1)))) := by
  refine (Exec.let_iff _ _ _ _ _ _).mpr ⟨state, .scalar (.uint8 1), ?_, ?_⟩
  · exact (EvalLet.isShared_iff _ _ _ _ _ _).mpr
      ⟨.heap 0, hp, IsSharedLogical.heap (object := object) hobject⟩
  refine (Exec.cases_iff _ _ _ _ _).mpr
    ⟨.scalar (.uint8 1), 1, _, rfl, Runtime.Value.readTag?_uint8 _ _ _, rfl, ?_⟩
  refine (Exec.increment_iff _ _ _ _ _ _ _ _ _).mpr ⟨.heap 1, _, hy, rfl, ?_⟩
  refine (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).mpr ⟨.heap 0, _, hp, rfl, ?_⟩
  refine (Exec.jump_iff _ _ _ _ _ _).mpr
    ⟨maskJoin, [.erased, .scalar (.uint8 1)], _, rfl,
      .cons .erased (.cons (.fvar rfl) .nil), rfl, ?_⟩
  refine (Exec.delete_iff _ _ _ _ _ _).mpr ⟨.erased, _, rfl, rfl, ?_⟩
  exact (Exec.return_iff _ _ _ _ _).mpr ⟨.heap 1, hy, rfl⟩

/-- `maskCode_logical_of` at `maskState`, which enters `j` at `maskEntry`. -/
theorem maskCode_logical (primitives : Runtime.Primitives) (joins : JoinEnv) :
    Exec (logicalModel primitives) (joins.insert maskJoin) maskState maskCode
      (.returned (.heap 1) maskEntry) :=
  maskCode_logical_of primitives joins (object := maskOuter) rfl rfl rfl

/-- The checker accepts `jp j (t f) := del t; return y; maskCode` from `maskChecked` in check mode
with fuel 5. -/
theorem maskCode_checked :
    ∃ out, checkCodeWithFuel 5 maskCtx maskChecked (.jp maskJoin maskCode) = .ok out := by
  cases h : checkCodeWithFuel 5 maskCtx maskChecked (.jp maskJoin maskCode) with
  | ok out => exact ⟨out, rfl⟩
  | error r =>
    have : (checkCodeWithFuel 5 maskCtx maskChecked (.jp maskJoin maskCode)).toBool = true := by
      decide +kernel
    rw [h] at this
    cases this

/-- The witness has an entry state of `j`, and the origins of its facts are variables of
`maskChecked`. -/
theorem maskJoin_entry : ∃ entry, maskCtx.entries.lookup joinId = some entry ∧
    EntryOrigins ⟨maskJoin.params.toList, maskChecked.map (·.1), entry⟩ := by
  obtain ⟨entry, hentry⟩ := Option.isSome_iff_exists.mp
    (show (maskCtx.entries.lookup joinId).isSome = true by decide +kernel)
  have horigins : entry.all (fun pair =>
      (pair.2.field?.all fun field => (maskChecked.map (·.1)).contains field.1) &&
        pair.2.slot?.all fun slot => (maskChecked.map (·.1)).contains slot.1) = true := by
    have : (maskCtx.entries.lookup joinId).map (fun entry => entry.all (fun pair =>
        (pair.2.field?.all fun field => (maskChecked.map (·.1)).contains field.1) &&
          pair.2.slot?.all fun slot => (maskChecked.map (·.1)).contains slot.1)) =
        some true := by
      decide +kernel
    rw [hentry] at this
    exact Option.some.inj this
  exact ⟨entry, hentry, entryOrigins_of_all horigins⟩

/-- `Exec.resetSwitch_slow_steps` at `maskSwitch` from `maskChecked` with the frame `[.heap 0]` on
`maskState` (cell 0 has count 2, so the switch is not exclusive), with no counted run: the masked
`y` reads `.heap 1`, so the slow arm increments `[.heap 1]`, the decrement of cell 0 exists, and
every counted run of the body of `j` from the state after them, with `t` bound to `◾` and `f` to
`1`, is a counted run of `maskCode`. -/
theorem maskCode_slow_steps (primitives : Runtime.Primitives) (joins : JoinEnv) :
    ∃ middle final : Runtime.State,
      Increments [.heap 1] (maskState.write checkId (.scalar (.uint8 1))) middle ∧
      ReferenceDecrement (.heap 0) 1 true false none middle final ∧
      ∀ {result : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)},
        Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert maskJoin)
          ((final.write tokenId .erased).write flagId (.scalar (.uint8 1))) maskJoin.value
          result →
        Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert maskJoin)
          maskState maskCode result := by
  obtain ⟨out, hcheck⟩ := maskCode_checked
  obtain ⟨_, -, -, -, -, hreset⟩ := checkCodeWithFuel_resetJoin_entry maskSwitch_eq rfl hcheck
  have htracks : Tracks primitives.byteOrder maskChecked [.heap 0] [] maskState maskState :=
    maskState_tracks
  obtain ⟨kept, middle, final, hkept, hincrements, hdecrement, hrun⟩ :=
    Exec.resetSwitch_slow_steps (primitives := primitives) (joins := joins) (cell := 0)
      (object := maskOuter) maskSwitch_eq htracks.toHolds maskState_children hreset rfl rfl
      rfl
      (Tracks.resetMasked_present htracks maskState_children hreset rfl rfl
        (Exec.resetSwitch_logical_bound maskSwitch_eq (maskCode_logical primitives joins)
          (by decide)))
  have hkept' : [some (Runtime.Value.heap 1)] = kept.map some := hkept
  obtain rfl : kept = [.heap 1] := by
    cases kept with
    | nil => cases hkept'
    | cons head tail =>
      cases tail with
      | nil => cases hkept'; rfl
      | cons _ _ => cases hkept'
  exact ⟨middle, final, hincrements, hdecrement, hrun⟩


/-- `maskOuter` with count 1. -/
def maskOne : HeapObject where
  header := { references := .singleThreaded 1, tag := 0, other := 0 }
  payload := .constructor [.heap 1, .tagged 0] [] []

/-- `maskState` with `maskOne` at address 0. -/
def maskOneState : Runtime.State where
  locals := maskState.locals
  heap := fun address => if address = 0 then some maskOne else
    if address = 1 then some cell else none
  next := 2

/-- `maskOneState` is related to itself and covers the token `[.heap 0]`: cell 0 has count 1, and
cell 1 count 1 for the one field that points to it. -/
theorem maskOneState_entry : Entry [.heap 0] maskOneState maskOneState := by
  refine Entry.refl (fun address object hlookup => ?_)
    (fun address object references hlookup hreferences => ?_) (fun address hmem => ?_)
  · by_cases h0 : address = 0
    · subst h0; decide
    · by_cases h1 : address = 1
      · subst h1; decide
      · simp [maskOneState, h0, h1] at hlookup
  · by_cases h0 : address = 0
    · subst h0
      simp only [maskOneState, ↓reduceIte, Option.some.injEq] at hlookup
      subst hlookup
      cases hreferences
      decide
    · by_cases h1 : address = 1
      · subst h1
        simp only [maskOneState, h0, ↓reduceIte, Option.some.injEq] at hlookup
        subst hlookup
        cases hreferences
        decide
      · simp [maskOneState, h0, h1] at hlookup
  · simp only [List.mem_cons, Runtime.Value.heap.injEq, List.not_mem_nil, or_false] at hmem
    subst hmem
    decide

/-- `Tracks` for `maskChecked` with no frame on `maskOneState`: `p` holds the one token on cell 0,
and `y` reads the field 0 of cell 0. -/
theorem maskOneState_tracks {byteOrder : ByteOrder} :
    Tracks byteOrder maskChecked [] [] maskOneState maskOneState := by
  have htokens : tokensOf maskOneState maskChecked ++ [] = [.heap 0] := by
    simp [maskChecked, tokensOf, varTokens, maskOneState, maskState, State.read, maskId,
      CertiLean.Source.Ownership.Kind.tokens]
  refine ⟨Holds.of_entry (htokens ▸ maskOneState_entry) (by simp [maskChecked, maskId]), ?_⟩
  intro entry hmem value hread
  simp only [maskChecked, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · have hy : maskOneState.read maskId = some (.heap 1) := rfl
    rw [hy] at hread
    cases hread
    refine ⟨fun h => ?_, fun origin index h => ?_, fun _ h => ?_, fun _ _ h => ?_⟩
    · rcases h with h | h <;> cases h
    · cases h
      refine ⟨by simp [maskChecked], 0, rfl, by decide, fun object hobject => ?_⟩
      have hcell : maskOneState.heap 0 = some maskOne := rfl
      rw [hcell] at hobject
      cases hobject
      exact ⟨[.heap 1, .tagged 0], [], [], rfl, rfl⟩
    · cases h
    · cases h
  · exact varHolds_owned 1 true

/-- Every child of an object of `maskOneState` is present: the fields of cell 0 are `.heap 1` and
`.tagged 0`, and cell 1 has none. -/
theorem maskOneState_children : ChildrenPresent maskOneState := by
  intro address object hlookup
  change (if address = 0 then some maskOne else
    if address = 1 then some cell else none) = some object at hlookup
  split at hlookup
  · cases hlookup
    refine ⟨[.heap 1, .tagged 0], rfl, fun value hmem => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact rfl
    · trivial
  · split at hlookup
    · cases hlookup
      exact ⟨[], rfl, fun value hmem => by cases hmem⟩
    · cases hlookup

/-- `maskOneState` with `c` bound to `1`, `t` to `◾` and `f` to `1`. -/
def maskOneEntry : Runtime.State :=
  ((maskOneState.write checkId (.scalar (.uint8 1))).write tokenId .erased).write flagId
    (.scalar (.uint8 1))

/-- `Tracks.resetEntry_fast` at `maskSwitch` from `maskChecked` with no frame on `maskOneState`,
where cell 0 has count 1, so the counted run takes the fast arm: it releases the field 1 of cell 0,
the tagged value `.tagged 0`, which changes no state, and keeps the field 0, `.heap 1`, which the
masked `y` reads. Then `Tracks` holds for the witness's entry state of `j` with the frame
`[.heap 0]` and the reuse cell 0 at `maskOneEntry`, both as the logical and as the counted state. -/
theorem maskCode_fast_entry {byteOrder : ByteOrder} :
    ∃ entry : Source.Ownership.State, maskCtx.entries.lookup joinId = some entry ∧
      Tracks byteOrder entry [.heap 0] [0] maskOneEntry maskOneEntry := by
  obtain ⟨out, hcheck⟩ := maskCode_checked
  obtain ⟨entry, hentry, horigins⟩ := maskJoin_entry
  refine ⟨entry, hentry, Tracks.resetEntry_fast (cell := 0) (object := maskOne)
    (dropped := [.tagged 0]) (kept := [.heap 1]) hcheck rfl maskSwitch_eq hentry
    maskOneState_tracks maskOneState_children rfl rfl rfl rfl rfl (List.Perm.swap _ _ [])
    (.cons (.taggedChecked 0 1 rfl _) (.nil _)) (fun z hz => ?_)
    (by decide) (by decide) horigins⟩
  simp only [maskSwitch, List.mem_cons, List.not_mem_nil, or_false] at hz
  subst hz
  rfl

/-- `Tracks.resetEntry_fast_delete` (`Tracks.resetEntry_fast`, then `Tracks.deleteCell`) at the
entry state of `j` of `maskCode_fast_entry`: the `del t` of the body of `j` erases the reuse cell
0, which holds `maskOne` with count 1 there. Then `Tracks` holds with no frame and no reuse cell
for that entry state with `t` owned with no tokens, at `maskOneEntry` as the logical state and
`maskOneEntry` without cell 0 as the counted state. -/
theorem maskCode_fast_deleteCell {byteOrder : ByteOrder} :
    ∃ (entry : Source.Ownership.State) (var : Var), maskCtx.entries.lookup joinId = some entry ∧
      entry.get? tokenId = some var ∧
      Tracks byteOrder (entry.set tokenId { var with kind := .owned 0 }) [] [] maskOneEntry
        (maskOneEntry.eraseObject 0) := by
  obtain ⟨out, hcheck⟩ := maskCode_checked
  obtain ⟨entry, hentry, horigins⟩ := maskJoin_entry
  have hsome : (entry.get? tokenId).isSome = true := by
    have : (maskCtx.entries.lookup joinId).map (fun entry => (entry.get? tokenId).isSome) =
        some true := by
      decide +kernel
    rw [hentry] at this
    exact Option.some.inj this
  obtain ⟨var, hget⟩ := Option.isSome_iff_exists.mp hsome
  refine ⟨entry, var, hentry, hget, Tracks.resetEntry_fast_delete (cell := 0) (object := maskOne)
    (dropped := [.tagged 0]) (kept := [.heap 1]) hcheck rfl maskSwitch_eq hentry
    maskOneState_tracks maskOneState_children rfl rfl rfl rfl rfl (List.Perm.swap _ _ [])
    (.cons (.taggedChecked 0 1 rfl _) (.nil _)) (fun z hz => ?_)
    (by decide) (by decide) horigins hget⟩
  simp only [maskSwitch, List.mem_cons, List.not_mem_nil, or_false] at hz
  subst hz
  rfl

/-- `ChildrenPresent.eraseObject` at `maskOneEntry`: no object outside cell 0 points to cell 0
(cell 1 has no fields), so erasing cell 0, as the `del t` of `maskCode_fast_deleteCell` does, keeps
present children. -/
theorem maskOneEntry_erase_children : ChildrenPresent (maskOneEntry.eraseObject 0) := by
  obtain ⟨entry, -, htracks⟩ := maskCode_fast_entry (byteOrder := .little)
  exact ChildrenPresent.eraseObject
    (fun address object _ => ((maskOneState_children.write _ _).write _ _).write _ _ address object)
    htracks.below (by decide)

/-- `ChildrenPresent.exclusiveArm_eraseObject` at `maskOneState` when the fast arm drops both
fields of cell 0: the decrement of `.heap 1` frees cell 1, so the children of cell 0 are no longer
present, and erasing cell 0 after the decrements gives `ChildrenPresent`. The decrements exist by
`Decrements.exists_exclusiveArm`. -/
theorem maskOneState_dropAll_erase_children :
    ∃ final, Decrements [.heap 1, .tagged 0] maskOneState final ∧
      ChildrenPresent (final.eraseObject 0) := by
  have hcovers : maskOneState.CoversExcept [] [.heap 0] [] :=
    maskOneState_entry.covers.coversExcept []
  have hnil : maskOneState.CellsOwnedBy [] [] := fun _ h => by cases h
  have hperm : ([.heap 1, .tagged 0] : List Runtime.Value).Perm ([.heap 1, .tagged 0] ++ []) :=
    List.Perm.of_eq (List.append_nil _).symm
  obtain ⟨final, hdecrements⟩ := Decrements.exists_exclusiveArm (cell := 0) (object := maskOne)
    hcovers maskOneState_entry.below hnil rfl rfl rfl hperm (by simp) maskOneState_children
  exact ⟨final, hdecrements, ChildrenPresent.exclusiveArm_eraseObject hcovers
    maskOneState_entry.below maskOneState_children rfl rfl rfl hperm hdecrements⟩

/-- `Backed` for `maskChecked` with no frame on `maskOneState`: `y` reads `.heap 1`, the field 0 of
cell 0, which `p` reads, and `p` is owned. -/
theorem maskOneState_backed : Backed maskChecked [] maskOneState maskOneState := by
  intro entry hmem value hread
  simp only [maskChecked, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · obtain rfl : value = .heap 1 :=
      Option.some.inj (hread.symm.trans (rfl : maskOneState.read maskId = some (.heap 1)))
    have hkey : uniqFVarId 1 ∈ maskChecked.map (·.1) := by
      rw [show maskChecked.map (·.1) = [maskId, uniqFVarId 1] from rfl]
      exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    refine .inr ⟨uniqFVarId 1, List.mem_cons_self .., hkey, .heap 0, rfl,
      .child .refl (by decide) fun object hobject => ?_⟩
    obtain rfl : object = maskOne :=
      Option.some.inj (hobject.symm.trans (rfl : maskOneState.heap 0 = some maskOne))
    exact ⟨[.heap 1, .tagged 0], rfl, List.mem_cons_self ..⟩
  · trivial

/-- `Backed.resetEntry_fast_delete` at the entry state of `j` of `maskCode_fast_deleteCell`: after
the fast arm, which releases `.tagged 0`, and the `del t` of cell 0, `Backed` holds for that entry
state with `t` owned with no tokens, at `maskOneEntry` and at `maskOneEntry` without cell 0. -/
theorem maskCode_fast_delete_backed :
    ∃ (entry : Source.Ownership.State) (var : Var), maskCtx.entries.lookup joinId = some entry ∧
      entry.get? tokenId = some var ∧
      Backed (entry.set tokenId { var with kind := .owned 0 }) [] maskOneEntry
        (maskOneEntry.eraseObject 0) := by
  obtain ⟨out, hcheck⟩ := maskCode_checked
  obtain ⟨entry, hentry, -⟩ := maskJoin_entry
  have hsome : (entry.get? tokenId).isSome = true := by
    have : (maskCtx.entries.lookup joinId).map (fun entry => (entry.get? tokenId).isSome) =
        some true := by
      decide +kernel
    rw [hentry] at this
    exact Option.some.inj this
  obtain ⟨var, hget⟩ := Option.isSome_iff_exists.mp hsome
  have hcounted : maskOne.header.references ≠ .uncounted := by
    rw [show maskOne.header.references = .singleThreaded 1 from rfl]
    intro h
    cases h
  exact ⟨entry, var, hentry, hget, Backed.resetEntry_fast_delete (cell := 0) (object := maskOne)
    hcheck rfl maskSwitch_eq hentry maskOneState_backed
    (.cons (.taggedChecked 0 1 rfl _) (.nil _)) rfl hcounted
    (List.Pairwise.of_map (S := fun a b : Name => a ≠ b) FVarId.name
      (fun _ _ h heq => h (congrArg FVarId.name heq)) (by decide)) (by decide) (by decide) hget⟩

/-- `Exec.resetSwitch_fast_entry` at `maskSwitch` from `maskChecked` with no frame on
`maskOneState`, with the logical run `maskCode_logical_of` from it: the decrements of the released
`.tagged 0` reach a state `final` such that `Tracks` holds for the witness's entry state of `j`
with the frame `[.heap 0]` and the reuse cell 0 at `maskOneEntry` and at `final` with `c t f`
bound to `1`, `◾` and `1`; the counted state at the jump of the fast arm has the heap and the next
address of `final`, and every counted run of the body of `j` from it with `t f` bound to `.heap 0`
and `0` is a counted run of `maskCode` from `maskOneState`. -/
theorem maskCode_fast_steps {byteOrder : ByteOrder} (primitives : Runtime.Primitives)
    (joins : JoinEnv) :
    ∃ (entry : Source.Ownership.State) (final atJump : Runtime.State),
      maskCtx.entries.lookup joinId = some entry ∧
      Tracks byteOrder entry [.heap 0] [0] maskOneEntry
        (((final.write checkId (.scalar (.uint8 1))).write tokenId .erased).write flagId
          (.scalar (.uint8 1))) ∧
      atJump.heap = final.heap ∧ atJump.next = final.next ∧
      ∀ {atEntry : Runtime.State}
        {result : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)},
        bindParams (Runtime.model primitives.withConcreteReferenceEffects)
          maskJoin.params.toList [.heap 0, .scalar (.uint8 0)] atJump = some atEntry →
        Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert maskJoin)
          atEntry maskJoin.value result →
        Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert maskJoin)
          maskOneState maskCode result := by
  obtain ⟨out, hcheck⟩ := maskCode_checked
  obtain ⟨entry, hentry, horigins⟩ := maskJoin_entry
  obtain ⟨-, final, -, htracks, atJump, hheap, hnext, -, hrun⟩ :=
    Exec.resetSwitch_fast_entry (primitives := primitives) (joins := joins) (cell := 0)
      (object := maskOne) (dropped := [.tagged 0]) (kept := [.heap 1]) hcheck rfl maskSwitch_eq
      hentry maskOneState_tracks maskOneState_children
      (maskCode_logical_of primitives joins (object := maskOne) rfl rfl rfl) rfl rfl rfl rfl
      rfl (List.Perm.swap _ _ []) (by decide) (by decide) horigins
  exact ⟨entry, final, atJump, hentry, htracks, hheap, hnext, hrun⟩


/-- `Exec.resetSwitch_mixed_entry_logical` at `maskSwitch` from `maskChecked` with no frame on
`maskOneState`, with the logical run `maskCode_logical_of` from it and no counted run: `Values`
holds for the witness's entry state of `j` at `maskOneEntry` and at a counted state `atJump` with
`t f` bound to `.heap 0` and `0`, and every counted run of the body of `j` from that state is a
counted run of `maskCode` from `maskOneState`. -/
theorem maskCode_mixed_entry_logical {byteOrder : ByteOrder} (primitives : Runtime.Primitives)
    (joins : JoinEnv) :
    ∃ (entry : Source.Ownership.State) (atJump : Runtime.State),
      maskCtx.entries.lookup joinId = some entry ∧
      Values byteOrder entry maskOneEntry
        ((atJump.write tokenId (.heap 0)).write flagId (.scalar (.uint8 0))) ∧
      ∀ {result : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)},
        Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert maskJoin)
          ((atJump.write tokenId (.heap 0)).write flagId (.scalar (.uint8 0))) maskJoin.value
          result →
        Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert maskJoin)
          maskOneState maskCode result := by
  obtain ⟨out, hcheck⟩ := maskCode_checked
  obtain ⟨entry, hentry, horigins⟩ := maskJoin_entry
  obtain ⟨atJump, -, -, -, -, hvalues, -, hrun⟩ :=
    Exec.resetSwitch_mixed_entry_logical (primitives := primitives) (joins := joins) (cell := 0)
      (object := maskOne) (dropped := [.tagged 0]) (kept := [.heap 1]) hcheck rfl maskSwitch_eq
      hentry maskOneState_tracks maskOneState_children
      (maskCode_logical_of primitives joins (object := maskOne) rfl rfl rfl) rfl rfl rfl rfl
      rfl (List.Perm.swap _ _ []) (by decide) (by decide) horigins
  exact ⟨entry, atJump, hentry, hvalues, hrun⟩

end CertiLeanTest.Ownership.ResetMasked
