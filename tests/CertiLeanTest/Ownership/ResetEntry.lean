/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.Ownership.ResetNames
import CertiLeanTest.Ownership.ReuseArms
import CertiLean.Source.Ownership.ResetReuse
import CertiLean.Tactic.Ownership.Search

/-!
# The entry of a `resetjp` after its `isShared` switch

The join point of `releasedFresh` (`jp j (t f) := body; let c := isShared x; cases c |
false => let u := oproj[0] x; dec u; jmp j x c | true => dec x; jmp j ◾ c`, with the searched
witness) at a checker state with `x` owned and known to be `C`, the owned `y` and the projection
`z = oproj[0] x`: `entry_premises` meets every premise of `Exec.resetSwitch_mixed_entry` about
the checker (its acceptance of the join point in check mode, the switch, the witness's entry, the
names and `EntryOrigins`). `body_reuseSwitch` follows the checker into the body of that join point
from the witness's entry state: under the join point `r` the checker accepts the reuse switch
`cases f` as `reuseSwitch` (`checkCodeWithFuel_cases_flag`), and the token of `f` is `t` with the
origin `x` and the size of the switch (`tokenOf?_of_entryKinds`).

`resetDecl_entry` applies `Exec.resetSwitch_mixed_entry` in full at the join point of
`resetDecl p := jp j (t f) := unreach; resetCode` with its searched witness, from
`ownedPDefinite` on `twoCell` (`tests/CertiLeanTest/Ownership/ReuseArms.lean`): the counted run
takes the fast arm, the logical run the slow arm, and `Values` holds for the witness's entry state
at the entry states of the join point. `resetSharedDecl_entry` applies
`Exec.resetSwitch_lockstep_entry` in full at the same join point with a second variable `q` on the
cell of `p` (count 2): both runs take the slow arm, and every heap child stays present
(`twoOwners_children`). `resetCode_shared_steps` applies `Exec.resetSwitch_shared_steps` there
with no counted run, and `twoOwners_increments` applies `Increments.exists_of_present` to two
objects and a tagged value. `resetSharedDecl_entry_of_steps` applies
`Exec.resetSwitch_entry_of_steps` at the join point of `resetSharedDecl` with the steps of
`Exec.resetSwitch_shared_steps`, with no counted run.
-/

namespace CertiLeanTest.Ownership.ResetEntry

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.Source.Ownership CertiLean.Tactic.Ownership
open CertiLean.Source.Ownership.Invariant
open CertiLeanTest.Ownership CertiLeanTest.Ownership.ResetNames

/-- `jp j (t : tobj) (f : u8) := storeBody` with `j = _uniq.10`. -/
def entryJoin : FunDecl .impure :=
  .mk (uniqFVarId 10) `j #[param 11 tobj false, param 12 u8 false] tobj storeBody

/-- The switch after `entryJoin` in `releasedFresh`. -/
def entryNext : Code .impure :=
  .let isSharedCheck (boolCases (uniqFVarId 13) (releaseArm 3) releaseSlow)

/-- The program of `releasedFresh`. -/
def program : Source.Program := { decls := [releasedFresh], prims := [] }

/-- The check-mode context of `releasedFresh` with the searched witness. -/
def ctx : Ctx :=
  { program, witness := search program [] [],
    entries := ((search program [] []).joins.lookup `releasedFresh).getD [] }

/-- The projection `z = _uniq.2` of `x = _uniq.1`, the owned `y = _uniq.4` and `x`, owned and
known to be `C`. -/
def checked : State :=
  [(uniqFVarId 2, { kind := .owned 0, field? := some (uniqFVarId 1, 0) }),
   (uniqFVarId 4, { kind := .owned 1, definite := true }),
   (uniqFVarId 1, { kind := .owned 1, definite := true, ctor? := some (ctorInfo `C 0 1) })]

/-- `EntryOrigins` from its Boolean form: every `field?` and `slot?` origin of `entry` is in
`domain`. -/
theorem entryOrigins_of_all {params : List (Param .impure)} {domain : List FVarId}
    {entry : State}
    (h : entry.all (fun pair => (pair.2.field?.all fun field => domain.contains field.1) &&
      pair.2.slot?.all fun slot => domain.contains slot.1) = true) :
    EntryOrigins ⟨params, domain, entry⟩ := by
  intro pair hpair
  have hpair := List.all_eq_true.mp h pair hpair
  rw [Bool.and_eq_true] at hpair
  refine ⟨fun origin index hfield => ?_, fun origin slot hslot => ?_⟩
  · have := hpair.1
    rw [hfield] at this
    exact List.contains_iff_mem.mp this
  · have := hpair.2
    rw [hslot] at this
    exact List.contains_iff_mem.mp this

/-- The premises of `Exec.resetSwitch_mixed_entry` about the checker hold for `entryJoin`. -/
theorem entry_premises : ∃ out entry sw,
    checkCodeWithFuel 31 ctx checked (.jp entryJoin entryNext) = .ok out ∧ ctx.search = false ∧
    resetSwitchOf? 30 entryJoin entryNext = some sw ∧
    ctx.entries.lookup entryJoin.fvarId = some entry ∧ (checked.map (·.1)).Nodup ∧
    (entryJoin.params.toList.map (·.fvarId.name)).Nodup ∧
    (∀ x ∈ checked.map (·.1), ∀ param ∈ entryJoin.params.toList, x.name ≠ param.fvarId.name) ∧
    EntryOrigins ⟨entryJoin.params.toList, checked.map (·.1), entry⟩ := by
  obtain ⟨out, hout⟩ :
      ∃ out, checkCodeWithFuel 31 ctx checked (.jp entryJoin entryNext) = .ok out := by
    cases h : checkCodeWithFuel 31 ctx checked (.jp entryJoin entryNext) with
    | ok out => exact ⟨out, rfl⟩
    | error r =>
      have : (checkCodeWithFuel 31 ctx checked (.jp entryJoin entryNext)).toBool = true := by
        decide +kernel
      rw [h] at this
      cases this
  obtain ⟨sw, hsw⟩ := Option.isSome_iff_exists.mp
    (show (resetSwitchOf? 30 entryJoin entryNext).isSome = true by decide +kernel)
  obtain ⟨entry, hentry⟩ := Option.isSome_iff_exists.mp
    (show (ctx.entries.lookup entryJoin.fvarId).isSome = true by decide +kernel)
  have horigins : entry.all (fun pair =>
      (pair.2.field?.all fun field => (checked.map (·.1)).contains field.1) &&
        pair.2.slot?.all fun slot => (checked.map (·.1)).contains slot.1) = true := by
    have : (ctx.entries.lookup entryJoin.fvarId).map (fun entry => entry.all (fun pair =>
        (pair.2.field?.all fun field => (checked.map (·.1)).contains field.1) &&
          pair.2.slot?.all fun slot => (checked.map (·.1)).contains slot.1)) = some true := by
      decide +kernel
    rw [hentry] at this
    exact Option.some.inj this
  exact ⟨out, entry, sw, hout, rfl, hsw, hentry,
    List.Pairwise.of_map (S := fun a b : Name => a ≠ b) FVarId.name
      (fun _ _ h heq => h (congrArg FVarId.name heq)) (by decide),
    by decide, by decide, entryOrigins_of_all horigins⟩

/-- The join point `r a := return a` of `storeBody`, with `r = _uniq.20` and `a = _uniq.21`. -/
def storeJoin : FunDecl .impure :=
  .mk (uniqFVarId 20) `r #[param 21 tobj false] tobj (.return (uniqFVarId 21))

/-- The reuse switch `cases f` of `storeBody` on the flag `f = _uniq.12`. -/
def storeCases : Cases .impure :=
  .mk ``Bool u8 (uniqFVarId 12)
    #[falseAlt (.oset (uniqFVarId 11) 0 (.fvar (uniqFVarId 4))
        (.jmp (uniqFVarId 20) #[.fvar (uniqFVarId 11)])),
      trueAlt (reuseAlloc #[.fvar (uniqFVarId 4)])]

/-- The body of `entryJoin` from the witness's entry state: under the join point `r` the checker
accepts the reuse switch `cases f` as `reuseSwitch` (`checkCodeWithFuel_cases_flag`), and the
token of `f` is `t`, with the origin `x` and the size of the switch (`tokenOf?_of_entryKinds`). -/
theorem body_reuseSwitch : ∃ (entry : Source.Ownership.State) (sw : ResetSwitch) (ctx' : Ctx)
    (out : Out), ctx.entries.lookup entryJoin.fvarId = some entry ∧
    resetSwitchOf? 30 entryJoin entryNext = some sw ∧
    Source.Ownership.State.tokenOf? entry sw.flag = some (sw.token, sw.origin, sw.size) ∧
    reuseSwitch ctx' entry 28 storeCases = .ok out := by
  obtain ⟨out, entry0, sw, hout, hsearch, hsw, -, -⟩ := entry_premises
  obtain ⟨entry, hentry, -, hkinds, ⟨outBody, hbody⟩, -⟩ :=
    checkCodeWithFuel_resetJoin_entry hsw hsearch hout
  rw [show entryJoin.value = .jp storeJoin (.cases storeCases) from rfl] at hbody
  obtain ⟨rEntry, -, -, -, hnext⟩ := checkCodeWithFuel_jp_entry hsearch hbody
  rw [show resetSwitchOf? 29 storeJoin (.cases storeCases) = none from rfl] at hnext
  obtain ⟨-, hcases⟩ := hnext
  -- The flag and the token of the switch.
  have hfields : (resetSwitchOf? 30 entryJoin entryNext).map
      (fun sw => sw.flag == uniqFVarId 12 && sw.token == uniqFVarId 11) = some true := by
    decide +kernel
  rw [hsw] at hfields
  simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true, beq_iff_eq] at hfields
  obtain ⟨hf, ht⟩ := hfields
  -- No variable of the entry other than `t` is a token of `f`.
  have hall : (ctx.entries.lookup entryJoin.fvarId).map (fun entry => entry.all fun pair =>
      match pair.2.kind with
      | .token (some flag) _ _ => flag != uniqFVarId 12 || pair.1 == uniqFVarId 11
      | _ => true) = some true := by
    decide +kernel
  rw [hentry] at hall
  have hunique : ∀ pair ∈ entry, ∀ origin size,
      pair.2.kind = .token (some sw.flag) origin size → pair.1 = sw.token := by
    intro pair hpair origin size hk
    have h := List.all_eq_true.mp (Option.some.inj hall) pair hpair
    rw [hk, hf] at h
    simpa [ht] using h
  obtain ⟨var, hget, hkind⟩ := get?_flag_of_entryKinds hkinds
  rw [hf] at hget
  exact ⟨entry, sw, _, _, hentry, hsw, tokenOf?_of_entryKinds hkinds hunique,
    checkCodeWithFuel_cases_flag hcases hget hkind⟩

section Run

open CertiLean.Runtime CertiLeanTest.Ownership.ReuseRun CertiLeanTest.Ownership.ReuseArms
open CertiLeanTest.Ownership.Invariant

/-- The parameter `p : obj` of `resetDecl`. -/
def pParam : Param .impure :=
  { fvarId := uniqFVarId 1, binderName := `p, type := .const `obj [], borrow := false }

/-- `resetDecl p := jp j (t f) := unreach; resetCode`. -/
def resetDecl : Decl .impure := decl `resetDecl [pParam] (.jp resetJoin resetCode)

/-- The program of `resetDecl`. -/
def resetProgram : Source.Program := { decls := [resetDecl], prims := [] }

/-- The check-mode context of `resetDecl` with the searched witness. -/
def resetDeclCtx : Ctx :=
  { program := resetProgram, witness := search resetProgram [] [],
    entries := ((search resetProgram [] []).joins.lookup `resetDecl).getD [] }

/-- The checker's state at the start of `resetDecl` is `ownedPDefinite`. -/
theorem paramState_pParam : paramState [pParam] = ownedPDefinite := rfl

/-- An owned record with no field, constructor or slot holds of every value. -/
theorem varHolds_owned {byteOrder : ByteOrder} {keys : List FVarId}
    {logical counted : Runtime.State} {value : Runtime.Value} (count : Nat) (definite : Bool) :
    VarHolds byteOrder keys logical counted { kind := .owned count, definite } value := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (h | h) <;> cases h
  · intro _ _ h
    cases h
  · intro _ h
    cases h
  · intro _ _ h
    cases h

/-- `Values` for `ownedPDefinite` on `twoCell`: `p` is owned and records no field, constructor or
slot. -/
theorem twoCellDefinite_values {byteOrder : ByteOrder} :
    Values byteOrder ownedPDefinite twoCell twoCell := by
  intro entry hmem value _
  simp only [ownedPDefinite, List.mem_singleton] at hmem
  subst hmem
  exact varHolds_owned 1 true

/-- `Exec.resetSwitch_mixed_entry` at the join point of `resetDecl` from `ownedPDefinite` on
`twoCell` (`Tracks` from `twoCellDefinite_holds` and `twoCellDefinite_values`), with the counted
run `resetCode_exec` (fast arm) and the logical run `resetCode_logical_exec` (slow arm), keeping
the field `.heap 1`: the checker accepts the body from the witness's entry state, and `Values`
holds for that state at the entry states of `resetJoin`. -/
theorem resetDecl_entry {byteOrder : ByteOrder} (primitives : Runtime.Primitives)
    (joins : JoinEnv) :
    ∃ (entry : Source.Ownership.State) (atJump : Runtime.State),
      resetDeclCtx.entries.lookup joinId = some entry ∧
      Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert resetJoin)
        ((atJump.write tokenId (.heap 0)).write flagId (.scalar (.uint8 0)))
        (.unreach (.const `obj [])) (.unreachable twoCellEntry) ∧
      (∃ outBody, checkCodeWithFuel 1 resetDeclCtx entry (.unreach (.const `obj [])) =
        .ok outBody) ∧
      Values byteOrder entry twoCellLogicalEntry
        ((atJump.write tokenId (.heap 0)).write flagId (.scalar (.uint8 0))) := by
  obtain ⟨out, hout⟩ :
      ∃ out, checkCodeWithFuel 2 resetDeclCtx ownedPDefinite (.jp resetJoin resetCode) =
        .ok out := by
    cases h : checkCodeWithFuel 2 resetDeclCtx ownedPDefinite (.jp resetJoin resetCode) with
    | ok out => exact ⟨out, rfl⟩
    | error r =>
      have : (checkCodeWithFuel 2 resetDeclCtx ownedPDefinite
          (.jp resetJoin resetCode)).toBool = true := by
        decide +kernel
      rw [h] at this
      cases this
  obtain ⟨entry, hentry⟩ := Option.isSome_iff_exists.mp
    (show (resetDeclCtx.entries.lookup joinId).isSome = true by decide +kernel)
  have horigins : entry.all (fun pair =>
      (pair.2.field?.all fun field => (ownedPDefinite.map (·.1)).contains field.1) &&
        pair.2.slot?.all fun slot => (ownedPDefinite.map (·.1)).contains slot.1) = true := by
    have : (resetDeclCtx.entries.lookup joinId).map (fun entry => entry.all (fun pair =>
        (pair.2.field?.all fun field => (ownedPDefinite.map (·.1)).contains field.1) &&
          pair.2.slot?.all fun slot => (ownedPDefinite.map (·.1)).contains slot.1)) =
        some true := by
      decide +kernel
    rw [hentry] at this
    exact Option.some.inj this
  obtain ⟨atJump, hbody, -, -, hcheckBody, hvalues, -⟩ :=
    Exec.resetSwitch_mixed_entry (byteOrder := byteOrder) (kept := [.heap 1]) (dropped := [])
      (object := outerCell) (logicalJoins := joins) (logicalPrimitives := primitives)
      hout rfl resetSwitchOf?_resetCode hentry
      ⟨twoCellDefinite_holds, twoCellDefinite_values⟩ (resetCode_exec primitives joins)
      (resetCode_logical_exec primitives joins) twoCell_read_p rfl rfl rfl rfl
      (List.Perm.refl _) (by simp [ownedPDefinite]) (by decide) (by decide)
      (entryOrigins_of_all horigins)
  exact ⟨entry, atJump, hentry, hbody, hcheckBody, hvalues⟩

/-- The parameter `q : obj`. -/
def qParam : Param .impure :=
  { fvarId := qId, binderName := `q, type := .const `obj [], borrow := false }

/-- `resetSharedDecl q p := jp j (t f) := unreach; resetCode`. -/
def resetSharedDecl : Decl .impure :=
  decl `resetSharedDecl [qParam, pParam] (.jp resetJoin resetCode)

/-- The program of `resetSharedDecl`. -/
def resetSharedProgram : Source.Program := { decls := [resetSharedDecl], prims := [] }

/-- The check-mode context of `resetSharedDecl` with the searched witness. -/
def resetSharedCtx : Ctx :=
  { program := resetSharedProgram, witness := search resetSharedProgram [] [],
    entries := ((search resetSharedProgram [] []).joins.lookup `resetSharedDecl).getD [] }

/-- The checker's state at the start of `resetSharedDecl`: `p` and `q` owned and definite. -/
def sharedChecked : Source.Ownership.State := paramState [qParam, pParam]

/-- `Holds` for `sharedChecked` on the logical `twoOwners outerCell` and the counted
`twoOwners sharedOuterCell`. -/
theorem sharedChecked_holds :
    Holds sharedChecked [] [] (twoOwners outerCell) (twoOwners sharedOuterCell) := by
  have htokens : tokensOf (twoOwners outerCell) sharedChecked ++ [] = [.heap 0, .heap 0] := by
    simp [sharedChecked, paramState, paramVar, refType, qParam, pParam, tokensOf, varTokens,
      twoOwners, State.read, qId, CertiLean.Source.Ownership.Kind.tokens]
  exact Holds.of_entry (htokens ▸ twoOwners_entry)
    (by simp [-uniqFVarId, sharedChecked, paramState, qParam, pParam, pId_ne_qId])

/-- `Values` for `sharedChecked` on the same states. -/
theorem sharedChecked_values {byteOrder : ByteOrder} :
    Values byteOrder sharedChecked (twoOwners outerCell) (twoOwners sharedOuterCell) := by
  intro entry hmem value _
  simp only [sharedChecked, paramState, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hmem
  rcases hmem with rfl | rfl <;> exact varHolds_owned 1 true

/-- The synchronous children of the objects of `twoOwners sharedOuterCell` are present: `[.heap 1]`
for cell 0 and none for cell 1. -/
theorem twoOwners_children : ChildrenPresent (twoOwners sharedOuterCell) := by
  intro address object hlookup
  change (if address = 0 then some sharedOuterCell else
    if address = 1 then some cell else none) = some object at hlookup
  split at hlookup
  · cases hlookup
    exact ⟨[.heap 1], rfl, fun value hmem => by cases List.mem_singleton.mp hmem; exact rfl⟩
  · split at hlookup
    · cases hlookup
      exact ⟨[], rfl, fun value hmem => by cases hmem⟩
    · cases hlookup

/-- The checker accepts the join point of `resetSharedDecl` from `sharedChecked`, the witness has
an entry state for `resetJoin`, and the origins of its facts are in the domain of the join
point. -/
theorem resetSharedDecl_check :
    ∃ (out : Out) (entry : Source.Ownership.State),
      checkCodeWithFuel 2 resetSharedCtx sharedChecked (.jp resetJoin resetCode) = .ok out ∧
      resetSharedCtx.entries.lookup joinId = some entry ∧
      EntryOrigins ⟨resetJoin.params.toList, sharedChecked.map (·.1), entry⟩ := by
  obtain ⟨out, hout⟩ :
      ∃ out, checkCodeWithFuel 2 resetSharedCtx sharedChecked (.jp resetJoin resetCode) =
        .ok out := by
    cases h : checkCodeWithFuel 2 resetSharedCtx sharedChecked (.jp resetJoin resetCode) with
    | ok out => exact ⟨out, rfl⟩
    | error r =>
      have : (checkCodeWithFuel 2 resetSharedCtx sharedChecked
          (.jp resetJoin resetCode)).toBool = true := by
        decide +kernel
      rw [h] at this
      cases this
  obtain ⟨entry, hentry⟩ := Option.isSome_iff_exists.mp
    (show (resetSharedCtx.entries.lookup joinId).isSome = true by decide +kernel)
  have horigins : entry.all (fun pair =>
      (pair.2.field?.all fun field => (sharedChecked.map (·.1)).contains field.1) &&
        pair.2.slot?.all fun slot => (sharedChecked.map (·.1)).contains slot.1) = true := by
    have : (resetSharedCtx.entries.lookup joinId).map (fun entry => entry.all (fun pair =>
        (pair.2.field?.all fun field => (sharedChecked.map (·.1)).contains field.1) &&
          pair.2.slot?.all fun slot => (sharedChecked.map (·.1)).contains slot.1)) =
        some true := by
      decide +kernel
    rw [hentry] at this
    exact Option.some.inj this
  exact ⟨out, entry, hout, hentry, entryOrigins_of_all horigins⟩

/-- `Exec.resetSwitch_lockstep_entry` at the join point of `resetSharedDecl` from
`sharedChecked` on `twoOwners` (`Tracks` from `sharedChecked_holds` and
`sharedChecked_values`), where cell 0 has count 2, with the runs `resetCode_counted_shared`
and `resetCode_logical_shared` (both take the slow arm): the checker accepts the body from the
witness's entry state, `Values` holds for that state at the `Rel`-related entry states of
`resetJoin`, and every heap child of the counted entry state is present. -/
theorem resetSharedDecl_entry {byteOrder : ByteOrder} (primitives : Runtime.Primitives)
    (joins : JoinEnv) :
    ∃ (entry : Source.Ownership.State) (final : Runtime.State),
      resetSharedCtx.entries.lookup joinId = some entry ∧
      Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert resetJoin)
        ((final.write tokenId .erased).write flagId (.scalar (.uint8 1)))
        (.unreach (.const `obj [])) (.unreachable twoOwnersCountedEntry) ∧
      Rel twoOwnersLogicalEntry
        ((final.write tokenId .erased).write flagId (.scalar (.uint8 1))) ∧
      (∃ outBody, checkCodeWithFuel 1 resetSharedCtx entry (.unreach (.const `obj [])) =
        .ok outBody) ∧
      Tracks byteOrder entry [] [] twoOwnersLogicalEntry
        ((final.write tokenId .erased).write flagId (.scalar (.uint8 1))) ∧
      ChildrenPresent ((final.write tokenId .erased).write flagId (.scalar (.uint8 1))) := by
  obtain ⟨out, entry, hout, hentry, horigins⟩ := resetSharedDecl_check
  obtain ⟨final, hbody, -, hrel, hcheckBody, htracks, hchildren, -⟩ :=
    Exec.resetSwitch_lockstep_entry (byteOrder := byteOrder) (object := sharedOuterCell)
      (cell := 0) (logicalJoins := joins) (logicalPrimitives := primitives)
      hout rfl resetSwitchOf?_resetCode hentry
      ⟨sharedChecked_holds, sharedChecked_values⟩
      (resetCode_counted_shared primitives joins) (resetCode_logical_shared primitives joins)
      (by simp [ReuseRun.resetSwitch, twoOwners, State.read]) rfl twoOwners_not_exclusive
      (by decide) (by decide) horigins
  exact ⟨entry, final, hentry, hbody, hrel, hcheckBody, htracks, hchildren twoOwners_children⟩

/-- `Exec.resetSwitch_shared_steps` at the switch of `resetCode` on `twoOwners sharedOuterCell`
(cell 0 has count 2, so its decrement is not final), with no counted run: the decrement of cell 0
exists, and every counted run of the body of `resetJoin` from the state after it is a counted run
of `resetCode`. The switch masks no variable. -/
theorem resetCode_shared_steps (primitives : Runtime.Primitives) (joins : JoinEnv) :
    ∃ final : Runtime.State,
      ReferenceDecrement (.heap 0) 1 true false none
        ((twoOwners sharedOuterCell).write checkId (.scalar (.uint8 1))) final ∧
      ∀ {result : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)},
        Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert resetJoin)
          ((final.write tokenId .erased).write flagId (.scalar (.uint8 1)))
          (.unreach (.const `obj [])) result →
        Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert resetJoin)
          (twoOwners sharedOuterCell) resetCode result := by
  obtain ⟨kept, middle, final, hkept, hincrements, hdecrement, hback⟩ :=
    Exec.resetSwitch_shared_steps (primitives := primitives) (joins := joins)
      (counted := twoOwners sharedOuterCell) (cell := 0) (object := sharedOuterCell)
      resetSwitchOf?_resetCode
      (by simp [ReuseRun.resetSwitch, twoOwners, State.read]) rfl rfl
      (fun _ h => by cases h) (fun _ h => by cases h)
  obtain rfl : kept = [] := by
    cases kept with
    | nil => rfl
    | cons _ _ => simp [ReuseRun.resetSwitch] at hkept
  cases hincrements
  exact ⟨final, hdecrement, hback⟩

/-- `Exec.resetSwitch_entry_of_steps` at the join point of `resetSharedDecl` from `sharedChecked`
on `twoOwners`, with the steps of `Exec.resetSwitch_shared_steps` and no counted run: the entry
states of `resetJoin` are `Rel`-related, `Tracks` holds for the witness's entry state there, the
counted entry state has present children, and every counted run of the body of `resetJoin` from
it is a counted run of `resetCode`. -/
theorem resetSharedDecl_entry_of_steps {byteOrder : ByteOrder} (primitives : Runtime.Primitives)
    (joins : JoinEnv) :
    ∃ (entry : Source.Ownership.State) (final : Runtime.State),
      resetSharedCtx.entries.lookup joinId = some entry ∧
      Rel twoOwnersLogicalEntry
        ((final.write tokenId .erased).write flagId (.scalar (.uint8 1))) ∧
      Tracks byteOrder entry [] [] twoOwnersLogicalEntry
        ((final.write tokenId .erased).write flagId (.scalar (.uint8 1))) ∧
      ChildrenPresent ((final.write tokenId .erased).write flagId (.scalar (.uint8 1))) ∧
      ∀ {result : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)},
        Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert resetJoin)
          ((final.write tokenId .erased).write flagId (.scalar (.uint8 1)))
          (.unreach (.const `obj [])) result →
        Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert resetJoin)
          (twoOwners sharedOuterCell) resetCode result := by
  obtain ⟨out, entry, hout, hentry, horigins⟩ := resetSharedDecl_check
  obtain ⟨kept, middle, final, hkept, hincrements, hdecrement, -⟩ :=
    Exec.resetSwitch_shared_steps (primitives := primitives) (joins := joins)
      (counted := twoOwners sharedOuterCell) (cell := 0) (object := sharedOuterCell)
      resetSwitchOf?_resetCode
      (by simp [ReuseRun.resetSwitch, twoOwners, State.read]) rfl rfl
      (fun _ h => by cases h) (fun _ h => by cases h)
  obtain ⟨hrel, -, htracks, hchildren, -, hrun⟩ :=
    Exec.resetSwitch_entry_of_steps (byteOrder := byteOrder) (primitives := primitives)
      (joins := joins) hout rfl resetSwitchOf?_resetCode hentry
      ⟨sharedChecked_holds, sharedChecked_values⟩
      (by simp [ReuseRun.resetSwitch, twoOwners, State.read]) rfl twoOwners_not_exclusive
      hkept hincrements hdecrement (by decide) (by decide) horigins
  exact ⟨entry, final, hentry, hrel, htracks, hchildren twoOwners_children, hrun⟩

/-- `Increments.exists_of_present` on `twoOwners sharedOuterCell` with the values `.heap 0`,
`.heap 1` and `.tagged 3`: the increments exist, and cell 0 (count 2, then 3) keeps a count whose
decrement is not final. -/
theorem twoOwners_increments :
    ∃ (final : Runtime.State) (object : HeapObject),
      Increments [.heap 0, .heap 1, .tagged 3] (twoOwners sharedOuterCell) final ∧
      final.heap 0 = some object ∧ object.header.references.decrementNonfinal.isSome :=
  Increments.exists_of_present (fun value hvalue => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hvalue
      rcases hvalue with rfl | rfl | rfl <;> first | exact rfl | trivial) rfl rfl

end Run

end CertiLeanTest.Ownership.ResetEntry
