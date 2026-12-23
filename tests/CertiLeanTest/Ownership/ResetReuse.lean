/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.Ownership.ResetEntry
import CertiLeanTest.Ownership.ReuseCheck

/-!
# The reuse switch in the body of a `resetjp`, from the `isShared` switch

`reuseDecl p := cases p | C => jp j (t f) := body; releaseCode`, where `C` is the constructor of
index 0 with one object field, `releaseCode` is `let c := isShared p; cases c | false =>
let u := oproj[0] p; dec u; jmp j p c | true => dec p; jmp j ◾ c`, and `body` is
`jp r (q) := unreach; cases f | false => oset t[0] := ◾; jmp r t | true => let a := ctor C[◾];
jmp r a`. The checker accepts `reuseDecl` (`reuseDecl_accepted`).

`reuseDecl_join` is what the checker computes at `j` once, for the theorems below: it accepts
`jp j …; releaseCode` from `ctorChecked`, `j` has an entry state in the witness, the origins of
its records are variables of `ctorChecked`, and no variable of it other than `t` is a token of `f`.

`reuseDecl_reuse` applies `Exec.resetSwitch_mixed_reuse` in full at the join point `j`, from the
checker's state `ctorChecked` (`p` owned and known to be `C`) on `taggedCell`, where `p` reads
`.heap 0` and cell 0 holds `oldCell` (`tests/CertiLeanTest/Ownership/ReuseBody.lean`: count 1,
the field `.tagged 0`). The counted run `releaseCode_exec` takes both fast arms and stores into
cell 0, the logical run `releaseCode_logical_exec` takes both slow arms and allocates at 1, and
at the entry of `r` the two states are related outside the dead variables `a f t c u`, with cell
0 renamed to 1. `releaseCode_fast` and `releaseCode_slow` are the two runs up to the entry of
`j`, for every body of `j` (`resetJoin`). `reuseDecl_reuse_logical` applies
`Exec.resetSwitch_mixed_reuse_logical` there with no counted run, from `taggedCell_children`; the
allocation `C[◾]` has no variable argument. It gives the same stores, allocation and related
states, and the counted run of `releaseCode` from `taggedCell` to `unreach`, built from the run of
the body of `r`.

`reuseDecl_shared_reuse` applies `Exec.resetSwitch_lockstep_reuse` in full at `j`, from
`ctorChecked` with the frame `[.heap 0]` on the logical `taggedCell` and the counted
`sharedTaggedCell`, where cell 0 has count 2: both runs take the slow arms of both switches
(`releaseCode_shared`, `releaseCode_logical_exec`) and allocate `C[◾]` at 1, the checker accepts
the jump to `r`, and `Tracks` holds at the two states after the allocation.
`reuseDecl_shared_target` applies `Exec.resetSwitch_lockstep_target` there: both runs bind `q` to
`C[◾]` at 1, the checker accepts the body of `r` from its entry state in the witness, and `Tracks`,
`Backed` and present children hold for that entry state at the two states after the binding
(`joinEntry_backed` and `sharedTaggedCell_children` give the premises at the entry of `j`).
`reuseDecl_shared_ghost` reads
the logical run of `jmp r a` there in `ghostRC (Runtime.model primitives)` (`Exec.ghostOfLogical`):
no `let` of the bodies of `j` and `r` is an `isShared`. `reuseDecl_shared_lift` applies
`Exec.resetSwitch_shared_lift_logical` there, with `unreachable` as the `FinalTree` body of `r`
and no counted run: count 2 is not exclusive, so the logical run of the code after
the `resetjp` lifts to a counted run of it from `sharedTaggedCell`;
`Backed` and present children at the entry of `r` come from `ctorChecked_backed` and
`sharedTaggedCell_children`, and the entry state of `r`, which keeps the flag `f` without its
token, has `NoSwitch`.

`releaseCode_fast_steps` applies `Exec.resetSwitch_fast_steps` at `j` from `ctorChecked` on
`twoCell` (`tests/CertiLeanTest/Ownership/Invariant.lean`), where cell 0 has count 1 and the
field `.heap 1`: the fast arm releases that field, and its decrement frees cell 1.
-/

namespace CertiLeanTest.Ownership.ResetReuse

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.Runtime CertiLean.Source.Ownership CertiLean.Tactic.Ownership
open CertiLean.Source.Ownership.Invariant
open CertiLeanTest.Ownership CertiLeanTest.Ownership.ReuseRun
open CertiLeanTest.Ownership.ResetEntry

/-- The released field `u` of the fast arm. -/
def releaseId : FVarId := uniqFVarId 53

/-- `let c := isShared p; cases c | false => let u := oproj[0] p; dec u; jmp j p c | true =>
dec p; jmp j ◾ c`: `resetCode` with the field 0 of `p` released in the fast arm. -/
def releaseCode : Code .impure :=
  .let (.mk checkId `c (.const `UInt8 []) (.isShared (uniqFVarId 1)))
    (.cases (.mk ``Bool (.const `obj []) checkId
      #[.ctorAlt (boolInfo 0)
          (.let { fvarId := releaseId, binderName := `u, type := obj,
                  value := .oproj 0 (uniqFVarId 1) }
            (.dec releaseId 1 true false none
              (.jmp joinId #[.fvar (uniqFVarId 1), .fvar checkId]))),
        .ctorAlt (boolInfo 1)
          (.dec (uniqFVarId 1) 1 true false none (.jmp joinId #[.erased, .fvar checkId]))]))

/-- The parameter `q : obj` of `r`. -/
def targetParam : Param .impure :=
  { fvarId := uniqFVarId 51, binderName := `q, type := obj, borrow := false }

/-- The target `r (q : obj) := unreach` of the reuse switch. -/
def targetJoin : FunDecl .impure := .mk (uniqFVarId 50) `r #[targetParam] obj (.unreach obj)

/-- `let a := ctor C[◾]`. -/
def allocLet : LetDecl .impure :=
  { fvarId := uniqFVarId 52, binderName := `a, type := obj,
    value := .ctor ReuseCheck.oldCtor #[.erased] }

/-- `cases f | false => oset t[0] := ◾; jmp r t | true => let a := ctor C[◾]; jmp r a`. -/
def flagCases : Cases .impure := .mk ``Bool u8 flagId
  #[falseAlt (.oset tokenId 0 .erased (.jmp (uniqFVarId 50) #[.fvar tokenId])),
    trueAlt (.let allocLet (.jmp (uniqFVarId 50) #[.fvar (uniqFVarId 52)]))]

/-- `jp j (t f) := body`, the join point that `releaseCode` enters. -/
def resetJoin (body : Code .impure) : FunDecl .impure :=
  .mk joinId `j #[tokenParam, flagParam] (.const `obj []) body

/-- `jp j (t f) := (jp r (q) := unreach; cases f | …)`. -/
def reuseJoin : FunDecl .impure := resetJoin (.jp targetJoin (.cases flagCases))

/-- `reuseDecl p := cases p | C => jp j (t f) := …; releaseCode`. -/
def reuseDecl : Decl .impure :=
  decl `reuseDecl [pParam] (underCases ReuseCheck.oldCtor (.jp reuseJoin releaseCode))

/-- The checker accepts `reuseDecl` with the searched witness. -/
theorem reuseDecl_accepted : ruleOfDecl reuseDecl = none := by decide +kernel

/-- The program of `reuseDecl`. -/
def reuseProgram : Source.Program := { decls := [reuseDecl], prims := [] }

/-- The check-mode context of `reuseDecl` with the searched witness. -/
def reuseDeclCtx : Ctx :=
  { program := reuseProgram, witness := search reuseProgram [] [],
    entries := ((search reuseProgram [] []).joins.lookup `reuseDecl).getD [] }

/-- The checker's state at `jp j` in `reuseDecl`: `p` is owned, definite and known to be `C`. -/
def ctorChecked : Source.Ownership.State :=
  [(uniqFVarId 1, { kind := .owned 1, definite := true, ctor? := some ReuseCheck.oldCtor })]

/-- The reset switch of `releaseCode`: origin `p`, check `c`, the released field `u` at 0. -/
def releaseSwitch : ResetSwitch :=
  { token := tokenId, flag := flagId, check := checkId, origin := uniqFVarId 1,
    released := [(releaseId, 0)], masked := [] }

/-- The reuse switch of `flagCases`: the store of `◾` at 0, the allocation `a` of `C[◾]` and the
target `r`. -/
def flagSwitch : ReuseSwitch :=
  ⟨none, [(0, .erased)], allocLet, ReuseCheck.oldCtor, [.erased], [], uniqFVarId 50⟩

/-- `p` reads `.heap 0`, and cell 0 holds `oldCell` (count 1, the field `.tagged 0`). -/
def taggedCell : Runtime.State where
  locals := fun fvarId => if fvarId.name = (uniqFVarId 1).name then some (.heap 0) else none
  heap := fun address => if address = 0 then some ReuseBody.oldCell else none
  next := 1

/-- `taggedCell` is related to itself with the token `.heap 0`. -/
theorem taggedCell_entry : Entry [.heap 0] taggedCell taggedCell := by
  refine Entry.refl (fun address object hlookup => ?_)
    (fun address object references hlookup hreferences => ?_) (fun address hmem => ?_)
  · by_cases h0 : address = 0
    · subst h0; decide
    · simp [taggedCell, h0] at hlookup
  · by_cases h0 : address = 0
    · subst h0
      simp only [taggedCell, ↓reduceIte, Option.some.injEq] at hlookup
      subst hlookup
      cases hreferences
      decide
    · simp [taggedCell, h0] at hlookup
  · cases List.mem_singleton.mp hmem
    decide

/-- `Tracks` for `ctorChecked` on `taggedCell`: the token of `p` is `.heap 0`, and cell 0 has the
layout of `C`. -/
theorem taggedCell_tracks {byteOrder : ByteOrder} :
    Tracks byteOrder ctorChecked [] [] taggedCell taggedCell := by
  have htokens : tokensOf taggedCell ctorChecked ++ [] = [.heap 0] := by
    simp [ctorChecked, tokensOf, varTokens, taggedCell, State.read,
      CertiLean.Source.Ownership.Kind.tokens]
  refine ⟨Holds.of_entry (htokens ▸ taggedCell_entry) (by simp [ctorChecked]), ?_⟩
  intro entry hmem value hread
  simp only [ctorChecked, List.mem_singleton] at hmem
  subst hmem
  have hp : taggedCell.read (uniqFVarId 1) = some (.heap 0) := rfl
  rw [hp] at hread
  cases hread
  refine ⟨by simp, by simp, fun info hinfo _ => ?_, by simp⟩
  cases hinfo
  refine ⟨0, rfl, by decide, fun object hobject => ?_⟩
  have hcell : taggedCell.heap 0 = some ReuseBody.oldCell := rfl
  rw [hcell] at hobject
  cases hobject
  exact ⟨rfl, [.tagged 0], [], [], rfl, rfl, rfl, rfl⟩

/-- The dead variables of the reuse switch: `a`, `f`, `t`, `c` and `u`. -/
def reuseDead : List Name :=
  [(uniqFVarId 52).name, flagId.name, tokenId.name, checkId.name, releaseId.name]

/-- Every heap address of `taggedCell` is below 1. -/
theorem taggedCell_belowNext : BelowNext reuseDead taggedCell where
  heap address object hlookup := by
    change (if address = 0 then some ReuseBody.oldCell else none) = some object at hlookup
    change address < 1
    split at hlookup
    · subst_vars
      decide
    · cases hlookup
  children address object hlookup := by
    change (if address = 0 then some ReuseBody.oldCell else none) = some object at hlookup
    split at hlookup
    · cases hlookup
      exact ⟨[.tagged 0], rfl, by simp [Value.Below]⟩
    · cases hlookup
  locals y value _ hread := by
    change (if y.name = (uniqFVarId 1).name then some (.heap 0) else none) = some value at hread
    split at hread
    · cases hread
      intro address h
      cases h
      decide
    · cases hread

/-- `taggedCell` with `c` bound to `0` and `u` to the field `.tagged 0`. -/
def taggedReleased : Runtime.State :=
  (taggedCell.write checkId (.scalar (.uint8 0))).write releaseId (.tagged 0)

/-- The counted entry of `j`: `taggedReleased` with `t` bound to `.heap 0` and `f` to `0`. -/
def taggedEntry : Runtime.State :=
  (taggedReleased.write tokenId (.heap 0)).write flagId (.scalar (.uint8 0))

/-- The counted state at `unreach`: `oset t[0] := ◾` on `taggedEntry`, and `q` bound to
`.heap 0`. -/
def taggedStored : Runtime.State :=
  (taggedEntry.replaceObject 0 (ReuseBody.oldCell.withObjectField 0 .erased)).write
    (uniqFVarId 51) (.heap 0)

/-- The counted run of `releaseCode` from `taggedCell` (count 1), for every body of `j`, takes
the fast arm of the `isShared` switch, releases the field `.tagged 0` and enters `j` with
`[.heap 0, 0]`, at `taggedEntry`. -/
theorem releaseCode_fast (primitives : Runtime.Primitives) (joins : JoinEnv)
    {body : Code .impure}
    {result : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)}
    (hbody : Exec (Runtime.model primitives.withConcreteReferenceEffects)
      (joins.insert (resetJoin body)) taggedEntry body result) :
    Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert (resetJoin body))
      taggedCell releaseCode result := by
  have hp : taggedCell.read (uniqFVarId 1) = some (.heap 0) := rfl
  refine (Exec.let_iff _ _ _ _ _ _).mpr ⟨taggedCell, .scalar (.uint8 0), ?_, ?_⟩
  · exact (EvalLet.isShared_iff _ _ _ _ _ _).mpr
      ⟨.heap 0, hp, IsShared.heap (object := ReuseBody.oldCell) rfl⟩
  refine (Exec.cases_iff _ _ _ _ _).mpr ⟨.scalar (.uint8 0), 0, _, rfl, rfl, rfl, ?_⟩
  refine (Exec.let_iff _ _ _ _ _ _).mpr
    ⟨taggedCell.write checkId (.scalar (.uint8 0)), .tagged 0, ?_, ?_⟩
  · exact (EvalLet.objectProjection_iff _ _ _ _ _ _ _).mpr
      ⟨.heap 0, rfl, .constructor (object := ReuseBody.oldCell) rfl rfl rfl⟩
  refine (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).mpr
    ⟨.tagged 0, _, rfl, .taggedChecked 0 1 rfl _, ?_⟩
  exact (Exec.jump_iff _ _ _ _ _ _).mpr
    ⟨resetJoin body, [.heap 0, .scalar (.uint8 0)], taggedEntry, rfl,
      .cons (.fvar rfl) (.cons (.fvar rfl) .nil), rfl, hbody⟩

/-- The counted run of `releaseCode` from `taggedCell` under `reuseJoin` enters `j` by
`releaseCode_fast` and takes the fast arm of the reuse switch: it stores `◾` into cell 0 and
enters `r` with `.heap 0`. -/
theorem releaseCode_exec (primitives : Runtime.Primitives) (joins : JoinEnv) :
    Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert reuseJoin)
      taggedCell releaseCode (.unreachable taggedStored) := by
  refine releaseCode_fast primitives joins (body := .jp targetJoin (.cases flagCases)) ?_
  refine (Exec.joinPoint_iff _ _ _ _ _ _).mpr ?_
  refine (Exec.cases_iff _ _ _ _ _).mpr ⟨.scalar (.uint8 0), 0, _, rfl, rfl, rfl, ?_⟩
  refine (Exec.objectSet_iff _ _ _ _ _ _ _ _).mpr
    ⟨.heap 0, .erased, _, rfl, .erased,
      .constructor (object := ReuseBody.oldCell) (objectFields := [.tagged 0]) (usizeFields := [])
        (scalarBytes := []) rfl rfl (by decide) trivial, ?_⟩
  exact (Exec.jump_iff _ _ _ _ _ _).mpr
    ⟨targetJoin, [.heap 0], _, rfl, .cons (.fvar rfl) .nil, rfl, .unreachable⟩

/-- The logical entry of `j`: `taggedCell` with `c` bound to `1`, `t` to `◾` and `f` to `1`. -/
def taggedLogicalEntry : Runtime.State :=
  ((taggedCell.write checkId (.scalar (.uint8 1))).write tokenId .erased).write flagId
    (.scalar (.uint8 1))

/-- The object `C[◾]` that the slow arm of the reuse switch allocates. -/
def taggedAllocated : HeapObject := HeapObject.initialConstructor ReuseCheck.oldCtor [.erased]

/-- The logical state at `unreach`: `taggedLogicalEntry` with `C[◾]` allocated at 1 and `a`
and `q` bound to `.heap 1`. -/
def taggedLogicalStored : Runtime.State :=
  (((taggedLogicalEntry.allocate taggedAllocated).1.write (uniqFVarId 52) (.heap 1)).write
    (uniqFVarId 51) (.heap 1))

/-- The logical run of `releaseCode` from `taggedCell`, for every body of `j`, takes the slow
arm of the `isShared` switch and enters `j` with `[◾, 1]`, at `taggedLogicalEntry`. -/
theorem releaseCode_slow (primitives : Runtime.Primitives) (joins : JoinEnv)
    {body : Code .impure} {result : ExecResult (logicalModel primitives)}
    (hbody : Exec (logicalModel primitives) (joins.insert (resetJoin body)) taggedLogicalEntry
      body result) :
    Exec (logicalModel primitives) (joins.insert (resetJoin body)) taggedCell releaseCode
      result := by
  have hp : taggedCell.read (uniqFVarId 1) = some (.heap 0) := rfl
  refine (Exec.let_iff _ _ _ _ _ _).mpr ⟨taggedCell, .scalar (.uint8 1), ?_, ?_⟩
  · exact (EvalLet.isShared_iff _ _ _ _ _ _).mpr
      ⟨.heap 0, hp, IsSharedLogical.heap (object := ReuseBody.oldCell) rfl⟩
  refine (Exec.cases_iff _ _ _ _ _).mpr
    ⟨.scalar (.uint8 1), 1, _, rfl, Runtime.Value.readTag?_uint8 _ _ _, rfl, ?_⟩
  refine (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).mpr ⟨.heap 0, _, rfl, rfl, ?_⟩
  exact (Exec.jump_iff _ _ _ _ _ _).mpr
    ⟨resetJoin body, [.erased, .scalar (.uint8 1)], taggedLogicalEntry, rfl,
      .cons .erased (.cons (.fvar rfl) .nil), rfl, hbody⟩

/-- The logical run of `releaseCode` from `taggedCell` under `reuseJoin` enters `j` by
`releaseCode_slow` and takes the slow arm of the reuse switch: it allocates `C[◾]` at 1 and
enters `r` with `.heap 1`. -/
theorem releaseCode_logical_exec (primitives : Runtime.Primitives) (joins : JoinEnv) :
    Exec (logicalModel primitives) (joins.insert reuseJoin) taggedCell releaseCode
      (.unreachable taggedLogicalStored) := by
  refine releaseCode_slow primitives joins (body := .jp targetJoin (.cases flagCases)) ?_
  refine (Exec.joinPoint_iff _ _ _ _ _ _).mpr ?_
  refine (Exec.cases_iff _ _ _ _ _).mpr
    ⟨.scalar (.uint8 1), 1, _, rfl, Runtime.Value.readTag?_uint8 _ _ _, rfl, ?_⟩
  refine (Exec.let_iff _ _ _ _ _ _).mpr
    ⟨(taggedLogicalEntry.allocate taggedAllocated).1, .heap 1, ?_, ?_⟩
  · exact (EvalLet.constructor_iff _ _ _ _ _ _ _).mpr
      ⟨[.erased], .cons .erased .nil, (show ConstructorAllocation ReuseCheck.oldCtor [.erased]
        taggedLogicalEntry (taggedLogicalEntry.allocate taggedAllocated).1 (.heap 1) from
          (ConstructorAllocation.reference_iff rfl).mpr rfl)⟩
  exact (Exec.jump_iff _ _ _ _ _ _).mpr
    ⟨targetJoin, [.heap 1], _, rfl, .cons (.fvar rfl) .nil, rfl, .unreachable⟩

/-- What the checker computes at the join point `j` of `reuseDecl`, for the lemmas below: it
accepts `jp j …; releaseCode` from `ctorChecked` with fuel 5, `j` has an entry state `entry` in
the witness, the origins of its records are variables of `ctorChecked`, and no variable of it
other than `t` is a token of `f`. -/
theorem reuseDecl_join : ∃ (out : Out) (entry : Source.Ownership.State),
    checkCodeWithFuel 5 reuseDeclCtx ctorChecked (.jp reuseJoin releaseCode) = .ok out ∧
    reuseDeclCtx.entries.lookup joinId = some entry ∧
    entry.all (fun pair =>
      (pair.2.field?.all fun field => (ctorChecked.map (·.1)).contains field.1) &&
        pair.2.slot?.all fun slot => (ctorChecked.map (·.1)).contains slot.1) = true ∧
    ∀ pair ∈ entry, ∀ origin size,
      pair.2.kind = .token (some flagId) origin size → pair.1 = tokenId := by
  obtain ⟨out, hcheck⟩ :
      ∃ out, checkCodeWithFuel 5 reuseDeclCtx ctorChecked (.jp reuseJoin releaseCode) =
        .ok out := by
    cases h : checkCodeWithFuel 5 reuseDeclCtx ctorChecked (.jp reuseJoin releaseCode) with
    | ok out => exact ⟨out, rfl⟩
    | error r =>
      have : (checkCodeWithFuel 5 reuseDeclCtx ctorChecked
          (.jp reuseJoin releaseCode)).toBool = true := by
        decide +kernel
      rw [h] at this
      cases this
  obtain ⟨entry, hentry⟩ := Option.isSome_iff_exists.mp
    (show (reuseDeclCtx.entries.lookup joinId).isSome = true by decide +kernel)
  have horigins : entry.all (fun pair =>
      (pair.2.field?.all fun field => (ctorChecked.map (·.1)).contains field.1) &&
        pair.2.slot?.all fun slot => (ctorChecked.map (·.1)).contains slot.1) = true := by
    have : (reuseDeclCtx.entries.lookup joinId).map (fun entry => entry.all (fun pair =>
        (pair.2.field?.all fun field => (ctorChecked.map (·.1)).contains field.1) &&
          pair.2.slot?.all fun slot => (ctorChecked.map (·.1)).contains slot.1)) =
        some true := by
      decide +kernel
    rw [hentry] at this
    exact Option.some.inj this
  have hall : (reuseDeclCtx.entries.lookup joinId).map (fun entry => entry.all fun pair =>
      match pair.2.kind with
      | .token (some flag) _ _ => flag != flagId || pair.1 == tokenId
      | _ => true) = some true := by
    decide +kernel
  rw [hentry] at hall
  have hunique : ∀ pair ∈ entry, ∀ origin size,
      pair.2.kind = .token (some flagId) origin size → pair.1 = tokenId := by
    intro pair hpair origin size hk
    have h := List.all_eq_true.mp (Option.some.inj hall) pair hpair
    rw [hk] at h
    simpa using h
  exact ⟨out, entry, hcheck, hentry, horigins, hunique⟩

/-- `Exec.resetSwitch_mixed_reuse` at the join point `j` of `reuseDecl` from `ctorChecked` on
`taggedCell`, with the counted run `releaseCode_exec` and the logical run
`releaseCode_logical_exec`: the counted stores into cell 0, the logical allocation of `C[◾]`
at 1, and at the entry of `r` the two states related outside `reuseDead` with cell 0 renamed to
1. -/
theorem reuseDecl_reuse {byteOrder : ByteOrder} (primitives : Runtime.Primitives)
    (joins : JoinEnv) :
    ∃ (atJump stored stored' : Runtime.State) (allocated : HeapObject),
      CellStores 0 ((atJump.write tokenId (.heap 0)).write flagId (.scalar (.uint8 0))) stored ∧
      Allocation reuseDead taggedLogicalEntry stored' allocated ∧
      Exec (Runtime.model primitives.withConcreteReferenceEffects)
        ((joins.insert reuseJoin).insert targetJoin) (stored.write (uniqFVarId 51) (.heap 0))
        (.unreach obj) (.unreachable taggedStored) ∧
      Exec (logicalModel primitives) ((joins.insert reuseJoin).insert targetJoin)
        (stored'.write (uniqFVarId 51) (.heap 1)) (.unreach obj)
        (.unreachable taggedLogicalStored) ∧
      RelRenamedOutside (reuseRename 0 1) reuseDead (stored'.write (uniqFVarId 51) (.heap 1))
        (stored.write (uniqFVarId 51) (.heap 0)) := by
  obtain ⟨out, entry, hcheck, hentry, horigins, hunique⟩ := reuseDecl_join
  obtain ⟨atJump, stored, stored', allocated, target, r, hstores, halloc, htarget, hparams,
      hbody, hlogicalBody, hrel⟩ :=
    Exec.resetSwitch_mixed_reuse (byteOrder := byteOrder) (fuel := 2) (sw := releaseSwitch)
      (rsw := flagSwitch) (object := ReuseBody.oldCell) (kept := []) (dropped := [.tagged 0])
      (logicalJoins := joins) (logicalPrimitives := primitives)
      hcheck rfl rfl hentry taggedCell_tracks taggedCell_belowNext
      (releaseCode_exec primitives joins) (releaseCode_logical_exec primitives joins) rfl rfl rfl
      rfl rfl (List.Perm.refl _) (by simp [ctorChecked]) (by decide) (by decide)
      (entryOrigins_of_all horigins) rfl rfl hunique rfl rfl ⟨rfl, rfl⟩ rfl
      (fun y hy => by simp [flagSwitch] at hy) rfl
  have htarget' : target = targetJoin := (Option.some.inj htarget).symm
  subst htarget'
  have hr : r = targetParam := by
    have h : [targetParam] = [r] := hparams
    simpa using h.symm
  subst hr
  exact ⟨atJump, stored, stored', allocated, hstores, halloc, hbody, hlogicalBody, hrel⟩

section Shared

/-- `oldCell` with count 2. -/
def sharedOldCell : HeapObject where
  header := { references := .singleThreaded 2, tag := 0, other := 1 }
  payload := .constructor [.tagged 0] [] []

/-- `taggedCell` with count 2 at cell 0: `p` reads `.heap 0`, and the second reference is outside
the checker's state. -/
def sharedTaggedCell : Runtime.State where
  locals := fun fvarId => if fvarId.name = (uniqFVarId 1).name then some (.heap 0) else none
  heap := fun address => if address = 0 then some sharedOldCell else none
  next := 1

/-- `taggedCell` (logical count 1) and `sharedTaggedCell` (counted count 2) are related, and the
counted state covers the tokens `[.heap 0, .heap 0]`. -/
theorem sharedTaggedCell_entry : Entry [.heap 0, .heap 0] taggedCell sharedTaggedCell := by
  refine ⟨⟨⟨rfl, fun address object hlookup => ?_⟩, rfl⟩, fun address object hlookup => ?_,
    fun address object references hlookup hreferences => ?_, fun address hmem => ?_⟩
  · by_cases h0 : address = 0
    · subst h0
      simp only [sharedTaggedCell, ↓reduceIte, Option.some.injEq] at hlookup
      subst hlookup
      exact ⟨.singleThreaded 1, rfl⟩
    · simp [sharedTaggedCell, h0] at hlookup
  · by_cases h0 : address = 0
    · subst h0; decide
    · simp [sharedTaggedCell, h0] at hlookup
  · by_cases h0 : address = 0
    · subst h0
      simp only [sharedTaggedCell, ↓reduceIte, Option.some.injEq] at hlookup
      subst hlookup
      cases hreferences
      decide
    · simp [sharedTaggedCell, h0] at hlookup
  · simp only [List.mem_cons, Runtime.Value.heap.injEq, List.not_mem_nil, or_false,
      or_self] at hmem
    subst hmem
    decide

/-- `Tracks` for `ctorChecked` with the frame `[.heap 0]` on the logical `taggedCell` and the
counted `sharedTaggedCell`: `p` and the frame hold one token each on cell 0, which has the layout
of `C`. -/
theorem sharedTaggedCell_tracks {byteOrder : ByteOrder} :
    Tracks byteOrder ctorChecked [.heap 0] [] taggedCell sharedTaggedCell := by
  have htokens : tokensOf taggedCell ctorChecked ++ [.heap 0] = [.heap 0, .heap 0] := by
    simp [ctorChecked, tokensOf, varTokens, taggedCell, State.read,
      CertiLean.Source.Ownership.Kind.tokens]
  refine ⟨Holds.of_entry (htokens ▸ sharedTaggedCell_entry) (by simp [ctorChecked]), ?_⟩
  intro entry hmem value hread
  simp only [ctorChecked, List.mem_singleton] at hmem
  subst hmem
  have hp : taggedCell.read (uniqFVarId 1) = some (.heap 0) := rfl
  rw [hp] at hread
  cases hread
  refine ⟨by simp, by simp, fun info hinfo _ => ?_, by simp⟩
  cases hinfo
  refine ⟨0, rfl, by decide, fun object hobject => ?_⟩
  have hcell : sharedTaggedCell.heap 0 = some sharedOldCell := rfl
  rw [hcell] at hobject
  cases hobject
  exact ⟨rfl, [.tagged 0], [], [], rfl, rfl, rfl, rfl⟩

/-- Every child of an object of `taggedCell` is present: the one field of cell 0 is
`.tagged 0`. -/
theorem taggedCell_children : ChildrenPresent taggedCell := by
  intro address object hlookup
  change (if address = 0 then some ReuseBody.oldCell else none) = some object at hlookup
  split at hlookup
  · cases hlookup
    exact ⟨[.tagged 0], rfl, by simp [PresentValue]⟩
  · cases hlookup

/-- Every child of an object of `sharedTaggedCell` is present: the one field of cell 0 is
`.tagged 0`. -/
theorem sharedTaggedCell_children : ChildrenPresent sharedTaggedCell := by
  intro address object hlookup
  change (if address = 0 then some sharedOldCell else none) = some object at hlookup
  split at hlookup
  · cases hlookup
    exact ⟨[.tagged 0], rfl, by simp [PresentValue]⟩
  · cases hlookup

/-- The entry state of `j` in the witness is `Backed` at `taggedLogicalEntry`, for every frame
and counted state: it has no borrowed variable, its token `t` reads `◾` and its flag `f` reads
`1`, and neither value is an address. -/
theorem joinEntry_backed {entry : Source.Ownership.State}
    (hentry : reuseDeclCtx.entries.lookup joinId = some entry) (frame : List Runtime.Value)
    (counted : Runtime.State) : Backed entry frame taggedLogicalEntry counted := by
  have hkinds : (reuseDeclCtx.entries.lookup joinId).map (fun entry => entry.all fun pair =>
      match pair.2.kind with
      | .borrowed .. => false
      | .token .. => pair.1 == tokenId
      | .flag => pair.1 == flagId
      | _ => true) = some true := by
    decide +kernel
  rw [hentry] at hkinds
  have ht : taggedLogicalEntry.read tokenId = some .erased :=
    (State.read_write_of_name_ne _ _ _ _ (by decide)).trans (by simp [State.read, State.write])
  have hf : taggedLogicalEntry.read flagId = some (.scalar (.uint8 1)) := by
    simp [taggedLogicalEntry, State.read, State.write]
  intro pair hpair value hread
  have h := List.all_eq_true.mp (Option.some.inj hkinds) pair hpair
  obtain ⟨x, var⟩ := pair
  dsimp only at h hread ⊢
  cases hk : var.kind with
  | borrowed backers n => rw [hk] at h; simp at h
  | token flag origin size =>
    rw [hk] at h
    have hx : x = tokenId := by simpa using h
    subst hx
    rw [ht] at hread
    cases hread
    exact Backs.persistent fun _ h => by cases h
  | flag =>
    rw [hk] at h
    have hx : x = flagId := by simpa using h
    subst hx
    rw [hf] at hread
    cases hread
    exact Backs.persistent fun _ h => by cases h
  | owned n => trivial
  | scalar => trivial
  | persistent => trivial

/-- `ctorChecked` is `Backed` for every frame and pair of states: its one variable `p` is
owned. -/
theorem ctorChecked_backed (frame : List Runtime.Value) (logical counted : Runtime.State) :
    Backed ctorChecked frame logical counted := by
  intro entry hmem _ _
  simp only [ctorChecked, List.mem_singleton] at hmem
  subst hmem
  trivial

/-- `sharedTaggedCell` with `c` bound to `1`. -/
def sharedTaggedChecked : Runtime.State := sharedTaggedCell.write checkId (.scalar (.uint8 1))

/-- `sharedTaggedChecked` after the counted `dec p`: cell 0 holds `sharedOldCell` with count
1. -/
def sharedTaggedReleased : Runtime.State :=
  sharedTaggedChecked.replaceObject 0 (sharedOldCell.withReferences (.singleThreaded 1))

/-- The counted entry of `j`: `sharedTaggedReleased` with `t` bound to `◾` and `f` to `1`. -/
def sharedTaggedEntry : Runtime.State :=
  (sharedTaggedReleased.write tokenId .erased).write flagId (.scalar (.uint8 1))

/-- The counted state at `unreach`: `sharedTaggedEntry` with `C[◾]` allocated at 1 and `a` and
`q` bound to `.heap 1`. -/
def sharedTaggedStored : Runtime.State :=
  (((sharedTaggedEntry.allocate taggedAllocated).1.write (uniqFVarId 52) (.heap 1)).write
    (uniqFVarId 51) (.heap 1))

/-- The counted run of `releaseCode` under `reuseJoin` from `sharedTaggedCell` (count 2) takes
the slow arm of the `isShared` switch: `dec p` brings the count to 1, and the run enters `j` with
`[◾, 1]`, at `sharedTaggedEntry`. There it takes the slow arm of the reuse switch as well: it
allocates `C[◾]` at 1 and enters `r` with `.heap 1`. -/
theorem releaseCode_shared (primitives : Runtime.Primitives) (joins : JoinEnv) :
    Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert reuseJoin)
      sharedTaggedCell releaseCode (.unreachable sharedTaggedStored) := by
  have hread : sharedTaggedCell.read (uniqFVarId 1) = some (.heap 0) := rfl
  have hcheck : sharedTaggedChecked.read checkId = some (.scalar (.uint8 1)) := by
    simp [sharedTaggedChecked, State.read, State.write]
  have hp : sharedTaggedChecked.read (uniqFVarId 1) = some (.heap 0) :=
    (State.read_write_of_name_ne _ _ _ _ (by decide)).trans hread
  have hcheck' : sharedTaggedReleased.read checkId = some (.scalar (.uint8 1)) := hcheck
  have hdecrement : ReferenceDecrement (.heap 0) 1 true false none sharedTaggedChecked
      sharedTaggedReleased :=
    .genericHeap rfl (.tail (.nonfinal (object := sharedOldCell) rfl rfl) (.refl _ _))
  refine (Exec.let_iff _ _ _ _ _ _).mpr ⟨sharedTaggedCell, .scalar (.uint8 1), ?_, ?_⟩
  · exact (EvalLet.isShared_iff _ _ _ _ _ _).mpr
      ⟨.heap 0, hread, IsShared.heap (object := sharedOldCell) rfl⟩
  refine (Exec.cases_iff _ _ _ _ _).mpr ⟨.scalar (.uint8 1), 1, _, hcheck, rfl, rfl, ?_⟩
  refine (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).mpr ⟨.heap 0, _, hp, hdecrement, ?_⟩
  refine (Exec.jump_iff _ _ _ _ _ _).mpr
    ⟨reuseJoin, [.erased, .scalar (.uint8 1)], sharedTaggedEntry, rfl,
      .cons .erased (.cons (.fvar hcheck') .nil), rfl, ?_⟩
  refine (Exec.joinPoint_iff _ _ _ _ _ _).mpr ?_
  refine (Exec.cases_iff _ _ _ _ _).mpr ⟨.scalar (.uint8 1), 1, _, rfl, rfl, rfl, ?_⟩
  refine (Exec.let_iff _ _ _ _ _ _).mpr
    ⟨(sharedTaggedEntry.allocate taggedAllocated).1, .heap 1, ?_, ?_⟩
  · exact (EvalLet.constructor_iff _ _ _ _ _ _ _).mpr
      ⟨[.erased], .cons .erased .nil, (show ConstructorAllocation ReuseCheck.oldCtor [.erased]
        sharedTaggedEntry (sharedTaggedEntry.allocate taggedAllocated).1 (.heap 1) from
          (ConstructorAllocation.reference_iff rfl).mpr rfl)⟩
  exact (Exec.jump_iff _ _ _ _ _ _).mpr
    ⟨targetJoin, [.heap 1], _, rfl, .cons (.fvar rfl) .nil, rfl, .unreachable⟩

/-- `Exec.resetSwitch_lockstep_reuse` at the join point `j` of `reuseDecl` from `ctorChecked`
with the frame `[.heap 0]`, on the logical `taggedCell` and the counted `sharedTaggedCell`, where
cell 0 has count 2, with the runs `releaseCode_shared` and `releaseCode_logical_exec` (both take
the slow arms of both switches): both allocate `C[◾]` with the same fields at the same address,
the checker accepts the jump to `r`, and `Tracks` holds at the two states after the allocation,
from which both runs stop at `unreach`. -/
theorem reuseDecl_shared_reuse {byteOrder : ByteOrder} (primitives : Runtime.Primitives)
    (joins : JoinEnv) :
    ∃ (final : Runtime.State) (fields : List Runtime.Value) (args : Array (Arg .impure))
      (ctx : Ctx) (slow : Source.Ownership.State) (slowOut : Out),
      args.toList = [.fvar (uniqFVarId 52)] ∧
      checkCodeWithFuel 1 ctx slow (.jmp (uniqFVarId 50) args) = .ok slowOut ∧
      Tracks byteOrder slow [.heap 0] []
        ((taggedLogicalEntry.allocateConstructor ReuseCheck.oldCtor fields).1.write
          (uniqFVarId 52) (.heap final.next))
        ((((final.write tokenId .erased).write flagId (.scalar (.uint8 1))).allocateConstructor
          ReuseCheck.oldCtor fields).1.write (uniqFVarId 52) (.heap final.next)) ∧
      Exec (Runtime.model primitives.withConcreteReferenceEffects)
        ((joins.insert reuseJoin).insert targetJoin)
        ((((final.write tokenId .erased).write flagId (.scalar (.uint8 1))).allocateConstructor
          ReuseCheck.oldCtor fields).1.write (uniqFVarId 52) (.heap final.next))
        (.jmp (uniqFVarId 50) args) (.unreachable sharedTaggedStored) ∧
      Exec (logicalModel primitives) ((joins.insert reuseJoin).insert targetJoin)
        ((taggedLogicalEntry.allocateConstructor ReuseCheck.oldCtor fields).1.write
          (uniqFVarId 52) (.heap final.next))
        (.jmp (uniqFVarId 50) args) (.unreachable taggedLogicalStored) := by
  obtain ⟨out, entry, hcheck, hentry, horigins, hunique⟩ := reuseDecl_join
  have hnames : (reuseDeclCtx.entries.lookup joinId).map (fun entry =>
      (entry.map (·.1)).all fun x => x.name != (uniqFVarId 52).name) = some true := by
    decide +kernel
  rw [hentry] at hnames
  have hallocFresh : ∀ x ∈ entry.map (·.1), x.name ≠ (uniqFVarId 52).name := by
    intro x hx
    have h := List.all_eq_true.mp (Option.some.inj hnames) x hx
    simpa using h
  obtain ⟨final, rEntry, fields, args, join, slow, slowOut, -, hargs, -, hjmp, -, htracks,
      hcounted, hlogical, -⟩ :=
    Exec.resetSwitch_lockstep_reuse (byteOrder := byteOrder) (fuel := 2) (sw := releaseSwitch)
      (rsw := flagSwitch) (object := sharedOldCell)
      (logicalJoins := joins) (logicalPrimitives := primitives)
      hcheck rfl rfl hentry sharedTaggedCell_tracks taggedCell_children
      taggedCell_belowNext.heap (releaseCode_shared primitives joins)
      (releaseCode_logical_exec primitives joins) rfl rfl rfl (by decide) (by decide)
      (entryOrigins_of_all horigins) rfl rfl hunique rfl rfl rfl rfl hallocFresh
  exact ⟨final, fields, args, _, slow, slowOut, hargs, hjmp, htracks, hcounted, hlogical⟩

/-- `Exec.resetSwitch_lockstep_target` at the join point `j` of `reuseDecl`, with the same
premises as `reuseDecl_shared_reuse` and the target `r`: both runs bind `q` to the allocated
`C[◾]` at 1 and run the body `unreach` of `r`, which the checker accepts from the entry state
`rEntry` of `r` in the witness, and `Tracks` holds for `rEntry` at the two states after the
binding. The entry state of `j` is `Backed` (`joinEntry_backed`), `sharedTaggedCell` has present
children, the allocation `C[◾]` reads no variable and no record of `rEntry` is borrowed, so
`rEntry` is `Backed` at the two states after the binding as well, and the counted one has present
children. -/
theorem reuseDecl_shared_target {byteOrder : ByteOrder} (primitives : Runtime.Primitives)
    (joins : JoinEnv) :
    ∃ (final : Runtime.State) (fields : List Runtime.Value) (rEntry : Source.Ownership.State)
      (rOut : Out),
      reuseDeclCtx.entries.lookup (uniqFVarId 50) = some rEntry ∧
      checkCodeWithFuel 3 reuseDeclCtx rEntry (.unreach obj) = .ok rOut ∧
      Tracks byteOrder rEntry [.heap 0] []
        (((taggedLogicalEntry.allocateConstructor ReuseCheck.oldCtor fields).1.write
          (uniqFVarId 52) (.heap final.next)).write (uniqFVarId 51) (.heap final.next))
        (((((final.write tokenId .erased).write flagId (.scalar (.uint8 1))).allocateConstructor
          ReuseCheck.oldCtor fields).1.write (uniqFVarId 52) (.heap final.next)).write
          (uniqFVarId 51) (.heap final.next)) ∧
      Exec (Runtime.model primitives.withConcreteReferenceEffects)
        ((joins.insert reuseJoin).insert targetJoin)
        (((((final.write tokenId .erased).write flagId (.scalar (.uint8 1))).allocateConstructor
          ReuseCheck.oldCtor fields).1.write (uniqFVarId 52) (.heap final.next)).write
          (uniqFVarId 51) (.heap final.next)) (.unreach obj) (.unreachable sharedTaggedStored) ∧
      Exec (logicalModel primitives) ((joins.insert reuseJoin).insert targetJoin)
        (((taggedLogicalEntry.allocateConstructor ReuseCheck.oldCtor fields).1.write
          (uniqFVarId 52) (.heap final.next)).write (uniqFVarId 51) (.heap final.next))
        (.unreach obj) (.unreachable taggedLogicalStored) ∧
      Backed rEntry [.heap 0]
        (((taggedLogicalEntry.allocateConstructor ReuseCheck.oldCtor fields).1.write
          (uniqFVarId 52) (.heap final.next)).write (uniqFVarId 51) (.heap final.next))
        (((((final.write tokenId .erased).write flagId (.scalar (.uint8 1))).allocateConstructor
          ReuseCheck.oldCtor fields).1.write (uniqFVarId 52) (.heap final.next)).write
          (uniqFVarId 51) (.heap final.next)) ∧
      ChildrenPresent
        (((((final.write tokenId .erased).write flagId (.scalar (.uint8 1))).allocateConstructor
          ReuseCheck.oldCtor fields).1.write (uniqFVarId 52) (.heap final.next)).write
          (uniqFVarId 51) (.heap final.next)) := by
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
  have hnames : (reuseDeclCtx.entries.lookup joinId).map (fun entry =>
      (entry.map (·.1)).all fun x => x.name != (uniqFVarId 52).name) = some true := by
    decide +kernel
  rw [hentry] at hnames
  have hallocFresh : ∀ x ∈ entry.map (·.1), x.name ≠ (uniqFVarId 52).name := by
    intro x hx
    have h := List.all_eq_true.mp (Option.some.inj hnames) x hx
    simpa using h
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
        entryBackers ⟨targetJoin.params.toList, entry.map (·.1), rEntry⟩) = some (some true) := by
    decide +kernel
  rw [hentry, hrEntry] at hbackers
  obtain ⟨final, fields, param, rOut, hparams, hcheckR, htracks, hcounted, hlogical, -,
      hbackedR, -⟩ :=
    Exec.resetSwitch_lockstep_target (byteOrder := byteOrder) (fuel := 2) (sw := releaseSwitch)
      (rsw := flagSwitch) (object := sharedOldCell)
      (logicalJoins := joins) (logicalPrimitives := primitives)
      hcheck rfl rfl hentry sharedTaggedCell_tracks taggedCell_children
      taggedCell_belowNext.heap (releaseCode_shared primitives joins)
      (releaseCode_logical_exec primitives joins) rfl rfl rfl (by decide) (by decide)
      (entryOrigins_of_all horigins) rfl rfl hunique rfl rfl rfl rfl hallocFresh rfl hrEntry
      (by decide) hrfresh (entryOrigins_of_all hrorigins)
  have hparams : [targetParam] = [param] := hparams
  obtain ⟨rfl, -⟩ := List.cons.inj hparams
  obtain ⟨hbackedR, hchildrenR⟩ := hbackedR (joinEntry_backed hentry _ _)
    sharedTaggedCell_children (fun x hx => by simp [flagSwitch] at hx)
    (Option.some.inj (Option.some.inj hbackers))
  exact ⟨final, fields, rEntry, rOut, hrEntry, hcheckR, htracks, hcounted, hlogical, hbackedR,
    hchildrenR⟩

/-- `Exec.ghostOfLogical` on the logical run of `jmp r a` of `reuseDecl_shared_reuse`, under the
join points `j` and `r` alone: no `let` of their bodies is an `isShared`, so that run is a run of
`ghostRC (Runtime.model primitives)` to the same state. -/
theorem reuseDecl_shared_ghost (primitives : Runtime.Primitives) :
    ∃ (final : Runtime.State) (fields : List Runtime.Value) (args : Array (Arg .impure)),
      args.toList = [.fvar (uniqFVarId 52)] ∧
      Exec (Source.ghostRC (Runtime.model primitives))
        ((JoinEnv.empty.insert reuseJoin).insert targetJoin)
        ((taggedLogicalEntry.allocateConstructor ReuseCheck.oldCtor fields).1.write
          (uniqFVarId 52) (.heap final.next))
        (.jmp (uniqFVarId 50) args) (.unreachable taggedLogicalStored) := by
  obtain ⟨final, fields, args, -, -, -, hargs, -, -, -, hlogical⟩ :=
    reuseDecl_shared_reuse (byteOrder := .little) primitives JoinEnv.empty
  refine ⟨final, fields, args, hargs, Exec.ghostOfLogical hlogical trivial ?_⟩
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

/-- `Exec.resetSwitch_shared_lift_logical` at the join point `j` of `reuseDecl`, under `j` alone,
with the `FinalTree` `unreachable` as the body of `r` and no counted run of the switch: the count 2
of cell 0 is not exclusive and `sharedTaggedCell` has present children
(`sharedTaggedCell_children`), so the logical run of the code after the `resetjp` lifts to a
counted run of it from `sharedTaggedCell`. The second
conjunct of the lift gives that the entry state of `r` is `Backed` and that the counted entry state
has present children, from `ctorChecked_backed`, `sharedTaggedCell_children`, the allocation `C[◾]`,
which reads no variable, and the backers of the entry state of `r`. The entry state of `r` keeps the
flag `f` of the reset switch without its token, so it has `NoSwitch` (computed by the kernel). This
is one example; `Exec.resetSwitch_shared_lift_logical` is the statement for every program. -/
theorem reuseDecl_shared_lift (primitives : Runtime.Primitives) :
    ∃ resultC, Exec (Runtime.model primitives.withConcreteReferenceEffects)
      (JoinEnv.empty.insert reuseJoin) sharedTaggedCell releaseCode resultC ∧
      LiftedOwned true [.heap 0]
        (ExecResult.ghostOfLogical (primitives := primitives)
          (.unreachable taggedLogicalStored)) resultC := by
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
  have hnames : (reuseDeclCtx.entries.lookup joinId).map (fun entry =>
      (entry.map (·.1)).all fun x => x.name != (uniqFVarId 52).name) = some true := by
    decide +kernel
  rw [hentry] at hnames
  have hallocFresh : ∀ x ∈ entry.map (·.1), x.name ≠ (uniqFVarId 52).name := by
    intro x hx
    have h := List.all_eq_true.mp (Option.some.inj hnames) x hx
    simpa using h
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
  have hbackers : (reuseDeclCtx.entries.lookup joinId).map (fun entry =>
      (reuseDeclCtx.entries.lookup (uniqFVarId 50)).map fun rEntry =>
        entryBackers ⟨targetJoin.params.toList, entry.map (·.1), rEntry⟩) = some (some true) := by
    decide +kernel
  rw [hentry, hrEntry] at hbackers
  have hswitch : (reuseDeclCtx.entries.lookup (uniqFVarId 50)).map (fun rEntry =>
      rEntry.all fun pair => !(pair.2.kind == .flag) || (State.tokenOf? rEntry pair.1).isNone) =
      some true := by
    decide +kernel
  rw [hrEntry] at hswitch
  have hnoSwitch : NoSwitch rEntry := fun pair hpair hflag => by
    have h := List.all_eq_true.mp (Option.some.inj hswitch) pair hpair
    simpa [hflag] using h
  obtain ⟨final, fields, param, hparams, hlift, hbackedR⟩ :=
    Exec.resetSwitch_shared_lift_logical (primitives := primitives) (fuel := 2)
      (sw := releaseSwitch) (rsw := flagSwitch) (object := sharedOldCell)
      (logicalPrimitives := primitives)
      (signs := fun _ => none) (names := rEntry.map (·.1.name)) (vars := [])
      (jumps := fun _ _ _ => True)
      hcheck rfl rfl hentry sharedTaggedCell_tracks taggedCell_children
      taggedCell_belowNext.heap (releaseCode_logical_exec primitives JoinEnv.empty) rfl rfl rfl
      sharedTaggedCell_children (by decide) (by decide)
      (entryOrigins_of_all horigins) rfl rfl
      hunique rfl rfl rfl rfl hallocFresh rfl hrEntry
      (by decide) hrfresh (entryOrigins_of_all hrorigins)
      (.final (.unreach [] obj) (by simp)) (fun _ _ h => by cases h) trivial trivial hjoins
  have hparams : [targetParam] = [param] := hparams
  obtain ⟨rfl, -⟩ := List.cons.inj hparams
  obtain ⟨hbacked, hchildren⟩ := hbackedR (ctorChecked_backed _ _ _) sharedTaggedCell_children
    (fun x hx => by simp [flagSwitch] at hx) (Option.some.inj (Option.some.inj hbackers))
  exact hlift hbacked hchildren trivial (fun entry h => List.mem_map.mpr ⟨entry, h, rfl⟩)
    hnoSwitch (fun _ h => by cases h) (fun _ h => by cases h)

end Shared

section Fast

open CertiLeanTest.Ownership.Invariant (outerCell twoCell twoCell_entry twoCell_children)

/-- `Exec.resetSwitch_fast_steps` at the switch of `releaseCode` from `ctorChecked` on `twoCell`,
where `p` reads `.heap 0`, cell 0 holds `outerCell` (count 1, the field `.heap 1`) and cell 1 an
object with count 1 and no fields: the fast arm releases the field `.heap 1`, whose decrement
frees cell 1, with no counted run of the switch. -/
theorem releaseCode_fast_steps (primitives : Runtime.Primitives) (joins : JoinEnv) :
    ∃ final : Runtime.State,
      Decrements [.heap 1] (twoCell.write checkId (.scalar (.uint8 0))) final ∧
      ∃ atJump : Runtime.State,
        { atJump with locals := (twoCell.write checkId (.scalar (.uint8 0))).locals } = final ∧
        ∀ {atEntry : Runtime.State}
          {result : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)},
          bindParams (Runtime.model primitives.withConcreteReferenceEffects)
            reuseJoin.params.toList [.heap 0, .scalar (.uint8 0)] atJump = some atEntry →
          Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert reuseJoin)
            atEntry reuseJoin.value result →
          Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert reuseJoin)
            twoCell releaseCode result := by
  obtain ⟨out, _, hcheck, -⟩ := reuseDecl_join
  have hswitch : resetSwitchOf? 4 reuseJoin releaseCode = some releaseSwitch := rfl
  obtain ⟨_, -, -, -, -, hreset⟩ := checkCodeWithFuel_resetJoin_entry hswitch rfl hcheck
  have htokens : tokensOf twoCell ctorChecked ++ [] = [.heap 0] := by
    simp [ctorChecked, tokensOf, varTokens, twoCell, State.read,
      CertiLean.Source.Ownership.Kind.tokens]
  obtain ⟨final, hdecrements, atJump, hfinal, -, hrun⟩ :=
    Exec.resetSwitch_fast_steps (primitives := primitives) (joins := joins) (cell := 0)
      (object := outerCell) (kept := []) (dropped := [.heap 1]) (objectFields := [.heap 1])
      (usizeFields := []) (scalarBytes := []) hswitch
      (Holds.of_entry (htokens ▸ twoCell_entry) (by simp [ctorChecked])) twoCell_children hreset
      (by simp [releaseSwitch, twoCell, State.read]) rfl rfl rfl
      (by simp [releaseSwitch]) (List.Perm.refl _)
  exact ⟨final, hdecrements, atJump, hfinal, hrun⟩

end Fast

section Logical

/-- `Exec.resetSwitch_mixed_reuse_logical` at the join point `j` of `reuseDecl` from
`ctorChecked` on `taggedCell`, with the logical run `releaseCode_logical_exec` and no counted
run: the counted stores into cell 0, the logical allocation of `C[◾]` at 1, the two states at the
entry of `r` related outside `reuseDead` with cell 0 renamed to 1, and the counted run of
`releaseCode` from `taggedCell` that reaches `unreach` there, built from the run of the body of
`r`. The allocation `C[◾]` has no variable argument, so the premise that the variable arguments
hold objects holds with no case. -/
theorem reuseDecl_reuse_logical {byteOrder : ByteOrder} (primitives : Runtime.Primitives)
    (joins : JoinEnv) :
    ∃ (atJump stored stored' : Runtime.State) (allocated : HeapObject),
      CellStores 0 ((atJump.write tokenId (.heap 0)).write flagId (.scalar (.uint8 0))) stored ∧
      Allocation reuseDead taggedLogicalEntry stored' allocated ∧
      Exec (logicalModel primitives) ((joins.insert reuseJoin).insert targetJoin)
        (stored'.write (uniqFVarId 51) (.heap 1)) (.unreach obj)
        (.unreachable taggedLogicalStored) ∧
      RelRenamedOutside (reuseRename 0 1) reuseDead (stored'.write (uniqFVarId 51) (.heap 1))
        (stored.write (uniqFVarId 51) (.heap 0)) ∧
      Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert reuseJoin)
        taggedCell releaseCode (.unreachable (stored.write (uniqFVarId 51) (.heap 0))) := by
  obtain ⟨out, entry, hcheck, hentry, horigins, hunique⟩ := reuseDecl_join
  obtain ⟨atJump, stored, stored', allocated, target, r, -, hstores, halloc, htarget, hparams,
      hlogicalBody, hrel, hrun, -⟩ :=
    Exec.resetSwitch_mixed_reuse_logical (byteOrder := byteOrder) (fuel := 2)
      (sw := releaseSwitch) (rsw := flagSwitch) (object := ReuseBody.oldCell) (kept := [])
      (dropped := [.tagged 0]) (logicalJoins := joins) (logicalPrimitives := primitives)
      (primitives := primitives) (joins := joins)
      hcheck rfl rfl hentry taggedCell_tracks taggedCell_children taggedCell_belowNext
      (releaseCode_logical_exec primitives joins) rfl rfl rfl rfl rfl (List.Perm.refl _)
      (by decide) (by decide) (entryOrigins_of_all horigins) rfl rfl hunique rfl rfl ⟨rfl, rfl⟩
      rfl (fun y hy => by simp [flagSwitch] at hy) (fun y hy => by simp [flagSwitch] at hy) rfl
  have htarget' : target = targetJoin := (Option.some.inj htarget).symm
  subst htarget'
  have hr : r = targetParam := by
    have h : [targetParam] = [r] := hparams
    simpa using h.symm
  subst hr
  exact ⟨atJump, stored, stored', allocated, hstores, halloc, hlogicalBody, hrel,
    hrun .unreachable⟩

end Logical

end CertiLeanTest.Ownership.ResetReuse
