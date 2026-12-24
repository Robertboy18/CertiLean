/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Ownership.ResetDeleteLift
import CertiLeanTest.Ownership.JoinTree
import CertiLeanTest.Ownership.ResetMasked

/-!
# The lift after the `del` of the token at the fast entry of `maskCode`

`maskCode_fast_delete_lift` applies `Exec.resetSwitch_mixed_delete_lift_entry` at the switch
`maskSwitch` of `maskCode` from `maskChecked` with no frame on `maskOneState`, where cell 0 holds
`maskOne` with count 1. The counted run takes the fast arm, which releases the tagged field 1 and
changes no state, and the body of `j` is `del t; return y`. The logical run of `return y` from the
entry state `maskOneEntry` of the slow arm returns `.heap 1`, and it lifts to a counted run of
`return y` from `maskOneEntry` without cell 0. `maskCode_delete_lift_logical` applies
`Exec.resetSwitch_mixed_delete_lift_logical` there: the counted run of
`jp j (t f) := del t; return y; maskCode` from `maskOneState` returns a result that agrees on every
local but `f t c u` with one to which the logical result lifts. The last example instantiates it at
the closed model of a program `P` over the modeled externs, whose let primitives observe agreeing
states (`Primitives.LetObservation.closeCalls`), so that no premise is left.

`Exec.resetSwitch_shared_delete_lift_logical` and `Exec.resetSwitch_delete_lift_logical` are the
lifts of such a `resetjp` at every count that is not exclusive and at every count, for every
program that the checker accepts, when `body` is a `FinalTree` without jumps. They are the
corollaries at a `FinalTree` body (`LogicalBodyLifts.of_finalTree`) of
`Exec.resetSwitch_shared_delete_lift_of_body` and `Exec.resetSwitch_delete_lift_of_body`, which
hold for every body that lifts. `maskCode_shared_delete_lift_logical` applies the first at
`maskState`, where cell 0 holds `maskOuter` with count 2: both runs take the slow arm, and the
logical return of `.heap 1` from `maskEntry` lifts to the counted run of the same code from
`maskState`. `maskCode_delete_lift_counts` applies the second, the lift at every count, at both
states. These are examples; the theorems are the statements for every program that the checker
accepts.

`retJump_bodyLifts` applies `LogicalBodyLifts.of_finalTree` with jumps (`jumping = true`), the
premise on the body after `del t` in the theorems above, at the body `jmp k p` from `ownedP` under
the join point `k (q) := return q`, for every frame and logical state. `retJump_jumpsReady` gives
its `JumpsReady true` by `JumpsReady.joinPoint`, with the facts of `k` with owned results
(`JoinLiftsOwned`) from `FinalTree.bodyLiftsOwned`. `retJump_body_liftedOwned` applies it to the
logical run from `oneCell`, which returns `.heap 0`. `letErased_bodyLifts` applies
`LogicalBodyLifts.letScalar` at the body `let x : UInt8 := ◾; return p` from `ownedP`, for every
frame and logical state.
-/

namespace CertiLeanTest.Ownership.ResetDeleteLift

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.Runtime CertiLean.Source.Ownership
open CertiLean.Source.Ownership.Invariant
open CertiLeanTest.Ownership CertiLeanTest.Ownership.ReuseRun
open CertiLeanTest.Ownership.ResetEntry CertiLeanTest.Ownership.ResetMasked

/-- The witness's entry state of `j` has a record `var` of the token `t`, and with `t` owned with
no tokens no record holds a token of the flag `f` (`NoSwitch`, computed by the kernel). -/
theorem maskJoin_token : ∃ (entry : Source.Ownership.Entry) (var : Var),
    maskCtx.entries.lookup joinId = some entry ∧
    EntryOrigins ⟨maskJoin.params.toList, maskChecked.map (·.1), entry⟩ ∧
    entry.get? tokenId = some var ∧ NoSwitch (entry.set tokenId { var with kind := .owned 0 }) := by
  obtain ⟨entry, hentry, horigins⟩ := maskJoin_entry
  have hsome : (entry.get? tokenId).isSome = true := by
    have : (maskCtx.entries.lookup joinId).map (fun entry => (entry.get? tokenId).isSome) =
        some true := by
      decide +kernel
    rw [hentry] at this
    exact Option.some.inj this
  obtain ⟨var, hget⟩ := Option.isSome_iff_exists.mp hsome
  have hswitch : (maskCtx.entries.lookup joinId).map (fun entry => (entry.get? tokenId).map
      fun var => (entry.set tokenId { var with kind := .owned 0 }).all fun pair =>
        !(pair.2.kind == .flag) ||
          (State.tokenOf? (entry.set tokenId { var with kind := .owned 0 }) pair.1).isNone) =
      some (some true) := by
    decide +kernel
  rw [hentry] at hswitch
  simp only [Option.map_some, hget] at hswitch
  exact ⟨entry, var, hentry, horigins, hget, fun pair hpair hflag => by
    have h := List.all_eq_true.mp (Option.some.inj (Option.some.inj hswitch)) pair hpair
    simpa [hflag] using h⟩

/-- No `let` of the body of `j` is an `isShared`. -/
theorem maskJoin_noShared : ∀ ⦃fvarId : FVarId⦄ ⦃decl : FunDecl .impure⦄,
    (JoinEnv.empty.insert maskJoin) fvarId = some decl →
    LetsHold (fun decl => ∀ x, decl.value ≠ .isShared x) decl.value := by
  intro fvarId decl hlookup
  simp only [JoinEnv.insert, JoinEnv.empty] at hlookup
  split at hlookup
  · cases hlookup
    exact trivial
  · cases hlookup

/-- `Exec.resetSwitch_mixed_delete_lift_entry` at `maskSwitch` from `maskChecked` with no frame on
`maskOneState`, under `j` alone: the `FinalTree` after `del t` is `return y` with no pending
variables, and the checker accepts it from the witness's entry state of `j` with `t` owned with no
tokens (`maskJoin_token`). The logical return of `.heap 1` from `maskOneEntry` lifts to a counted
run of `return y` from `maskOneEntry` without cell 0, which returns `.heap 1` with the token `y`
holds. -/
theorem maskCode_fast_delete_lift (primitives : Runtime.Primitives) :
    ∃ resultC, Exec (Runtime.model primitives.withConcreteReferenceEffects)
      (JoinEnv.empty.insert maskJoin) (maskOneEntry.eraseObject 0) (.return maskId) resultC ∧
      LiftedOwned true []
        (ExecResult.ghostOfLogical (primitives := primitives)
          (.returned (.heap 1) maskOneEntry)) resultC := by
  obtain ⟨out, hcheck⟩ := maskCode_checked
  obtain ⟨entry, var, hentry, horigins, hget, hnoSwitch⟩ := maskJoin_token
  have hbody : (maskCtx.entries.lookup joinId).map (fun entry => (entry.get? tokenId).map
      fun var => (checkCodeWithFuel 4 maskCtx (entry.set tokenId { var with kind := .owned 0 })
        (.return maskId)).toBool) = some (some true) := by
    decide +kernel
  rw [hentry] at hbody
  simp only [Option.map_some, hget] at hbody
  obtain ⟨outBody, hcheckBody⟩ : ∃ outBody, checkCodeWithFuel 4 maskCtx
      (entry.set tokenId { var with kind := .owned 0 }) (.return maskId) = .ok outBody := by
    cases h : checkCodeWithFuel 4 maskCtx (entry.set tokenId { var with kind := .owned 0 })
        (.return maskId) with
    | ok outBody => exact ⟨outBody, rfl⟩
    | error r =>
      rw [h] at hbody
      cases hbody
  exact Exec.resetSwitch_mixed_delete_lift_entry (primitives := primitives)
    (logicalPrimitives := primitives) (fuel := 4) (cell := 0) (object := maskOne)
    (dropped := [.tagged 0]) (kept := [.heap 1]) (final := maskOneState)
    (signs := fun _ => none) (names := (entry.set tokenId { var with kind := .owned 0 }).map
      (·.1.name)) (vars := []) (jumps := fun _ _ _ => True)
    hcheck rfl maskSwitch_eq hentry maskOneState_tracks maskOneState_children maskOneState_backed
    rfl rfl rfl rfl rfl (List.Perm.swap _ _ []) (.cons (.taggedChecked 0 1 rfl _) (.nil _))
    (fun z hz => by
      simp only [maskSwitch, List.mem_cons, List.not_mem_nil, or_false] at hz
      subst hz
      rfl)
    (List.Pairwise.of_map (S := fun a b : Name => a ≠ b) FVarId.name
      (fun _ _ h heq => h (congrArg FVarId.name heq)) (by decide))
    (by decide) (by decide) horigins hget hcheckBody
    ((Exec.return_iff _ _ _ _ _).mpr ⟨.heap 1, rfl, rfl⟩)
    (.final (.return [] maskId) (fun _ h => by cases h)) (fun _ _ h => by cases h) trivial trivial
    maskJoin_noShared trivial (fun pair h => List.mem_map.mpr ⟨pair, h, rfl⟩) hnoSwitch
    (fun _ h => by cases h) (fun _ h => by cases h)

/-- `Exec.resetSwitch_mixed_delete_lift_logical` at `maskSwitch` from `maskChecked` with no frame
on `maskOneState`, under no join point, for let primitives that observe agreeing states: the
counted run of `jp j (t f) := del t; return y; maskCode` from `maskOneState` takes the fast arm,
frees cell 0 and returns, and the logical return of `.heap 1` from `maskOneEntry` lifts to a result
that agrees with the counted one on every local but `f t c u`. `return y` reads only `y`. -/
theorem maskCode_delete_lift_logical (primitives : Runtime.Primitives)
    (hlets : primitives.LetObservation) :
    ∃ resultM resultC : ExecResult (Runtime.model primitives.withConcreteReferenceEffects),
      Exec (Runtime.model primitives.withConcreteReferenceEffects) JoinEnv.empty maskOneState
        (.jp maskJoin maskCode) resultC ∧
      LiftedOwned true []
        (ExecResult.ghostOfLogical (primitives := primitives)
          (.returned (.heap 1) maskOneEntry)) resultM ∧
      ExecResult.AgreesOn (fun y => y.name ∉ [flagId.name, tokenId.name, checkId.name,
        dropId.name]) resultM resultC := by
  obtain ⟨out, hcheck⟩ := maskCode_checked
  obtain ⟨entry, var, hentry, horigins, hget, hnoSwitch⟩ := maskJoin_token
  exact Exec.resetSwitch_mixed_delete_lift_logical (primitives := primitives)
    (logicalPrimitives := primitives) (fuel := 3) (cell := 0) (object := maskOne)
    (dropped := [.tagged 0]) (kept := [.heap 1])
    (signs := fun _ => none) (names := (entry.set tokenId { var with kind := .owned 0 }).map
      (·.1.name)) (vars := []) (jumps := fun _ _ _ => True)
    hlets hcheck rfl maskSwitch_eq hentry maskOneState_tracks maskOneState_children
    maskOneState_backed
    (maskCode_logical_of primitives JoinEnv.empty (object := maskOne) rfl rfl rfl)
    rfl rfl rfl rfl rfl (List.Perm.swap _ _ [])
    (List.Pairwise.of_map (S := fun a b : Name => a ≠ b) FVarId.name
      (fun _ _ h heq => h (congrArg FVarId.name heq)) (by decide))
    (by decide) (by decide) horigins rfl hget
    (.final (.return [] maskId) (fun _ h => by cases h)) (fun _ _ h => by cases h) trivial trivial
    maskJoin_noShared trivial (fun pair h => List.mem_map.mpr ⟨pair, h, rfl⟩) hnoSwitch
    (fun _ h => by cases h) (fun _ h => by cases h) (.return (by decide))

example (P : List (Decl .impure)) :=
  maskCode_delete_lift_logical _ (Source.Model.prims_letObservation.closeCalls P)

/-- `Backed` for `maskChecked` with the frame `[.heap 0]` on `maskState`: `y` reads `.heap 1`, the
field 0 of cell 0, which `p` reads, and `p` is owned. -/
theorem maskState_backed : Backed maskChecked [.heap 0] maskState maskState := by
  intro entry hmem value hread
  simp only [maskChecked, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · obtain rfl : value = .heap 1 :=
      Option.some.inj (hread.symm.trans (rfl : maskState.read maskId = some (.heap 1)))
    have hkey : uniqFVarId 1 ∈ maskChecked.map (·.1) := by
      rw [show maskChecked.map (·.1) = [maskId, uniqFVarId 1] from rfl]
      exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    refine .inr ⟨uniqFVarId 1, List.mem_cons_self .., hkey, .heap 0, rfl,
      .child .refl (by decide) fun object hobject => ?_⟩
    obtain rfl : object = maskOuter :=
      Option.some.inj (hobject.symm.trans (rfl : maskState.heap 0 = some maskOuter))
    exact ⟨[.heap 1, .tagged 0], rfl, List.mem_cons_self ..⟩
  · trivial

/-- **The `resetjp` whose body deletes the token, at every count that is not exclusive, as one
counted run, for every program that the checker accepts.** Both runs take the slow arm of the
`isShared` switch and enter `decl` with `t` bound to `◾`, so `del t` changes neither state. When
`body` is a `FinalTree` without jumps, the logical run of `next` from `logical` lifts to a counted
run of `jp decl next` from `counted` (`LiftedOwned`), with no counted run assumed. The steps of the
slow arm exist (`Exec.resetSwitch_slow_steps`, at the masked variables bound by the logical run and
read as present values by `Tracks.resetMasked_present`); `Exec.resetSwitch_entry_of_steps` gives
`Tracks`, `Backed` and present children at the entry of `decl` and the way back to `next`;
`Holds.set`, `Values.setKind` and `Backed.set` carry them over `t` owned with no tokens, and
`Tracks.lift_finalTree` builds the counted run of `body`. It is
`Exec.resetSwitch_shared_delete_lift_of_body`, for every body that lifts, at a `FinalTree` body
(`LogicalBodyLifts.of_finalTree`). The
premises are those of `Exec.resetSwitch_mixed_delete_lift_logical` without the facts of count 1
(the object fields, the count, the let observation and `ReadsIn`), plus `hshared`. -/
theorem Exec.resetSwitch_shared_delete_lift_logical
    {primitives logicalPrimitives : Runtime.Primitives} {joins : JoinEnv} {fuel : Nat}
    {decl : FunDecl .impure} {next body : Code .impure} {sw : ResetSwitch}
    {logical counted : Runtime.State}
    {logicalResult : ExecResult (logicalModel logicalPrimitives)}
    {frame : List Value} {cell : Address} {object : HeapObject}
    {ctx : Ctx} {checked : Source.Ownership.State} {out : Out}
    {entry : Source.Ownership.Entry} {var : Var}
    {signs : Name → Option (List Bool)} {names : List Name} {vars : List FVarId}
    {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop}
    (hcheck : checkCodeWithFuel (fuel + 2) ctx checked (.jp decl next) = .ok out)
    (hsearch : ctx.search = false) (hswitch : resetSwitchOf? (fuel + 1) decl next = some sw)
    (hentry : ctx.entries.lookup decl.fvarId = some entry)
    (htracks : Tracks logicalPrimitives.byteOrder checked frame [] logical counted)
    (hchildren : ChildrenPresent counted) (hbacked : Backed checked frame logical counted)
    (hlogical : Exec (logicalModel logicalPrimitives) (joins.insert decl) logical next
      logicalResult)
    (hx : counted.read sw.origin = some (.heap cell)) (hlookup : counted.heap cell = some object)
    (hshared : object.header.references.isExclusive = false)
    (hnodup : (decl.params.toList.map (·.fvarId.name)).Nodup)
    (hfresh : ∀ x ∈ checked.map (·.1), ∀ param ∈ decl.params.toList,
      x.name ≠ param.fvarId.name)
    (horigins : EntryOrigins ⟨decl.params.toList, checked.map (·.1), entry⟩)
    (hvalue : decl.value = .del sw.token body) (hget : entry.get? sw.token = some var)
    (htree : FinalTree logicalPrimitives primitives signs (fun _ => []) false names vars body)
    (hsigns : ∀ function flags, signs function = some flags → signature ctx function = some flags)
    (htyped : LetsHold LetTyped body)
    (hnoShared : LetsHold (fun decl => ∀ x, decl.value ≠ .isShared x) body)
    (hjoinsNoShared : ∀ ⦃fvarId : FVarId⦄ ⦃decl' : FunDecl .impure⦄,
      (joins.insert decl) fvarId = some decl' →
      LetsHold (fun decl => ∀ x, decl.value ≠ .isShared x) decl'.value)
    (hfit : CasesFit (Source.ghostRC (Runtime.model logicalPrimitives)) AltValue jumps
      (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
        (.scalar (.uint8 1))) body)
    (hnames : ∀ pair ∈ entry.set sw.token { var with kind := .owned 0 }, pair.1.name ∈ names)
    (hnoSwitch : NoSwitch (entry.set sw.token { var with kind := .owned 0 }))
    (htakes : ∀ x ∈ vars,
      takesTokenAt (entry.set sw.token { var with kind := .owned 0 }) x = true)
    (hvars : ∀ x ∈ vars, ∃ value,
      (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
        (.scalar (.uint8 1))).read x = some value ∧ value.IsObject ∧ ∀ payload,
        value = .tagged payload →
          ((entry.set sw.token { var with kind := .owned 0 }).get? x).any (!·.definite)) :
    ∃ resultC, Exec (Runtime.model primitives.withConcreteReferenceEffects) joins counted
        (.jp decl next) resultC ∧
      LiftedOwned true frame logicalResult.ghostOfLogical resultC := by
  obtain ⟨_, hcheckBody⟩ := checkCodeWithFuel_resetJoin_delete hcheck hsearch hswitch hentry
    hvalue hget
  exact Exec.resetSwitch_shared_delete_lift_of_body hcheck hsearch hswitch hentry htracks hchildren
    hbacked hlogical hx hlookup hshared hnodup hfresh horigins hvalue hget
    (LogicalBodyLifts.of_finalTree (objects := fun _ => []) (grows := false) htree hsigns
      (fun _ _ _ _ => ctorsAt_nil _ _) (fun h => Bool.noConfusion h) htyped hnoShared
      hjoinsNoShared hfit hcheckBody hnames hnoSwitch htakes hvars)

/-- **The `resetjp` whose body deletes the token, at every count, as one counted run, for every
program that the checker accepts.** When `body` is a `FinalTree` without jumps that reads no name
of the switch, the logical run of `next` from `logical` lifts to a result that agrees with the
result of one counted run of `jp decl next` from `counted` on every local but the names of the
switch, with no counted run assumed. At count 1 (`RefCount.eq_of_isExclusive`) this is
`Exec.resetSwitch_mixed_delete_lift_logical`; at every other count it is
`Exec.resetSwitch_shared_delete_lift_logical`, whose lifted result is the counted one. The object
at `x` is a constructor whose fields at the released indices are `dropped` (`hpayload`,
`hdropped`, `hfields`), which the fast arm reads at count 1. The premises are those of
`Exec.resetSwitch_mixed_delete_lift_logical` without the count and without the distinct keys of
`checked`, which `Tracks` gives. It is `Exec.resetSwitch_delete_lift_of_body` with
`LogicalBodyLifts.of_finalTree`. -/
theorem Exec.resetSwitch_delete_lift_logical
    {primitives logicalPrimitives : Runtime.Primitives} {joins : JoinEnv} {fuel : Nat}
    {decl : FunDecl .impure} {next body : Code .impure} {sw : ResetSwitch}
    {logical counted : Runtime.State}
    {logicalResult : ExecResult (logicalModel logicalPrimitives)}
    {frame kept dropped : List Value} {cell : Address} {object : HeapObject}
    {objectFields : List Value} {usizeFields : List UInt64} {scalarBytes : List UInt8}
    {ctx : Ctx} {checked : Source.Ownership.State} {out : Out}
    {entry : Source.Ownership.Entry} {var : Var}
    {signs : Name → Option (List Bool)} {names : List Name} {vars : List FVarId}
    {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop}
    (hlets : primitives.LetObservation)
    (hcheck : checkCodeWithFuel (fuel + 2) ctx checked (.jp decl next) = .ok out)
    (hsearch : ctx.search = false) (hswitch : resetSwitchOf? (fuel + 1) decl next = some sw)
    (hentry : ctx.entries.lookup decl.fvarId = some entry)
    (htracks : Tracks logicalPrimitives.byteOrder checked frame [] logical counted)
    (hchildren : ChildrenPresent counted) (hbacked : Backed checked frame logical counted)
    (hlogical : Exec (logicalModel logicalPrimitives) (joins.insert decl) logical next
      logicalResult)
    (hx : counted.read sw.origin = some (.heap cell)) (hlookup : counted.heap cell = some object)
    (hpayload : object.payload = .constructor objectFields usizeFields scalarBytes)
    (hdropped : sw.released.map (fun p => objectFields[p.2]?) = dropped.map some)
    (hfields : objectFields.Perm (dropped ++ kept))
    (hnodup : (decl.params.toList.map (·.fvarId.name)).Nodup)
    (hfresh : ∀ x ∈ checked.map (·.1), ∀ param ∈ decl.params.toList,
      x.name ≠ param.fvarId.name)
    (horigins : EntryOrigins ⟨decl.params.toList, checked.map (·.1), entry⟩)
    (hvalue : decl.value = .del sw.token body) (hget : entry.get? sw.token = some var)
    (htree : FinalTree logicalPrimitives primitives signs (fun _ => []) false names vars body)
    (hsigns : ∀ function flags, signs function = some flags → signature ctx function = some flags)
    (htyped : LetsHold LetTyped body)
    (hnoShared : LetsHold (fun decl => ∀ x, decl.value ≠ .isShared x) body)
    (hjoinsNoShared : ∀ ⦃fvarId : FVarId⦄ ⦃decl' : FunDecl .impure⦄,
      (joins.insert decl) fvarId = some decl' →
      LetsHold (fun decl => ∀ x, decl.value ≠ .isShared x) decl'.value)
    (hfit : CasesFit (Source.ghostRC (Runtime.model logicalPrimitives)) AltValue jumps
      (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
        (.scalar (.uint8 1))) body)
    (hnames : ∀ pair ∈ entry.set sw.token { var with kind := .owned 0 }, pair.1.name ∈ names)
    (hnoSwitch : NoSwitch (entry.set sw.token { var with kind := .owned 0 }))
    (htakes : ∀ x ∈ vars,
      takesTokenAt (entry.set sw.token { var with kind := .owned 0 }) x = true)
    (hvars : ∀ x ∈ vars, ∃ value,
      (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
        (.scalar (.uint8 1))).read x = some value ∧ value.IsObject ∧ ∀ payload,
        value = .tagged payload →
          ((entry.set sw.token { var with kind := .owned 0 }).get? x).any (!·.definite))
    (hreads : ReadsIn (fun y => y.name ∉ sw.flag.name :: sw.token.name :: sw.check.name ::
      sw.released.map (·.1.name)) (fun _ => False) body) :
    ∃ resultM resultC : ExecResult (Runtime.model primitives.withConcreteReferenceEffects),
      Exec (Runtime.model primitives.withConcreteReferenceEffects) joins counted (.jp decl next)
        resultC ∧
      LiftedOwned true frame logicalResult.ghostOfLogical resultM ∧
      ExecResult.AgreesOn (fun y => y.name ∉ sw.flag.name :: sw.token.name :: sw.check.name ::
        sw.released.map (·.1.name)) resultM resultC := by
  obtain ⟨_, hcheckBody⟩ := checkCodeWithFuel_resetJoin_delete hcheck hsearch hswitch hentry
    hvalue hget
  exact Exec.resetSwitch_delete_lift_of_body hlets hcheck hsearch hswitch hentry htracks hchildren
    hbacked hlogical hx hlookup hpayload hdropped hfields hnodup hfresh horigins hvalue hget
    (LogicalBodyLifts.of_finalTree (objects := fun _ => []) (grows := false) htree hsigns
      (fun _ _ _ _ => ctorsAt_nil _ _) (fun h => Bool.noConfusion h) htyped hnoShared
      hjoinsNoShared hfit hcheckBody hnames hnoSwitch htakes hvars) hreads

/-- `Exec.resetSwitch_shared_delete_lift_logical` at `maskSwitch` from `maskChecked` with the frame
`[.heap 0]` on `maskState`, where cell 0 has count 2, under no join point: with no counted run
assumed, the logical return of `.heap 1` from `maskEntry` lifts to a counted run of
`jp j (t f) := del t; return y; maskCode` from `maskState`, which takes the slow arm. -/
theorem maskCode_shared_delete_lift_logical (primitives : Runtime.Primitives) :
    ∃ resultC, Exec (Runtime.model primitives.withConcreteReferenceEffects) JoinEnv.empty
        maskState (.jp maskJoin maskCode) resultC ∧
      LiftedOwned true [.heap 0]
        (ExecResult.ghostOfLogical (primitives := primitives)
          (.returned (.heap 1) maskEntry)) resultC := by
  obtain ⟨out, hcheck⟩ := maskCode_checked
  obtain ⟨entry, var, hentry, horigins, hget, hnoSwitch⟩ := maskJoin_token
  exact Exec.resetSwitch_shared_delete_lift_logical (primitives := primitives)
    (logicalPrimitives := primitives) (fuel := 3) (cell := 0) (object := maskOuter)
    (signs := fun _ => none) (names := (entry.set tokenId { var with kind := .owned 0 }).map
      (·.1.name)) (vars := []) (jumps := fun _ _ _ => True)
    hcheck rfl maskSwitch_eq hentry maskState_tracks maskState_children maskState_backed
    (maskCode_logical primitives JoinEnv.empty) rfl rfl rfl (by decide) (by decide) horigins rfl
    hget
    (.final (.return [] maskId) (fun _ h => by cases h)) (fun _ _ h => by cases h) trivial trivial
    maskJoin_noShared trivial (fun pair h => List.mem_map.mpr ⟨pair, h, rfl⟩) hnoSwitch
    (fun _ h => by cases h) (fun _ h => by cases h)

/-- The same lift from `Exec.resetSwitch_shared_lift_of_body`, for every body of the `resetjp`
that lifts, at the body `del t; return y`: it lifts by `LogicalBodyLifts.delete_erased`, as `t`
reads `◾` at the entry state, and `return y` lifts by `LogicalBodyLifts.of_finalTree`. -/
example (primitives : Runtime.Primitives) :
    ∃ resultC, Exec (Runtime.model primitives.withConcreteReferenceEffects) JoinEnv.empty
        maskState (.jp maskJoin maskCode) resultC ∧
      LiftedOwned true [.heap 0]
        (ExecResult.ghostOfLogical (primitives := primitives)
          (.returned (.heap 1) maskEntry)) resultC := by
  obtain ⟨out, hcheck⟩ := maskCode_checked
  obtain ⟨entry, var, hentry, horigins, hget, hnoSwitch⟩ := maskJoin_token
  obtain ⟨_, hcheckBody⟩ := checkCodeWithFuel_resetJoin_delete (fuel := 3) hcheck rfl
    maskSwitch_eq hentry rfl hget
  exact Exec.resetSwitch_shared_lift_of_body (primitives := primitives)
    (logicalPrimitives := primitives) (fuel := 4) (cell := 0) (object := maskOuter)
    hcheck rfl maskSwitch_eq hentry maskState_tracks maskState_children maskState_backed
    (maskCode_logical primitives JoinEnv.empty) rfl rfl rfl (by decide) (by decide) horigins
    (LogicalBodyLifts.delete_erased rfl hget
      (LogicalBodyLifts.of_finalTree (objects := fun _ => []) (jumping := false)
        (grows := false) (signs := fun _ => none)
        (names := (entry.set tokenId { var with kind := .owned 0 }).map (·.1.name)) (vars := [])
        (jumps := fun _ _ _ => True)
        (.final (.return [] maskId) (fun _ h => by cases h)) (fun _ _ h => by cases h)
        (fun _ _ _ _ => ctorsAt_nil _ _) (fun h => Bool.noConfusion h) trivial trivial
        maskJoin_noShared trivial hcheckBody (fun pair h => List.mem_map.mpr ⟨pair, h, rfl⟩)
        hnoSwitch (fun _ h => by cases h) (fun _ h => by cases h)))

/-- `Exec.resetSwitch_delete_lift_logical` at `maskSwitch` from `maskChecked`, under no join point,
for let primitives that observe agreeing states, at two counts of cell 0: at `maskOneState` (count
1, no frame), and at `maskState` (count 2, the frame `[.heap 0]`). In both cases the logical
return of `.heap 1` lifts to a result that agrees with the result of a counted run of
`jp j (t f) := del t; return y; maskCode` on every local but `f t c u`. -/
theorem maskCode_delete_lift_counts (primitives : Runtime.Primitives)
    (hlets : primitives.LetObservation) :
    (∃ resultM resultC : ExecResult (Runtime.model primitives.withConcreteReferenceEffects),
      Exec (Runtime.model primitives.withConcreteReferenceEffects) JoinEnv.empty maskOneState
        (.jp maskJoin maskCode) resultC ∧
      LiftedOwned true []
        (ExecResult.ghostOfLogical (primitives := primitives)
          (.returned (.heap 1) maskOneEntry)) resultM ∧
      ExecResult.AgreesOn (fun y => y.name ∉ [flagId.name, tokenId.name, checkId.name,
        dropId.name]) resultM resultC) ∧
    (∃ resultM resultC : ExecResult (Runtime.model primitives.withConcreteReferenceEffects),
      Exec (Runtime.model primitives.withConcreteReferenceEffects) JoinEnv.empty maskState
        (.jp maskJoin maskCode) resultC ∧
      LiftedOwned true [.heap 0]
        (ExecResult.ghostOfLogical (primitives := primitives)
          (.returned (.heap 1) maskEntry)) resultM ∧
      ExecResult.AgreesOn (fun y => y.name ∉ [flagId.name, tokenId.name, checkId.name,
        dropId.name]) resultM resultC) := by
  obtain ⟨out, hcheck⟩ := maskCode_checked
  obtain ⟨entry, var, hentry, horigins, hget, hnoSwitch⟩ := maskJoin_token
  refine ⟨Exec.resetSwitch_delete_lift_logical (primitives := primitives)
    (logicalPrimitives := primitives) (fuel := 3) (cell := 0) (object := maskOne)
    (dropped := [.tagged 0]) (kept := [.heap 1])
    (signs := fun _ => none) (names := (entry.set tokenId { var with kind := .owned 0 }).map
      (·.1.name)) (vars := []) (jumps := fun _ _ _ => True)
    hlets hcheck rfl maskSwitch_eq hentry maskOneState_tracks maskOneState_children
    maskOneState_backed
    (maskCode_logical_of primitives JoinEnv.empty (object := maskOne) rfl rfl rfl)
    rfl rfl rfl rfl (List.Perm.swap _ _ []) (by decide) (by decide) horigins rfl hget
    (.final (.return [] maskId) (fun _ h => by cases h)) (fun _ _ h => by cases h) trivial trivial
    maskJoin_noShared trivial (fun pair h => List.mem_map.mpr ⟨pair, h, rfl⟩) hnoSwitch
    (fun _ h => by cases h) (fun _ h => by cases h) (.return (by decide)),
    Exec.resetSwitch_delete_lift_logical (primitives := primitives)
    (logicalPrimitives := primitives) (fuel := 3) (cell := 0) (object := maskOuter)
    (dropped := [.tagged 0]) (kept := [.heap 1])
    (signs := fun _ => none) (names := (entry.set tokenId { var with kind := .owned 0 }).map
      (·.1.name)) (vars := []) (jumps := fun _ _ _ => True)
    hlets hcheck rfl maskSwitch_eq hentry maskState_tracks maskState_children maskState_backed
    (maskCode_logical primitives JoinEnv.empty)
    rfl rfl rfl rfl (List.Perm.swap _ _ []) (by decide) (by decide) horigins rfl hget
    (.final (.return [] maskId) (fun _ h => by cases h)) (fun _ _ h => by cases h) trivial trivial
    maskJoin_noShared trivial (fun pair h => List.mem_map.mpr ⟨pair, h, rfl⟩) hnoSwitch
    (fun _ h => by cases h) (fun _ h => by cases h) (.return (by decide))⟩

example (P : List (Decl .impure)) :=
  maskCode_delete_lift_counts _ (Source.Model.prims_letObservation.closeCalls P)

section JumpBody

open CertiLeanTest.Ownership.Invariant CertiLeanTest.Ownership.Backed
open CertiLeanTest.Ownership.JumpOwned CertiLeanTest.Ownership.JoinTree

/-- `JumpsReady true` at `jmp k p` from `ownedP`, under the join environment of
`jp k (q) := return q` and its checker context `jumpCtx retCtx`, for every two primitive sets:
`JumpsReady.joinPoint` over the empty context, where the facts of `k` with owned results
(`JoinLiftsOwned`) come from `FinalTree.bodyLiftsOwned` at `return q`. -/
theorem retJump_jumpsReady (primitives primitives' : Runtime.Primitives) :
    JumpsReady true primitives primitives' (fun _ => []) (JoinEnv.empty.insert retJoin)
      (jumpCtx retCtx) [(uniqFVarId 5).name, (uniqFVarId 1).name] ownedP
      (fun _ _ _ => True) := by
  obtain ⟨_, hbody⟩ : ∃ out,
      checkCodeWithFuel 1 retCtx oneJoin.entry (.return (uniqFVarId 5)) = .ok out := ⟨_, rfl⟩
  have hbase : JumpsReady true primitives primitives' (fun _ => []) JoinEnv.empty retCtx
      [(uniqFVarId 5).name, (uniqFVarId 1).name] ownedP (fun _ _ _ => True) :=
    ⟨rfl, fun h => Bool.noConfusion h, fun _ _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩
  exact JumpsReady.joinPoint (owned := true) (primitives := primitives)
    (primitives' := primitives') (objects := fun _ => []) (joins := JoinEnv.empty)
    (ctx := retCtx) (names := [(uniqFVarId 5).name, (uniqFVarId 1).name]) (state := ownedP)
    (jumps := fun _ _ _ => True) (decl := retJoin) (entry := oneJoin.entry) (grows := false)
    hbase
    (fun h => Bool.noConfusion h) (by simp [joinParam, uniqFVarId])
    (by simp [ownedP, joinParam, uniqFVarId])
    (fun _ _ _ => ⟨fun _ _ _ _ x hx => (nomatch hx),
      fun _ _ hmem htype => (joinParam_object hmem htype).elim⟩)
    (fun _ => ⟨⟨rfl, by simp, by simp [oneJoin, uniqFVarId],
        by simp [ownedP, oneJoin, joinParam], by simp [EntryOrigins, oneJoin]⟩,
      by simp [ownedP, oneJoin], rfl, retJoin, rfl, rfl,
      fun _ => FinalTree.bodyLiftsOwned (signs := fun _ => none)
        (names := [(uniqFVarId 5).name, (uniqFVarId 1).name])
        (.final (.return [] _) fun x hx => hx) (fun _ _ h => nomatch h) trivial hbody
        (by simp [oneJoin, uniqFVarId]) (by simp [oneJoin]; exact ⟨rfl, rfl⟩)
        (fun x hx => nomatch hx) (fun h => Bool.noConfusion h),
      fun _ _ _ _ _ _ _ => ⟨fun _ _ _ => True, trivial⟩⟩)

/-- `LogicalBodyLifts.of_finalTree` with jumps (`jumping = true`) at the body `jmp k p` from
`ownedP` under the join point `k (q) := return q`, for every two primitive sets, frame and
logical state: the checker accepts the jump in `jumpCtx retCtx`, and `retJump_jumpsReady` gives
`JumpsReady true`. -/
theorem retJump_bodyLifts (primitives primitives' : Runtime.Primitives) (frame : List Value)
    (logical : Runtime.State) :
    LogicalBodyLifts primitives primitives' (JoinEnv.empty.insert retJoin) ownedP frame logical
      (.jmp (uniqFVarId 6) #[.fvar (uniqFVarId 1)]) := by
  have hcheck : checkCodeWithFuel 1 (jumpCtx retCtx) ownedP
      (.jmp (uniqFVarId 6) #[.fvar (uniqFVarId 1)]) = .ok {} := rfl
  have hjoinsNoShared : ∀ ⦃fvarId : FVarId⦄ ⦃decl : FunDecl .impure⦄,
      JoinEnv.empty.insert retJoin fvarId = some decl →
      LetsHold (fun decl => ∀ x, decl.value ≠ .isShared x) decl.value := by
    intro fvarId decl hlookup
    simp only [JoinEnv.insert, JoinEnv.empty] at hlookup
    split at hlookup
    · cases hlookup
      exact trivial
    · cases hlookup
  exact LogicalBodyLifts.of_finalTree (fits := fun _ => []) (objects := fun _ => [])
    (grows := false) (signs := fun _ => none)
    (names := [(uniqFVarId 5).name, (uniqFVarId 1).name]) (vars := [])
    (jumps := fun _ _ _ => True) (.jump rfl) (fun _ _ h => nomatch h)
    (fun _ _ _ _ => ctorsAt_nil _ _) (fun _ => retJump_jumpsReady primitives primitives')
    (by simp [LetsHold]) (by simp [LetsHold]) hjoinsNoShared trivial hcheck
    (by simp [ownedP, uniqFVarId]) (NoSwitch.of_noFlags (by simp [ownedP]; rfl))
    (fun x hx => nomatch hx) (fun x hx => nomatch hx)

/-- `retJump_bodyLifts` at `oneCell_tracks`, `ownedP_backed` and `oneCell_children`: the logical
run of `jmp k p` from `oneCell`, which jumps to `k` with `q := .heap 0` and returns `q`, lifts to
a counted run that returns `.heap 0` with the token of `q` (`LiftedOwned true`). -/
theorem retJump_body_liftedOwned (primitives primitives' : Runtime.Primitives) :
    ∃ resultC, Exec (Runtime.model primitives'.withConcreteReferenceEffects)
        (JoinEnv.empty.insert retJoin) oneCell (.jmp (uniqFVarId 6) #[.fvar (uniqFVarId 1)])
        resultC ∧
      LiftedOwned true [] (ExecResult.ghostOfLogical (primitives := primitives)
        (.returned (.heap 0) (oneCell.write (uniqFVarId 5) (.heap 0)))) resultC := by
  have hread : oneCell.read (uniqFVarId 1) = some (.heap 0) := by
    simp [oneCell, Runtime.State.read]
  exact retJump_bodyLifts primitives primitives' [] oneCell _
    (.jump (show JoinEnv.empty.insert retJoin (uniqFVarId 6) = some retJoin from rfl)
      (.cons (.fvar hread) .nil) rfl
      (.return (show (oneCell.write (uniqFVarId 5) (.heap 0)).read (uniqFVarId 5) =
        some (.heap 0) by simp [Runtime.State.read, Runtime.State.write])))
    oneCell oneCell_tracks (ownedP_backed [] oneCell oneCell) oneCell_children

/-- `LogicalBodyLifts.letScalar` at the body `let x : UInt8 := ◾; return p` from `ownedP`, under
no join point, for every two primitive sets, frame and logical state: the checker accepts the body,
and `return p` lifts with `x` bound by `LogicalBodyLifts.of_finalTree`. -/
theorem letErased_bodyLifts (primitives primitives' : Runtime.Primitives) (frame : List Value)
    (logical : Runtime.State) :
    LogicalBodyLifts primitives primitives' JoinEnv.empty ownedP frame logical
      (.let erasedDecl (.return (uniqFVarId 1))) := by
  obtain ⟨_, hcheck⟩ : ∃ out, checkCodeWithFuel 2 emptyCtx ownedP
      (.let erasedDecl (.return (uniqFVarId 1))) = .ok out := ⟨_, rfl⟩
  obtain ⟨_, hcheckNext⟩ : ∃ out, checkCodeWithFuel 1 emptyCtx
      ((erasedDecl.fvarId, freshVar erasedDecl.type) :: ownedP) (.return (uniqFVarId 1)) =
        .ok out := ⟨_, rfl⟩
  exact LogicalBodyLifts.letScalar .erased rfl (by simp [ownedP, erasedDecl, uniqFVarId]) hcheck
    fun value _ => LogicalBodyLifts.of_finalTree (fits := fun _ => []) (objects := fun _ => [])
      (jumping := false) (grows := false) (signs := fun _ => none)
      (names := [(uniqFVarId 2).name, (uniqFVarId 1).name]) (vars := [])
      (jumps := fun _ _ _ => True) (.final (.return [] _) (fun _ h => by cases h))
      (fun _ _ h => nomatch h) (fun _ _ _ _ => ctorsAt_nil _ _) (fun h => Bool.noConfusion h)
      trivial trivial (fun _ _ h => nomatch h) trivial hcheckNext
      (by simp [ownedP, erasedDecl]) (NoSwitch.of_noFlags (by simp [ownedP]; exact ⟨rfl, rfl⟩))
      (fun x hx => nomatch hx) (fun x hx => nomatch hx)

end JumpBody

end CertiLeanTest.Ownership.ResetDeleteLift
