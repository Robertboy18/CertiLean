/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Ownership.ResetDelete
public import CertiLean.Source.Ownership.DeadLocals
public import CertiLean.Source.Ownership.ResetReuse

/-!
# The lift at the entry of a `resetjp` whose body deletes the token

* `Exec.resetSwitch_mixed_delete_lift_entry`: at count 1, when the body of the `resetjp` is
  `del t; body` and `body` is a `FinalTree` without jumps, the logical run of `body` from the
  entry state of the slow arm lifts to a counted run of `body` from the counted state after the
  fast arm and the erase of the reuse cell.
* `Exec.resetSwitch_mixed_delete_lift_logical`: the same `resetjp` as one counted run of
  `jp decl next` from the counted state before the switch, whose result agrees on every local but
  the names of the switch with a result to which the logical result lifts.

The two are corollaries, at a `FinalTree` body (`LogicalBodyLifts.of_finalTree`), of theorems for
every body that lifts (`Exec.resetSwitch_mixed_delete_lift_entry_of_body`,
`Exec.resetSwitch_mixed_delete_lift_of_body`): their premises on `body` are one premise,
`LogicalBodyLifts`, that the logical runs of `body` from the entry state of the slow arm with `t`
owned lift from every counted state with `Tracks`, `Backed` and present children.

* `Exec.resetSwitch_shared_lift_of_body`: at every count that is not exclusive, for every body of
  the `resetjp` whose logical runs lift from its entry state (`LogicalBodyLifts`), the logical run
  of `next` lifts to one counted run of `jp decl next`, with no counted run assumed.
* `Exec.resetSwitch_shared_delete_lift_of_body`: its case of the body `del t; body`
  (`LogicalBodyLifts.delete_erased`: `del t` of a `t` that reads `◾` lifts when `body` lifts).
* `LogicalBodyLifts.letScalar`: a body `let x := v; next` with a scalar `v` lifts when `next`
  lifts with `x` bound, for every `next`, so that `let`s may come before a switch in a body.
* `Exec.resetSwitch_delete_lift_of_body`: `Exec.resetSwitch_mixed_delete_lift_of_body` and
  `Exec.resetSwitch_shared_delete_lift_of_body` at every count, with the conclusion of
  `Exec.resetSwitch_mixed_delete_lift_logical`.
* `LogicalBodyLifts.of_finalTree`: a `FinalTree` body lifts, also one with jumps whose join points
  lift with owned results (`JumpsReady true`); `checkCodeWithFuel_resetJoin_delete` gives the
  check of `body` that it needs.
-/

@[expose] public section

namespace CertiLean

open Lean Lean.Compiler.LCNF Source.Ownership Source.Ownership.Invariant CertiLean.Runtime

/-- `LogicalBodyLifts logicalPrimitives primitives joins entry frame logical body`: every run of
`body` from `logical` under the logical model lifts, from every counted state that `entry` tracks
with the frame `frame` and no reuse cells (`Tracks`), with `Backed` and present children, to a
counted run of `body` with the concrete `dec` and the token of a returned value
(`LiftedOwned true`). -/
def LogicalBodyLifts (logicalPrimitives primitives : Runtime.Primitives) (joins : JoinEnv)
    (entry : Source.Ownership.State) (frame : List Value) (logical : Runtime.State)
    (body : Code .impure) : Prop :=
  ∀ result : ExecResult (logicalModel logicalPrimitives),
    Exec (logicalModel logicalPrimitives) joins logical body result →
    ∀ counted : Runtime.State, Tracks logicalPrimitives.byteOrder entry frame [] logical counted →
      Backed entry frame logical counted → ChildrenPresent counted →
      ∃ resultC, Exec (Runtime.model primitives.withConcreteReferenceEffects) joins counted body
        resultC ∧ LiftedOwned true frame result.ghostOfLogical resultC

/-- A `FinalTree` body whose `let`s are typed and contain no `isShared`, whose calls under
`OwningCall` the checker signs, that the checker accepts from `entry`, whose names are among
`names`, with `NoSwitch`, in which the variables `vars` take tokens and read objects at
`logical`, and that meets `AltValue` at its `cases`, lifts from `logical` (`LogicalBodyLifts`, by
`Tracks.lift_finalTree` with the token of a returned value); with jumps (`jumping = true`), when
the jumps are ready with owned results (`JumpsReady true`). -/
theorem LogicalBodyLifts.of_finalTree {logicalPrimitives primitives : Runtime.Primitives}
    {joins : JoinEnv} {entry : Source.Ownership.State} {frame : List Value}
    {logical : Runtime.State} {body : Code .impure} {fuel : Nat} {ctx : Ctx} {out : Out}
    {signs : Name → Option (List Bool)} {fits} {objects : Join → List FVarId}
    {jumping grows : Bool} {names : List Name} {vars : List FVarId}
    {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop}
    (htree : FinalTree logicalPrimitives primitives signs fits jumping names vars body)
    (hsigns : ∀ function flags, signs function = some flags → signature ctx function = some flags)
    (hfits : ∀ function now values, CtorsAt ((ctx.calls.lookup function).getD []) now values →
      CtorsAt (fits function) now values)
    (hready : jumping = true →
      JumpsReady true logicalPrimitives primitives objects joins ctx names entry jumps grows)
    (htyped : LetsHold LetTyped body)
    (hnoShared : LetsHold (fun decl => ∀ x, decl.value ≠ .isShared x) body)
    (hjoinsNoShared : ∀ ⦃fvarId : FVarId⦄ ⦃decl' : FunDecl .impure⦄, joins fvarId = some decl' →
      LetsHold (fun decl => ∀ x, decl.value ≠ .isShared x) decl'.value)
    (hfit : CasesFit (Source.ghostRC (Runtime.model logicalPrimitives)) AltValue jumps logical
      body)
    (hcheck : checkCodeWithFuel fuel ctx entry body = .ok out)
    (hnames : ∀ pair ∈ entry, pair.1.name ∈ names) (hnoSwitch : NoSwitch entry)
    (htakes : ∀ x ∈ vars, takesTokenAt entry x = true)
    (hvars : ∀ x ∈ vars, ∃ value, logical.read x = some value ∧ value.IsObject ∧ ∀ payload,
      value = .tagged payload → (entry.get? x).any (!·.definite)) :
    LogicalBodyLifts logicalPrimitives primitives joins entry frame logical body := by
  intro result hrun counted htracks hbacked hchildren
  obtain ⟨resultC, hrunC, hlifted, -⟩ := Tracks.lift_finalTree (owned := true) htree
    (fun h => Bool.noConfusion h.2) hsigns hfits hready
    (Exec.ghostOfLogical hrun hnoShared hjoinsNoShared) htyped hfit htracks hcheck hnames
    hnoSwitch htakes hvars (fun h => Bool.noConfusion h.2) hbacked hchildren
  rw [Bool.or_true] at hlifted
  exact ⟨resultC, hrunC, hlifted⟩

/-- The checker accepts the body after `del t` of a `resetjp` that it accepts, from the entry
state of the witness with `t` owned with no tokens (`checkCodeWithFuel_resetJoin_entry`,
`checkCodeWithFuel_delete`). -/
theorem Source.Ownership.Invariant.checkCodeWithFuel_resetJoin_delete {fuel : Nat} {ctx : Ctx}
    {checked : Source.Ownership.State} {decl : FunDecl .impure} {next body : Code .impure}
    {out : Out} {sw : ResetSwitch} {entry : Source.Ownership.Entry} {var : Var}
    (hcheck : checkCodeWithFuel (fuel + 2) ctx checked (.jp decl next) = .ok out)
    (hsearch : ctx.search = false) (hswitch : resetSwitchOf? (fuel + 1) decl next = some sw)
    (hentry : ctx.entries.lookup decl.fvarId = some entry)
    (hvalue : decl.value = .del sw.token body) (hget : entry.get? sw.token = some var) :
    ∃ outBody, checkCodeWithFuel fuel ctx (entry.set sw.token { var with kind := .owned 0 }) body =
      .ok outBody := by
  obtain ⟨entry', hentry', -, -, ⟨_, hcheckDecl⟩, -⟩ :=
    checkCodeWithFuel_resetJoin_entry hswitch hsearch hcheck
  rw [hentry] at hentry'
  cases hentry'
  rw [hvalue] at hcheckDecl
  obtain ⟨var', hget', hcheckBody⟩ := checkCodeWithFuel_delete hcheckDecl
  obtain rfl := Option.some.inj (hget.symm.trans hget')
  exact ⟨_, hcheckBody⟩

/-- At count 1, when the body of the `resetjp` is `del t; body` and the logical runs of `body`
from the entry state of the slow arm with `t` owned lift (`LogicalBodyLifts`), the logical run of
`body` lifts to a counted run of `body` from the counted state after the fast arm and the erase of
the reuse cell, where `Tracks` (`Tracks.resetEntry_fast_delete`), `Backed`
(`Backed.resetEntry_fast_delete`) and present children
(`ChildrenPresent.exclusiveArm_eraseObject`) hold. -/
theorem Exec.resetSwitch_mixed_delete_lift_entry_of_body
    {primitives logicalPrimitives : Runtime.Primitives} {joins : JoinEnv} {fuel : Nat}
    {decl : FunDecl .impure} {next body : Code .impure} {sw : ResetSwitch}
    {logical counted final : Runtime.State}
    {logicalResult : ExecResult (logicalModel logicalPrimitives)}
    {frame kept dropped : List Value} {cell : Address} {object : HeapObject}
    {objectFields : List Value} {usizeFields : List UInt64} {scalarBytes : List UInt8}
    {ctx : Ctx} {checked : Source.Ownership.State} {out : Out}
    {entry : Source.Ownership.Entry} {var : Var}
    (hcheck : checkCodeWithFuel (fuel + 1) ctx checked (.jp decl next) = .ok out)
    (hsearch : ctx.search = false) (hswitch : resetSwitchOf? fuel decl next = some sw)
    (hentry : ctx.entries.lookup decl.fvarId = some entry)
    (htracks : Tracks logicalPrimitives.byteOrder checked frame [] logical counted)
    (hchildren : ChildrenPresent counted) (hbacked : Backed checked frame logical counted)
    (hx : counted.read sw.origin = some (.heap cell)) (hlookup : counted.heap cell = some object)
    (hpayload : object.payload = .constructor objectFields usizeFields scalarBytes)
    (hexclusive : object.header.references = .singleThreaded 1)
    (hdropped : sw.released.map (fun p => objectFields[p.2]?) = dropped.map some)
    (hfields : objectFields.Perm (dropped ++ kept))
    (hdecrements : Decrements dropped counted final)
    (hbound : ∀ z ∈ sw.masked, (logical.read z).isSome)
    (hnodupState : (checked.map (·.1)).Nodup)
    (hnodup : (decl.params.toList.map (·.fvarId.name)).Nodup)
    (hfresh : ∀ x ∈ checked.map (·.1), ∀ param ∈ decl.params.toList,
      x.name ≠ param.fvarId.name)
    (horigins : EntryOrigins ⟨decl.params.toList, checked.map (·.1), entry⟩)
    (hget : entry.get? sw.token = some var)
    (hlogicalBody : Exec (logicalModel logicalPrimitives) (joins.insert decl)
      (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
        (.scalar (.uint8 1))) body logicalResult)
    (hlift : LogicalBodyLifts logicalPrimitives primitives (joins.insert decl)
      (entry.set sw.token { var with kind := .owned 0 }) frame
      (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
        (.scalar (.uint8 1))) body) :
    ∃ resultC, Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl)
        ((((final.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1))).eraseObject cell) body resultC ∧
      LiftedOwned true frame logicalResult.ghostOfLogical resultC := by
  obtain ⟨entry', hentry', -, -, -, hreset⟩ := checkCodeWithFuel_resetJoin_entry hswitch hsearch
    hcheck
  rw [hentry] at hentry'
  cases hentry'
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
  have hcounted : object.header.references ≠ .uncounted := by
    rw [hexclusive]
    nofun
  have htracksD := Tracks.resetEntry_fast_delete hcheck hsearch hswitch hentry htracks hchildren
    hx hlookup hpayload hexclusive hdropped hfields hdecrements hbound hnodup hfresh horigins hget
  have hbackedD := Backed.resetEntry_fast_delete hcheck hsearch hswitch hentry hbacked
    hdecrements hfinal hcounted hnodupState hnodup hfresh hget
  have hchildrenFinal := ChildrenPresent.exclusiveArm_eraseObject hcovers htracks.below hchildren
    hlookup hexclusive hsync hfields hdecrements
  -- The writes change only locals.
  have hchildrenD : ChildrenPresent ((((final.write sw.check (.scalar (.uint8 1))).write sw.token
      .erased).write sw.flag (.scalar (.uint8 1))).eraseObject cell) := hchildrenFinal
  exact hlift _ hlogicalBody _ htracksD hbackedD hchildrenD

/-- `Tracks.lift_finalTree` at the state after `del t` at the fast entry of a `resetjp` at count
1: `Tracks` (`Tracks.resetEntry_fast_delete`), `Backed` (`Backed.resetEntry_fast_delete`) and
present children (`ChildrenPresent.exclusiveArm_eraseObject`) hold there, and the logical run
of `body` from the entry state of the slow arm is a ghost run (`Exec.ghostOfLogical`). It is
`Exec.resetSwitch_mixed_delete_lift_entry_of_body` with `LogicalBodyLifts.of_finalTree`. -/
theorem Exec.resetSwitch_mixed_delete_lift_entry
    {primitives logicalPrimitives : Runtime.Primitives} {joins : JoinEnv} {fuel bodyFuel : Nat}
    {decl : FunDecl .impure} {next body : Code .impure} {sw : ResetSwitch}
    {logical counted final : Runtime.State}
    {logicalResult : ExecResult (logicalModel logicalPrimitives)}
    {frame kept dropped : List Value} {cell : Address} {object : HeapObject}
    {objectFields : List Value} {usizeFields : List UInt64} {scalarBytes : List UInt8}
    {ctx : Ctx} {checked : Source.Ownership.State} {out outBody : Out}
    {entry : Source.Ownership.Entry} {var : Var}
    {signs : Name → Option (List Bool)} {names : List Name} {vars : List FVarId}
    {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop}
    (hcheck : checkCodeWithFuel (fuel + 1) ctx checked (.jp decl next) = .ok out)
    (hsearch : ctx.search = false) (hswitch : resetSwitchOf? fuel decl next = some sw)
    (hentry : ctx.entries.lookup decl.fvarId = some entry)
    (htracks : Tracks logicalPrimitives.byteOrder checked frame [] logical counted)
    (hchildren : ChildrenPresent counted) (hbacked : Backed checked frame logical counted)
    (hx : counted.read sw.origin = some (.heap cell)) (hlookup : counted.heap cell = some object)
    (hpayload : object.payload = .constructor objectFields usizeFields scalarBytes)
    (hexclusive : object.header.references = .singleThreaded 1)
    (hdropped : sw.released.map (fun p => objectFields[p.2]?) = dropped.map some)
    (hfields : objectFields.Perm (dropped ++ kept))
    (hdecrements : Decrements dropped counted final)
    (hbound : ∀ z ∈ sw.masked, (logical.read z).isSome)
    (hnodupState : (checked.map (·.1)).Nodup)
    (hnodup : (decl.params.toList.map (·.fvarId.name)).Nodup)
    (hfresh : ∀ x ∈ checked.map (·.1), ∀ param ∈ decl.params.toList,
      x.name ≠ param.fvarId.name)
    (horigins : EntryOrigins ⟨decl.params.toList, checked.map (·.1), entry⟩)
    (hget : entry.get? sw.token = some var)
    (hcheckBody : checkCodeWithFuel bodyFuel ctx
      (entry.set sw.token { var with kind := .owned 0 }) body = .ok outBody)
    (hlogicalBody : Exec (logicalModel logicalPrimitives) (joins.insert decl)
      (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
        (.scalar (.uint8 1))) body logicalResult)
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
    ∃ resultC, Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl)
        ((((final.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1))).eraseObject cell) body resultC ∧
      LiftedOwned true frame logicalResult.ghostOfLogical resultC := 
  Exec.resetSwitch_mixed_delete_lift_entry_of_body hcheck hsearch hswitch hentry htracks hchildren
    hbacked hx hlookup hpayload hexclusive hdropped hfields hdecrements hbound hnodupState hnodup
    hfresh horigins hget hlogicalBody
    (LogicalBodyLifts.of_finalTree (objects := fun _ => []) (grows := false) htree hsigns
      (fun _ _ _ _ => ctorsAt_nil _ _) (fun h => Bool.noConfusion h) htyped hnoShared
      hjoinsNoShared hfit hcheckBody hnames hnoSwitch htakes hvars)

/-- **The mixed `resetjp` whose body deletes the token, as one counted run, for every body that
lifts.** `Exec.resetSwitch_mixed_delete_lift_logical` with the premises on `body` replaced by
`LogicalBodyLifts` of `body` at the entry state of the slow arm with `t` owned
(`Exec.resetSwitch_mixed_delete_lift_entry_of_body`); `body` still reads no name of the switch
and has no jumps (`ReadsIn`). -/
theorem Exec.resetSwitch_mixed_delete_lift_of_body
    {primitives logicalPrimitives : Runtime.Primitives} {joins : JoinEnv} {fuel : Nat}
    {decl : FunDecl .impure} {next body : Code .impure} {sw : ResetSwitch}
    {logical counted : Runtime.State}
    {logicalResult : ExecResult (logicalModel logicalPrimitives)}
    {frame kept dropped : List Value} {cell : Address} {object : HeapObject}
    {objectFields : List Value} {usizeFields : List UInt64} {scalarBytes : List UInt8}
    {ctx : Ctx} {checked : Source.Ownership.State} {out : Out}
    {entry : Source.Ownership.Entry} {var : Var}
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
    (hexclusive : object.header.references = .singleThreaded 1)
    (hdropped : sw.released.map (fun p => objectFields[p.2]?) = dropped.map some)
    (hfields : objectFields.Perm (dropped ++ kept))
    (hnodupState : (checked.map (·.1)).Nodup)
    (hnodup : (decl.params.toList.map (·.fvarId.name)).Nodup)
    (hfresh : ∀ x ∈ checked.map (·.1), ∀ param ∈ decl.params.toList,
      x.name ≠ param.fvarId.name)
    (horigins : EntryOrigins ⟨decl.params.toList, checked.map (·.1), entry⟩)
    (hvalue : decl.value = .del sw.token body) (hget : entry.get? sw.token = some var)
    (hlift : LogicalBodyLifts logicalPrimitives primitives (joins.insert decl)
      (entry.set sw.token { var with kind := .owned 0 }) frame
      (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
        (.scalar (.uint8 1))) body)
    (hreads : ReadsIn (fun y => y.name ∉ sw.flag.name :: sw.token.name :: sw.check.name ::
      sw.released.map (·.1.name)) (fun _ => False) body) :
    ∃ resultM resultC : ExecResult (Runtime.model primitives.withConcreteReferenceEffects),
      Exec (Runtime.model primitives.withConcreteReferenceEffects) joins counted (.jp decl next)
        resultC ∧
      LiftedOwned true frame logicalResult.ghostOfLogical resultM ∧
      ExecResult.AgreesOn (fun y => y.name ∉ sw.flag.name :: sw.token.name :: sw.check.name ::
        sw.released.map (·.1.name)) resultM resultC := by
  obtain ⟨entry', hentry', -, -, -, hreset⟩ := checkCodeWithFuel_resetJoin_entry hswitch hsearch
    hcheck
  rw [hentry] at hentry'
  cases hentry'
  obtain ⟨-, final, hdecrements, -, atJump, hheap, hnext, hreadsJump, hrun⟩ :=
    Exec.resetSwitch_fast_entry (primitives := primitives) (joins := joins) (logicalJoins := joins)
      hcheck hsearch hswitch hentry htracks hchildren hlogical hx hlookup hpayload hexclusive
      hdropped hfields hnodup hfresh horigins
  -- The logical run of `decl.value` from the slow arm, whose deletion is ghost.
  have hlogicalDecl := Exec.resetSwitch_logical hswitch hlogical
  rw [hvalue] at hlogicalDecl
  obtain ⟨_, logical', _, hghost, hlogicalBody⟩ := (Exec.delete_iff _ _ _ _ _ _).mp hlogicalDecl
  change logical' = ((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write
    sw.flag (.scalar (.uint8 1)) at hghost
  subst hghost
  have hbound := Exec.resetSwitch_logical_bound hswitch hlogical
    (ResetSwitch.namesFresh_spec (resetSwitch_namesFresh hreset)).2
  -- The lift from the state with the heap of `final` without `cell`.
  obtain ⟨resultM, hrunM, hlifted⟩ := Exec.resetSwitch_mixed_delete_lift_entry_of_body
    (primitives := primitives) (fuel := fuel + 1) (final := { final with locals := counted.locals })
    hcheck hsearch hswitch hentry htracks hchildren hbacked hx hlookup hpayload hexclusive
    hdropped hfields (hdecrements.withLocals counted.locals) hbound hnodupState hnodup hfresh
    horigins hget hlogicalBody hlift
  -- The cell is unchanged at the jump, so `del t` frees it there.
  obtain ⟨varOrigin, hgetOrigin, htokensOrigin⟩ := resetSwitch_origin_tokens hreset
  have hxl : logical.read sw.origin = some (.heap cell) := (htracks.rel.read _).symm.trans hx
  obtain ⟨others, -, hcovers, -⟩ :=
    htracks.toHolds.coversExcept_token hgetOrigin htokensOrigin hxl
  have hnil : counted.CellsOwnedBy [] others := fun _ h => by cases h
  have hsync : object.payload.synchronousChildren? = some objectFields := by
    rw [hpayload]
    rfl
  have hnotin : cell ∉ ([] : List Address) := by simp
  obtain ⟨-, -, hcell, -, -⟩ :=
    hcovers.exclusiveArm htracks.below hnil hlookup hexclusive hsync hfields hnotin hdecrements
  have htf : sw.token.name ≠ sw.flag.name := by
    obtain ⟨t, f, _, _, _, _, hparams, -, -, -, -, -, -, -, -, -, htoken, hflag⟩ :=
      resetSwitchOf?_eq_some hswitch
    rw [hparams] at hnodup
    rw [htoken, hflag]
    simpa using hnodup
  have hreadToken : ((atJump.write sw.token (.heap cell)).write sw.flag
      (.scalar (.uint8 0))).read sw.token = some (.heap cell) := by
    rw [State.read_write_of_name_ne _ _ _ _ htf]
    simp [State.read_write]
  have hdelete : DeleteObject (.heap cell)
      ((atJump.write sw.token (.heap cell)).write sw.flag (.scalar (.uint8 0)))
      (((atJump.write sw.token (.heap cell)).write sw.flag (.scalar (.uint8 0))).eraseObject
        cell) := .heap (by
    show atJump.heap cell = some object
    rw [hheap]
    exact hcell)
  -- The two states agree outside the names of the switch.
  have hagree : State.AgreesOn (fun y : FVarId => y.name ∉ sw.flag.name :: sw.token.name ::
        sw.check.name :: sw.released.map (·.1.name))
      ((((({ final with locals := counted.locals } : Runtime.State).write sw.check
        (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1))).eraseObject cell)
      (((atJump.write sw.token (.heap cell)).write sw.flag (.scalar (.uint8 0))).eraseObject
        cell) := by
    refine ⟨?_, hnext.symm, fun y hy => ?_⟩
    · show final.heap.erase cell = atJump.heap.erase cell
      rw [hheap]
    · have hyf : y.name ≠ sw.flag.name := fun h => hy (by simp [h])
      have hyt : y.name ≠ sw.token.name := fun h => hy (by simp [h])
      have hyc : y.name ≠ sw.check.name := fun h => hy (by simp [h])
      have hyr : ∀ p ∈ sw.released, p.1.name ≠ y.name := fun p hp h =>
        hy (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_map.mpr ⟨p, hp, h⟩))))
      show (((({ final with locals := counted.locals } : Runtime.State).write sw.check
        (.scalar (.uint8 1))).write sw.token .erased).write sw.flag (.scalar (.uint8 1))).read y =
        ((atJump.write sw.token (.heap cell)).write sw.flag (.scalar (.uint8 0))).read y
      rw [State.read_write_of_name_ne _ _ _ _ hyf, State.read_write_of_name_ne _ _ _ _ hyt,
        State.read_write_of_name_ne _ _ _ _ hyc, State.read_write_of_name_ne _ _ _ _ hyf,
        State.read_write_of_name_ne _ _ _ _ hyt, hreadsJump y hyr,
        State.read_write_of_name_ne _ _ _ _ hyc]
      all_goals rfl
  obtain ⟨resultC, hrunC, hagreeResult⟩ := Exec.agreesOn_dead (jumps := fun _ => False)
    hlets.withConcreteReferenceEffects
    (Primitives.withConcreteReferenceEffects_observation primitives) hrunM
    (fun _ _ hjump _ => False.elim hjump) hreads hagree
  refine ⟨resultM, resultC, Exec.joinPoint (hrun (bindParams_of_resetSwitchOf? hswitch _ _ _) ?_),
    hlifted, hagreeResult⟩
  rw [hvalue]
  exact (Exec.delete_iff _ _ _ _ _ _).mpr ⟨.heap cell, _, hreadToken, hdelete, hrunC⟩

/-- **The mixed `resetjp` whose body deletes the token, as one counted run, for every program
that the checker accepts.** At count 1 the counted run of `jp decl next` from `counted` takes the
fast arm of the `isShared` switch, enters `decl` with `t` bound to `.heap cell`, frees the cell by
`del t` and runs `body`; the logical run of `next` takes the slow arm, where the deletion is ghost.
When `body` is a `FinalTree` without jumps that reads no name of the switch (`ReadsIn`, with the
names of `f`, `t`, `c` and the released fields dead), the logical result lifts (`LiftedOwned`) to
a result `resultM` that agrees with the result `resultC` of the counted run on every other local
(`ExecResult.AgreesOn`). The run of `Exec.resetSwitch_mixed_delete_lift_entry` starts at a state
with the heap and `next` of the counted state after `del t` and the same reads of the live locals,
and `Exec.agreesOn_dead` moves it there; the counted run of the switch
(`Exec.resetSwitch_fast_entry`) then reaches it. The let primitives must observe agreeing states
(`Primitives.LetObservation`). It is `Exec.resetSwitch_mixed_delete_lift_of_body` with
`LogicalBodyLifts.of_finalTree`. -/
theorem Exec.resetSwitch_mixed_delete_lift_logical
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
    (hexclusive : object.header.references = .singleThreaded 1)
    (hdropped : sw.released.map (fun p => objectFields[p.2]?) = dropped.map some)
    (hfields : objectFields.Perm (dropped ++ kept))
    (hnodupState : (checked.map (·.1)).Nodup)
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
  exact Exec.resetSwitch_mixed_delete_lift_of_body hlets hcheck hsearch hswitch hentry htracks
    hchildren hbacked hlogical hx hlookup hpayload hexclusive hdropped hfields hnodupState hnodup
    hfresh horigins hvalue hget
    (LogicalBodyLifts.of_finalTree (objects := fun _ => []) (grows := false) htree hsigns
      (fun _ _ _ _ => ctorsAt_nil _ _) (fun h => Bool.noConfusion h) htyped hnoShared
      hjoinsNoShared hfit hcheckBody hnames hnoSwitch htakes hvars) hreads

/-- A body `del t; body` lifts from `logical` (`LogicalBodyLifts`) when `t` reads `◾` there and
`body` lifts from `logical` with `t` owned with no tokens: the logical deletion is ghost, a counted
state that `Tracks` relates reads `◾` at `t` as well, so the counted deletion keeps it, and
`Holds.set`, `Values.setKind` and `Backed.set` carry `Tracks` and `Backed` over `t` owned. -/
theorem LogicalBodyLifts.delete_erased {logicalPrimitives primitives : Runtime.Primitives}
    {joins : JoinEnv} {entry : Source.Ownership.State} {frame : List Value}
    {logical : Runtime.State} {t : FVarId} {var : Var} {body : Code .impure}
    (hread : logical.read t = some .erased) (hget : entry.get? t = some var)
    (hlift : LogicalBodyLifts logicalPrimitives primitives joins
      (entry.set t { var with kind := .owned 0 }) frame logical body) :
    LogicalBodyLifts logicalPrimitives primitives joins entry frame logical (.del t body) := by
  intro result hrun counted htracks hbacked hchildren
  obtain ⟨_, logical', _, hghost, hbody⟩ := (Exec.delete_iff _ _ _ _ _ _).mp hrun
  change logical' = logical at hghost
  subst hghost
  have htracksD : Tracks logicalPrimitives.byteOrder (entry.set t { var with kind := .owned 0 })
      frame [] logical' counted :=
    ⟨htracks.toHolds.set hget (Nat.zero_le _), htracks.values.setKind hget rfl⟩
  obtain ⟨resultC, hrunC, hlifted⟩ := hlift _ hbody _ htracksD
    (Backed.set (var' := { var with kind := .owned 0 }) hbacked htracks.nodup hget
      (fun _ _ => trivial)) hchildren
  exact ⟨resultC, (Exec.delete_iff _ _ _ _ _ _).mpr
    ⟨.erased, _, (htracks.rel.read t).trans hread, (DeleteObject.tagged 0 _), hrunC⟩, hlifted⟩

/-- A body `let x := v; next` with a scalar value `v` (`◾`, a literal or an unboxing,
`ScalarValue`) of a type that is not a reference, which the checker accepts, lifts from `logical`
(`LogicalBodyLifts`) when `x` is fresh in `entry` and `next` lifts from `logical` with `x` bound
to every value that is not a heap reference, with `x` added to `entry` (`freshVar`): the counted
run evaluates `v` to the same value and keeps its state, and `Holds.push`, `Values.push`,
`Backed.cons` and `ChildrenPresent.write` carry `Tracks`, `Backed` and present children. -/
theorem LogicalBodyLifts.letScalar {logicalPrimitives primitives : Runtime.Primitives}
    {joins : JoinEnv} {entry : Source.Ownership.State} {frame : List Value}
    {logical : Runtime.State} {decl : LetDecl .impure} {next : Code .impure} {fuel : Nat}
    {ctx : Ctx} {out : Out}
    (hdecl : ScalarValue logicalPrimitives primitives decl.value)
    (htype : refType decl.type = none)
    (hfresh : ∀ pair ∈ entry, pair.1.name ≠ decl.fvarId.name)
    (hcheck : checkCodeWithFuel (fuel + 1) ctx entry (.let decl next) = .ok out)
    (hnext : ∀ value : Value, (∀ address, value ≠ .heap address) →
      LogicalBodyLifts logicalPrimitives primitives joins
        ((decl.fvarId, freshVar decl.type) :: entry) frame (logical.write decl.fvarId value)
        next) :
    LogicalBodyLifts logicalPrimitives primitives joins entry frame logical (.let decl next) := by
  intro result hrun counted h hbacked hchildren
  obtain ⟨logical', value, hvalueL, hrunL⟩ := (Exec.let_iff _ _ _ _ _ _).mp hrun
  have hvalue := EvalLet.ghostOfLogical (fun x hx => by rw [hx] at hdecl; nomatch hdecl) hvalueL
  obtain ⟨state', hlet, -⟩ := checkCodeWithFuel_let hcheck
  have hap := hbacked.alivePresent h hchildren
  have hstep : ∀ letValue, decl.value = letValue →
      ScalarValue logicalPrimitives primitives letValue →
        state' = (decl.fvarId, freshVar decl.type) :: entry ∧ logical' = logical ∧
          (∀ address, value ≠ .heap address) ∧
          EvalLet (model primitives.withConcreteReferenceEffects) counted decl.type decl.value
            counted value := by
    intro letValue hletValue hscalar
    rw [hletValue] at hvalue ⊢
    cases hscalar with
    | erased =>
        obtain ⟨rfl, rfl⟩ := (EvalLet.erased_iff _ _ _ _ _).mp hvalue
        exact ⟨letValue_of_lit_or_erased (.inr hletValue) hlet, rfl, (fun _ h => nomatch h),
          .erased⟩
    | literal hlit =>
        obtain ⟨hstate, hheap, hcounted⟩ := hlit _ _ _ hvalue.literal_inv
        exact ⟨letValue_of_lit_or_erased (.inl ⟨_, hletValue⟩) hlet, hstate, hheap,
          .literal (hcounted counted)⟩
    | @unbox object hunbox =>
        obtain ⟨input, hinput, hunboxing⟩ := (EvalLet.unbox_iff _ _ _ _ _ _).mp hvalue
        have hcountedInput := (h.rel.read _).trans hinput
        obtain ⟨hcounted, hstate, hheap⟩ := h.rel.unbox (hunbox.1 _ _ _ _ _ hunboxing)
          (fun address heq => hap _
            (alive_of_letValue_object hlet (.inr (.inr (.inr (.inr hletValue))))) _
            (heq ▸ hcountedInput))
        exact ⟨letValue_of_boxing (.inl hletValue) hlet, hstate, hheap,
          (EvalLet.unbox_iff _ _ _ _ _ _).mpr
            ⟨input, hcountedInput, hunbox.2 _ _ _ _ _ hcounted⟩⟩
  obtain ⟨-, rfl, hnotHeap, hstepC⟩ := hstep _ rfl hdecl
  have h' := h.push hfresh (freshVar_tokens htype) value
  obtain ⟨resultC, hrunC, hlifted⟩ := hnext value hnotHeap result hrunL _
    ⟨h', h.values.push hfresh h.below ⟨fun _ address hv => absurd hv (hnotHeap address),
      fun _ _ hfield => by simp [freshVar, htype] at hfield,
      fun _ hctor => by simp [freshVar, htype] at hctor,
      fun _ _ hslot => by simp [freshVar, htype] at hslot⟩⟩
    (hbacked.cons hfresh (.of_heap rfl rfl) KindBacked.fresh)
    (hchildren.write decl.fvarId _)
  exact ⟨resultC, .letStep hstepC hrunC, hlifted⟩

/-- **The `resetjp` at every count that is not exclusive, as one counted run, for every body of
the join point that lifts.** For every program: both runs take the slow arm of the `isShared`
switch and enter `decl` with `t` bound to `◾` and `f` to `1`. When the logical runs of the body
of `decl` from that entry state lift (`LogicalBodyLifts`), the logical run of `next` from
`logical` lifts to a counted run of `jp decl next` from `counted` (`LiftedOwned`), with no counted
run assumed. The steps of the slow arm exist (`Exec.resetSwitch_slow_steps`, at the masked
variables bound by the logical run and read as present values by `Tracks.resetMasked_present`);
`Exec.resetSwitch_entry_of_steps` gives `Tracks`, `Backed` and present children at the entry of
`decl` and the way back to `next`, and `Exec.resetSwitch_logical` the logical run of the body. -/
theorem Exec.resetSwitch_shared_lift_of_body
    {primitives logicalPrimitives : Runtime.Primitives} {joins : JoinEnv} {fuel : Nat}
    {decl : FunDecl .impure} {next : Code .impure} {sw : ResetSwitch}
    {logical counted : Runtime.State}
    {logicalResult : ExecResult (logicalModel logicalPrimitives)}
    {frame : List Value} {cell : Address} {object : HeapObject}
    {ctx : Ctx} {checked : Source.Ownership.State} {out : Out}
    {entry : Source.Ownership.Entry}
    (hcheck : checkCodeWithFuel (fuel + 1) ctx checked (.jp decl next) = .ok out)
    (hsearch : ctx.search = false) (hswitch : resetSwitchOf? fuel decl next = some sw)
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
    (hlift : LogicalBodyLifts logicalPrimitives primitives (joins.insert decl) entry frame
      (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
        (.scalar (.uint8 1))) decl.value) :
    ∃ resultC, Exec (Runtime.model primitives.withConcreteReferenceEffects) joins counted
        (.jp decl next) resultC ∧
      LiftedOwned true frame logicalResult.ghostOfLogical resultC := by
  obtain ⟨entry', hentry', -, -, -, hreset⟩ := checkCodeWithFuel_resetJoin_entry hswitch hsearch
    hcheck
  rw [hentry] at hentry'
  cases hentry'
  -- The steps of the slow arm: the masked variables are bound and read present values.
  obtain ⟨kept, middle, final, hkept, hincrements, hdecrement, -⟩ :=
    Exec.resetSwitch_slow_steps (primitives := primitives) (joins := joins) hswitch
      htracks.toHolds hchildren hreset hx hlookup hshared
      (Tracks.resetMasked_present htracks hchildren hreset hx hlookup
        (Exec.resetSwitch_logical_bound hswitch hlogical
          (ResetSwitch.namesFresh_spec (resetSwitch_namesFresh hreset)).2))
  obtain ⟨-, -, htracksEntry, hchildrenEntry, hbackedEntry, hrun⟩ :=
    Exec.resetSwitch_entry_of_steps (primitives := primitives) (joins := joins) hcheck hsearch
      hswitch hentry htracks hx hlookup hshared hkept hincrements hdecrement hnodup hfresh
      horigins
  obtain ⟨resultC, hrunC, hlifted⟩ := hlift _ (Exec.resetSwitch_logical hswitch hlogical) _
    htracksEntry (hbackedEntry hbacked) (hchildrenEntry hchildren)
  exact ⟨resultC, Exec.joinPoint (hrun hrunC), hlifted⟩

/-- **The `resetjp` whose body deletes the token, at every count that is not exclusive, as one
counted run, for every body that lifts.** Both runs take the slow arm of the `isShared` switch and
enter `decl` with `t` bound to `◾`, so `del t` changes neither state. When the logical runs of
`body` from the entry state of the slow arm with `t` owned lift (`LogicalBodyLifts`, which
`LogicalBodyLifts.of_finalTree` gives for a `FinalTree`, also for one with jumps whose join points
lift with owned results), the logical run of `next` from `logical` lifts to a counted run of
`jp decl next` from `counted` (`LiftedOwned`), with no counted run assumed. It is
`Exec.resetSwitch_shared_lift_of_body` at the body `del t; body`, which lifts by
`LogicalBodyLifts.delete_erased`. -/
theorem Exec.resetSwitch_shared_delete_lift_of_body
    {primitives logicalPrimitives : Runtime.Primitives} {joins : JoinEnv} {fuel : Nat}
    {decl : FunDecl .impure} {next body : Code .impure} {sw : ResetSwitch}
    {logical counted : Runtime.State}
    {logicalResult : ExecResult (logicalModel logicalPrimitives)}
    {frame : List Value} {cell : Address} {object : HeapObject}
    {ctx : Ctx} {checked : Source.Ownership.State} {out : Out}
    {entry : Source.Ownership.Entry} {var : Var}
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
    (hlift : LogicalBodyLifts logicalPrimitives primitives (joins.insert decl)
      (entry.set sw.token { var with kind := .owned 0 }) frame
      (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
        (.scalar (.uint8 1))) body) :
    ∃ resultC, Exec (Runtime.model primitives.withConcreteReferenceEffects) joins counted
        (.jp decl next) resultC ∧
      LiftedOwned true frame logicalResult.ghostOfLogical resultC := by
  -- `t` reads `◾` at the logical entry state.
  have htf : sw.token.name ≠ sw.flag.name := by
    obtain ⟨t, f, _, _, _, _, hparams, -, -, -, -, -, -, -, -, -, htoken, hflag⟩ :=
      resetSwitchOf?_eq_some hswitch
    rw [hparams] at hnodup
    rw [htoken, hflag]
    simpa using hnodup
  have hreadToken : (((logical.write sw.check (.scalar (.uint8 1))).write sw.token
      .erased).write sw.flag (.scalar (.uint8 1))).read sw.token = some .erased := by
    rw [State.read_write_of_name_ne _ _ _ _ htf]
    simp [State.read_write]
  exact Exec.resetSwitch_shared_lift_of_body hcheck hsearch hswitch hentry htracks hchildren
    hbacked hlogical hx hlookup hshared hnodup hfresh horigins
    (by rw [hvalue]; exact LogicalBodyLifts.delete_erased hreadToken hget hlift)

/-- **The `resetjp` whose body deletes the token, at every count, as one counted run, for every
body that lifts and reads no name of the switch.** At count 1 (`RefCount.eq_of_isExclusive`) this
is `Exec.resetSwitch_mixed_delete_lift_of_body`; at every other count it is
`Exec.resetSwitch_shared_delete_lift_of_body`, whose lifted result is the counted one. -/
theorem Exec.resetSwitch_delete_lift_of_body
    {primitives logicalPrimitives : Runtime.Primitives} {joins : JoinEnv} {fuel : Nat}
    {decl : FunDecl .impure} {next body : Code .impure} {sw : ResetSwitch}
    {logical counted : Runtime.State}
    {logicalResult : ExecResult (logicalModel logicalPrimitives)}
    {frame kept dropped : List Value} {cell : Address} {object : HeapObject}
    {objectFields : List Value} {usizeFields : List UInt64} {scalarBytes : List UInt8}
    {ctx : Ctx} {checked : Source.Ownership.State} {out : Out}
    {entry : Source.Ownership.Entry} {var : Var}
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
    (hlift : LogicalBodyLifts logicalPrimitives primitives (joins.insert decl)
      (entry.set sw.token { var with kind := .owned 0 }) frame
      (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
        (.scalar (.uint8 1))) body)
    (hreads : ReadsIn (fun y => y.name ∉ sw.flag.name :: sw.token.name :: sw.check.name ::
      sw.released.map (·.1.name)) (fun _ => False) body) :
    ∃ resultM resultC : ExecResult (Runtime.model primitives.withConcreteReferenceEffects),
      Exec (Runtime.model primitives.withConcreteReferenceEffects) joins counted (.jp decl next)
        resultC ∧
      LiftedOwned true frame logicalResult.ghostOfLogical resultM ∧
      ExecResult.AgreesOn (fun y => y.name ∉ sw.flag.name :: sw.token.name :: sw.check.name ::
        sw.released.map (·.1.name)) resultM resultC := by
  cases hcount : object.header.references.isExclusive with
  | true =>
    exact Exec.resetSwitch_mixed_delete_lift_of_body hlets hcheck hsearch hswitch hentry htracks
      hchildren hbacked hlogical hx hlookup hpayload (RefCount.eq_of_isExclusive hcount) hdropped
      hfields htracks.nodup hnodup hfresh horigins hvalue hget hlift hreads
  | false =>
    -- The lifted result is the counted one.
    obtain ⟨resultC, hrunC, hlifted⟩ := Exec.resetSwitch_shared_delete_lift_of_body hcheck hsearch
      hswitch hentry htracks hchildren hbacked hlogical hx hlookup hcount hnodup hfresh horigins
      hvalue hget hlift
    refine ⟨resultC, resultC, hrunC, hlifted, ?_⟩
    cases resultC with
    | returned value state => exact .returned (State.AgreesOn.refl state)
    | unreachable state => exact .unreachable (State.AgreesOn.refl state)

end CertiLean
