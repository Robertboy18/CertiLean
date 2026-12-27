/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Ownership.ResetDeleteLift
public import CertiLean.Simulation.Ownership.ResetReuseFinal
public import CertiLean.Source.Ownership.HeapFields

/-!
# Typed states at the entry of a reuse join point

The moved lift of a `resetjp` reuse at count 1 (`Exec.resetSwitch_mixed_moved_lift`) asks for
`CasesFit` of the body of the target `r` at the moved entry state: the logical state after the
allocation, moved to the reuse cell (`State.reuseMoved`), with the parameter of `r` bound to
`.heap cell`. `CasesFit.ofTyped` gives `CasesFit` from typed variables (`VarsTyped`) and object
fields (`FieldsObjects`) at that state. This module carries both from the logical state before
the allocation to the moved entry state, for every state, and states the lift of
`Exec.resetSwitch_mixed_moved_lift_reads_of_body` at a `FinalTree` body without jumps, with
every premise at the moved entry state replaced by a fact at the logical state after the writes
of the switch (`Exec.resetSwitch_mixed_reuse_lift_logical`, for every program), as a corollary of
`Exec.resetSwitch_mixed_reuse_lift_of_body`, the same lift for every body of `r` that lifts
(`LogicalBodyLifts`) from the moved entry states of `r`. At a count that is not
exclusive the slow arm allocates without a move; `VarsTyped.writeHeap`, `readsObject_writeHeap`
and `FieldsObjects.insert` carry the same facts to the entry of `r` there, and
`Exec.resetSwitch_shared_reuse_lift_logical` states the lift of that case from them (for every
program), as a corollary of `Exec.resetSwitch_shared_reuse_lift_of_body`, the same lift for every
body of `r` that lifts (`LogicalBodyLifts`) from the entry states of `r`. That lift is
`Exec.resetSwitch_shared_lift_of_body` at the body `jp r := …; cases f` of the `resetjp`, which
lifts by `LogicalBodyLifts.reuseJoin_slow`: at every logical state where the flag `f` reads `1`,
the slow arm of the reuse switch and its jump to `r` lift when the body of `r` lifts.
-/

@[expose] public section

namespace CertiLean.Source.Ownership.Invariant

open Lean Lean.Compiler.LCNF CertiLean.Runtime

/-- For every state: typed variables (`VarsTyped`) of `logical` stay typed after the allocation of a
constructor bound to `alloc` at `next`, the move of `next` to `cell` (`State.reuseMoved`) and the
binding of `param` to `.heap cell`, when the variables of types without a reference kind are
neither `param` nor `alloc` (the two read heap references). The renaming keeps objects, tagged
values and values that are no heap reference (`readsObject_reuseMoved` for the reference kinds). -/
theorem VarsTyped.reuseMoved {vars : List (FVarId × Expr)} {logical : Runtime.State}
    {info : CtorInfo} {fields : List Value} {alloc param : FVarId} {cell next : Address}
    (h : VarsTyped vars logical)
    (hrefs : ∀ x ty, (x, ty) ∈ vars → refType ty = none →
      x.name ≠ param.name ∧ x.name ≠ alloc.name) :
    VarsTyped vars ((((logical.allocateConstructor info fields).1.write alloc
      (.heap next)).reuseMoved cell next).write param (.heap cell)) := by
  intro x ty hmem
  obtain ⟨value, hread, hfit⟩ := h x ty hmem
  cases hty : refType ty with
  | none =>
    rw [hty] at hfit
    obtain ⟨hp, ha⟩ := hrefs x ty hmem hty
    refine ⟨value.rename (reuseRename cell next), ?_, fun address heq => ?_⟩
    · rw [State.read_write_of_name_ne _ _ _ _ hp]
      show (((logical.allocateConstructor info fields).1.write alloc (.heap next)).read x).map
        (Value.rename (reuseRename cell next)) = _
      rw [State.read_write_of_name_ne _ _ _ _ ha, State.read_allocateConstructor, hread]
      rfl
    · cases value <;> simp_all [Value.rename]
  | some definite =>
    rw [hty] at hfit
    exact readsObject_reuseMoved ⟨value, hread, hfit⟩

/-- For every state: `State.reuseMoved` keeps `FieldsObjects`, since the renaming keeps objects. -/
theorem FieldsObjects.reuseMoved {state : Runtime.State} {cell next : Address}
    (h : FieldsObjects state) : FieldsObjects (state.reuseMoved cell next) := by
  intro address object objectFields usizeFields scalarBytes hlookup hpayload
  have hlookup' : (state.heap (reuseUnrename cell next address)).map
      (HeapObject.rename (reuseRename cell next)) = some object := hlookup
  cases horig : state.heap (reuseUnrename cell next address) with
  | none =>
    rw [horig] at hlookup'
    cases hlookup'
  | some original =>
    rw [horig] at hlookup'
    injection hlookup' with heq
    subst heq
    cases hp : original.payload with
    | constructor fs us ss =>
      simp only [HeapObject.rename, hp, Payload.rename, Payload.constructor.injEq] at hpayload
      obtain ⟨rfl, -, -⟩ := hpayload
      intro v hv
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      exact (h _ _ _ _ _ horig hp w hw).rename _
    | _ => simp [HeapObject.rename, hp, Payload.rename] at hpayload

/-- For every state: `FieldsObjects` of `logical` holds after the allocation of a constructor at
object fields `fields` bound to `alloc`, the move of `next` to `cell` and the binding of `param`
(`FieldsObjects.insert`, then `FieldsObjects.reuseMoved`; the writes keep the heap). -/
theorem FieldsObjects.reuseMoved_entry {logical : Runtime.State} {info : CtorInfo}
    {fields : List Value} {alloc param : FVarId} {cell next : Address}
    (h : FieldsObjects logical) (hfields : allObjectValues fields) :
    FieldsObjects ((((logical.allocateConstructor info fields).1.write alloc
      (.heap next)).reuseMoved cell next).write param (.heap cell)) :=
  FieldsObjects.reuseMoved (state := (logical.allocateConstructor info fields).1.write alloc
    (.heap next))
    (h.insert (object := HeapObject.initialConstructor info fields)
      (fun _ _ _ hpayload => by cases hpayload; exact hfields) rfl)

/-- For every state: a write of a heap reference to `y` keeps `VarsTyped vars` when no variable of
`vars` at a type without a reference kind has the name of `y`; a heap reference is an object that
is not tagged, so it fits every reference kind. -/
theorem VarsTyped.writeHeap {vars : List (FVarId × Expr)} {state : Runtime.State} {y : FVarId}
    {address : Address} (h : VarsTyped vars state)
    (hrefs : ∀ x ty, (x, ty) ∈ vars → refType ty = none → x.name ≠ y.name) :
    VarsTyped vars (state.write y (.heap address)) := by
  intro x ty hmem
  by_cases hname : x.name = y.name
  · cases hty : refType ty with
    | none => exact absurd hname (hrefs x ty hmem hty)
    | some definite =>
      exact ⟨.heap address, by simp [State.read_write, hname], trivial, fun _ h => by cases h⟩
  · obtain ⟨value, hread, hfit⟩ := h x ty hmem
    exact ⟨value, by rw [State.read_write_of_name_ne _ _ _ _ hname, hread], hfit⟩

/-- For every state: a variable `x` that reads an object (a tagged one only when `tagged` holds)
reads one after a write of a heap reference to a variable `y`: if `x` has the name of `y` it reads
the reference, which is an object that is not tagged. -/
theorem readsObject_writeHeap {state : Runtime.State} {x y : FVarId} {address : Address}
    {tagged : Prop}
    (h : ∃ value, state.read x = some value ∧ value.IsObject ∧
      ∀ payload, value = .tagged payload → tagged) :
    ∃ value, (state.write y (.heap address)).read x = some value ∧ value.IsObject ∧
      ∀ payload, value = .tagged payload → tagged := by
  rw [State.read_write]
  split
  · exact ⟨_, rfl, trivial, fun _ h => by cases h⟩
  · exact h

end CertiLean.Source.Ownership.Invariant

namespace CertiLean

open Lean Lean.Compiler.LCNF Source.Ownership Source.Ownership.Invariant CertiLean.Runtime

/-- **The lift of a `resetjp` reuse at count 1, for every body of `r` that lifts.** For every
program: `Exec.resetSwitch_mixed_moved_lift_reads_of_body` with the backers of the borrowed records
of `rEntry` in the domain of `r` (`hbackersR`) and the logical runs of the body of `r` lifting
(`LogicalBodyLifts`) from every moved entry state of `r` that the checker accepts the body from:
the logical state after the writes of the switch (`check`, `token`, `flag`), the allocation of the
constructor from fields that are objects and the binding of the allocated variable to its
address, moved to the reuse cell, with the parameter of `r` bound to `.heap cell`. -/
theorem Exec.resetSwitch_mixed_reuse_lift_of_body
    {primitives logicalPrimitives : Runtime.Primitives} {joins : JoinEnv}
    {fuel : Nat} {decl : FunDecl .impure}
    {next : Code .impure} {sw : ResetSwitch} {logical counted : Runtime.State}
    {logicalResult : ExecResult (logicalModel logicalPrimitives)}
    {frame kept dropped : List Value} {cell : Address} {object : HeapObject}
    {objectFields : List Value} {usizeFields : List UInt64} {scalarBytes : List UInt8}
    {ctx : Ctx} {checked : Source.Ownership.State} {out : Out}
    {entry rEntry : Source.Ownership.Entry}
    {rdecl : FunDecl .impure} {cases : Cases .impure} {rsw : ReuseSwitch}
    (hletsR : logicalPrimitives.LetRenaming) (hletsO : primitives.LetObservation)
    (hcheck : checkCodeWithFuel (fuel + 3) ctx checked (.jp decl next) = .ok out)
    (hsearch : ctx.search = false) (hswitch : resetSwitchOf? (fuel + 2) decl next = some sw)
    (hentry : ctx.entries.lookup decl.fvarId = some entry)
    (htracks : Tracks logicalPrimitives.byteOrder checked frame [] logical counted)
    (hbacked : Backed checked frame logical counted) (hchildren : ChildrenPresent counted)
    (hbelow : BelowNext (rsw.alloc.fvarId.name :: sw.flag.name :: sw.token.name ::
      sw.check.name :: sw.released.map (fun p : FVarId × Nat => p.1.name)) logical)
    (hlogical : Exec (logicalModel logicalPrimitives) (joins.insert decl) logical next
      logicalResult)
    (hx : counted.read sw.origin = some (.heap cell)) (hlookup : counted.heap cell = some object)
    (hpayload : object.payload = .constructor objectFields usizeFields scalarBytes)
    (hexclusive : object.header.references = .singleThreaded 1)
    (hdropped : sw.released.map (fun p => objectFields[p.2]?) = dropped.map some)
    (hfields : objectFields.Perm (dropped ++ kept))
    (hbound : ∀ z ∈ sw.masked, (logical.read z).isSome)
    (hnodup : (decl.params.toList.map (fun p : Param .impure => p.fvarId.name)).Nodup)
    (hfresh : ∀ x ∈ checked.map Prod.fst, ∀ param ∈ decl.params.toList,
      x.name ≠ param.fvarId.name)
    (horigins : EntryOrigins ⟨decl.params.toList, checked.map Prod.fst, entry⟩)
    (hvalue : decl.value = .jp rdecl (.cases cases)) (hdiscr : cases.discr = sw.flag)
    (hunique : ∀ pair ∈ entry, ∀ origin size,
      pair.2.kind = .token (some sw.flag) origin size → pair.1 = sw.token)
    (hreuse : reuseSwitchOf? fuel sw.token cases.alts.toList = some rsw)
    (hscalars : rsw.scalars = []) (hinfo : rsw.info.isRef = true)
    (htype : (refType rsw.alloc.type).isSome = true)
    (hother : object.header.other = rsw.info.size)
    (hscalarFree : rsw.info.usize = 0 ∧ rsw.info.ssize = 0)
    (hreference : rsw.info.isScalar = false)
    (hallocFresh : ∀ x ∈ entry.map Prod.fst, x.name ≠ rsw.alloc.fvarId.name)
    (hargs : ∀ y, Arg.fvar y ∈ rsw.args → y.name ∉ rsw.alloc.fvarId.name :: sw.flag.name ::
      sw.token.name :: sw.check.name :: sw.released.map (fun p : FVarId × Nat => p.1.name))
    (hobjects : ∀ y, Arg.fvar y ∈ rsw.args → ∃ value, logical.read y = some value ∧
      value.IsObject)
    (hpending : ∀ x, PendingOrigin entry sw.token x →
      (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
        (.scalar (.uint8 1))).read x ≠ some (.heap cell))
    (htarget : rsw.target = rdecl.fvarId)
    (hrEntry : ctx.entries.lookup rdecl.fvarId = some rEntry)
    (hrtypes : ∀ param ∈ rdecl.params.toList, (refType param.type).isSome = true)
    (hrfresh : ∀ x ∈ rsw.alloc.fvarId :: entry.map Prod.fst, ∀ param ∈ rdecl.params.toList,
      x.name ≠ param.fvarId.name)
    (hrorigins : EntryOrigins ⟨rdecl.params.toList, entry.map Prod.fst, rEntry⟩)
    (liveB : FVarId → Bool)
    (hreadsB : codeReadsOnly liveB (fun _ => false) rdecl.value = true)
    (hliveB : ∀ y, liveB y = true → y.name ∉ rsw.alloc.fvarId.name :: sw.flag.name ::
        sw.token.name :: sw.check.name :: sw.released.map (fun p : FVarId × Nat => p.1.name) ∧
      ((∃ p ∈ rdecl.params.toList, y.name = p.fvarId.name) ∨
        (y ∈ entry.map Prod.fst ∧ Source.Ownership.State.alive rEntry y = true) ∨
        logical.read y = none))
    (hbackersR : entryBackers ⟨rdecl.params.toList, entry.map Prod.fst, rEntry⟩ = true)
    (hbody : ∀ (fields : List Value) (param : Param .impure) (address : Address) (rOut : Out),
      rdecl.params.toList = [param] → allObjectValues fields →
      checkCodeWithFuel (fuel + 1) ctx rEntry rdecl.value = .ok rOut →
      LogicalBodyLifts logicalPrimitives primitives ((joins.insert decl).insert rdecl) rEntry frame
        (((((((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write
          sw.flag (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write
          rsw.alloc.fvarId (.heap address)).reuseMoved cell address).write param.fvarId
          (.heap cell)) rdecl.value) :
    ∃ (atJump : Runtime.State) (param : Param .impure)
      (movedResult : ExecResult (logicalModel logicalPrimitives))
      (resultM resultC : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)),
      rdecl.params.toList = [param] ∧
      ExecResult.RenamedOn (reuseRename cell atJump.next)
        (fun y => y.name = param.fvarId.name ∨ y.name ∉ rsw.alloc.fvarId.name :: sw.flag.name ::
          sw.token.name :: sw.check.name :: sw.released.map (fun p : FVarId × Nat => p.1.name) ∧
          ((y ∈ entry.map Prod.fst ∧ Source.Ownership.State.alive rEntry y = true) ∨
            logical.read y = none)) logicalResult movedResult ∧
      Exec (Runtime.model primitives.withConcreteReferenceEffects) joins counted (.jp decl next)
        resultC ∧
      LiftedOwned true frame movedResult.ghostOfLogical resultM ∧
      ExecResult.AgreesOn (fun y => y.name ∉ rsw.alloc.fvarId.name :: sw.flag.name ::
        sw.token.name :: sw.check.name :: sw.released.map (fun p : FVarId × Nat => p.1.name))
        resultM resultC := by
  obtain ⟨atJump, _, fields, param, rOut, hparams, hobjectFields, hcheckR, h⟩ :=
    Exec.resetSwitch_mixed_moved_lift_reads_of_body (primitives := primitives) (joins := joins)
      hletsR hletsO hcheck hsearch hswitch hentry htracks hbacked hchildren hbelow hlogical hx
      hlookup hpayload hexclusive hdropped hfields hbound hnodup hfresh horigins hvalue hdiscr
      hunique hreuse hscalars hinfo htype hother hscalarFree hreference hallocFresh hargs hobjects
      hpending htarget hrEntry hrtypes hrfresh hrorigins liveB hreadsB hliveB
  obtain ⟨movedResult, resultM, resultC, hrenamed, hrun, hlifted, hagree⟩ :=
    h (hbody fields param atJump.next rOut hparams hobjectFields hcheckR) (Or.inl hbackersR)
  exact ⟨atJump, param, movedResult, resultM, resultC, hparams, hrenamed, hrun, hlifted, hagree⟩

/-- **The lift of a `resetjp` reuse at count 1 from the logical state.** For every program:
`Exec.resetSwitch_mixed_moved_lift_reads_of_body` at a `FinalTree` body without jumps
(`LogicalBodyLifts.of_finalTree`), with its three premises at the moved entry state of `r` given
by facts at the logical state after the writes of the switch (`check`, `token`, `flag`):
the backers of the borrowed records of `rEntry` lie in the domain of `r` (`hbackersR`); the
variables `vars` read objects there (`hvarsL`, carried to the moved entry state by
`readsObject_reuseMoved`); `CasesFit` of the body of `r` holds at every state where the variables
`varsR` are typed and the object fields are objects (`hfit`), which holds at the moved entry state
by `VarsTyped.reuseMoved` (the variables of `varsR` without a reference type are neither the
parameter of `r` nor the allocated variable) and `FieldsObjects.reuseMoved_entry` (the fields of
the allocation are objects). The local functions of the statement carry their argument types, so
that the statement elaborates without postponed lambdas.
This is `Exec.resetSwitch_mixed_reuse_lift_of_body` at a `FinalTree` body without jumps
(`LogicalBodyLifts.of_finalTree`). -/
theorem Exec.resetSwitch_mixed_reuse_lift_logical
    {primitives logicalPrimitives : Runtime.Primitives} {joins : JoinEnv}
    {fuel : Nat} {decl : FunDecl .impure}
    {next : Code .impure} {sw : ResetSwitch} {logical counted : Runtime.State}
    {logicalResult : ExecResult (logicalModel logicalPrimitives)}
    {frame kept dropped : List Value} {cell : Address} {object : HeapObject}
    {objectFields : List Value} {usizeFields : List UInt64} {scalarBytes : List UInt8}
    {ctx : Ctx} {checked : Source.Ownership.State} {out : Out}
    {entry rEntry : Source.Ownership.Entry}
    {rdecl : FunDecl .impure} {cases : Cases .impure} {rsw : ReuseSwitch}
    {signs : Name → Option (List Bool)} {names : List Name} {vars : List FVarId}
    {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop}
    (hletsR : logicalPrimitives.LetRenaming) (hletsO : primitives.LetObservation)
    (hcheck : checkCodeWithFuel (fuel + 3) ctx checked (.jp decl next) = .ok out)
    (hsearch : ctx.search = false) (hswitch : resetSwitchOf? (fuel + 2) decl next = some sw)
    (hentry : ctx.entries.lookup decl.fvarId = some entry)
    (htracks : Tracks logicalPrimitives.byteOrder checked frame [] logical counted)
    (hbacked : Backed checked frame logical counted) (hchildren : ChildrenPresent counted)
    (hbelow : BelowNext (rsw.alloc.fvarId.name :: sw.flag.name :: sw.token.name ::
      sw.check.name :: sw.released.map (fun p : FVarId × Nat => p.1.name)) logical)
    (hlogical : Exec (logicalModel logicalPrimitives) (joins.insert decl) logical next
      logicalResult)
    (hx : counted.read sw.origin = some (.heap cell)) (hlookup : counted.heap cell = some object)
    (hpayload : object.payload = .constructor objectFields usizeFields scalarBytes)
    (hexclusive : object.header.references = .singleThreaded 1)
    (hdropped : sw.released.map (fun p => objectFields[p.2]?) = dropped.map some)
    (hfields : objectFields.Perm (dropped ++ kept))
    (hbound : ∀ z ∈ sw.masked, (logical.read z).isSome)
    (hnodup : (decl.params.toList.map (fun p : Param .impure => p.fvarId.name)).Nodup)
    (hfresh : ∀ x ∈ checked.map Prod.fst, ∀ param ∈ decl.params.toList,
      x.name ≠ param.fvarId.name)
    (horigins : EntryOrigins ⟨decl.params.toList, checked.map Prod.fst, entry⟩)
    (hvalue : decl.value = .jp rdecl (.cases cases)) (hdiscr : cases.discr = sw.flag)
    (hunique : ∀ pair ∈ entry, ∀ origin size,
      pair.2.kind = .token (some sw.flag) origin size → pair.1 = sw.token)
    (hreuse : reuseSwitchOf? fuel sw.token cases.alts.toList = some rsw)
    (hscalars : rsw.scalars = []) (hinfo : rsw.info.isRef = true)
    (htype : (refType rsw.alloc.type).isSome = true)
    (hother : object.header.other = rsw.info.size)
    (hscalarFree : rsw.info.usize = 0 ∧ rsw.info.ssize = 0)
    (hreference : rsw.info.isScalar = false)
    (hallocFresh : ∀ x ∈ entry.map Prod.fst, x.name ≠ rsw.alloc.fvarId.name)
    (hargs : ∀ y, Arg.fvar y ∈ rsw.args → y.name ∉ rsw.alloc.fvarId.name :: sw.flag.name ::
      sw.token.name :: sw.check.name :: sw.released.map (fun p : FVarId × Nat => p.1.name))
    (hobjects : ∀ y, Arg.fvar y ∈ rsw.args → ∃ value, logical.read y = some value ∧
      value.IsObject)
    (hpending : ∀ x, PendingOrigin entry sw.token x →
      (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
        (.scalar (.uint8 1))).read x ≠ some (.heap cell))
    (htarget : rsw.target = rdecl.fvarId)
    (hrEntry : ctx.entries.lookup rdecl.fvarId = some rEntry)
    (hrtypes : ∀ param ∈ rdecl.params.toList, (refType param.type).isSome = true)
    (hrfresh : ∀ x ∈ rsw.alloc.fvarId :: entry.map Prod.fst, ∀ param ∈ rdecl.params.toList,
      x.name ≠ param.fvarId.name)
    (hrorigins : EntryOrigins ⟨rdecl.params.toList, entry.map Prod.fst, rEntry⟩)
    (htree : FinalTree logicalPrimitives primitives signs (fun _ => []) false names vars
      rdecl.value)
    (hsigns : ∀ function flags, signs function = some flags → signature ctx function = some flags)
    (htyped : LetsHold LetTyped rdecl.value)
    (hnoShared : LetsHold (fun decl => ∀ x, decl.value ≠ .isShared x) rdecl.value)
    (hjoinsNoShared : ∀ ⦃fvarId : FVarId⦄ ⦃decl' : FunDecl .impure⦄,
      ((joins.insert decl).insert rdecl) fvarId = some decl' →
      LetsHold (fun decl => ∀ x, decl.value ≠ .isShared x) decl'.value)
    (hnames : ∀ pair ∈ rEntry, pair.1.name ∈ names) (hnoSwitch : NoSwitch rEntry)
    (htakes : ∀ x ∈ vars, takesTokenAt rEntry x = true) (liveB : FVarId → Bool)
    (hreadsB : codeReadsOnly liveB (fun _ => false) rdecl.value = true)
    (hliveB : ∀ y, liveB y = true → y.name ∉ rsw.alloc.fvarId.name :: sw.flag.name ::
        sw.token.name :: sw.check.name :: sw.released.map (fun p : FVarId × Nat => p.1.name) ∧
      ((∃ p ∈ rdecl.params.toList, y.name = p.fvarId.name) ∨
        (y ∈ entry.map Prod.fst ∧ Source.Ownership.State.alive rEntry y = true) ∨
        logical.read y = none))
    (hbackersR : entryBackers ⟨rdecl.params.toList, entry.map Prod.fst, rEntry⟩ = true)
    (hvarsL : ∀ x ∈ vars, ∃ value, (((logical.write sw.check (.scalar (.uint8 1))).write sw.token
        .erased).write sw.flag (.scalar (.uint8 1))).read x = some value ∧ value.IsObject ∧
      ∀ payload, value = .tagged payload →
        (rEntry.get? x).any (fun v : Source.Ownership.Var => !v.definite))
    {varsR : List (FVarId × Expr)}
    (htypedL : VarsTyped varsR (((logical.write sw.check (.scalar (.uint8 1))).write sw.token
      .erased).write sw.flag (.scalar (.uint8 1))))
    (hrefs : ∀ x ty, (x, ty) ∈ varsR → refType ty = none → ∀ param ∈ rdecl.params.toList,
      x.name ≠ param.fvarId.name ∧ x.name ≠ rsw.alloc.fvarId.name)
    (hfieldsL : FieldsObjects (((logical.write sw.check (.scalar (.uint8 1))).write sw.token
      .erased).write sw.flag (.scalar (.uint8 1))))
    (hfit : ∀ state, VarsTyped varsR state → FieldsObjects state →
      CasesFit (Source.ghostRC (Runtime.model logicalPrimitives)) AltValue jumps state
        rdecl.value) :
    ∃ (atJump : Runtime.State) (param : Param .impure)
      (movedResult : ExecResult (logicalModel logicalPrimitives))
      (resultM resultC : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)),
      rdecl.params.toList = [param] ∧
      ExecResult.RenamedOn (reuseRename cell atJump.next)
        (fun y => y.name = param.fvarId.name ∨ y.name ∉ rsw.alloc.fvarId.name :: sw.flag.name ::
          sw.token.name :: sw.check.name :: sw.released.map (fun p : FVarId × Nat => p.1.name) ∧
          ((y ∈ entry.map Prod.fst ∧ Source.Ownership.State.alive rEntry y = true) ∨
            logical.read y = none)) logicalResult movedResult ∧
      Exec (Runtime.model primitives.withConcreteReferenceEffects) joins counted (.jp decl next)
        resultC ∧
      LiftedOwned true frame movedResult.ghostOfLogical resultM ∧
      ExecResult.AgreesOn (fun y => y.name ∉ rsw.alloc.fvarId.name :: sw.flag.name ::
        sw.token.name :: sw.check.name :: sw.released.map (fun p : FVarId × Nat => p.1.name))
        resultM resultC := by
  refine Exec.resetSwitch_mixed_reuse_lift_of_body hletsR hletsO hcheck hsearch hswitch hentry
    htracks hbacked hchildren hbelow hlogical hx hlookup hpayload hexclusive hdropped hfields
    hbound hnodup hfresh horigins hvalue hdiscr hunique hreuse hscalars hinfo htype hother
    hscalarFree hreference hallocFresh hargs hobjects hpending htarget hrEntry hrtypes hrfresh
    hrorigins liveB hreadsB hliveB hbackersR
    fun fields param address rOut hparams hobjectFields hcheckR => ?_
  have hparam : param ∈ rdecl.params.toList := by
    rw [hparams]
    exact List.mem_singleton_self _
  have htypedM := VarsTyped.reuseMoved (info := rsw.info) (fields := fields)
    (alloc := rsw.alloc.fvarId) (param := param.fvarId) (cell := cell) (next := address)
    htypedL fun x ty hmem hty => hrefs x ty hmem hty param hparam
  have hfieldsM := FieldsObjects.reuseMoved_entry (info := rsw.info) (alloc := rsw.alloc.fvarId)
    (param := param.fvarId) (cell := cell) (next := address) hfieldsL hobjectFields
  have hreadsM := fun x (hx : x ∈ vars) => readsObject_reuseMoved (info := rsw.info)
    (fields := fields) (alloc := rsw.alloc.fvarId) (param := param.fvarId) (cell := cell)
    (next := address) (hvarsL x hx)
  exact LogicalBodyLifts.of_finalTree (objects := fun _ => []) (grows := false) htree hsigns
    (fun _ _ _ _ => ctorsAt_nil _ _) (fun h => Bool.noConfusion h) htyped hnoShared
    hjoinsNoShared (hfit _ htypedM hfieldsM) hcheckR hnames hnoSwitch htakes hreadsM

/-- An argument list evaluates in `logicalModel` as in `Runtime.model`, the converse of
`EvalArgs.ofLogical`: both read variables with `State.read` and evaluate `◾` to `Value.erased`. -/
theorem EvalArgs.toLogical {primitives logicalPrimitives : Runtime.Primitives}
    {state : Runtime.State} :
    ∀ {args : List (Arg .impure)} {values : List Value},
      EvalArgs (Runtime.model primitives) state args values →
      EvalArgs (logicalModel logicalPrimitives) state args values
  | _, _, .nil => .nil
  | _, _, .cons .erased rest => .cons .erased (EvalArgs.toLogical rest)
  | _, _, .cons (.fvar h) rest => .cons (.fvar h) (EvalArgs.toLogical rest)

/-- **The slow arm of a reuse switch after its target join point, for every body of the target
that lifts.** For every program, at every logical state where the flag `f` of the switch reads
`1`: the body `jp r := …; cases f` of a `resetjp`, with the reuse switch `cases f` on the token
`t` of `f` (`reuseSwitch`), whose slow arm allocates a constructor with fields at a reference type,
has no scalar stores and jumps to `r`, lifts (`LogicalBodyLifts`) when the body of `r` lifts from
every entry state of `r` that the checker accepts the body from: the logical state after the
allocation of the constructor from fields that are objects and the binding of the allocated
variable and of the parameter of `r` to its address. `Exec.reuseSwitch_slow_of_logical` gives
the allocation and `Tracks` and `Backed` after it, `Tracks.jump_entry` and `Backed.jump_entry`
the same facts at the entry of `r`. The logical state has every child present and every object
below `next`, so that no object has an edge into the allocated address. -/
theorem LogicalBodyLifts.reuseJoin_slow {primitives logicalPrimitives : Runtime.Primitives}
    {joins : JoinEnv} {fuel : Nat} {ctx : Ctx} {entry : Source.Ownership.State}
    {rEntry : Source.Ownership.Entry} {frame : List Value} {logical : Runtime.State}
    {rdecl : FunDecl .impure} {cases : Cases .impure} {t origin : FVarId} {size : Nat}
    {rsw : ReuseSwitch} {var flag : Source.Ownership.Var} {out : Out}
    (hsearch : ctx.search = false)
    (hcheck : checkCodeWithFuel (fuel + 2) ctx entry (.jp rdecl (.cases cases)) = .ok out)
    (hflagGet : entry.get? cases.discr = some flag) (hflagKind : flag.kind = .flag)
    (htoken : State.tokenOf? entry cases.discr = some (t, origin, size))
    (hget : entry.get? t = some var)
    (hreuse : reuseSwitchOf? fuel t cases.alts.toList = some rsw)
    (hflag : logical.read cases.discr = some (.scalar (.uint8 1)))
    (hchildren : ChildrenPresent logical) (hbelow : logical.HeapBelowNext)
    (hscalars : rsw.scalars = []) (hinfo : rsw.info.isRef = true)
    (htype : (refType rsw.alloc.type).isSome = true)
    (hallocFresh : ∀ x ∈ entry.map Prod.fst, x.name ≠ rsw.alloc.fvarId.name)
    (htarget : rsw.target = rdecl.fvarId)
    (hrEntry : ctx.entries.lookup rdecl.fvarId = some rEntry)
    (hrtypes : ∀ param ∈ rdecl.params.toList, (refType param.type).isSome = true)
    (hrfresh : ∀ x ∈ rsw.alloc.fvarId :: entry.map Prod.fst, ∀ param ∈ rdecl.params.toList,
      x.name ≠ param.fvarId.name)
    (hrorigins : EntryOrigins ⟨rdecl.params.toList, entry.map Prod.fst, rEntry⟩)
    (hobjects : ∀ y, Arg.fvar y ∈ rsw.args → ∃ value, logical.read y = some value ∧
      value.IsObject)
    (hbackersR : entryBackers ⟨rdecl.params.toList, entry.map Prod.fst, rEntry⟩ = true)
    (hbody : ∀ (fields : List Value) (param : Param .impure) (address : Address) (rOut : Out),
      rdecl.params.toList = [param] → allObjectValues fields →
      checkCodeWithFuel (fuel + 1) ctx rEntry rdecl.value = .ok rOut →
      LogicalBodyLifts logicalPrimitives primitives (joins.insert rdecl) rEntry frame
        (((logical.allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
          (.heap address)).write param.fvarId (.heap address)) rdecl.value) :
    LogicalBodyLifts logicalPrimitives primitives joins entry frame logical
      (.jp rdecl (.cases cases)) := by
  intro result hrun counted htracks hbacked hchildrenC
  obtain ⟨rEntry', hrEntry', hdomain, ⟨rOut, hrcheck⟩, hnext⟩ :=
    checkCodeWithFuel_jp_entry hsearch hcheck
  obtain rfl := Option.some.inj (hrEntry.symm.trans hrEntry')
  rw [resetSwitchOf?_cases] at hnext
  obtain ⟨hkinds, hcases⟩ := hnext
  have hreuseCheck := checkCodeWithFuel_cases_flag hcases hflagGet hflagKind
  -- No object has an edge into the address of the allocation.
  have hedges := heapOwnedCountExcept_next_eq_zero hchildren hbelow htracks.rel.erasure
    htracks.rel.next []
  obtain ⟨fields, args, join, slow, slowOut, hargs, hjoin, hjmp, hkeys, -, hfields, htracksSlow,
      hlogicalRun, hretail, hslowBacked⟩ :=
    Exec.reuseSwitch_slow_of_logical (primitives := primitives) (joins := joins.insert rdecl)
      hreuseCheck htoken hreuse htracks hget hflag hscalars hinfo htype hallocFresh
      List.not_mem_nil hedges ((Exec.joinPoint_iff _ _ _ _ _ _).1 hrun)
  -- The jump goes to `r`.
  rw [htarget] at hjoin hjmp hlogicalRun hretail
  obtain rfl : (⟨rdecl.params.toList, entry.map (·.1), rEntry⟩ : Join) = join := by
    simpa [List.lookup] using hjoin
  have hins : ∀ env : JoinEnv, (env.insert rdecl) rdecl.fvarId = some rdecl := fun env => by
    simp [JoinEnv.insert]
  obtain ⟨ldecl, lvalues, lbound, hldecl, hlargs, hlbind, hlbody⟩ :=
    (Exec.jump_iff _ _ _ _ _ _).mp hlogicalRun
  rw [hins] at hldecl
  obtain rfl := Option.some.inj hldecl
  rw [hargs] at hlargs
  cases hlargs with
  | cons hl hlrest =>
  cases hlrest
  cases hl with
  | fvar hl =>
  have hlread : ∀ {s : Runtime.State} {x : FVarId} {v : Value},
      (logicalModel logicalPrimitives).read s x = some v → s.read x = some v := fun h => h
  have hl' := hlread hl
  simp only [State.read_write, ↓reduceIte] at hl'
  obtain rfl := Option.some.inj hl'
  obtain ⟨param, hparams, rfl⟩ := bindParams_eq_some_singleton hlbind
  -- `Tracks` at the entry of `r`.
  have hnodupEntry : (entry.map (·.1)).Nodup := by
    have h := htracksSlow.nodup
    rw [hkeys] at h
    exact (List.nodup_cons.mp h).2
  have hfreshEntry : ∀ x ∈ entry.map (·.1), ∀ param ∈ rdecl.params.toList,
      x.name ≠ param.fvarId.name := fun x hx => hrfresh x (List.mem_cons_of_mem _ hx)
  have hnodupParams : (rdecl.params.toList.map (·.fvarId.name)).Nodup := by
    rw [hparams]
    simp
  have hpersistent : ∀ (p : Param .impure) (arg : Arg .impure),
      (p, arg) ∈ rdecl.params.toList.zip [.fvar rsw.alloc.fvarId] →
      ((rEntry.lookup p.fvarId).getD { kind := .owned 0 }).kind = .scalar ∨
        ((rEntry.lookup p.fvarId).getD { kind := .owned 0 }).kind = .persistent → False := by
    intro p arg hmem hkind
    have hp : p ∈ rdecl.params.toList := (List.of_mem_zip hmem).1
    have hk := List.all_eq_true.mp hkinds p hp
    cases hvar : rEntry.lookup p.fvarId with
    | none => simp [hvar] at hk
    | some var =>
      rw [hvar] at hk hkind
      obtain ⟨definite, hdefinite⟩ := Option.isSome_iff_exists.mp (hrtypes p hp)
      simp only [paramEntryKind, hdefinite, Option.getD_some] at hk hkind
      rcases hkind with hkind | hkind <;> rw [hkind] at hk <;> simp at hk
  obtain ⟨countedBound, hcountedBind, htracksEntry⟩ :=
    Tracks.jump_entry (primitives := logicalPrimitives)
      (primitives' := primitives.withConcreteReferenceEffects)
      (bound := (((logical.allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
          (.heap counted.next)).write param.fvarId (.heap counted.next)))
      htracksSlow hjmp hsearch hjoin hkinds (by rw [hargs]; exact .cons (.fvar hl) .nil)
      (fun x hx => hrfresh x (hkeys ▸ hx)) hnodupParams (by rw [hparams]; rfl)
      (nodup_of_entryDomain hdomain hnodupEntry hnodupParams hfreshEntry)
      (mem_of_entryDomain hdomain hnodupEntry hnodupParams hfreshEntry) hrorigins
      (fun x hx => hkeys ▸ List.mem_cons_of_mem _ hx)
      (fun p arg hmem hkind => (hpersistent p arg (hargs ▸ hmem) hkind).elim)
  have hcb : countedBound = (((counted.allocateConstructor rsw.info fields).1.write
      rsw.alloc.fvarId (.heap counted.next)).write param.fvarId (.heap counted.next)) := by
    rw [hparams] at hcountedBind
    exact (Option.some.inj hcountedBind).symm
  subst hcb
  -- `Backed` at the entry of `r` (`Backed.jump_entry`) and present children after the binding.
  obtain ⟨hbackedSlow, hchildrenSlow⟩ := hslowBacked hbacked hchildrenC hobjects
  have hbackedEntry := Backed.jump_entry (primitives := logicalPrimitives)
      (primitives' := primitives.withConcreteReferenceEffects)
      (bound := (((logical.allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
          (.heap counted.next)).write param.fvarId (.heap counted.next)))
      htracksSlow hbackedSlow hjmp hsearch hjoin hkinds
      (by rw [hargs]; exact .cons (.fvar hl) .nil) (fun x hx => hrfresh x (hkeys ▸ hx))
      hnodupParams (by rw [hparams]; rfl) hcountedBind
      (nodup_of_entryDomain hdomain hnodupEntry hnodupParams hfreshEntry)
      (mem_of_entryDomain hdomain hnodupEntry hnodupParams hfreshEntry)
      (fun x hx => (entryDomain_required hdomain hnodupEntry hnodupParams hfreshEntry).2.1
        (List.mem_append_left _ hx))
      (fun x hx => hkeys ▸ List.mem_cons_of_mem _ hx) hbackersR
  -- The fields of the allocation are the values of its arguments, which read objects.
  have hobjectFields : allObjectValues fields :=
    EvalArgs.allObjectValues_logical (logicalPrimitives := logicalPrimitives)
      (EvalArgs.toLogical (EvalArgs.of_read_eq
        (rt := Runtime.model primitives.withConcreteReferenceEffects)
        (by exact fun x => htracks.rel.read x) hfields)) hobjects
  obtain ⟨resultC, hrunC, hlifted⟩ := hbody fields param counted.next rOut hparams
    hobjectFields hrcheck result hlbody _ htracksEntry hbackedEntry (hchildrenSlow.write _ _)
  have hcwrite : ∀ {s : Runtime.State} {x : FVarId} {v : Value}, s.read x = some v →
      (Runtime.model primitives.withConcreteReferenceEffects).read s x = some v := fun h => h
  exact ⟨resultC, Exec.joinPoint (hretail (.jump (hins _)
    (by rw [hargs]; exact .cons (.fvar (hcwrite (by simp [State.read_write]))) .nil)
    hcountedBind hrunC)), hlifted⟩

/-- **The lift of a `resetjp` reuse at a count that is not exclusive, for every body of `r` that
lifts.** For every program: the logical run of `next` lifts to a counted run of `next` from
`counted` (`LiftedOwned`) when the logical runs of the body of the target join point `r` of the
reuse switch lift (`LogicalBodyLifts`) from every entry state of `r` that the checker accepts the
body from: the logical state after the writes of the switch (`check`, `token`, `flag`), the
allocation of the constructor from fields that are objects, and the binding of the allocated
variable and of the parameter of `r` to its address. It is `Exec.resetSwitch_shared_lift_of_body`
at the body `jp r := …; cases f` of the `resetjp`, which lifts by `LogicalBodyLifts.reuseJoin_slow`
at the logical state after the writes of the switch, where `f` reads `1`. -/
theorem Exec.resetSwitch_shared_reuse_lift_of_body
    {primitives logicalPrimitives : Runtime.Primitives}
    {joins : JoinEnv} {fuel : Nat} {decl : FunDecl .impure}
    {next : Code .impure} {sw : ResetSwitch} {logical counted : Runtime.State}
    {logicalResult : ExecResult (logicalModel logicalPrimitives)}
    {frame : List Value} {cell : Address} {object : HeapObject}
    {ctx : Ctx} {checked : Source.Ownership.State} {out : Out}
    {entry rEntry : Source.Ownership.Entry}
    {rdecl : FunDecl .impure} {cases : Cases .impure} {rsw : ReuseSwitch}
    (hcheck : checkCodeWithFuel (fuel + 3) ctx checked (.jp decl next) = .ok out)
    (hsearch : ctx.search = false) (hswitch : resetSwitchOf? (fuel + 2) decl next = some sw)
    (hentry : ctx.entries.lookup decl.fvarId = some entry)
    (htracks : Tracks logicalPrimitives.byteOrder checked frame [] logical counted)
    (hchildren : ChildrenPresent logical) (hbelow : logical.HeapBelowNext)
    (hlogical : Exec (logicalModel logicalPrimitives) (joins.insert decl) logical next
      logicalResult)
    (hx : counted.read sw.origin = some (.heap cell)) (hlookup : counted.heap cell = some object)
    (hshared : object.header.references.isExclusive = false)
    (hchildrenC : ChildrenPresent counted)
    (hnodup : (decl.params.toList.map (fun p : Param .impure => p.fvarId.name)).Nodup)
    (hfresh : ∀ x ∈ checked.map Prod.fst, ∀ param ∈ decl.params.toList,
      x.name ≠ param.fvarId.name)
    (horigins : EntryOrigins ⟨decl.params.toList, checked.map Prod.fst, entry⟩)
    (hvalue : decl.value = .jp rdecl (.cases cases)) (hdiscr : cases.discr = sw.flag)
    (hunique : ∀ pair ∈ entry, ∀ origin size,
      pair.2.kind = .token (some sw.flag) origin size → pair.1 = sw.token)
    (hreuse : reuseSwitchOf? fuel sw.token cases.alts.toList = some rsw)
    (hscalars : rsw.scalars = []) (hinfo : rsw.info.isRef = true)
    (htype : (refType rsw.alloc.type).isSome = true)
    (hallocFresh : ∀ x ∈ entry.map Prod.fst, x.name ≠ rsw.alloc.fvarId.name)
    (htarget : rsw.target = rdecl.fvarId)
    (hrEntry : ctx.entries.lookup rdecl.fvarId = some rEntry)
    (hrtypes : ∀ param ∈ rdecl.params.toList, (refType param.type).isSome = true)
    (hrfresh : ∀ x ∈ rsw.alloc.fvarId :: entry.map Prod.fst, ∀ param ∈ rdecl.params.toList,
      x.name ≠ param.fvarId.name)
    (hrorigins : EntryOrigins ⟨rdecl.params.toList, entry.map Prod.fst, rEntry⟩)
    (hbacked : Backed checked frame logical counted)
    (hobjects : ∀ y, Arg.fvar y ∈ rsw.args → ∃ value, (((logical.write sw.check
        (.scalar (.uint8 1))).write sw.token .erased).write sw.flag (.scalar (.uint8 1))).read y =
        some value ∧ value.IsObject)
    (hbackersR : entryBackers ⟨rdecl.params.toList, entry.map Prod.fst, rEntry⟩ = true)
    (hbody : ∀ (fields : List Value) (param : Param .impure) (address : Address) (rOut : Out),
      rdecl.params.toList = [param] → allObjectValues fields →
      checkCodeWithFuel (fuel + 1) ctx rEntry rdecl.value = .ok rOut →
      LogicalBodyLifts logicalPrimitives primitives ((joins.insert decl).insert rdecl) rEntry frame
        ((((((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
          (.heap address)).write param.fvarId (.heap address)) rdecl.value) :
    ∃ resultC, Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl)
      counted next resultC ∧
      LiftedOwned true frame logicalResult.ghostOfLogical resultC := by
  obtain ⟨entry', hentry', -, hkinds, ⟨outBody, hcheckBody⟩, -⟩ :=
    checkCodeWithFuel_resetJoin_entry hswitch hsearch hcheck
  rw [hentry] at hentry'
  cases hentry'
  rw [hvalue] at hcheckBody
  obtain ⟨flagVar, hflagGet, hflagKind⟩ := get?_flag_of_entryKinds hkinds
  rw [← hdiscr] at hflagGet
  -- The token `t` is bound in the entry state.
  obtain ⟨tokenVar, htokenGet⟩ : ∃ var, entry.get? sw.token = some var := by
    unfold ResetSwitch.entryKinds at hkinds
    simp only [Bool.and_eq_true] at hkinds
    have hkind := hkinds.1
    rw [← get?_eq_lookup] at hkind
    cases h : entry.get? sw.token with
    | none => simp [h] at hkind
    | some var => exact ⟨var, rfl⟩
  obtain ⟨resultC, hrunC, hlifted⟩ := Exec.resetSwitch_shared_lift_of_body
    (primitives := primitives) hcheck hsearch hswitch hentry htracks hchildrenC hbacked hlogical
    hx hlookup hshared hnodup hfresh horigins (by
      rw [hvalue]
      exact LogicalBodyLifts.reuseJoin_slow hsearch hcheckBody hflagGet hflagKind
        (by rw [hdiscr]; exact tokenOf?_of_entryKinds hkinds hunique) htokenGet hreuse
        (by rw [hdiscr]; simp [State.read_write]) hchildren hbelow hscalars hinfo htype
        hallocFresh htarget hrEntry hrtypes hrfresh hrorigins hobjects hbackersR hbody)
  exact ⟨resultC, (Exec.joinPoint_iff _ _ _ _ _ _).1 hrunC, hlifted⟩

/-- **The lift of a `resetjp` reuse at a count that is not exclusive, from the logical state.**
For every program: the logical run of `next` lifts to a counted run of `next` from `counted`
(`LiftedOwned`) when the body of the target join point `r` of the reuse switch is a `FinalTree`
without jumps, with every premise that `Exec.resetSwitch_shared_lift_logical` leaves at the entry
state of `r` given by facts before the `resetjp` and at the logical state after the writes of the
switch (`check`, `token`, `flag`): `checked` is `Backed` at `logical` and `counted`, `counted` has
present children, the arguments of the allocation read objects (`hobjects`), the backers of the
borrowed records of `rEntry` lie in the domain of `r` (`hbackersR`), the variables `vars` read
objects (`hvarsL`, carried to the entry of `r` by `readsObject_writeHeap`), and `CasesFit` of the
body of `r` holds at every state where the variables `varsR` are typed and the object fields are
objects (`hfit`). These two hold at the entry of `r` by `VarsTyped.writeHeap` (the variables of
`varsR` without a reference type are neither the parameter of `r` nor the allocated variable) and
`FieldsObjects.insert` (the fields of the allocation are the values of its arguments,
`EvalArgs.allObjectValues_logical`). This is `Exec.resetSwitch_shared_reuse_lift_of_body` at a
`FinalTree` body without jumps (`LogicalBodyLifts.of_finalTree`). -/
theorem Exec.resetSwitch_shared_reuse_lift_logical
    {primitives logicalPrimitives : Runtime.Primitives}
    {joins : JoinEnv} {fuel : Nat} {decl : FunDecl .impure}
    {next : Code .impure} {sw : ResetSwitch} {logical counted : Runtime.State}
    {logicalResult : ExecResult (logicalModel logicalPrimitives)}
    {frame : List Value} {cell : Address} {object : HeapObject}
    {ctx : Ctx} {checked : Source.Ownership.State} {out : Out}
    {entry rEntry : Source.Ownership.Entry}
    {rdecl : FunDecl .impure} {cases : Cases .impure} {rsw : ReuseSwitch}
    {signs : Name → Option (List Bool)} {names : List Name} {vars : List FVarId}
    {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop}
    (hcheck : checkCodeWithFuel (fuel + 3) ctx checked (.jp decl next) = .ok out)
    (hsearch : ctx.search = false) (hswitch : resetSwitchOf? (fuel + 2) decl next = some sw)
    (hentry : ctx.entries.lookup decl.fvarId = some entry)
    (htracks : Tracks logicalPrimitives.byteOrder checked frame [] logical counted)
    (hchildren : ChildrenPresent logical) (hbelow : logical.HeapBelowNext)
    (hlogical : Exec (logicalModel logicalPrimitives) (joins.insert decl) logical next
      logicalResult)
    (hx : counted.read sw.origin = some (.heap cell)) (hlookup : counted.heap cell = some object)
    (hshared : object.header.references.isExclusive = false)
    (hchildrenC : ChildrenPresent counted)
    (hnodup : (decl.params.toList.map (fun p : Param .impure => p.fvarId.name)).Nodup)
    (hfresh : ∀ x ∈ checked.map Prod.fst, ∀ param ∈ decl.params.toList,
      x.name ≠ param.fvarId.name)
    (horigins : EntryOrigins ⟨decl.params.toList, checked.map Prod.fst, entry⟩)
    (hvalue : decl.value = .jp rdecl (.cases cases)) (hdiscr : cases.discr = sw.flag)
    (hunique : ∀ pair ∈ entry, ∀ origin size,
      pair.2.kind = .token (some sw.flag) origin size → pair.1 = sw.token)
    (hreuse : reuseSwitchOf? fuel sw.token cases.alts.toList = some rsw)
    (hscalars : rsw.scalars = []) (hinfo : rsw.info.isRef = true)
    (htype : (refType rsw.alloc.type).isSome = true)
    (hallocFresh : ∀ x ∈ entry.map Prod.fst, x.name ≠ rsw.alloc.fvarId.name)
    (htarget : rsw.target = rdecl.fvarId)
    (hrEntry : ctx.entries.lookup rdecl.fvarId = some rEntry)
    (hrtypes : ∀ param ∈ rdecl.params.toList, (refType param.type).isSome = true)
    (hrfresh : ∀ x ∈ rsw.alloc.fvarId :: entry.map Prod.fst, ∀ param ∈ rdecl.params.toList,
      x.name ≠ param.fvarId.name)
    (hrorigins : EntryOrigins ⟨rdecl.params.toList, entry.map Prod.fst, rEntry⟩)
    (htree : FinalTree logicalPrimitives primitives signs (fun _ => []) false names vars
      rdecl.value)
    (hsigns : ∀ function flags, signs function = some flags → signature ctx function = some flags)
    (htyped : LetsHold LetTyped rdecl.value)
    (hnoShared : LetsHold (fun decl => ∀ x, decl.value ≠ .isShared x) rdecl.value)
    (hjoinsNoShared : ∀ ⦃fvarId : FVarId⦄ ⦃decl' : FunDecl .impure⦄,
      ((joins.insert decl).insert rdecl) fvarId = some decl' →
      LetsHold (fun decl => ∀ x, decl.value ≠ .isShared x) decl'.value)
    (hbacked : Backed checked frame logical counted)
    (hobjects : ∀ y, Arg.fvar y ∈ rsw.args → ∃ value, (((logical.write sw.check
        (.scalar (.uint8 1))).write sw.token .erased).write sw.flag (.scalar (.uint8 1))).read y =
        some value ∧ value.IsObject)
    (hbackersR : entryBackers ⟨rdecl.params.toList, entry.map Prod.fst, rEntry⟩ = true)
    (hnames : ∀ pair ∈ rEntry, pair.1.name ∈ names) (hnoSwitch : NoSwitch rEntry)
    (htakes : ∀ x ∈ vars, takesTokenAt rEntry x = true)
    (hvarsL : ∀ x ∈ vars, ∃ value, (((logical.write sw.check (.scalar (.uint8 1))).write sw.token
        .erased).write sw.flag (.scalar (.uint8 1))).read x = some value ∧ value.IsObject ∧
      ∀ payload, value = .tagged payload →
        (rEntry.get? x).any (fun v : Source.Ownership.Var => !v.definite))
    {varsR : List (FVarId × Expr)}
    (htypedL : VarsTyped varsR (((logical.write sw.check (.scalar (.uint8 1))).write sw.token
      .erased).write sw.flag (.scalar (.uint8 1))))
    (hrefs : ∀ x ty, (x, ty) ∈ varsR → refType ty = none → ∀ param ∈ rdecl.params.toList,
      x.name ≠ param.fvarId.name ∧ x.name ≠ rsw.alloc.fvarId.name)
    (hfieldsL : FieldsObjects (((logical.write sw.check (.scalar (.uint8 1))).write sw.token
      .erased).write sw.flag (.scalar (.uint8 1))))
    (hfit : ∀ state, VarsTyped varsR state → FieldsObjects state →
      CasesFit (Source.ghostRC (Runtime.model logicalPrimitives)) AltValue jumps state
        rdecl.value) :
    ∃ resultC, Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl)
      counted next resultC ∧
      LiftedOwned true frame logicalResult.ghostOfLogical resultC := by
  refine Exec.resetSwitch_shared_reuse_lift_of_body hcheck hsearch hswitch hentry htracks
    hchildren hbelow hlogical hx hlookup hshared hchildrenC hnodup hfresh horigins hvalue hdiscr
    hunique hreuse hscalars hinfo htype hallocFresh htarget hrEntry hrtypes hrfresh hrorigins
    hbacked hobjects hbackersR fun fields param address rOut hparams hobjectFields hcheckR => ?_
  have hparam : param ∈ rdecl.params.toList := by
    rw [hparams]
    exact List.mem_singleton_self _
  have htypedS := VarsTyped.writeHeap (y := param.fvarId) (address := address)
    (VarsTyped.writeHeap (y := rsw.alloc.fvarId) (address := address)
      (htypedL.ofLocals (state' := ((((logical.write sw.check (.scalar (.uint8 1))).write sw.token
        .erased).write sw.flag (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1) rfl)
      fun x ty hmem hty => (hrefs x ty hmem hty param hparam).2)
    fun x ty hmem hty => (hrefs x ty hmem hty param hparam).1
  have hfieldsS : FieldsObjects ((((((logical.write sw.check (.scalar (.uint8 1))).write sw.token
      .erased).write sw.flag (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write
      rsw.alloc.fvarId (.heap address)).write param.fvarId (.heap address)) :=
    hfieldsL.insert (object := HeapObject.initialConstructor rsw.info fields)
      (fun _ _ _ hpayload => by cases hpayload; exact hobjectFields) rfl
  have hreadsS := fun x (hx : x ∈ vars) => readsObject_writeHeap (y := param.fvarId)
    (address := address) (readsObject_writeHeap (y := rsw.alloc.fvarId)
      (address := address) (hvarsL x hx))
  exact LogicalBodyLifts.of_finalTree (objects := fun _ => []) (grows := false) htree hsigns
    (fun _ _ _ _ => ctorsAt_nil _ _) (fun h => Bool.noConfusion h) htyped hnoShared
    hjoinsNoShared (hfit _ htypedS hfieldsS) hcheckR hnames hnoSwitch htakes hreadsS

end CertiLean
