/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Ownership.ForgetCell
public import CertiLean.Source.Ownership.ResetEntry
public import CertiLean.Source.Ownership.ReuseCheck
public import CertiLean.Source.Ownership.TreeValues
public import CertiLean.Source.Ownership.Typed

import all Lean.Compiler.LCNF.Basic

/-!
# The reuse switch in the body of a `resetjp`

The body of the join point `j (t f)` of an `isShared` switch (`resetSwitchOf?`) ends in the reuse
switch `cases f` on its flag. The checker accepts a `cases` on a flag with `reuseSwitch`, which
reads the token of the flag with `State.tokenOf?`. This module connects the entry state of `j`
to that switch, for every program:

* `Kind.eq_of_beq`: the derived `==` of kinds decides equality.
* `reuseSwitch_slow_check`: an accepted reuse switch accepts the allocation of its slow arm from
  the state without the facts about the reused cell (`State.forgetCell`) with the token recorded
  as `owned 0`, and the jump to the target after it.
* `checkCodeWithFuel_cases_flag`: the checker's acceptance of a `cases` on a variable of kind
  `flag` is `reuseSwitch`.
* `tokenOf?_of_entryKinds`: in an entry state with the kinds of `ResetSwitch.entryKinds`, where no
  variable other than `t` is a token of the flag `f`, the token of `f` is `t`, with the origin and
  size of the switch.
* `get?_flag_of_entryKinds`: in such an entry state the flag `f` is bound with the kind `flag`.
* `reuseSwitch_store_mem`: every value that the fast arm of an accepted reuse switch stores into
  the reused cell is an argument of the allocation of its slow arm.
* `BelowNext.write`: a write of a value below `next` keeps `BelowNext`.
* `Exec.resetSwitch_mixed_reuse`: with count 1, when the body of `j` is the reuse switch `cases f`
  under a join point `r`, the runs of `Exec.resetSwitch_mixed_entry` go on through the reuse
  switch (`Exec.reuseSwitch_related`): the counted run stores into the cell of `x`, the logical
  run allocates, and both continue with the body of the target at related states.
* `Exec.resetSwitch_mixed_reuse_logical`: the same with no counted run
  (`Exec.resetSwitch_mixed_entry_logical`, `Exec.reuseSwitch_related_of_logical`), from present
  children in the counted state and objects in the variable arguments of the allocation in the
  logical state; every counted run of the body of the target from its entry state is a counted
  run of the code after the `resetjp`.
* `Exec.reuseSwitch_slow_jump`: a run of the reuse switch with the flag `1` runs its slow arm,
  the allocation followed by the jump to the target; `Exec.reuseSwitch_slow_of_jump` is the
  converse. `EvalArgs.ofLogical` and
  `EvalArgs.of_read_eq` move argument evaluations between the two models and between states that
  read the same.
* `Exec.ghostOfLogical`: a run of the logical model whose code and join point bodies have no
  `isShared` is a run of `ghostRC (Runtime.model primitives)` (`EvalLet.ghostOfLogical`,
  `ExecResult.ghostOfLogical`), the model of the whole-run lifts.
* `Exec.reuseSwitch_slow_of_logical`: when the logical run takes the slow arm of an accepted reuse
  switch, the counted state evaluates the arguments of the allocation to the same fields, the
  checker accepts the jump to the target, and `Tracks` holds after the same allocation in both
  states; every counted run of the jump from the state after the allocation is a counted run of
  the switch. It needs no counted run. From `Backed` and present children at the switch, and
  objects in the arguments of the allocation, `Backed` and present children hold after it.
* `Exec.reuseSwitch_slow_counted`: on the slow arm of a reuse switch, once the arguments of the
  allocation evaluate to `fields` in the counted state, every counted run of the switch allocates
  the constructor with `fields` and runs the jump to the target.
* `Exec.reuseSwitch_slow_tracks`: when both runs take the slow arm of an accepted reuse switch,
  they allocate the same constructor at the same address, the checker accepts the jump to the
  target, and `Tracks` holds after the allocation; every counted run of the jump from the state
  after the allocation is a counted run of the switch. From `Backed` and present children at the
  switch, and objects in the arguments of the allocation, `Backed` and present children hold after
  the allocation.
* `Exec.resetSwitch_shared_reuse`: `Exec.resetSwitch_lockstep_reuse` from the steps of the slow
  arm of the `isShared` switch, with no counted run.
* `Exec.resetSwitch_lockstep_reuse`: at a count that is not exclusive, the runs of
  `Exec.resetSwitch_lockstep_entry` go on through the slow arm of the reuse switch
  (`Exec.reuseSwitch_slow_tracks`), with `Tracks` after the allocation, and `Backed` and present
  children there when they hold at the entry of `j` and the allocation reads objects; `Backed` at
  the entry of `j` when it holds before the `resetjp` (`Backed.resetEntry`).
* `resetSwitchOf?_cases`: no `isShared` switch follows a join point whose continuation is a
  `cases`.
* `Exec.resetSwitch_shared_target`: `Exec.resetSwitch_lockstep_target` from the steps of the slow
  arm of the `isShared` switch, with no counted run.
* `Exec.resetSwitch_lockstep_target`: when the target of the reuse switch is the join point `r`
  declared in the body of `j`, both runs go on with the body of `r` from states where `Tracks`
  holds for the entry state of `r` (`Tracks.jump_entry`). Every counted run of the body of `r`
  from that state is a counted run of the code after the `resetjp`, so a run built from the entry
  of `r` on (as by a whole-run lift) is a run of the whole switch. When the entry state of `j` is
  `Backed`, the counted state before the `resetjp` has present children, the allocation reads
  objects and the backers of the borrowed records of the entry state of `r` are in its domain
  (`entryBackers`), the entry state of `r` is `Backed` (`Backed.jump_entry`) and the counted state
  there has present children; the entry state of `j` is `Backed` when the state before the
  `resetjp` is.
* `Exec.resetSwitch_shared_lift_of_steps`: when the body of `r` is a `FinalTree` without jumps and
  without `isShared`, the logical run of the code after the `resetjp` lifts to a counted run of it
  (`Tracks.lift_finalTree` at the entry of `r`), from the steps of the slow arm and with no counted
  run (`Exec.SharedLift` names the conclusion). The lift assumes `Backed` and present children at
  the entry state of `r`; a second conjunct derives both from `Backed` and present children before
  the `resetjp`, objects in the arguments of the allocation and `entryBackers`.
* `Exec.resetSwitch_shared_lift_logical`: the same lift at every count that is not exclusive,
  when the counted state has present children: the masked variables read tagged values or
  present objects (`Tracks.resetMasked_present`) and the steps exist
  (`Exec.resetSwitch_slow_steps`), so nothing assumes a counted run.
* `Exec.resetSwitch_shared_lift`: the lift of `Exec.resetSwitch_shared_lift_of_steps` with the
  steps taken from a counted run of the code after the `resetjp`.
-/

@[expose] public section

namespace CertiLean.Source.Ownership

/-- The derived `==` of kinds decides equality. -/
theorem Kind.eq_of_beq {left right : Kind} (h : (left == right) = true) : left = right := by
  change instBEqKind.beq left right = true at h
  cases left <;> cases right <;>
    simp only [instBEqKind.beq, Bool.and_eq_true, beq_iff_eq, reduceCtorEq] at h ⊢ <;>
    simp_all

open Lean Lean.Compiler.LCNF in
/-- The slow arm of an accepted reuse switch `cases f`: the token `t` of `f` with its origin and
size, the switch `sw` that `reuseSwitchOf?` reads off the alternatives and its join point; from the
checker state without the facts about the reused cell (`State.forgetCell`), with `t` recorded as
`owned 0`, the checker accepts the allocation of the slow arm (`letValue`) and the jump to the
target with the allocated variable. -/
theorem reuseSwitch_slow_check {ctx : Ctx} {state : State} {fuel : Nat} {cases : Cases .impure}
    {out : Out} (h : reuseSwitch ctx state fuel cases = .ok out) :
    ∃ (t origin : FVarId) (size : Nat) (sw : ReuseSwitch) (join : Join) (slow : State)
      (slowOut : Out),
      State.tokenOf? state cases.discr = some (t, origin, size) ∧
      reuseSwitchOf? fuel t cases.alts.toList = some sw ∧
      ctx.joins.lookup sw.target = some join ∧
      letValue ctx ((State.forgetCell state t).set t { kind := .owned 0 }) sw.alloc = .ok slow ∧
      jump ctx slow sw.target join [.fvar sw.alloc.fvarId] = .ok slowOut := by
  unfold reuseSwitch at h
  split at h
  · rename_i t origin size htoken
    split at h
    · rename_i sw hsw
      split at h
      · rename_i join hjoin
        obtain ⟨_, -, h⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp h
        obtain ⟨_, -, h⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp h
        obtain ⟨_, -, h⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp h
        split at h
        · obtain ⟨_, -, h⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp h
          obtain ⟨_, -, h⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp h
          obtain ⟨_, -, h⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp h
          obtain ⟨_, -, h⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp h
          obtain ⟨_, -, h⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp h
          obtain ⟨slow, hslow, h⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp h
          obtain ⟨_, -, h⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp h
          obtain ⟨slowOut, hjump, -⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp h
          exact ⟨t, origin, size, sw, join, slow, slowOut, htoken, hsw, hjoin, hslow, hjump⟩
        · cases h
      · cases h
    · cases h
  · cases h

open Lean Lean.Compiler.LCNF in
/-- No `isShared` switch follows a join point whose continuation is a `cases`: the switch starts
with `let c := isShared x`. -/
theorem resetSwitchOf?_cases {fuel : Nat} {decl : FunDecl .impure} {cases : Cases .impure} :
    resetSwitchOf? fuel decl (.cases cases) = none := by
  cases h : resetSwitchOf? fuel decl (.cases cases) with
  | none => rfl
  | some sw =>
    obtain ⟨_, _, _, _, _, _, _, hnext, -⟩ := resetSwitchOf?_eq_some h
    cases hnext

private theorem lookup_eq_of_mem_nodup {β : Type} {l : List (Nat × β)} {i : Nat} {b : β}
    (hnodup : (l.map (·.1)).Nodup) (hmem : (i, b) ∈ l) : l.lookup i = some b := by
  induction l with
  | nil => cases hmem
  | cons p l ih =>
    obtain ⟨j, c⟩ := p
    rw [List.map_cons, List.nodup_cons] at hnodup
    simp only [List.mem_cons, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · simp [List.lookup]
    · have hne : i ≠ j := fun h =>
        hnodup.1 (by rw [← h]; exact List.mem_map_of_mem (f := (·.1)) hmem)
      have hb : (i == j) = false := by simpa using hne
      simp [List.lookup, hb, ih hnodup.2 hmem]

open Lean Lean.Compiler.LCNF in
/-- Every value that the fast arm of an accepted reuse switch stores into the reused cell is an
argument of the allocation of its slow arm. -/
theorem reuseSwitch_store_mem {ctx : Ctx} {state : State} {fuel : Nat} {cases : Cases .impure}
    {out : Out} {t origin : FVarId} {size : Nat} {sw : ReuseSwitch}
    (hcheck : reuseSwitch ctx state fuel cases = .ok out)
    (htoken : State.tokenOf? state cases.discr = some (t, origin, size))
    (hswitch : reuseSwitchOf? fuel t cases.alts.toList = some sw)
    {store : Nat × Arg .impure} (hstore : store ∈ sw.stores) : store.2 ∈ sw.args := by
  obtain ⟨t', origin', size', sw', -, -, htoken', hswitch', -, -, hlength, hnodup, hbelow, hpos,
    -⟩ := reuseSwitch_spec hcheck
  rw [htoken] at htoken'
  cases htoken'
  rw [hswitch] at hswitch'
  cases hswitch'
  obtain ⟨i, a⟩ := store
  have hi : i < size := hbelow _ hstore
  have hi' : i < sw.args.length := hlength ▸ hi
  rcases hpos i hi _ (List.getElem?_eq_getElem hi') with h | ⟨h, -⟩
  · rw [lookup_eq_of_mem_nodup hnodup hstore] at h
    cases h
    exact List.getElem_mem hi'
  · rw [lookup_eq_of_mem_nodup hnodup hstore] at h
    cases h

end CertiLean.Source.Ownership

namespace CertiLean.Source.Ownership.Invariant

open Lean Lean.Compiler.LCNF
open CertiLean.Runtime

/-- The checker accepts `cases x` with `fuel + 1`, where `x` is a `resetjp` flag, exactly as the
reuse switch `reuseSwitch` with `fuel`. -/
theorem checkCodeWithFuel_cases_flag {fuel : Nat} {ctx : Ctx} {state : Ownership.State}
    {cases : Cases .impure} {out : Out} {var : Var}
    (h : checkCodeWithFuel (fuel + 1) ctx state (.cases cases) = .ok out)
    (hget : state.get? cases.discr = some var) (hkind : var.kind = .flag) :
    reuseSwitch ctx state fuel cases = .ok out := by
  simp only [checkCodeWithFuel, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i var' halive
    obtain rfl : var' = var := Option.some.inj ((get?_of_requireAlive halive).symm.trans hget)
    have hflag : (Kind.flag == Kind.flag) = true := rfl
    simpa only [hkind, hflag, ↓reduceIte] using h

/-- In an entry state `entry` with the kinds of `sw.entryKinds`, where every variable that is a
token of the flag `sw.flag` is `sw.token`, the token of `sw.flag` is `sw.token`, with the origin
`sw.origin` and the size `sw.size`. -/
theorem tokenOf?_of_entryKinds {sw : ResetSwitch} {entry : Ownership.State}
    (hkinds : sw.entryKinds entry = true)
    (hunique : ∀ pair ∈ entry, ∀ origin size,
      pair.2.kind = .token (some sw.flag) origin size → pair.1 = sw.token) :
    State.tokenOf? entry sw.flag = some (sw.token, sw.origin, sw.size) := by
  unfold ResetSwitch.entryKinds at hkinds
  simp only [Bool.and_eq_true] at hkinds
  have hkind := hkinds.1
  clear hkinds
  induction entry with
  | nil => simp at hkind
  | cons pair rest ih =>
    obtain ⟨x, var⟩ := pair
    unfold State.tokenOf?
    rw [List.findSome?_cons]
    by_cases hx : x = sw.token
    · subst hx
      have hlookup : List.lookup sw.token ((sw.token, var) :: rest) = some var := by simp
      rw [hlookup, Option.map_some] at hkind
      have hk : var.kind = .token (some sw.flag) sw.origin sw.size :=
        Kind.eq_of_beq (by simpa using hkind)
      simp only [hk, beq_self_eq_true, ↓reduceIte]
    · have hlookup : List.lookup sw.token ((x, var) :: rest) = List.lookup sw.token rest := by
        simp only [List.lookup, beq_eq_false_iff_ne.mpr (Ne.symm hx)]
      rw [hlookup] at hkind
      have hrest := ih (fun pair hpair => hunique pair (List.mem_cons_of_mem _ hpair)) hkind
      unfold State.tokenOf? at hrest
      cases hk : var.kind with
      | token flag origin size =>
        cases flag with
        | none => simpa only [hk] using hrest
        | some flag =>
          by_cases hf : flag = sw.flag
          · subst hf
            exact absurd (hunique _ (List.mem_cons_self ..) origin size hk) hx
          · simpa only [hk, beq_iff_eq, hf, ite_false] using hrest
      | _ => simpa only [hk] using hrest

/-- In an entry state `entry` with the kinds of `sw.entryKinds`, the flag `sw.flag` is bound with
the kind `.flag`. -/
theorem get?_flag_of_entryKinds {sw : ResetSwitch} {entry : Ownership.State}
    (hkinds : sw.entryKinds entry = true) :
    ∃ var, entry.get? sw.flag = some var ∧ var.kind = .flag := by
  unfold ResetSwitch.entryKinds at hkinds
  simp only [Bool.and_eq_true] at hkinds
  have hkind := hkinds.2
  rw [← get?_eq_lookup] at hkind
  cases hget : entry.get? sw.flag with
  | none => simp [hget] at hkind
  | some var => exact ⟨var, rfl, Kind.eq_of_beq (by simpa [hget] using hkind)⟩

/-- A write of a value below `next` keeps `BelowNext dead`: the heap and `next` do not change, and
the written variable reads a value below `next`. -/
theorem BelowNext.write {dead : List Name} {logical : Runtime.State} (h : BelowNext dead logical)
    (x : FVarId) {value : Runtime.Value} (hvalue : value.Below logical.next) :
    BelowNext dead (logical.write x value) := by
  refine ⟨h.heap, h.children, fun y v hy hread => ?_⟩
  rw [State.read_write] at hread
  split at hread
  · cases hread
    exact hvalue
  · exact h.locals y v hy hread

end CertiLean.Source.Ownership.Invariant

namespace CertiLean

open Lean Lean.Compiler.LCNF Source.Ownership Source.Ownership.Invariant CertiLean.Runtime

/-- `Exec.resetSwitch_mixed_entry` followed by `Exec.reuseSwitch_related`, when the body of the
`resetjp` `decl` is `jp r := …; cases f`, the reuse switch on the flag `f` of `sw`. With count 1
the counted run takes the fast arm of the `isShared` switch and then the fast arm of the reuse
switch, which stores into `cell` (`CellStores`); the logical run takes both slow arms, and the
reuse switch allocates at `logical.next` (`Allocation`). Both runs continue with the body of the
target of the reuse switch, at states related by `RelRenamedOutside (reuseRename cell
logical.next) dead`, where `dead` holds the names of the allocated variable, of `f`, `t`, `c` and
of the released fields. The premises beyond those of `Exec.resetSwitch_mixed_entry`: `BelowNext
dead` for the logical state before the switch, no variable of the entry state of `decl` other
than `t` is a token of `f` (`tokenOf?_of_entryKinds`), and the side conditions of
`Exec.reuseSwitch_related` (the cell's header records the size of the constructor, which has no
scalar fields, no argument of the constructor is dead, and the join environments agree at the
target). -/
theorem Exec.resetSwitch_mixed_reuse {primitives logicalPrimitives : Runtime.Primitives}
    {byteOrder : ByteOrder} {joins logicalJoins : JoinEnv} {fuel : Nat} {decl : FunDecl .impure}
    {next : Code .impure} {sw : ResetSwitch} {logical counted : Runtime.State}
    {result : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)}
    {logicalResult : ExecResult (logicalModel logicalPrimitives)}
    {frame kept dropped : List Value} {cell : Address} {object : HeapObject}
    {objectFields : List Value} {usizeFields : List UInt64} {scalarBytes : List UInt8}
    {ctx : Ctx} {checked : Source.Ownership.State} {out : Out} {entry : Source.Ownership.Entry}
    {rdecl : FunDecl .impure} {cases : Cases .impure} {rsw : ReuseSwitch}
    (hcheck : checkCodeWithFuel (fuel + 3) ctx checked (.jp decl next) = .ok out)
    (hsearch : ctx.search = false) (hswitch : resetSwitchOf? (fuel + 2) decl next = some sw)
    (hentry : ctx.entries.lookup decl.fvarId = some entry)
    (htracks : Tracks byteOrder checked frame [] logical counted)
    (hbelow : BelowNext (rsw.alloc.fvarId.name :: sw.flag.name :: sw.token.name ::
      sw.check.name :: sw.released.map (·.1.name)) logical)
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
    (hvalue : decl.value = .jp rdecl (.cases cases)) (hdiscr : cases.discr = sw.flag)
    (hunique : ∀ pair ∈ entry, ∀ origin size,
      pair.2.kind = .token (some sw.flag) origin size → pair.1 = sw.token)
    (hreuse : reuseSwitchOf? fuel sw.token cases.alts.toList = some rsw)
    (hother : object.header.other = rsw.info.size)
    (hscalarFree : rsw.info.usize = 0 ∧ rsw.info.ssize = 0)
    (hreference : rsw.info.isScalar = false)
    (hargs : ∀ y, Arg.fvar y ∈ rsw.args → y.name ∉ rsw.alloc.fvarId.name :: sw.flag.name ::
      sw.token.name :: sw.check.name :: sw.released.map (·.1.name))
    (hjoins : ((logicalJoins.insert decl).insert rdecl) rsw.target =
      ((joins.insert decl).insert rdecl) rsw.target) :
    ∃ (atJump stored stored' : Runtime.State) (allocated : HeapObject)
      (target : FunDecl .impure) (r : Param .impure),
      CellStores cell ((atJump.write sw.token (.heap cell)).write sw.flag (.scalar (.uint8 0)))
        stored ∧
      Allocation (rsw.alloc.fvarId.name :: sw.flag.name :: sw.token.name :: sw.check.name ::
          sw.released.map (·.1.name))
        (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1))) stored' allocated ∧
      ((joins.insert decl).insert rdecl) rsw.target = some target ∧
      target.params.toList = [r] ∧
      Exec (Runtime.model primitives.withConcreteReferenceEffects)
        ((joins.insert decl).insert rdecl) (stored.write r.fvarId (.heap cell)) target.value
        result ∧
      Exec (logicalModel logicalPrimitives) ((logicalJoins.insert decl).insert rdecl)
        (stored'.write r.fvarId (.heap logical.next)) target.value logicalResult ∧
      RelRenamedOutside (reuseRename cell logical.next)
        (rsw.alloc.fvarId.name :: sw.flag.name :: sw.token.name :: sw.check.name ::
          sw.released.map (·.1.name))
        (stored'.write r.fvarId (.heap logical.next)) (stored.write r.fvarId (.heap cell)) := by
  obtain ⟨entry', hentry', -, hkinds, -, hreset⟩ :=
    checkCodeWithFuel_resetJoin_entry hswitch hsearch hcheck
  rw [hentry] at hentry'
  cases hentry'
  obtain ⟨atJump, hbody, hlogicalBody, hrel, ⟨outBody, hcheckBody⟩, hvalues, hcell⟩ :=
    Exec.resetSwitch_mixed_entry hcheck hsearch hswitch hentry htracks hexec hlogical hx hlookup
      hpayload hexclusive hdropped hfields hnodupState hnodup hfresh horigins
  -- The checker accepts the reuse switch at the entry state.
  rw [hvalue] at hcheckBody hbody hlogicalBody
  obtain ⟨rEntry, -, -, -, hnext⟩ := checkCodeWithFuel_jp_entry hsearch hcheckBody
  rw [resetSwitchOf?_cases] at hnext
  obtain ⟨-, hcases⟩ := hnext
  obtain ⟨var, hget, hkind⟩ := get?_flag_of_entryKinds hkinds
  rw [← hdiscr] at hget
  have hreuseCheck := checkCodeWithFuel_cases_flag hcases hget hkind
  -- The names of the switch.
  obtain ⟨t, f, _, _, _, _, hparams, -, -, -, -, hne, -, -, -, -, htoken, hflag⟩ :=
    resetSwitchOf?_eq_some hswitch
  have htf : sw.token.name ≠ sw.flag.name := by
    rw [hparams] at hnodup
    rw [htoken, hflag]
    simpa using hnodup
  obtain ⟨varOrigin, hgetOrigin, -⟩ := resetSwitch_origin_tokens hreset
  have horiginMem : sw.origin ∈ checked.map (·.1) :=
    List.mem_map_of_mem (f := (·.1)) (mem_of_get? hgetOrigin)
  have hot : sw.origin.name ≠ sw.token.name := by
    rw [htoken]
    exact hfresh _ horiginMem t (by rw [hparams]; simp)
  have hof : sw.origin.name ≠ sw.flag.name := by
    rw [hflag]
    exact hfresh _ horiginMem f (by rw [hparams]; simp)
  have hoc : sw.origin.name ≠ sw.check.name := fun h => hne (congrArg FVarId.mk h.symm)
  have hlx : logical.read sw.origin = some (.heap cell) := (htracks.rel.read _).symm.trans hx
  have hscalar : ∀ scalar : Scalar, (Value.scalar scalar).Below logical.next :=
    fun _ _ h => by cases h
  exact ⟨atJump, Exec.reuseSwitch_related (byteOrder := byteOrder) (t := sw.token)
    (origin := sw.origin) (size := sw.size) hreuseCheck hvalues
    ⟨hrel.objects, fun y hy => hrel.read y (fun h => hy (List.mem_cons_of_mem _ h)), hrel.next⟩
    (((hbelow.write _ (hscalar _)).write _ (fun _ h => by cases h)).write _ (hscalar _))
    (by rw [hdiscr]; simp [State.read_write]) (by rw [hdiscr]; simp [State.read_write])
    (by rw [hdiscr]; exact tokenOf?_of_entryKinds hkinds hunique) hreuse
    (by rw [State.read_write_of_name_ne _ _ _ _ htf]; simp [State.read_write])
    (by rw [State.read_write_of_name_ne _ _ _ _ hof, State.read_write_of_name_ne _ _ _ _ hot,
      State.read_write_of_name_ne _ _ _ _ hoc, hlx])
    hcell hother hscalarFree hreference (List.mem_cons_self ..) hargs hjoins
    ((Exec.joinPoint_iff _ _ _ _ _ _).1 hbody) ((Exec.joinPoint_iff _ _ _ _ _ _).1 hlogicalBody)⟩

/-- `Exec.resetSwitch_mixed_entry_logical` followed by `Exec.reuseSwitch_related_of_logical`: the
lift step of `Exec.resetSwitch_mixed_reuse` with no counted run. With count 1, when the body of the
`resetjp` `decl` is `jp r := …; cases f`, the reuse switch on the flag `f` of `sw`, and the counted
state has present children: the logical run takes both slow arms and allocates at `logical.next`
(`Allocation`); in the counted state, after the fast arm of the `isShared` switch, whose decrements
reach the heap and `next` of the state `atJump` at its jump (`Decrements`), the fast arm of the
reuse switch stores into `cell` (`CellStores`). The states at the entry of the target of the reuse
switch are related by `RelRenamedOutside (reuseRename cell logical.next) dead`, the logical run
continues with the body of the target from the second, every counted run of that body from the first
is a counted run of the code after the `resetjp`, and `cell` after the stores holds, up to its
count, the initial constructor object of the logical values of the arguments. The premises beyond
those of `Exec.resetSwitch_mixed_reuse` (without its counted run and without the duplicate-free
checker state): present children in the counted state, and every variable argument of the allocation
holds an object in the logical state. -/
theorem Exec.resetSwitch_mixed_reuse_logical {primitives logicalPrimitives : Runtime.Primitives}
    {byteOrder : ByteOrder} {joins logicalJoins : JoinEnv} {fuel : Nat} {decl : FunDecl .impure}
    {next : Code .impure} {sw : ResetSwitch} {logical counted : Runtime.State}
    {logicalResult : ExecResult (logicalModel logicalPrimitives)}
    {frame kept dropped : List Value} {cell : Address} {object : HeapObject}
    {objectFields : List Value} {usizeFields : List UInt64} {scalarBytes : List UInt8}
    {ctx : Ctx} {checked : Source.Ownership.State} {out : Out} {entry : Source.Ownership.Entry}
    {rdecl : FunDecl .impure} {cases : Cases .impure} {rsw : ReuseSwitch}
    (hcheck : checkCodeWithFuel (fuel + 3) ctx checked (.jp decl next) = .ok out)
    (hsearch : ctx.search = false) (hswitch : resetSwitchOf? (fuel + 2) decl next = some sw)
    (hentry : ctx.entries.lookup decl.fvarId = some entry)
    (htracks : Tracks byteOrder checked frame [] logical counted)
    (hchildren : ChildrenPresent counted)
    (hbelow : BelowNext (rsw.alloc.fvarId.name :: sw.flag.name :: sw.token.name ::
      sw.check.name :: sw.released.map (·.1.name)) logical)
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
    (hvalue : decl.value = .jp rdecl (.cases cases)) (hdiscr : cases.discr = sw.flag)
    (hunique : ∀ pair ∈ entry, ∀ origin size,
      pair.2.kind = .token (some sw.flag) origin size → pair.1 = sw.token)
    (hreuse : reuseSwitchOf? fuel sw.token cases.alts.toList = some rsw)
    (hother : object.header.other = rsw.info.size)
    (hscalarFree : rsw.info.usize = 0 ∧ rsw.info.ssize = 0)
    (hreference : rsw.info.isScalar = false)
    (hargs : ∀ y, Arg.fvar y ∈ rsw.args → y.name ∉ rsw.alloc.fvarId.name :: sw.flag.name ::
      sw.token.name :: sw.check.name :: sw.released.map (·.1.name))
    (hobjects : ∀ y, Arg.fvar y ∈ rsw.args → ∃ value, logical.read y = some value ∧
      value.IsObject)
    (hjoins : ((logicalJoins.insert decl).insert rdecl) rsw.target =
      ((joins.insert decl).insert rdecl) rsw.target) :
    ∃ (atJump stored stored' : Runtime.State) (allocated : HeapObject)
      (target : FunDecl .impure) (r : Param .impure),
      Decrements dropped counted { atJump with locals := counted.locals } ∧
      CellStores cell ((atJump.write sw.token (.heap cell)).write sw.flag (.scalar (.uint8 0)))
        stored ∧
      Allocation (rsw.alloc.fvarId.name :: sw.flag.name :: sw.token.name :: sw.check.name ::
          sw.released.map (·.1.name))
        (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1))) stored' allocated ∧
      ((joins.insert decl).insert rdecl) rsw.target = some target ∧
      target.params.toList = [r] ∧
      Exec (logicalModel logicalPrimitives) ((logicalJoins.insert decl).insert rdecl)
        (stored'.write r.fvarId (.heap logical.next)) target.value logicalResult ∧
      RelRenamedOutside (reuseRename cell logical.next)
        (rsw.alloc.fvarId.name :: sw.flag.name :: sw.token.name :: sw.check.name ::
          sw.released.map (·.1.name))
        (stored'.write r.fvarId (.heap logical.next)) (stored.write r.fvarId (.heap cell)) ∧
      (∀ {result : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)},
        Exec (Runtime.model primitives.withConcreteReferenceEffects)
          ((joins.insert decl).insert rdecl) (stored.write r.fvarId (.heap cell)) target.value
          result →
        Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl) counted
          next result) ∧
      ∃ (reused : HeapObject) (values : List Runtime.Value), stored.heap cell = some reused ∧
        EvalArgs (logicalModel logicalPrimitives)
          (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
            (.scalar (.uint8 1))) rsw.args values ∧
        HeapObject.initialConstructor rsw.info values =
          reused.withReferences (.singleThreaded 1) := by
  obtain ⟨entry', hentry', -, hkinds, -, hreset⟩ :=
    checkCodeWithFuel_resetJoin_entry hswitch hsearch hcheck
  rw [hentry] at hentry'
  cases hentry'
  obtain ⟨atJump, hdecrements, hlogicalBody, hrel, ⟨outBody, hcheckBody⟩, hvalues, hcell, hrun⟩ :=
    Exec.resetSwitch_mixed_entry_logical (primitives := primitives) (joins := joins) hcheck
      hsearch hswitch hentry htracks hchildren hlogical hx hlookup hpayload hexclusive hdropped
      hfields hnodup hfresh horigins
  -- The checker accepts the reuse switch at the entry state.
  rw [hvalue] at hcheckBody hlogicalBody
  obtain ⟨rEntry, -, -, -, hnext⟩ := checkCodeWithFuel_jp_entry hsearch hcheckBody
  rw [resetSwitchOf?_cases] at hnext
  obtain ⟨-, hcases⟩ := hnext
  obtain ⟨var, hget, hkind⟩ := get?_flag_of_entryKinds hkinds
  rw [← hdiscr] at hget
  have hreuseCheck := checkCodeWithFuel_cases_flag hcases hget hkind
  have htokenOf : State.tokenOf? entry cases.discr = some (sw.token, sw.origin, sw.size) := by
    rw [hdiscr]; exact tokenOf?_of_entryKinds hkinds hunique
  -- The names of the switch.
  obtain ⟨t, f, _, _, _, _, hparams, -, -, -, -, hne, -, -, -, -, htoken, hflag⟩ :=
    resetSwitchOf?_eq_some hswitch
  have htf : sw.token.name ≠ sw.flag.name := by
    rw [hparams] at hnodup
    rw [htoken, hflag]
    simpa using hnodup
  obtain ⟨varOrigin, hgetOrigin, -⟩ := resetSwitch_origin_tokens hreset
  have horiginMem : sw.origin ∈ checked.map (·.1) :=
    List.mem_map_of_mem (f := (·.1)) (mem_of_get? hgetOrigin)
  have hot : sw.origin.name ≠ sw.token.name := by
    rw [htoken]
    exact hfresh _ horiginMem t (by rw [hparams]; simp)
  have hof : sw.origin.name ≠ sw.flag.name := by
    rw [hflag]
    exact hfresh _ horiginMem f (by rw [hparams]; simp)
  have hoc : sw.origin.name ≠ sw.check.name := fun h => hne (congrArg FVarId.mk h.symm)
  have hlx : logical.read sw.origin = some (.heap cell) := (htracks.rel.read _).symm.trans hx
  have hscalar : ∀ scalar : Scalar, (Value.scalar scalar).Below logical.next :=
    fun _ _ h => by cases h
  -- The stored arguments hold objects in the counted state at the switch.
  have hstores : ∀ store ∈ rsw.stores, ∃ value : Runtime.Value,
      EvalArg (Runtime.model primitives.withConcreteReferenceEffects)
        ((atJump.write sw.token (.heap cell)).write sw.flag (.scalar (.uint8 0))) store.2 value ∧
      value.IsObject := by
    intro store hstore
    have hmem := reuseSwitch_store_mem hreuseCheck htokenOf hreuse hstore
    generalize store.2 = arg at hmem ⊢
    cases arg with
    | erased => exact ⟨_, .erased, trivial⟩
    | fvar y =>
      obtain ⟨value, hread, hobject⟩ := hobjects y hmem
      have hy := hargs y hmem
      have hy' : y.name ∉ sw.flag.name :: sw.token.name :: sw.check.name ::
          sw.released.map (·.1.name) := fun h => hy (List.mem_cons_of_mem _ h)
      simp only [List.mem_cons, not_or] at hy
      obtain ⟨-, hyf, hyt, hyc, -⟩ := hy
      refine ⟨value, .fvar ((hrel.read y hy').trans ?_), hobject⟩
      rw [State.read_write_of_name_ne _ _ _ _ hyf, State.read_write_of_name_ne _ _ _ _ hyt,
        State.read_write_of_name_ne _ _ _ _ hyc]
      exact hread
    | type _ h => nomatch h
  obtain ⟨stored, stored', allocated, target, r, hcellStores, halloc, hjoin, hparams', hbody',
      hrel', hrunBody, hmatchCell⟩ :=
    Exec.reuseSwitch_related_of_logical (byteOrder := byteOrder)
      (primitives := primitives.withConcreteReferenceEffects) (t := sw.token)
      (origin := sw.origin) (size := sw.size) hreuseCheck hvalues
      ⟨hrel.objects, fun y hy => hrel.read y (fun h => hy (List.mem_cons_of_mem _ h)), hrel.next⟩
      (((hbelow.write _ (hscalar _)).write _ (fun _ h => by cases h)).write _ (hscalar _))
      (by rw [hdiscr]; simp [State.read_write]) (by rw [hdiscr]; simp [State.read_write])
      htokenOf hreuse
      (by rw [State.read_write_of_name_ne _ _ _ _ htf]; simp [State.read_write])
      (by rw [State.read_write_of_name_ne _ _ _ _ hof, State.read_write_of_name_ne _ _ _ _ hot,
        State.read_write_of_name_ne _ _ _ _ hoc, hlx])
      hcell hother hscalarFree hreference (List.mem_cons_self ..) hargs hjoins hstores
      ((Exec.joinPoint_iff _ _ _ _ _ _).1 hlogicalBody)
  refine ⟨atJump, stored, stored', allocated, target, r, hdecrements, hcellStores, halloc, hjoin,
    hparams', hbody', hrel', fun hexec => hrun ?_, hmatchCell⟩
  rw [hvalue]
  exact (Exec.joinPoint_iff _ _ _ _ _ _).2 (hrunBody hexec)

/-- The slow arm of the reuse switch `cases f` (`reuseSwitchOf?`) without scalar stores is the
allocation followed by the jump `jmp r a` to the target with the allocated variable, and a run of
the switch in any runtime model with `f` bound to a value of tag `1` runs that arm. -/
theorem Exec.reuseSwitch_slow_jump {fuel : Nat} {t : FVarId} {cases : Cases .impure}
    {sw : ReuseSwitch} (hswitch : reuseSwitchOf? fuel t cases.alts.toList = some sw)
    (hscalars : sw.scalars = []) :
    ∃ args : Array (Arg .impure), args.toList = [.fvar sw.alloc.fvarId] ∧
      ∀ {rt : RuntimeModel} {joins : JoinEnv} {state : rt.State} {flag : rt.Value}
        {result : ExecResult rt}, rt.read state cases.discr = some flag →
        rt.tag flag state = some 1 → Exec rt joins state (.cases cases) result →
        Exec rt joins state (.let sw.alloc (.jmp sw.target args)) result := by
  obtain ⟨fastInfo, slowInfo, fast, next, -, halts, hfastCidx, hslowCidx, -, -, -,
    hstored⟩ := reuseSwitchOf?_eq_some hswitch
  rw [hscalars] at hstored
  cases fuel with
  | zero => simp [storedScalars] at hstored
  | succ fuel =>
    rcases storedScalars_succ_eq_some hstored with
      ⟨_, _, _, _, _, _, -, -, hys⟩ | ⟨_, _, _, _, -, -, hys⟩ | ⟨args, rfl, hargs, -⟩
    · cases hys
    · cases hys
    refine ⟨args, hargs, fun hflag htag hexec => ?_⟩
    obtain ⟨discr, tag, body, hdiscr, htag', hselect, hbody⟩ :=
      (Exec.cases_iff _ _ _ _ _).mp hexec
    rw [hflag] at hdiscr
    obtain rfl := Option.some.inj hdiscr
    rw [htag] at htag'
    obtain rfl := Option.some.inj htag'
    rw [halts] at hselect
    have hsel : selectAlt? 1 [Alt.ctorAlt fastInfo fast,
        Alt.ctorAlt slowInfo (.let sw.alloc (.jmp sw.target args))] =
        some (.let sw.alloc (.jmp sw.target args)) := by
      simp [selectAlt?, findCtorBody?, hfastCidx, hslowCidx]
    obtain rfl := Option.some.inj (hselect.symm.trans hsel)
    exact hbody

/-- The converse of `Exec.reuseSwitch_slow_jump`: from a state in which the discriminant holds a
flag with tag `1`, a run of the slow arm `let a := ctor …; jmp r a` of the reuse switch is a run
of the switch, in every model. -/
theorem Exec.reuseSwitch_slow_of_jump {fuel : Nat} {t : FVarId} {cases : Cases .impure}
    {sw : ReuseSwitch} {args : Array (Arg .impure)} {rt : RuntimeModel} {joins : JoinEnv}
    {state : rt.State} {flag : rt.Value} {result : ExecResult rt}
    (hswitch : reuseSwitchOf? fuel t cases.alts.toList = some sw) (hscalars : sw.scalars = [])
    (hargs : args.toList = [.fvar sw.alloc.fvarId])
    (hflag : rt.read state cases.discr = some flag) (htag : rt.tag flag state = some 1)
    (hexec : Exec rt joins state (.let sw.alloc (.jmp sw.target args)) result) :
    Exec rt joins state (.cases cases) result := by
  obtain ⟨fastInfo, slowInfo, fast, next, -, halts, hfastCidx, hslowCidx, -, -, -,
    hstored⟩ := reuseSwitchOf?_eq_some hswitch
  rw [hscalars] at hstored
  cases fuel with
  | zero => simp [storedScalars] at hstored
  | succ fuel =>
    rcases storedScalars_succ_eq_some hstored with
      ⟨_, _, _, _, _, _, -, -, hys⟩ | ⟨_, _, _, _, -, -, hys⟩ | ⟨args', rfl, hargs', -⟩
    · cases hys
    · cases hys
    obtain rfl : args = args' := Array.ext' (hargs.trans hargs'.symm)
    refine (Exec.cases_iff _ _ _ _ _).mpr ⟨flag, 1, _, hflag, htag, ?_, hexec⟩
    rw [halts]
    simp [selectAlt?, findCtorBody?, hfastCidx, hslowCidx]

/-- An argument list evaluates in `Runtime.model` as in `logicalModel`: both read variables with
`State.read` and evaluate `◾` to `Value.erased`. -/
theorem EvalArgs.ofLogical {primitives logicalPrimitives : Runtime.Primitives}
    {state : Runtime.State} :
    ∀ {args : List (Arg .impure)} {values : List Value},
      EvalArgs (logicalModel logicalPrimitives) state args values →
      EvalArgs (Runtime.model primitives) state args values
  | _, _, .nil => .nil
  | _, _, .cons .erased rest => .cons .erased (EvalArgs.ofLogical rest)
  | _, _, .cons (.fvar h) rest => .cons (.fvar h) (EvalArgs.ofLogical rest)

/-- An argument list evaluates to the same values from two states that read every variable the
same. -/
theorem EvalArgs.of_read_eq {rt : RuntimeModel} {state state' : rt.State}
    (hread : ∀ x, rt.read state x = rt.read state' x) :
    ∀ {args : List (Arg .impure)} {values : List rt.Value},
      EvalArgs rt state args values → EvalArgs rt state' args values
  | _, _, .nil => .nil
  | _, _, .cons .erased rest => .cons .erased (EvalArgs.of_read_eq hread rest)
  | _, _, .cons (.fvar h) rest =>
    .cons (.fvar ((hread _).symm.trans h)) (EvalArgs.of_read_eq hread rest)

/-- A `let` that is not an `isShared` evaluates in `ghostRC (Runtime.model primitives)` as in
`logicalModel primitives`: the two models differ only in `isShared`. -/
theorem EvalLet.ghostOfLogical {primitives : Runtime.Primitives}
    {state state' : (logicalModel primitives).State} {type : Expr} {value : LetValue .impure}
    {result : (logicalModel primitives).Value}
    (hvalue : ∀ x, value ≠ .isShared x)
    (h : EvalLet (logicalModel primitives) state type value state' result) :
    EvalLet (Source.ghostRC (Runtime.model primitives)) state type value state' result := by
  cases h with
  | literal h => exact .literal h
  | erased => exact .erased
  | closureApply h1 h2 h3 =>
    exact .closureApply h1 (Source.evalArgs_toGhost (EvalArgs.ofLogical h2)) h3
  | constructor h1 h2 => exact .constructor (Source.evalArgs_toGhost (EvalArgs.ofLogical h1)) h2
  | objectProjection h1 h2 => exact .objectProjection h1 h2
  | usizeProjection h1 h2 => exact .usizeProjection h1 h2
  | scalarProjection h1 h2 => exact .scalarProjection h1 h2
  | fullApply h1 h2 => exact .fullApply (Source.evalArgs_toGhost (EvalArgs.ofLogical h1)) h2
  | partialApply h1 h2 =>
    exact .partialApply (Source.evalArgs_toGhost (EvalArgs.ofLogical h1)) h2
  | reset h1 h2 => exact .reset h1 h2
  | reuse h1 h2 h3 => exact .reuse h1 (Source.evalArgs_toGhost (EvalArgs.ofLogical h2)) h3
  | box h1 h2 => exact .box h1 h2
  | unbox h1 h2 => exact .unbox h1 h2
  | isShared => exact absurd rfl (hvalue _)

/-- A result of `logicalModel primitives`, read in `ghostRC (Runtime.model primitives)` (the two
models share values and states). -/
def ExecResult.ghostOfLogical {primitives : Runtime.Primitives} :
    ExecResult (logicalModel primitives) → ExecResult (Source.ghostRC (Runtime.model primitives))
  | .returned value state => .returned value state
  | .unreachable state => .unreachable state

/-- For every program: a run of `logicalModel primitives` is a run of
`ghostRC (Runtime.model primitives)` with the same result when no `let` of the code and of the
bodies of the join points is an `isShared` (`LetsHold`): the two models differ only in `isShared`.
-/
theorem Exec.ghostOfLogical {primitives : Runtime.Primitives} :
    ∀ {joins : JoinEnv} {state : (logicalModel primitives).State} {code : Code .impure}
      {result : ExecResult (logicalModel primitives)},
      Exec (logicalModel primitives) joins state code result →
      LetsHold (fun decl => ∀ x, decl.value ≠ .isShared x) code →
      (∀ ⦃fvarId : FVarId⦄ ⦃decl : FunDecl .impure⦄, joins fvarId = some decl →
        LetsHold (fun decl => ∀ x, decl.value ≠ .isShared x) decl.value) →
      Exec (Source.ghostRC (Runtime.model primitives)) joins state code result.ghostOfLogical := by
  have hbind : ∀ (params : List (Param .impure)) (values : List (logicalModel primitives).Value)
      (state : (logicalModel primitives).State),
      bindParams (Source.ghostRC (Runtime.model primitives)) params values state =
        bindParams (logicalModel primitives) params values state := by
    intro params
    induction params with
    | nil => intro values state; cases values <;> rfl
    | cons param params ih =>
      intro values state
      cases values with
      | nil => rfl
      | cons value values => exact ih values _
  intro joins state code result execution
  induction execution with
  | letStep evaluation _ induction =>
    intro checked joinsChecked
    simp only [LetsHold] at checked
    exact .letStep (EvalLet.ghostOfLogical checked.1 evaluation)
      (induction checked.2 joinsChecked)
  | joinPoint _ induction =>
    intro checked joinsChecked
    simp only [LetsHold] at checked
    refine .joinPoint (induction checked.2 fun fvarId decl lookup => ?_)
    simp only [JoinEnv.insert] at lookup
    split at lookup
    · cases lookup
      rename_i joinDecl _ _
      cases joinDecl
      exact checked.1
    · exact joinsChecked lookup
  | jump found args bound _ induction =>
    intro _ joinsChecked
    exact .jump found (Source.evalArgs_toGhost (EvalArgs.ofLogical args))
      ((hbind _ _ _).trans bound) (induction (joinsChecked found) joinsChecked)
  | cases discr tag selected _ induction =>
    intro checked joinsChecked
    obtain ⟨alt, member, rfl⟩ := selectAlt?_mem selected
    exact .cases discr tag selected
      (induction (LetsHold.cases checked alt (Array.mem_toList_iff.mp member)) joinsChecked)
  | «return» hvalue => intro _ _; exact .return hvalue
  | unreachable => intro _ _; exact .unreachable
  | objectSet object value step _ induction =>
    intro checked joinsChecked
    have next := induction (by simpa only [LetsHold] using checked) joinsChecked
    cases value with
    | erased => exact .objectSet object .erased step next
    | fvar h => exact .objectSet object (.fvar h) step next
  | usizeSet object value step _ induction =>
    exact fun checked joinsChecked => .usizeSet object value step
      (induction (by simpa only [LetsHold] using checked) joinsChecked)
  | scalarSet object value step _ induction =>
    exact fun checked joinsChecked => .scalarSet object value step
      (induction (by simpa only [LetsHold] using checked) joinsChecked)
  | setTag object step _ induction =>
    exact fun checked joinsChecked => .setTag object step
      (induction (by simpa only [LetsHold] using checked) joinsChecked)
  | increment value step _ induction =>
    exact fun checked joinsChecked => .increment value step
      (induction (by simpa only [LetsHold] using checked) joinsChecked)
  | decrement value step _ induction =>
    exact fun checked joinsChecked => .decrement value step
      (induction (by simpa only [LetsHold] using checked) joinsChecked)
  | delete value step _ induction =>
    exact fun checked joinsChecked => .delete value step
      (induction (by simpa only [LetsHold] using checked) joinsChecked)

/-- The slow arm of a reuse switch `cases f` that the checker accepts (`reuseSwitch`), on a
constructor with fields at a reference type and without scalar stores, taken by the logical run (`f`
is `1` in it, as at a count that is not exclusive), with no counted run: from `Tracks` at the
switch, where the token `t` of `f` is bound in the checker state and no variable of it has the name
of the allocated variable, the logical run allocates the constructor with some fields `fields` at
`counted.next` (not a reuse cell, and no object outside the reuse cells has an edge into it), binds
the allocated variable to it and runs the jump `jmp r a` to the target; the counted state evaluates
the arguments of the allocation to the same `fields`. The checker accepts that jump (with fuel `1`)
from a state `slow`, the checker state of the allocation (from the state without the facts about
the reused cell, `State.forgetCell`, with `t` recorded as `owned 0`), for which `Tracks` holds at
the two states after the allocation. Every counted
run of the jump from the counted state after the allocation is a counted run of the switch
(`Exec.reuseSwitch_slow_of_jump`). When moreover the checker state is `Backed` at the switch, the
counted state there has present children (`ChildrenPresent`) and the arguments of the allocation
hold objects (`Value.IsObject`) in the logical state, `slow` is `Backed` at the two states after the
allocation and the counted one has present children. -/
theorem Exec.reuseSwitch_slow_of_logical {primitives logicalPrimitives : Runtime.Primitives}
    {byteOrder : ByteOrder} {joins logicalJoins : JoinEnv} {fuel : Nat} {ctx : Ctx}
    {state : Source.Ownership.State} {cases : Cases .impure} {out : Out} {t origin : FVarId}
    {size : Nat} {rsw : ReuseSwitch} {var : Var} {frame : List Value} {cells : List Address}
    {logical counted : Runtime.State}
    {logicalResult : ExecResult (logicalModel logicalPrimitives)}
    (hcheck : reuseSwitch ctx state fuel cases = .ok out)
    (htoken : State.tokenOf? state cases.discr = some (t, origin, size))
    (hreuse : reuseSwitchOf? fuel t cases.alts.toList = some rsw)
    (htracks : Tracks byteOrder state frame cells logical counted)
    (hget : state.get? t = some var)
    (hflag : logical.read cases.discr = some (.scalar (.uint8 1)))
    (hscalars : rsw.scalars = []) (hinfo : rsw.info.isRef = true)
    (htype : (refType rsw.alloc.type).isSome = true)
    (hfresh : ∀ x ∈ state.map (·.1), x.name ≠ rsw.alloc.fvarId.name)
    (hcell : counted.next ∉ cells) (hedges : counted.heapOwnedCountExcept cells counted.next = 0)
    (hlogical : Exec (logicalModel logicalPrimitives) logicalJoins logical (.cases cases)
      logicalResult) :
    ∃ (fields : List Value) (args : Array (Arg .impure)) (join : Join)
      (slow : Source.Ownership.State) (slowOut : Out),
      args.toList = [.fvar rsw.alloc.fvarId] ∧ ctx.joins.lookup rsw.target = some join ∧
      checkCodeWithFuel 1 ctx slow (.jmp rsw.target args) = .ok slowOut ∧
      slow.map (·.1) = rsw.alloc.fvarId :: state.map (·.1) ∧
      letValue ctx ((state.forgetCell t).set t { kind := .owned 0 }) rsw.alloc = .ok slow ∧
      EvalArgs (Runtime.model primitives.withConcreteReferenceEffects) counted rsw.args fields ∧
      Tracks byteOrder slow frame cells
        ((logical.allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
          (.heap counted.next))
        ((counted.allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
          (.heap counted.next)) ∧
      Exec (logicalModel logicalPrimitives) logicalJoins
        ((logical.allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
          (.heap counted.next)) (.jmp rsw.target args) logicalResult ∧
      (∀ {result : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)},
        Exec (Runtime.model primitives.withConcreteReferenceEffects) joins
          ((counted.allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
            (.heap counted.next)) (.jmp rsw.target args) result →
        Exec (Runtime.model primitives.withConcreteReferenceEffects) joins counted
          (.cases cases) result) ∧
      (Backed state frame logical counted → ChildrenPresent counted →
        (∀ x, Arg.fvar x ∈ rsw.args → ∃ value, logical.read x = some value ∧ value.IsObject) →
        Backed slow frame
          ((logical.allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
            (.heap counted.next))
          ((counted.allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
            (.heap counted.next)) ∧
        ChildrenPresent
          ((counted.allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
            (.heap counted.next))) := by
  -- The checker's slow arm.
  obtain ⟨t', origin', size', rsw', join, slow, slowOut, htoken', hreuse', hjoin, hslow, hjump⟩ :=
    reuseSwitch_slow_check hcheck
  rw [htoken] at htoken'
  simp only [Option.some.injEq, Prod.mk.injEq] at htoken'
  obtain ⟨rfl, rfl, rfl⟩ := htoken'
  obtain rfl := Option.some.inj (hreuse.symm.trans hreuse')
  obtain ⟨t'', origin'', size'', rsw'', join'', info'', htoken'', hreuse'', -, hsize, hlength, -⟩ :=
    reuseSwitch_spec hcheck
  rw [htoken] at htoken''
  simp only [Option.some.injEq, Prod.mk.injEq] at htoken''
  obtain ⟨rfl, -, rfl⟩ := htoken''
  obtain rfl := Option.some.inj (hreuse.symm.trans hreuse'')
  obtain ⟨-, -, -, -, args, -, -, -, -, hvalue, hargs, -⟩ := reuseSwitchOf?_eq_some hreuse
  have hscalar : rsw.info.isScalar = false := by simp [CtorInfo.isScalar, hinfo]
  -- The logical run takes the slow arm and allocates; the counted state evaluates the same fields.
  obtain ⟨jargs, hjargs, hrun⟩ := Exec.reuseSwitch_slow_jump hreuse hscalars
  have hlogicalRun := hrun hflag (Runtime.Value.readTag?_uint8 _ _ _) hlogical
  obtain ⟨lState, lValue, hleval, hlnext⟩ := (Exec.let_iff _ _ _ _ _ _).mp hlogicalRun
  rw [hvalue] at hleval
  obtain ⟨fields, hlargs, hlctor⟩ := (EvalLet.constructor_iff _ _ _ _ _ _ _).mp hleval
  have hlargs' : EvalArgs (Runtime.model primitives.withConcreteReferenceEffects) logical
      args.toList fields := EvalArgs.ofLogical hlargs
  have hcargs : EvalArgs (Runtime.model primitives.withConcreteReferenceEffects) counted
      args.toList fields :=
    EvalArgs.of_read_eq (rt := Runtime.model primitives.withConcreteReferenceEffects)
      (fun x => (htracks.rel.read x).symm) hlargs'
  have hcevalLet : EvalLet (Runtime.model primitives.withConcreteReferenceEffects) counted
      rsw.alloc.type rsw.alloc.value (counted.allocateConstructor rsw.info fields).1
      (.heap counted.next) := by
    rw [hvalue]
    exact (EvalLet.constructor_iff _ _ _ _ _ _ _).mpr
      ⟨fields, hcargs, (ConstructorAllocation.reference_iff hscalar).mpr rfl⟩
  have hlalloc : logical.allocateConstructor rsw.info fields = (lState, lValue) :=
    (ConstructorAllocation.reference_iff hscalar).mp hlctor
  obtain rfl : lState = (logical.allocateConstructor rsw.info fields).1 := by rw [hlalloc]
  obtain rfl : lValue = .heap counted.next := by
    rw [show lValue = (logical.allocateConstructor rsw.info fields).2 by rw [hlalloc],
      htracks.rel.next]; rfl
  -- The checker accepts the jump, and `Tracks` holds after the allocation.
  have hjmp : checkCodeWithFuel 1 ctx slow (.jmp rsw.target jargs) = .ok slowOut := by
    simp only [checkCodeWithFuel, hjoin, hjargs]
    exact hjump
  have hget' : (state.forgetCell t).get? t = some (state.forgetCellVar t t var) := by
    rw [get?_forgetCell, hget]; rfl
  have hvar : ∀ value, logical.read t = some value →
      VarHolds byteOrder ((state.forgetCell t).map (·.1)) logical counted { kind := .owned 0 }
        value := by
    intro _ _
    refine ⟨fun hk => ?_, fun _ _ h => ?_, fun _ h => ?_, fun _ _ h => ?_⟩
    · rcases hk with hk | hk <;> simp at hk
    · simp at h
    · simp at h
    · simp at h
  have htracks' : Tracks byteOrder ((state.forgetCell t).set t { kind := .owned 0 }) frame cells
      logical counted :=
    ⟨(htracks.forgetCell t).toHolds.set hget' (Nat.zero_le _),
      (htracks.forgetCell t).values.set hvar⟩
  have hfresh' : ∀ entry ∈ (state.forgetCell t).set t { kind := .owned 0 },
      entry.1.name ≠ rsw.alloc.fvarId.name := fun entry hentry =>
    hfresh entry.1 (by
      rw [← keys_forgetCell state t, ← keys_set t { kind := .owned 0 } (state.forgetCell t)]
      exact List.mem_map_of_mem hentry)
  have hsize' : fields.length = rsw.info.size := hlargs'.length_eq.trans (by
    rw [← hargs, hlength, hsize])
  have hkeys : slow.map (·.1) = rsw.alloc.fvarId :: state.map (·.1) := by
    obtain ⟨middle, hconsume, rfl⟩ := letValue_of_constructor hvalue hslow
    rw [List.map_cons, keys_consumeArgs hconsume, keys_set, keys_forgetCell]
  refine ⟨fields, jargs, join, slow, slowOut, hjargs, hjoin, hjmp, hkeys, hslow,
    by rw [hargs]; exact hcargs,
    ⟨htracks'.toHolds.constructor_of_values htracks'.values hvalue hinfo hslow hfresh' hlargs'
      hcell hedges, htracks'.values.constructor htracks'.below hvalue hinfo htype hslow hfresh'
      hsize'⟩, hlnext, fun hj => Exec.reuseSwitch_slow_of_jump hreuse hscalars hjargs
      ((htracks.rel.read _).trans hflag) (Runtime.Value.readTag?_uint8 false 1 counted)
      ((Exec.let_iff _ _ _ _ _ _).mpr ⟨_, _, hcevalLet, hj⟩),
      fun hbacked hchildren hobjects => ?_⟩
  -- `Backed` and present children after the allocation.
  have hbacked' : Backed ((state.forgetCell t).set t { kind := .owned 0 }) frame logical
      counted :=
    (hbacked.forgetCell t).set (htracks.forgetCell t).nodup hget' fun _ _ => trivial
  have hfields : ∀ value ∈ fields, PresentValue counted value :=
    (hbacked'.alivePresent htracks' hchildren).evalArgs
      (alive_of_letValue_args hslow (.inl ⟨rsw.info, hvalue⟩)) hcargs fun x hx => by
        obtain ⟨value, hread, hobject⟩ := hobjects x (by rw [hargs]; exact hx)
        exact ⟨value, (htracks.rel.read x).trans hread, hobject⟩
  refine ⟨hbacked'.letValue htracks'.nodup hslow hfresh' rfl
    ((Keeps.allocate htracks.below _).trans (.of_heap rfl rfl))
    (fun _ _ h => by rw [hvalue] at h; cases h) (fun _ _ _ h => by rw [hvalue] at h; cases h)
    (fun _ _ h => by rw [hvalue] at h; cases h),
    (hchildren.allocateConstructor hfields rsw.info).write _ _⟩

/-- The counted run of the slow arm of a reuse switch `cases f` (`reuseSwitchOf?`) on a constructor
with fields at a reference type and without scalar stores, with `f` bound to `1`: when the
arguments of the allocation evaluate to `fields` in the counted state, every run of the switch
allocates the constructor with the fields `fields` at `counted.next`, binds the allocated variable
to it and runs the jump `jmp r a` to the target, for any `a` that passes the allocated variable. -/
theorem Exec.reuseSwitch_slow_counted {primitives : Runtime.Primitives} {joins : JoinEnv}
    {fuel : Nat} {t : FVarId} {cases : Cases .impure} {rsw : ReuseSwitch}
    {counted : Runtime.State} {fields : List Value} {args : Array (Arg .impure)}
    {result : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)}
    (hreuse : reuseSwitchOf? fuel t cases.alts.toList = some rsw)
    (hscalars : rsw.scalars = []) (hinfo : rsw.info.isRef = true)
    (hargs : args.toList = [.fvar rsw.alloc.fvarId])
    (hflag : counted.read cases.discr = some (.scalar (.uint8 1)))
    (hfields : EvalArgs (Runtime.model primitives.withConcreteReferenceEffects) counted rsw.args
      fields)
    (hexec : Exec (Runtime.model primitives.withConcreteReferenceEffects) joins counted
      (.cases cases) result) :
    Exec (Runtime.model primitives.withConcreteReferenceEffects) joins
      ((counted.allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
        (.heap counted.next)) (.jmp rsw.target args) result := by
  obtain ⟨-, -, -, -, cargs, -, -, -, -, hvalue, hcargs, -⟩ := reuseSwitchOf?_eq_some hreuse
  obtain ⟨jargs, hjargs, hrun⟩ := Exec.reuseSwitch_slow_jump hreuse hscalars
  obtain rfl : args = jargs := Array.ext' (hargs.trans hjargs.symm)
  obtain ⟨cState, cValue, hceval, hcnext⟩ := (Exec.let_iff _ _ _ _ _ _).mp
    (hrun hflag (Runtime.Value.readTag?_uint8 false 1 counted) hexec)
  rw [hvalue] at hceval
  obtain ⟨cfields, hcfields, hcctor⟩ := (EvalLet.constructor_iff _ _ _ _ _ _ _).mp hceval
  obtain rfl : fields = cfields :=
    EvalArgs.values_eq (by rw [← hcargs]; exact hfields) hcfields
  have hcalloc : counted.allocateConstructor rsw.info fields = (cState, cValue) :=
    (ConstructorAllocation.reference_iff (by simp [CtorInfo.isScalar, hinfo])).mp hcctor
  obtain rfl : cState = (counted.allocateConstructor rsw.info fields).1 := by rw [hcalloc]
  obtain rfl : cValue = .heap counted.next := by
    rw [show cValue = (counted.allocateConstructor rsw.info fields).2 by rw [hcalloc]]; rfl
  exact hcnext

/-- The slow arm of a reuse switch `cases f` that the checker accepts (`reuseSwitch`), on a
constructor with fields at a reference type and without scalar stores, taken by both runs (`f` is
`1` in both, as at a count that is not exclusive): from `Tracks` at the switch, where the token
`t` of `f` is bound in the checker state and no variable of it has the name of the allocated
variable, both runs allocate the constructor with the same fields `fields` at the same address
`counted.next` (not a reuse cell, and no object outside the reuse cells has an edge into it),
bind the allocated variable to it and run the jump `jmp r a` to the target. The checker accepts
that jump (with fuel `1`) from a state `slow` for which `Tracks` holds at the two states after the
allocation. Every counted run of the jump from the counted state after the allocation is a counted
run of the switch (`Exec.reuseSwitch_slow_of_jump`). When moreover the checker state is `Backed` at
the switch, the counted state there has present children (`ChildrenPresent`) and the arguments of
the allocation hold objects (`Value.IsObject`) in the logical state, `slow` is `Backed` at the two
states after the allocation and the counted one has present children.
`Exec.reuseSwitch_slow_of_logical` gives all of this but the counted run after the allocation, with
no counted run, and `Exec.reuseSwitch_slow_counted` gives that run. -/
theorem Exec.reuseSwitch_slow_tracks {primitives logicalPrimitives : Runtime.Primitives}
    {byteOrder : ByteOrder} {joins logicalJoins : JoinEnv} {fuel : Nat} {ctx : Ctx}
    {state : Source.Ownership.State} {cases : Cases .impure} {out : Out} {t origin : FVarId}
    {size : Nat} {rsw : ReuseSwitch} {var : Var} {frame : List Value} {cells : List Address}
    {logical counted : Runtime.State}
    {result : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)}
    {logicalResult : ExecResult (logicalModel logicalPrimitives)}
    (hcheck : reuseSwitch ctx state fuel cases = .ok out)
    (htoken : State.tokenOf? state cases.discr = some (t, origin, size))
    (hreuse : reuseSwitchOf? fuel t cases.alts.toList = some rsw)
    (htracks : Tracks byteOrder state frame cells logical counted)
    (hget : state.get? t = some var)
    (hflag : logical.read cases.discr = some (.scalar (.uint8 1)))
    (hscalars : rsw.scalars = []) (hinfo : rsw.info.isRef = true)
    (htype : (refType rsw.alloc.type).isSome = true)
    (hfresh : ∀ x ∈ state.map (·.1), x.name ≠ rsw.alloc.fvarId.name)
    (hcell : counted.next ∉ cells) (hedges : counted.heapOwnedCountExcept cells counted.next = 0)
    (hexec : Exec (Runtime.model primitives.withConcreteReferenceEffects) joins counted
      (.cases cases) result)
    (hlogical : Exec (logicalModel logicalPrimitives) logicalJoins logical (.cases cases)
      logicalResult) :
    ∃ (fields : List Value) (args : Array (Arg .impure)) (join : Join)
      (slow : Source.Ownership.State) (slowOut : Out),
      args.toList = [.fvar rsw.alloc.fvarId] ∧ ctx.joins.lookup rsw.target = some join ∧
      checkCodeWithFuel 1 ctx slow (.jmp rsw.target args) = .ok slowOut ∧
      slow.map (·.1) = rsw.alloc.fvarId :: state.map (·.1) ∧
      Tracks byteOrder slow frame cells
        ((logical.allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
          (.heap counted.next))
        ((counted.allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
          (.heap counted.next)) ∧
      Exec (Runtime.model primitives.withConcreteReferenceEffects) joins
        ((counted.allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
          (.heap counted.next)) (.jmp rsw.target args) result ∧
      Exec (logicalModel logicalPrimitives) logicalJoins
        ((logical.allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
          (.heap counted.next)) (.jmp rsw.target args) logicalResult ∧
      (∀ {result' : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)},
        Exec (Runtime.model primitives.withConcreteReferenceEffects) joins
          ((counted.allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
            (.heap counted.next)) (.jmp rsw.target args) result' →
        Exec (Runtime.model primitives.withConcreteReferenceEffects) joins counted
          (.cases cases) result') ∧
      (Backed state frame logical counted → ChildrenPresent counted →
        (∀ x, Arg.fvar x ∈ rsw.args → ∃ value, logical.read x = some value ∧ value.IsObject) →
        Backed slow frame
          ((logical.allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
            (.heap counted.next))
          ((counted.allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
            (.heap counted.next)) ∧
        ChildrenPresent
          ((counted.allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
            (.heap counted.next))) := by
  obtain ⟨fields, args, join, slow, slowOut, hargs, hjoin, hjmp, hkeys, -, hfields, htracks',
      hlnext, hback, hbacked⟩ :=
    Exec.reuseSwitch_slow_of_logical (primitives := primitives) (joins := joins) hcheck htoken
      hreuse htracks hget hflag hscalars hinfo htype hfresh hcell hedges hlogical
  exact ⟨fields, args, join, slow, slowOut, hargs, hjoin, hjmp, hkeys, htracks',
    Exec.reuseSwitch_slow_counted hreuse hscalars hinfo hargs ((htracks.rel.read _).trans hflag)
      hfields hexec, hlnext, hback, hbacked⟩

/-- `Exec.resetSwitch_entry_of_steps` followed by the slow arm of the reuse switch
(`Exec.reuseSwitch_slow_of_logical`), with the steps of the slow arm of the `isShared` switch
(`Exec.resetSwitch_shared_steps`) and no counted run: the body of the `resetjp` `decl` is
`jp r := …; cases f`, the reuse switch on the flag `f` of `sw`, whose slow arm allocates a
constructor with fields at a reference type and has no scalar stores. The logical run takes the
slow arm of the `isShared` switch and of the reuse switch: it allocates the constructor with some
fields `fields` at `final.next`, which the counted state after the steps evaluates the arguments of
the allocation to, binds the allocated variable to it and runs the jump `jmp r a` to the target.
The checker accepts that jump, under the context with the join point `r`, from a state `slow` for
which `Tracks` holds at the two states after the allocation. Every counted run of the jump from
the counted state after the allocation is a counted run of `next` from `counted`. The `Backed` and
present-children parts are those of `Exec.resetSwitch_lockstep_reuse`. -/
theorem Exec.resetSwitch_shared_reuse {primitives logicalPrimitives : Runtime.Primitives}
    {byteOrder : ByteOrder} {joins logicalJoins : JoinEnv} {fuel : Nat} {decl : FunDecl .impure}
    {next : Code .impure} {sw : ResetSwitch} {logical counted middle final : Runtime.State}
    {logicalResult : ExecResult (logicalModel logicalPrimitives)}
    {frame kept : List Value} {cell : Address} {object : HeapObject}
    {ctx : Ctx} {checked : Source.Ownership.State} {out : Out} {entry : Source.Ownership.Entry}
    {rdecl : FunDecl .impure} {cases : Cases .impure} {rsw : ReuseSwitch}
    (hcheck : checkCodeWithFuel (fuel + 3) ctx checked (.jp decl next) = .ok out)
    (hsearch : ctx.search = false) (hswitch : resetSwitchOf? (fuel + 2) decl next = some sw)
    (hentry : ctx.entries.lookup decl.fvarId = some entry)
    (htracks : Tracks byteOrder checked frame [] logical counted)
    (hchildren : ChildrenPresent logical) (hbelow : logical.HeapBelowNext)
    (hlogical : Exec (logicalModel logicalPrimitives) (logicalJoins.insert decl) logical next
      logicalResult)
    (hx : counted.read sw.origin = some (.heap cell)) (hlookup : counted.heap cell = some object)
    (hshared : object.header.references.isExclusive = false)
    (hkept : sw.masked.map counted.read = kept.map some)
    (hincrements : Increments kept (counted.write sw.check (.scalar (.uint8 1))) middle)
    (hdecrement : ReferenceDecrement (.heap cell) 1 true false none middle final)
    (hnodup : (decl.params.toList.map (·.fvarId.name)).Nodup)
    (hfresh : ∀ x ∈ checked.map (·.1), ∀ param ∈ decl.params.toList,
      x.name ≠ param.fvarId.name)
    (horigins : EntryOrigins ⟨decl.params.toList, checked.map (·.1), entry⟩)
    (hvalue : decl.value = .jp rdecl (.cases cases)) (hdiscr : cases.discr = sw.flag)
    (hunique : ∀ pair ∈ entry, ∀ origin size,
      pair.2.kind = .token (some sw.flag) origin size → pair.1 = sw.token)
    (hreuse : reuseSwitchOf? fuel sw.token cases.alts.toList = some rsw)
    (hscalars : rsw.scalars = []) (hinfo : rsw.info.isRef = true)
    (htype : (refType rsw.alloc.type).isSome = true)
    (hallocFresh : ∀ x ∈ entry.map (·.1), x.name ≠ rsw.alloc.fvarId.name) :
    ∃ (rEntry : Source.Ownership.Entry) (fields : List Value)
      (args : Array (Arg .impure)) (join : Join) (slow : Source.Ownership.State) (slowOut : Out),
      ctx.entries.lookup rdecl.fvarId = some rEntry ∧
      args.toList = [.fvar rsw.alloc.fvarId] ∧
      ((rdecl.fvarId, (⟨rdecl.params.toList, entry.map (·.1), rEntry⟩ : Join)) ::
        ctx.joins).lookup rsw.target = some join ∧
      checkCodeWithFuel 1 { ctx with joins := (rdecl.fvarId,
          ⟨rdecl.params.toList, entry.map (·.1), rEntry⟩) :: ctx.joins } slow
        (.jmp rsw.target args) = .ok slowOut ∧
      slow.map (·.1) = rsw.alloc.fvarId :: entry.map (·.1) ∧
      EvalArgs (Runtime.model primitives.withConcreteReferenceEffects)
        ((final.write sw.token .erased).write sw.flag (.scalar (.uint8 1))) rsw.args fields ∧
      Tracks byteOrder slow frame []
        (((((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
          (.heap final.next))
        ((((final.write sw.token .erased).write sw.flag (.scalar (.uint8 1))).allocateConstructor
          rsw.info fields).1.write rsw.alloc.fvarId (.heap final.next)) ∧
      Exec (logicalModel logicalPrimitives) ((logicalJoins.insert decl).insert rdecl)
        (((((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
          (.heap final.next))
        (.jmp rsw.target args) logicalResult ∧
      (∀ {result' : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)},
        Exec (Runtime.model primitives.withConcreteReferenceEffects)
          ((joins.insert decl).insert rdecl)
          ((((final.write sw.token .erased).write sw.flag (.scalar (.uint8 1))).allocateConstructor
            rsw.info fields).1.write rsw.alloc.fvarId (.heap final.next))
          (.jmp rsw.target args) result' →
        Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl) counted
          next result') ∧
      (Backed entry frame
          (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
            (.scalar (.uint8 1)))
          ((final.write sw.token .erased).write sw.flag (.scalar (.uint8 1))) →
        ChildrenPresent counted →
        (∀ x, Arg.fvar x ∈ rsw.args → ∃ value,
          (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
            (.scalar (.uint8 1))).read x = some value ∧ value.IsObject) →
        Backed slow frame
          (((((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
            (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
            (.heap final.next))
          ((((final.write sw.token .erased).write sw.flag (.scalar (.uint8 1))).allocateConstructor
            rsw.info fields).1.write rsw.alloc.fvarId (.heap final.next)) ∧
        ChildrenPresent
          ((((final.write sw.token .erased).write sw.flag (.scalar (.uint8 1))).allocateConstructor
            rsw.info fields).1.write rsw.alloc.fvarId (.heap final.next))) ∧
      (Backed checked frame logical counted →
        Backed entry frame
          (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
            (.scalar (.uint8 1)))
          ((final.write sw.token .erased).write sw.flag (.scalar (.uint8 1)))) := by
  obtain ⟨entry', hentry', -, hkinds, -, -⟩ :=
    checkCodeWithFuel_resetJoin_entry hswitch hsearch hcheck
  rw [hentry] at hentry'
  cases hentry'
  obtain ⟨hrel, ⟨outBody, hcheckBody⟩, htracksEntry, hchildrenEntry, hbackedEntry, hretail⟩ :=
    Exec.resetSwitch_entry_of_steps (primitives := primitives) (joins := joins) hcheck hsearch
      hswitch hentry htracks hx hlookup hshared hkept hincrements hdecrement hnodup hfresh horigins
  have hlogicalBody := Exec.resetSwitch_logical hswitch hlogical
  -- The checker accepts the reuse switch at the entry state, under the join point `r`.
  rw [hvalue] at hcheckBody hlogicalBody
  obtain ⟨rEntry, hrEntry, -, -, hnext⟩ := checkCodeWithFuel_jp_entry hsearch hcheckBody
  rw [resetSwitchOf?_cases] at hnext
  obtain ⟨-, hcases⟩ := hnext
  obtain ⟨var, hget, hkind⟩ := get?_flag_of_entryKinds hkinds
  rw [← hdiscr] at hget
  have hreuseCheck := checkCodeWithFuel_cases_flag hcases hget hkind
  -- The token `t` is bound in the entry state.
  obtain ⟨tokenVar, htokenGet⟩ : ∃ var, entry.get? sw.token = some var := by
    unfold ResetSwitch.entryKinds at hkinds
    simp only [Bool.and_eq_true] at hkinds
    have hkind := hkinds.1
    rw [← get?_eq_lookup] at hkind
    cases h : entry.get? sw.token with
    | none => simp [h] at hkind
    | some var => exact ⟨var, rfl⟩
  -- No object has an edge into the address of the allocation.
  have hedges := heapOwnedCountExcept_next_eq_zero
    (state := ((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write
      sw.flag (.scalar (.uint8 1))) hchildren hbelow hrel.erasure hrel.next []
  obtain ⟨fields, args, join, slow, slowOut, hargs, hjoin, hjmp, hkeys, -, hfields, htracks',
      hlogical', hretailSwitch, hslowBacked⟩ :=
    Exec.reuseSwitch_slow_of_logical (byteOrder := byteOrder) (primitives := primitives)
      (joins := (joins.insert decl).insert rdecl) hreuseCheck
      (by rw [hdiscr]; exact tokenOf?_of_entryKinds hkinds hunique) hreuse htracksEntry
      htokenGet (by rw [hdiscr]; simp [State.read_write]) hscalars hinfo htype hallocFresh
      List.not_mem_nil hedges ((Exec.joinPoint_iff _ _ _ _ _ _).1 hlogicalBody)
  exact ⟨rEntry, fields, args, join, slow, slowOut, hrEntry, hargs, hjoin, hjmp,
    hkeys, hfields, htracks', hlogical', fun hj => hretail (by
      rw [hvalue]
      exact .joinPoint (hretailSwitch hj)),
    fun hbacked hchildrenC hobjects => hslowBacked hbacked (hchildrenEntry hchildrenC) hobjects,
    hbackedEntry⟩

/-- `Exec.resetSwitch_lockstep_entry` followed by the slow arm of the reuse switch
(`Exec.reuseSwitch_slow_tracks`), when the body of the `resetjp` `decl` is `jp r := …; cases f`,
the reuse switch on the flag `f` of `sw`, whose slow arm allocates a constructor with fields at a
reference type and has no scalar stores. At a count that is not exclusive both runs take the slow
arm of the `isShared` switch and then the slow arm of the reuse switch: they allocate the
constructor with the same fields `fields` at the same address, bind the allocated variable to it
and run the jump `jmp r a` to the target. The checker accepts that jump, under the context with
the join point `r`, from a state `slow` for which `Tracks` holds at the two states after the
allocation. Every counted run of the jump from the counted state after the allocation is a counted
run of `next` from `counted`. When moreover the entry state of `decl` is `Backed` at the two states
after the entry of `j`, `counted` has present children (`ChildrenPresent`) and the arguments of
the allocation hold objects (`Value.IsObject`) in the logical state at the entry of `j`, `slow` is
`Backed` at the two states after the allocation and the counted one has present children. When
`checked` is `Backed` at `logical` and `counted`, the entry state of `decl` is `Backed` at the two
states after the entry of `j` (`Backed.resetEntry`). The premises beyond those of
`Exec.resetSwitch_lockstep_entry`: no
variable of the entry state of `decl` other than `t` is a token of `f` (`tokenOf?_of_entryKinds`),
none has the name of the allocated variable, and the logical state before the switch has every
child present and every object below `next`, so that no object has an edge into the allocated
address. -/
theorem Exec.resetSwitch_lockstep_reuse {primitives logicalPrimitives : Runtime.Primitives}
    {byteOrder : ByteOrder} {joins logicalJoins : JoinEnv} {fuel : Nat} {decl : FunDecl .impure}
    {next : Code .impure} {sw : ResetSwitch} {logical counted : Runtime.State}
    {result : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)}
    {logicalResult : ExecResult (logicalModel logicalPrimitives)}
    {frame : List Value} {cell : Address} {object : HeapObject}
    {ctx : Ctx} {checked : Source.Ownership.State} {out : Out} {entry : Source.Ownership.Entry}
    {rdecl : FunDecl .impure} {cases : Cases .impure} {rsw : ReuseSwitch}
    (hcheck : checkCodeWithFuel (fuel + 3) ctx checked (.jp decl next) = .ok out)
    (hsearch : ctx.search = false) (hswitch : resetSwitchOf? (fuel + 2) decl next = some sw)
    (hentry : ctx.entries.lookup decl.fvarId = some entry)
    (htracks : Tracks byteOrder checked frame [] logical counted)
    (hchildren : ChildrenPresent logical) (hbelow : logical.HeapBelowNext)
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
    (hvalue : decl.value = .jp rdecl (.cases cases)) (hdiscr : cases.discr = sw.flag)
    (hunique : ∀ pair ∈ entry, ∀ origin size,
      pair.2.kind = .token (some sw.flag) origin size → pair.1 = sw.token)
    (hreuse : reuseSwitchOf? fuel sw.token cases.alts.toList = some rsw)
    (hscalars : rsw.scalars = []) (hinfo : rsw.info.isRef = true)
    (htype : (refType rsw.alloc.type).isSome = true)
    (hallocFresh : ∀ x ∈ entry.map (·.1), x.name ≠ rsw.alloc.fvarId.name) :
    ∃ (final : Runtime.State) (rEntry : Source.Ownership.Entry) (fields : List Value)
      (args : Array (Arg .impure)) (join : Join) (slow : Source.Ownership.State) (slowOut : Out),
      ctx.entries.lookup rdecl.fvarId = some rEntry ∧
      args.toList = [.fvar rsw.alloc.fvarId] ∧
      ((rdecl.fvarId, (⟨rdecl.params.toList, entry.map (·.1), rEntry⟩ : Join)) ::
        ctx.joins).lookup rsw.target = some join ∧
      checkCodeWithFuel 1 { ctx with joins := (rdecl.fvarId,
          ⟨rdecl.params.toList, entry.map (·.1), rEntry⟩) :: ctx.joins } slow
        (.jmp rsw.target args) = .ok slowOut ∧
      slow.map (·.1) = rsw.alloc.fvarId :: entry.map (·.1) ∧
      Tracks byteOrder slow frame []
        (((((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
          (.heap final.next))
        ((((final.write sw.token .erased).write sw.flag (.scalar (.uint8 1))).allocateConstructor
          rsw.info fields).1.write rsw.alloc.fvarId (.heap final.next)) ∧
      Exec (Runtime.model primitives.withConcreteReferenceEffects)
        ((joins.insert decl).insert rdecl)
        ((((final.write sw.token .erased).write sw.flag (.scalar (.uint8 1))).allocateConstructor
          rsw.info fields).1.write rsw.alloc.fvarId (.heap final.next))
        (.jmp rsw.target args) result ∧
      Exec (logicalModel logicalPrimitives) ((logicalJoins.insert decl).insert rdecl)
        (((((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
          (.heap final.next))
        (.jmp rsw.target args) logicalResult ∧
      (∀ {result' : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)},
        Exec (Runtime.model primitives.withConcreteReferenceEffects)
          ((joins.insert decl).insert rdecl)
          ((((final.write sw.token .erased).write sw.flag (.scalar (.uint8 1))).allocateConstructor
            rsw.info fields).1.write rsw.alloc.fvarId (.heap final.next))
          (.jmp rsw.target args) result' →
        Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl) counted
          next result') ∧
      (Backed entry frame
          (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
            (.scalar (.uint8 1)))
          ((final.write sw.token .erased).write sw.flag (.scalar (.uint8 1))) →
        ChildrenPresent counted →
        (∀ x, Arg.fvar x ∈ rsw.args → ∃ value,
          (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
            (.scalar (.uint8 1))).read x = some value ∧ value.IsObject) →
        Backed slow frame
          (((((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
            (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
            (.heap final.next))
          ((((final.write sw.token .erased).write sw.flag (.scalar (.uint8 1))).allocateConstructor
            rsw.info fields).1.write rsw.alloc.fvarId (.heap final.next)) ∧
        ChildrenPresent
          ((((final.write sw.token .erased).write sw.flag (.scalar (.uint8 1))).allocateConstructor
            rsw.info fields).1.write rsw.alloc.fvarId (.heap final.next))) ∧
      (Backed checked frame logical counted →
        Backed entry frame
          (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
            (.scalar (.uint8 1)))
          ((final.write sw.token .erased).write sw.flag (.scalar (.uint8 1)))) := by
  obtain ⟨entry', hentry', -, -, -, hreset⟩ :=
    checkCodeWithFuel_resetJoin_entry hswitch hsearch hcheck
  rw [hentry] at hentry'
  cases hentry'
  obtain ⟨-, kept, final, -, hkept, -, -, -, ⟨middle, hincrements, hdecrement⟩, hbody, -,
    -⟩ := Exec.resetSwitch_lockstep_of_holds hswitch htracks.toHolds
      (State.cellsOwnedBy_nil _ _) hexec hlogical hreset hx hlookup hshared List.not_mem_nil
  obtain ⟨rEntry, fields, args, join, slow, slowOut, hrEntry, hargs, hjoin, hjmp, hkeys, hfields,
      htracks', hlogical', hback, hslowBacked, hbackedEntry⟩ :=
    Exec.resetSwitch_shared_reuse (primitives := primitives) (joins := joins) hcheck hsearch
      hswitch hentry htracks hchildren hbelow hlogical hx hlookup hshared hkept hincrements
      hdecrement hnodup hfresh horigins hvalue hdiscr hunique hreuse hscalars hinfo htype
      hallocFresh
  rw [hvalue] at hbody
  exact ⟨final, rEntry, fields, args, join, slow, slowOut, hrEntry, hargs, hjoin, hjmp, hkeys,
    htracks', Exec.reuseSwitch_slow_counted hreuse hscalars hinfo hargs
      (by rw [hdiscr]; simp [State.read_write]) hfields ((Exec.joinPoint_iff _ _ _ _ _ _).1 hbody),
    hlogical', hback, hslowBacked, hbackedEntry⟩

/-- `Exec.resetSwitch_shared_reuse` followed by the jump `jmp r a` of the slow arm to the join
point `r` declared in the body of the `resetjp` (`jp r := …; cases f`), with the steps of the slow
arm of the `isShared` switch and no counted run: the logical run binds the parameter of `r` to the
allocated constructor and runs the body of `r`, which the checker accepts from the entry state
`rEntry` of `r`; the counted state after the steps evaluates the arguments of the allocation to
the same fields; `Tracks` holds for `rEntry` at the two states after the binding. Every counted
run of the body of `r` from the counted state after the binding is a counted run of `next` from
`counted`. The `Backed` and present-children parts are those of
`Exec.resetSwitch_lockstep_target`. -/
theorem Exec.resetSwitch_shared_target {primitives logicalPrimitives : Runtime.Primitives}
    {byteOrder : ByteOrder} {joins logicalJoins : JoinEnv} {fuel : Nat} {decl : FunDecl .impure}
    {next : Code .impure} {sw : ResetSwitch} {logical counted middle final : Runtime.State}
    {logicalResult : ExecResult (logicalModel logicalPrimitives)}
    {frame kept : List Value} {cell : Address} {object : HeapObject}
    {ctx : Ctx} {checked : Source.Ownership.State} {out : Out}
    {entry rEntry : Source.Ownership.Entry}
    {rdecl : FunDecl .impure} {cases : Cases .impure} {rsw : ReuseSwitch}
    (hcheck : checkCodeWithFuel (fuel + 3) ctx checked (.jp decl next) = .ok out)
    (hsearch : ctx.search = false) (hswitch : resetSwitchOf? (fuel + 2) decl next = some sw)
    (hentry : ctx.entries.lookup decl.fvarId = some entry)
    (htracks : Tracks byteOrder checked frame [] logical counted)
    (hchildren : ChildrenPresent logical) (hbelow : logical.HeapBelowNext)
    (hlogical : Exec (logicalModel logicalPrimitives) (logicalJoins.insert decl) logical next
      logicalResult)
    (hx : counted.read sw.origin = some (.heap cell)) (hlookup : counted.heap cell = some object)
    (hshared : object.header.references.isExclusive = false)
    (hkept : sw.masked.map counted.read = kept.map some)
    (hincrements : Increments kept (counted.write sw.check (.scalar (.uint8 1))) middle)
    (hdecrement : ReferenceDecrement (.heap cell) 1 true false none middle final)
    (hnodup : (decl.params.toList.map (·.fvarId.name)).Nodup)
    (hfresh : ∀ x ∈ checked.map (·.1), ∀ param ∈ decl.params.toList,
      x.name ≠ param.fvarId.name)
    (horigins : EntryOrigins ⟨decl.params.toList, checked.map (·.1), entry⟩)
    (hvalue : decl.value = .jp rdecl (.cases cases)) (hdiscr : cases.discr = sw.flag)
    (hunique : ∀ pair ∈ entry, ∀ origin size,
      pair.2.kind = .token (some sw.flag) origin size → pair.1 = sw.token)
    (hreuse : reuseSwitchOf? fuel sw.token cases.alts.toList = some rsw)
    (hscalars : rsw.scalars = []) (hinfo : rsw.info.isRef = true)
    (htype : (refType rsw.alloc.type).isSome = true)
    (hallocFresh : ∀ x ∈ entry.map (·.1), x.name ≠ rsw.alloc.fvarId.name)
    (htarget : rsw.target = rdecl.fvarId)
    (hrEntry : ctx.entries.lookup rdecl.fvarId = some rEntry)
    (hrtypes : ∀ param ∈ rdecl.params.toList, (refType param.type).isSome = true)
    (hrfresh : ∀ x ∈ rsw.alloc.fvarId :: entry.map (·.1), ∀ param ∈ rdecl.params.toList,
      x.name ≠ param.fvarId.name)
    (hrorigins : EntryOrigins ⟨rdecl.params.toList, entry.map (·.1), rEntry⟩) :
    ∃ (fields : List Value) (param : Param .impure) (rOut : Out),
      rdecl.params.toList = [param] ∧
      EvalArgs (Runtime.model primitives.withConcreteReferenceEffects)
        ((final.write sw.token .erased).write sw.flag (.scalar (.uint8 1))) rsw.args fields ∧
      checkCodeWithFuel (fuel + 1) ctx rEntry rdecl.value = .ok rOut ∧
      Tracks byteOrder rEntry frame []
        ((((((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
          (.heap final.next)).write param.fvarId (.heap final.next))
        (((((final.write sw.token .erased).write sw.flag (.scalar (.uint8 1))).allocateConstructor
          rsw.info fields).1.write rsw.alloc.fvarId (.heap final.next)).write param.fvarId
          (.heap final.next)) ∧
      Exec (logicalModel logicalPrimitives) ((logicalJoins.insert decl).insert rdecl)
        ((((((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
          (.heap final.next)).write param.fvarId (.heap final.next))
        rdecl.value logicalResult ∧
      (∀ {result' : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)},
        Exec (Runtime.model primitives.withConcreteReferenceEffects)
          ((joins.insert decl).insert rdecl)
          (((((final.write sw.token .erased).write sw.flag (.scalar (.uint8 1))).allocateConstructor
            rsw.info fields).1.write rsw.alloc.fvarId (.heap final.next)).write param.fvarId
            (.heap final.next)) rdecl.value result' →
        Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl) counted
          next result') ∧
      (Backed entry frame
          (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
            (.scalar (.uint8 1)))
          ((final.write sw.token .erased).write sw.flag (.scalar (.uint8 1))) →
        ChildrenPresent counted →
        (∀ x, Arg.fvar x ∈ rsw.args → ∃ value,
          (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
            (.scalar (.uint8 1))).read x = some value ∧ value.IsObject) →
        entryBackers ⟨rdecl.params.toList, entry.map (·.1), rEntry⟩ = true →
        Backed rEntry frame
          ((((((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
            (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
            (.heap final.next)).write param.fvarId (.heap final.next))
          (((((final.write sw.token .erased).write sw.flag (.scalar (.uint8 1))).allocateConstructor
            rsw.info fields).1.write rsw.alloc.fvarId (.heap final.next)).write param.fvarId
            (.heap final.next)) ∧
        ChildrenPresent
          (((((final.write sw.token .erased).write sw.flag (.scalar (.uint8 1))).allocateConstructor
            rsw.info fields).1.write rsw.alloc.fvarId (.heap final.next)).write param.fvarId
            (.heap final.next))) ∧
      (Backed checked frame logical counted →
        Backed entry frame
          (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
            (.scalar (.uint8 1)))
          ((final.write sw.token .erased).write sw.flag (.scalar (.uint8 1)))) := by
  obtain ⟨rEntry', fields, args, join, slow, slowOut, hrEntry', hargs, hjoin, hjmp, hkeys, hfields,
      htracksSlow, hlogicalRun, hretail, hslowBacked, hbackedEntry⟩ :=
    Exec.resetSwitch_shared_reuse (primitives := primitives) (joins := joins) hcheck hsearch
      hswitch hentry htracks hchildren hbelow hlogical hx hlookup hshared hkept hincrements
      hdecrement hnodup hfresh horigins hvalue hdiscr hunique hreuse hscalars hinfo htype
      hallocFresh
  obtain rfl := Option.some.inj (hrEntry.symm.trans hrEntry')
  -- The checker's facts on `r`: the domain of its entry state, the entry kinds of its
  -- parameters and the acceptance of its body.
  obtain ⟨entry', hentry', -, -, ⟨outBody, hcheckBody⟩, -⟩ :=
    checkCodeWithFuel_resetJoin_entry hswitch hsearch hcheck
  obtain rfl := Option.some.inj (hentry.symm.trans hentry')
  rw [hvalue] at hcheckBody
  obtain ⟨rEntry'', hrEntry'', hdomain, ⟨rOut, hrcheck⟩, hnext⟩ :=
    checkCodeWithFuel_jp_entry hsearch hcheckBody
  obtain rfl := Option.some.inj (hrEntry.symm.trans hrEntry'')
  rw [resetSwitchOf?_cases] at hnext
  obtain ⟨hkinds, -⟩ := hnext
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
      (bound := ((((((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write
          sw.flag (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write
          rsw.alloc.fvarId (.heap final.next)).write param.fvarId (.heap final.next)))
      htracksSlow hjmp hsearch hjoin hkinds (by rw [hargs]; exact .cons (.fvar hl) .nil)
      (fun x hx => hrfresh x (hkeys ▸ hx)) hnodupParams (by rw [hparams]; rfl)
      (nodup_of_entryDomain hdomain hnodupEntry hnodupParams hfreshEntry)
      (mem_of_entryDomain hdomain hnodupEntry hnodupParams hfreshEntry) hrorigins
      (fun x hx => hkeys ▸ List.mem_cons_of_mem _ hx)
      (fun p arg hmem hkind => (hpersistent p arg (hargs ▸ hmem) hkind).elim)
  have hcb : countedBound = (((((final.write sw.token .erased).write sw.flag
          (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
          (.heap final.next)).write param.fvarId (.heap final.next)) := by
    rw [hparams] at hcountedBind
    exact (Option.some.inj hcountedBind).symm
  subst hcb
  have hcwrite : ∀ {s : Runtime.State} {x : FVarId} {v : Value}, s.read x = some v →
      (Runtime.model primitives.withConcreteReferenceEffects).read s x = some v := fun h => h
  refine ⟨fields, param, rOut, hparams, hfields, hrcheck, htracksEntry, hlbody, fun hb =>
    hretail (.jump (hins _)
      (by rw [hargs]; exact .cons (.fvar (hcwrite (by simp [State.read_write]))) .nil)
      hcountedBind hb),
    fun hbacked hchildrenC hobjects hbackers => ?_, hbackedEntry⟩
  -- `Backed` at the entry of `r` (`Backed.jump_entry`) and present children after the binding.
  obtain ⟨hbackedSlow, hchildrenSlow⟩ := hslowBacked hbacked hchildrenC hobjects
  exact ⟨Backed.jump_entry (primitives := logicalPrimitives)
      (primitives' := primitives.withConcreteReferenceEffects)
      (bound := ((((((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write
          sw.flag (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write
          rsw.alloc.fvarId (.heap final.next)).write param.fvarId (.heap final.next)))
      htracksSlow hbackedSlow hjmp hsearch hjoin hkinds
      (by rw [hargs]; exact .cons (.fvar hl) .nil) (fun x hx => hrfresh x (hkeys ▸ hx))
      hnodupParams (by rw [hparams]; rfl) hcountedBind
      (nodup_of_entryDomain hdomain hnodupEntry hnodupParams hfreshEntry)
      (mem_of_entryDomain hdomain hnodupEntry hnodupParams hfreshEntry)
      (fun x hx => (entryDomain_required hdomain hnodupEntry hnodupParams hfreshEntry).2.1
        (List.mem_append_left _ hx))
      (fun x hx => hkeys ▸ List.mem_cons_of_mem _ hx) hbackers,
    hchildrenSlow.write _ _⟩

/-- `Exec.resetSwitch_lockstep_reuse` followed by the jump `jmp r a` of the slow arm, when its
target is the join point `r` declared in the body of the `resetjp` (`jp r := …; cases f`, as
`ExpandResetReuse` emits it). At a count that is not exclusive both runs bind the parameter of `r`
to the allocated constructor and run the body of `r`, which the checker accepts from the entry
state `rEntry` of `r` in the witness, and `Tracks` holds for `rEntry` at the two states after the
binding (`Tracks.jump_entry`). Every counted run of the body of `r` from the counted state after
the binding is a counted run of `next` from `counted`. When moreover the entry state of `decl` is
`Backed` at the two states after the entry of `j`, `counted` has present children, the arguments
of the allocation hold objects in the logical state at the entry of `j` and the backers of the
borrowed records of `rEntry` are in the domain of `r` (`entryBackers`), `rEntry` is `Backed` at
the two states after the binding (`Backed.jump_entry`) and the counted one has present children.
When `checked` is `Backed` at `logical` and `counted`, the entry state of `decl` is `Backed` at
the two states after the entry of `j`. The premises beyond those of
`Exec.resetSwitch_lockstep_reuse`: the
parameters of `r` have reference types and names other than those of the allocated variable and
of the variables of the entry state of the `resetjp`, and the origins of the field and slot facts
of `rEntry` are in the domain of `r` (`EntryOrigins`). -/
theorem Exec.resetSwitch_lockstep_target {primitives logicalPrimitives : Runtime.Primitives}
    {byteOrder : ByteOrder} {joins logicalJoins : JoinEnv} {fuel : Nat} {decl : FunDecl .impure}
    {next : Code .impure} {sw : ResetSwitch} {logical counted : Runtime.State}
    {result : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)}
    {logicalResult : ExecResult (logicalModel logicalPrimitives)}
    {frame : List Value} {cell : Address} {object : HeapObject}
    {ctx : Ctx} {checked : Source.Ownership.State} {out : Out}
    {entry rEntry : Source.Ownership.Entry}
    {rdecl : FunDecl .impure} {cases : Cases .impure} {rsw : ReuseSwitch}
    (hcheck : checkCodeWithFuel (fuel + 3) ctx checked (.jp decl next) = .ok out)
    (hsearch : ctx.search = false) (hswitch : resetSwitchOf? (fuel + 2) decl next = some sw)
    (hentry : ctx.entries.lookup decl.fvarId = some entry)
    (htracks : Tracks byteOrder checked frame [] logical counted)
    (hchildren : ChildrenPresent logical) (hbelow : logical.HeapBelowNext)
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
    (hvalue : decl.value = .jp rdecl (.cases cases)) (hdiscr : cases.discr = sw.flag)
    (hunique : ∀ pair ∈ entry, ∀ origin size,
      pair.2.kind = .token (some sw.flag) origin size → pair.1 = sw.token)
    (hreuse : reuseSwitchOf? fuel sw.token cases.alts.toList = some rsw)
    (hscalars : rsw.scalars = []) (hinfo : rsw.info.isRef = true)
    (htype : (refType rsw.alloc.type).isSome = true)
    (hallocFresh : ∀ x ∈ entry.map (·.1), x.name ≠ rsw.alloc.fvarId.name)
    (htarget : rsw.target = rdecl.fvarId)
    (hrEntry : ctx.entries.lookup rdecl.fvarId = some rEntry)
    (hrtypes : ∀ param ∈ rdecl.params.toList, (refType param.type).isSome = true)
    (hrfresh : ∀ x ∈ rsw.alloc.fvarId :: entry.map (·.1), ∀ param ∈ rdecl.params.toList,
      x.name ≠ param.fvarId.name)
    (hrorigins : EntryOrigins ⟨rdecl.params.toList, entry.map (·.1), rEntry⟩) :
    ∃ (final : Runtime.State) (fields : List Value) (param : Param .impure) (rOut : Out),
      rdecl.params.toList = [param] ∧
      checkCodeWithFuel (fuel + 1) ctx rEntry rdecl.value = .ok rOut ∧
      Tracks byteOrder rEntry frame []
        ((((((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
          (.heap final.next)).write param.fvarId (.heap final.next))
        (((((final.write sw.token .erased).write sw.flag (.scalar (.uint8 1))).allocateConstructor
          rsw.info fields).1.write rsw.alloc.fvarId (.heap final.next)).write param.fvarId
          (.heap final.next)) ∧
      Exec (Runtime.model primitives.withConcreteReferenceEffects)
        ((joins.insert decl).insert rdecl)
        (((((final.write sw.token .erased).write sw.flag (.scalar (.uint8 1))).allocateConstructor
          rsw.info fields).1.write rsw.alloc.fvarId (.heap final.next)).write param.fvarId
          (.heap final.next)) rdecl.value result ∧
      Exec (logicalModel logicalPrimitives) ((logicalJoins.insert decl).insert rdecl)
        ((((((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
          (.heap final.next)).write param.fvarId (.heap final.next))
        rdecl.value logicalResult ∧
      (∀ {result' : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)},
        Exec (Runtime.model primitives.withConcreteReferenceEffects)
          ((joins.insert decl).insert rdecl)
          (((((final.write sw.token .erased).write sw.flag (.scalar (.uint8 1))).allocateConstructor
            rsw.info fields).1.write rsw.alloc.fvarId (.heap final.next)).write param.fvarId
            (.heap final.next)) rdecl.value result' →
        Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl) counted
          next result') ∧
      (Backed entry frame
          (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
            (.scalar (.uint8 1)))
          ((final.write sw.token .erased).write sw.flag (.scalar (.uint8 1))) →
        ChildrenPresent counted →
        (∀ x, Arg.fvar x ∈ rsw.args → ∃ value,
          (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
            (.scalar (.uint8 1))).read x = some value ∧ value.IsObject) →
        entryBackers ⟨rdecl.params.toList, entry.map (·.1), rEntry⟩ = true →
        Backed rEntry frame
          ((((((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
            (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
            (.heap final.next)).write param.fvarId (.heap final.next))
          (((((final.write sw.token .erased).write sw.flag (.scalar (.uint8 1))).allocateConstructor
            rsw.info fields).1.write rsw.alloc.fvarId (.heap final.next)).write param.fvarId
            (.heap final.next)) ∧
        ChildrenPresent
          (((((final.write sw.token .erased).write sw.flag (.scalar (.uint8 1))).allocateConstructor
            rsw.info fields).1.write rsw.alloc.fvarId (.heap final.next)).write param.fvarId
            (.heap final.next))) ∧
      (Backed checked frame logical counted →
        Backed entry frame
          (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
            (.scalar (.uint8 1)))
          ((final.write sw.token .erased).write sw.flag (.scalar (.uint8 1)))) := by
  obtain ⟨entry', hentry', -, -, -, hreset⟩ :=
    checkCodeWithFuel_resetJoin_entry hswitch hsearch hcheck
  rw [hentry] at hentry'
  cases hentry'
  obtain ⟨-, kept, final, -, hkept, -, -, -, ⟨middle, hincrements, hdecrement⟩, hbody, -,
    -⟩ := Exec.resetSwitch_lockstep_of_holds hswitch htracks.toHolds
      (State.cellsOwnedBy_nil _ _) hexec hlogical hreset hx hlookup hshared List.not_mem_nil
  obtain ⟨fields, param, rOut, hparams, hfields, hrcheck, htracksEntry, hlbody, hback, hbacked,
      hbackedEntry⟩ :=
    Exec.resetSwitch_shared_target (primitives := primitives) (joins := joins) hcheck hsearch
      hswitch hentry htracks hchildren hbelow hlogical hx hlookup hshared hkept hincrements
      hdecrement hnodup hfresh horigins hvalue hdiscr hunique hreuse hscalars hinfo htype
      hallocFresh htarget hrEntry hrtypes hrfresh hrorigins
  -- The counted run of the slow arm and of the jump to `r`.
  obtain ⟨args, hargs, -⟩ := Exec.reuseSwitch_slow_jump hreuse hscalars
  rw [hvalue] at hbody
  have hjump := Exec.reuseSwitch_slow_counted hreuse hscalars hinfo hargs
    (by rw [hdiscr]; simp [State.read_write]) hfields ((Exec.joinPoint_iff _ _ _ _ _ _).1 hbody)
  rw [htarget] at hjump
  obtain ⟨cdecl, cvalues, cbound, hcdecl, hcargs, hcbind, hcbody⟩ :=
    (Exec.jump_iff _ _ _ _ _ _).mp hjump
  have hins : ∀ env : JoinEnv, (env.insert rdecl) rdecl.fvarId = some rdecl := fun env => by
    simp [JoinEnv.insert]
  rw [hins] at hcdecl
  obtain rfl := Option.some.inj hcdecl
  rw [hargs] at hcargs
  cases hcargs with
  | cons hc hcrest =>
  cases hcrest
  cases hc with
  | fvar hc =>
  have hcread : ∀ {s : Runtime.State} {x : FVarId} {v : Value},
      (Runtime.model primitives.withConcreteReferenceEffects).read s x = some v →
        s.read x = some v := fun h => h
  have hc' := hcread hc
  simp only [State.read_write, ↓reduceIte] at hc'
  obtain rfl := Option.some.inj hc'
  obtain ⟨param', hparams', rfl⟩ := bindParams_eq_some_singleton hcbind
  obtain rfl : param = param' := (List.cons.inj (hparams.symm.trans hparams')).1
  exact ⟨final, fields, param, rOut, hparams, hrcheck, htracksEntry, hcbody, hlbody, hback,
    hbacked, hbackedEntry⟩

/-- The conclusion of the lift through the `isShared` switch and the reuse switch after it, at
the counted state `final` after the steps of the slow arm: the parameter `param` of the target join
point `r` of the reuse switch and the fields of its allocation are such that the logical run of
`next` lifts to a counted run of `next` from `counted` (`LiftedOwned`) once, at the two states after
the binding of `param`, the entry state `rEntry` of `r` is `Backed`, the counted state has present
children, the logical run fits the alternatives it selects (`CasesFit`), the variables of `rEntry`
have names among `names`, no flag of it has its token (`NoSwitch`), and the pending variables `vars`
take tokens and read objects; and `Backed` and present children at the entry of `r` follow from
`Backed` of `checked` at `logical` and `counted`, present children of `counted`, objects in the
arguments of the allocation and `entryBackers`. -/
def Exec.SharedLift (primitives logicalPrimitives : Runtime.Primitives) (joins : JoinEnv)
    (decl : FunDecl .impure) (next : Code .impure) (sw : ResetSwitch)
    (logical counted final : Runtime.State)
    (logicalResult : ExecResult (logicalModel logicalPrimitives)) (frame : List Value)
    (checked : Source.Ownership.State) (entry rEntry : Source.Ownership.Entry)
    (rdecl : FunDecl .impure) (rsw : ReuseSwitch) (names : List Name) (vars : List FVarId)
    (jumps : FVarId → List (Arg .impure) → Runtime.State → Prop) : Prop :=
  ∃ (fields : List Value) (param : Param .impure),
    rdecl.params.toList = [param] ∧
    (Backed rEntry frame
      ((((((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
        (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
        (.heap final.next)).write param.fvarId (.heap final.next))
      (((((final.write sw.token .erased).write sw.flag (.scalar (.uint8 1))).allocateConstructor
        rsw.info fields).1.write rsw.alloc.fvarId (.heap final.next)).write param.fvarId
        (.heap final.next)) →
     ChildrenPresent
      (((((final.write sw.token .erased).write sw.flag (.scalar (.uint8 1))).allocateConstructor
        rsw.info fields).1.write rsw.alloc.fvarId (.heap final.next)).write param.fvarId
        (.heap final.next)) →
     CasesFit (Source.ghostRC (Runtime.model logicalPrimitives)) AltValue jumps
      ((((((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
        (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
        (.heap final.next)).write param.fvarId (.heap final.next))
      rdecl.value →
     (∀ entry ∈ rEntry, entry.1.name ∈ names) →
     NoSwitch rEntry →
     (∀ x ∈ vars, takesTokenAt rEntry x = true) →
     (∀ x ∈ vars, ∃ value,
       ((((((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
        (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
        (.heap final.next)).write param.fvarId (.heap final.next)).read x = some value ∧
       value.IsObject ∧ ∀ payload, value = .tagged payload → (rEntry.get? x).any (!·.definite)) →
     ∃ resultC, Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl)
       counted next resultC ∧
       LiftedOwned true frame logicalResult.ghostOfLogical resultC) ∧
    (Backed checked frame logical counted → ChildrenPresent counted →
     (∀ x, Arg.fvar x ∈ rsw.args → ∃ value,
       (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
         (.scalar (.uint8 1))).read x = some value ∧ value.IsObject) →
     entryBackers ⟨rdecl.params.toList, entry.map (·.1), rEntry⟩ = true →
     Backed rEntry frame
      ((((((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
        (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
        (.heap final.next)).write param.fvarId (.heap final.next))
      (((((final.write sw.token .erased).write sw.flag (.scalar (.uint8 1))).allocateConstructor
        rsw.info fields).1.write rsw.alloc.fvarId (.heap final.next)).write param.fvarId
        (.heap final.next)) ∧
     ChildrenPresent
      (((((final.write sw.token .erased).write sw.flag (.scalar (.uint8 1))).allocateConstructor
        rsw.info fields).1.write rsw.alloc.fvarId (.heap final.next)).write param.fvarId
        (.heap final.next)))

/-- For every program, from the steps of the slow arm of the `isShared` switch and with no counted
run: when the body of the target join point `r` of the reuse switch is a `FinalTree` without jumps
whose `let`s are typed, and no `let` of it or of the bodies of the join points in scope is an
`isShared`, the logical run of `next` lifts to a counted run of `next` from `counted`
(`LiftedOwned`, in the form `Exec.SharedLift`). The steps are the increments `hincrements` of the
values `kept` of the masked variables after `c := 1` and the decrement `hdecrement` of the cell of
`x`, as given by `Exec.resetSwitch_shared_steps`; they fix the counted state `final` after them. The
lift holds once, at the two states after the binding of the parameter of `r`, the entry state of `r`
is `Backed`, the counted state has present children, the logical run fits the alternatives it
selects (`CasesFit`), the variables of the entry state of `r` have names among `names`, no flag of
it has its token (`NoSwitch`: the flag of the switch stays, its token is gone), and the pending
variables `vars` take tokens and read objects. `Exec.resetSwitch_shared_target` gives `Tracks` at
the entry of `r` and the way back from the body of `r` to `next`; `Exec.ghostOfLogical` moves the
logical run of the body of `r` to the model of `Tracks.lift_finalTree`, which builds the counted run
of the body. The second conjunct derives `Backed` and present children at the entry of `r` from
facts before the `resetjp`: `checked` is `Backed` at `logical` and `counted`, `counted` has present
children, the arguments of the allocation hold objects in the logical state at the entry of `j` and
the backers of the borrowed records of `rEntry` are in the domain of `r` (`entryBackers`). -/
theorem Exec.resetSwitch_shared_lift_of_steps {primitives logicalPrimitives : Runtime.Primitives}
    {joins : JoinEnv} {fuel : Nat} {decl : FunDecl .impure}
    {next : Code .impure} {sw : ResetSwitch} {logical counted middle final : Runtime.State}
    {logicalResult : ExecResult (logicalModel logicalPrimitives)}
    {frame kept : List Value} {cell : Address} {object : HeapObject}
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
    (hkept : sw.masked.map counted.read = kept.map some)
    (hincrements : Increments kept (counted.write sw.check (.scalar (.uint8 1))) middle)
    (hdecrement : ReferenceDecrement (.heap cell) 1 true false none middle final)
    (hnodup : (decl.params.toList.map (·.fvarId.name)).Nodup)
    (hfresh : ∀ x ∈ checked.map (·.1), ∀ param ∈ decl.params.toList,
      x.name ≠ param.fvarId.name)
    (horigins : EntryOrigins ⟨decl.params.toList, checked.map (·.1), entry⟩)
    (hvalue : decl.value = .jp rdecl (.cases cases)) (hdiscr : cases.discr = sw.flag)
    (hunique : ∀ pair ∈ entry, ∀ origin size,
      pair.2.kind = .token (some sw.flag) origin size → pair.1 = sw.token)
    (hreuse : reuseSwitchOf? fuel sw.token cases.alts.toList = some rsw)
    (hscalars : rsw.scalars = []) (hinfo : rsw.info.isRef = true)
    (htype : (refType rsw.alloc.type).isSome = true)
    (hallocFresh : ∀ x ∈ entry.map (·.1), x.name ≠ rsw.alloc.fvarId.name)
    (htarget : rsw.target = rdecl.fvarId)
    (hrEntry : ctx.entries.lookup rdecl.fvarId = some rEntry)
    (hrtypes : ∀ param ∈ rdecl.params.toList, (refType param.type).isSome = true)
    (hrfresh : ∀ x ∈ rsw.alloc.fvarId :: entry.map (·.1), ∀ param ∈ rdecl.params.toList,
      x.name ≠ param.fvarId.name)
    (hrorigins : EntryOrigins ⟨rdecl.params.toList, entry.map (·.1), rEntry⟩)
    (htree : FinalTree logicalPrimitives primitives signs (fun _ => []) false names vars
      rdecl.value)
    (hsigns : ∀ function flags, signs function = some flags → signature ctx function = some flags)
    (htyped : LetsHold LetTyped rdecl.value)
    (hnoShared : LetsHold (fun decl => ∀ x, decl.value ≠ .isShared x) rdecl.value)
    (hjoinsNoShared : ∀ ⦃fvarId : FVarId⦄ ⦃decl' : FunDecl .impure⦄,
      ((joins.insert decl).insert rdecl) fvarId = some decl' →
      LetsHold (fun decl => ∀ x, decl.value ≠ .isShared x) decl'.value) :
    Exec.SharedLift primitives logicalPrimitives joins decl next sw logical counted final
      logicalResult frame checked entry rEntry rdecl rsw names vars jumps := by
  unfold Exec.SharedLift
  obtain ⟨fields, param, rOut, hparams, -, hcheckR, htracksR, hlogicalR, hretail, hbackedR,
      hbackedEntry⟩ :=
    Exec.resetSwitch_shared_target (primitives := primitives) (joins := joins) hcheck hsearch
      hswitch hentry htracks hchildren hbelow hlogical hx hlookup hshared hkept hincrements
      hdecrement hnodup hfresh horigins hvalue hdiscr hunique hreuse hscalars hinfo htype
      hallocFresh htarget hrEntry hrtypes hrfresh hrorigins
  refine ⟨fields, param, hparams,
    fun hbacked hchildrenC hfit hnames hflags htakes hvars => ?_,
    fun hbacked hchildrenC hobjects hbackers =>
      hbackedR (hbackedEntry hbacked) hchildrenC hobjects hbackers⟩
  obtain ⟨resultC, hrunC, hlifted, -⟩ :=
    Tracks.lift_finalTree (owned := true) (grows := false) (objects := fun _ => []) htree (by simp)
      hsigns (fun _ _ _ _ => ctorsAt_nil _ _) (by simp)
      (Exec.ghostOfLogical hlogicalR hnoShared hjoinsNoShared) htyped hfit
      htracksR hcheckR hnames hflags htakes hvars (by simp) hbacked hchildrenC
  exact ⟨resultC, hretail hrunC, hlifted⟩

/-- For every program, at every count that is not exclusive and with no counted run: the lift
of `Exec.resetSwitch_shared_lift_of_steps`, when the counted state has present children
(`hchildrenC`). The masked variables of the slow arm differ from `c` by
`ResetSwitch.namesFresh_spec`, so they are bound, since the logical run takes the slow arm
(`Exec.resetSwitch_logical_bound`), and read tagged values or present objects
(`Tracks.resetMasked_present`). The steps of the slow arm exist
(`Exec.resetSwitch_slow_steps`); at a multi-threaded count of one the decrement is a release.
The premises are those of `Exec.resetSwitch_shared_lift` without the counted run `hexec`, plus
`hchildrenC`. -/
theorem Exec.resetSwitch_shared_lift_logical {primitives logicalPrimitives : Runtime.Primitives}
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
    (hnodup : (decl.params.toList.map (·.fvarId.name)).Nodup)
    (hfresh : ∀ x ∈ checked.map (·.1), ∀ param ∈ decl.params.toList,
      x.name ≠ param.fvarId.name)
    (horigins : EntryOrigins ⟨decl.params.toList, checked.map (·.1), entry⟩)
    (hvalue : decl.value = .jp rdecl (.cases cases)) (hdiscr : cases.discr = sw.flag)
    (hunique : ∀ pair ∈ entry, ∀ origin size,
      pair.2.kind = .token (some sw.flag) origin size → pair.1 = sw.token)
    (hreuse : reuseSwitchOf? fuel sw.token cases.alts.toList = some rsw)
    (hscalars : rsw.scalars = []) (hinfo : rsw.info.isRef = true)
    (htype : (refType rsw.alloc.type).isSome = true)
    (hallocFresh : ∀ x ∈ entry.map (·.1), x.name ≠ rsw.alloc.fvarId.name)
    (htarget : rsw.target = rdecl.fvarId)
    (hrEntry : ctx.entries.lookup rdecl.fvarId = some rEntry)
    (hrtypes : ∀ param ∈ rdecl.params.toList, (refType param.type).isSome = true)
    (hrfresh : ∀ x ∈ rsw.alloc.fvarId :: entry.map (·.1), ∀ param ∈ rdecl.params.toList,
      x.name ≠ param.fvarId.name)
    (hrorigins : EntryOrigins ⟨rdecl.params.toList, entry.map (·.1), rEntry⟩)
    (htree : FinalTree logicalPrimitives primitives signs (fun _ => []) false names vars
      rdecl.value)
    (hsigns : ∀ function flags, signs function = some flags → signature ctx function = some flags)
    (htyped : LetsHold LetTyped rdecl.value)
    (hnoShared : LetsHold (fun decl => ∀ x, decl.value ≠ .isShared x) rdecl.value)
    (hjoinsNoShared : ∀ ⦃fvarId : FVarId⦄ ⦃decl' : FunDecl .impure⦄,
      ((joins.insert decl).insert rdecl) fvarId = some decl' →
      LetsHold (fun decl => ∀ x, decl.value ≠ .isShared x) decl'.value) :
    ∃ final : Runtime.State,
      Exec.SharedLift primitives logicalPrimitives joins decl next sw logical counted final
        logicalResult frame checked entry rEntry rdecl rsw names vars jumps := by
  obtain ⟨entry', hentry', -, -, -, hreset⟩ :=
    checkCodeWithFuel_resetJoin_entry hswitch hsearch hcheck
  rw [hentry] at hentry'
  cases hentry'
  have hnames := (ResetSwitch.namesFresh_spec (resetSwitch_namesFresh hreset)).2
  obtain ⟨kept, middle, final, hkept, hincrements, hdecrement, -⟩ :=
    Exec.resetSwitch_slow_steps (primitives := primitives) (joins := joins) hswitch
      htracks.toHolds hchildrenC hreset hx hlookup hshared
      (Tracks.resetMasked_present htracks hchildrenC hreset hx hlookup
        (Exec.resetSwitch_logical_bound hswitch hlogical hnames))
  exact ⟨final, Exec.resetSwitch_shared_lift_of_steps hcheck hsearch hswitch hentry htracks
    hchildren hbelow hlogical hx hlookup hshared
    hkept hincrements hdecrement hnodup hfresh horigins hvalue hdiscr hunique hreuse hscalars
    hinfo htype hallocFresh htarget hrEntry hrtypes hrfresh hrorigins htree hsigns htyped
    hnoShared hjoinsNoShared⟩

/-- For every program, at a count that is not exclusive: when the body of the target join point `r`
of the reuse switch is a `FinalTree` without jumps whose `let`s are typed, and no `let` of it or of
the bodies of the join points in scope is an `isShared`, the logical run of `next` lifts to a
counted run of `next` from `counted` (`LiftedOwned`). The lift holds once, at the two states after
the binding of the parameter of `r`, the entry state of `r` is `Backed`, the counted state has
present children, the logical run fits the alternatives it selects (`CasesFit`), the variables of
the entry state of `r` have names among `names`, no flag of it has its token (`NoSwitch`: the flag
of the switch stays, its token is gone), and the pending variables `vars` take tokens and read
objects. The steps of the slow arm come from the counted run `hexec`
(`Exec.resetSwitch_lockstep_of_holds`), and the lift is `Exec.resetSwitch_shared_lift_of_steps`. The
premises are those of `Exec.resetSwitch_lockstep_target`, with one join environment and the byte
order of the logical primitives, and those of `Tracks.lift_finalTree` at the body of `r`. The
statement is conditional: it assumes a counted run `hexec` of `next` from `counted` (whose state at
the entry of `j` it uses), and the lift assumes that `rEntry` is `Backed` and that the counted state
has present children at the entry of `r`. The second conjunct derives these two facts from facts
before the `resetjp`: `checked` is `Backed` at `logical` and `counted`, `counted` has present
children, the arguments of the allocation hold objects in the logical state at the entry of `j` and
the backers of the borrowed records of `rEntry` are in the domain of `r` (`entryBackers`). -/
theorem Exec.resetSwitch_shared_lift {primitives logicalPrimitives : Runtime.Primitives}
    {joins : JoinEnv} {fuel : Nat} {decl : FunDecl .impure}
    {next : Code .impure} {sw : ResetSwitch} {logical counted : Runtime.State}
    {result : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)}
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
    (hexec : Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl)
      counted next result)
    (hlogical : Exec (logicalModel logicalPrimitives) (joins.insert decl) logical next
      logicalResult)
    (hx : counted.read sw.origin = some (.heap cell)) (hlookup : counted.heap cell = some object)
    (hshared : object.header.references.isExclusive = false)
    (hnodup : (decl.params.toList.map (·.fvarId.name)).Nodup)
    (hfresh : ∀ x ∈ checked.map (·.1), ∀ param ∈ decl.params.toList,
      x.name ≠ param.fvarId.name)
    (horigins : EntryOrigins ⟨decl.params.toList, checked.map (·.1), entry⟩)
    (hvalue : decl.value = .jp rdecl (.cases cases)) (hdiscr : cases.discr = sw.flag)
    (hunique : ∀ pair ∈ entry, ∀ origin size,
      pair.2.kind = .token (some sw.flag) origin size → pair.1 = sw.token)
    (hreuse : reuseSwitchOf? fuel sw.token cases.alts.toList = some rsw)
    (hscalars : rsw.scalars = []) (hinfo : rsw.info.isRef = true)
    (htype : (refType rsw.alloc.type).isSome = true)
    (hallocFresh : ∀ x ∈ entry.map (·.1), x.name ≠ rsw.alloc.fvarId.name)
    (htarget : rsw.target = rdecl.fvarId)
    (hrEntry : ctx.entries.lookup rdecl.fvarId = some rEntry)
    (hrtypes : ∀ param ∈ rdecl.params.toList, (refType param.type).isSome = true)
    (hrfresh : ∀ x ∈ rsw.alloc.fvarId :: entry.map (·.1), ∀ param ∈ rdecl.params.toList,
      x.name ≠ param.fvarId.name)
    (hrorigins : EntryOrigins ⟨rdecl.params.toList, entry.map (·.1), rEntry⟩)
    (htree : FinalTree logicalPrimitives primitives signs (fun _ => []) false names vars
      rdecl.value)
    (hsigns : ∀ function flags, signs function = some flags → signature ctx function = some flags)
    (htyped : LetsHold LetTyped rdecl.value)
    (hnoShared : LetsHold (fun decl => ∀ x, decl.value ≠ .isShared x) rdecl.value)
    (hjoinsNoShared : ∀ ⦃fvarId : FVarId⦄ ⦃decl' : FunDecl .impure⦄,
      ((joins.insert decl).insert rdecl) fvarId = some decl' →
      LetsHold (fun decl => ∀ x, decl.value ≠ .isShared x) decl'.value) :
    ∃ (final : Runtime.State) (fields : List Value) (param : Param .impure),
      rdecl.params.toList = [param] ∧
      (Backed rEntry frame
        ((((((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
          (.heap final.next)).write param.fvarId (.heap final.next))
        (((((final.write sw.token .erased).write sw.flag (.scalar (.uint8 1))).allocateConstructor
          rsw.info fields).1.write rsw.alloc.fvarId (.heap final.next)).write param.fvarId
          (.heap final.next)) →
       ChildrenPresent
        (((((final.write sw.token .erased).write sw.flag (.scalar (.uint8 1))).allocateConstructor
          rsw.info fields).1.write rsw.alloc.fvarId (.heap final.next)).write param.fvarId
          (.heap final.next)) →
       CasesFit (Source.ghostRC (Runtime.model logicalPrimitives)) AltValue jumps
        ((((((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
          (.heap final.next)).write param.fvarId (.heap final.next))
        rdecl.value →
       (∀ entry ∈ rEntry, entry.1.name ∈ names) →
       NoSwitch rEntry →
       (∀ x ∈ vars, takesTokenAt rEntry x = true) →
       (∀ x ∈ vars, ∃ value,
         ((((((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
          (.heap final.next)).write param.fvarId (.heap final.next)).read x = some value ∧
         value.IsObject ∧ ∀ payload, value = .tagged payload → (rEntry.get? x).any (!·.definite)) →
       ∃ resultC, Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl)
         counted next resultC ∧
         LiftedOwned true frame logicalResult.ghostOfLogical resultC) ∧
      (Backed checked frame logical counted → ChildrenPresent counted →
       (∀ x, Arg.fvar x ∈ rsw.args → ∃ value,
         (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
           (.scalar (.uint8 1))).read x = some value ∧ value.IsObject) →
       entryBackers ⟨rdecl.params.toList, entry.map (·.1), rEntry⟩ = true →
       Backed rEntry frame
        ((((((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
          (.heap final.next)).write param.fvarId (.heap final.next))
        (((((final.write sw.token .erased).write sw.flag (.scalar (.uint8 1))).allocateConstructor
          rsw.info fields).1.write rsw.alloc.fvarId (.heap final.next)).write param.fvarId
          (.heap final.next)) ∧
       ChildrenPresent
        (((((final.write sw.token .erased).write sw.flag (.scalar (.uint8 1))).allocateConstructor
          rsw.info fields).1.write rsw.alloc.fvarId (.heap final.next)).write param.fvarId
          (.heap final.next))) := by
  obtain ⟨entry', hentry', -, -, -, hreset⟩ :=
    checkCodeWithFuel_resetJoin_entry hswitch hsearch hcheck
  rw [hentry] at hentry'
  cases hentry'
  obtain ⟨-, kept, final, -, hkept, -, -, -, ⟨middle, hincrements, hdecrement⟩, -, -,
    -⟩ := Exec.resetSwitch_lockstep_of_holds hswitch htracks.toHolds
      (State.cellsOwnedBy_nil _ _) hexec hlogical hreset hx hlookup hshared List.not_mem_nil
  exact ⟨final, Exec.resetSwitch_shared_lift_of_steps hcheck hsearch hswitch hentry htracks
    hchildren hbelow hlogical hx hlookup hshared hkept hincrements hdecrement hnodup hfresh
    horigins hvalue hdiscr hunique hreuse hscalars hinfo htype hallocFresh htarget hrEntry hrtypes
    hrfresh hrorigins htree hsigns htyped hnoShared hjoinsNoShared⟩

end CertiLean
