/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Ownership.Call
public import CertiLean.Source.Ownership.JumpBacked
public import CertiLean.Source.Ownership.ReuseArms

/-!
# The entry state of a `resetjp` after the slow arm of its `isShared` switch

The checker accepts `jp j (t f) := body; let c := isShared x; cases c ...` (the switch that
`resetSwitchOf?` reads) in check mode by checking the body from the entry state `entry` of the
witness and the switch with `resetSwitch`, whose slow arm jumps to `j` with `◾` and `c`. Every run
of the switch in the logical model takes the slow arm (`Exec.resetSwitch_logical`): it enters the
body with `c` bound to `1` and `t f` bound to `◾` and `1`. This module shows, for every program and
every such accepted switch, that `Values` holds for `entry` there, and `Tracks` when the counted
run takes the slow arm too, or at count 1 at the counted heap of the fast arm with the logical
locals of the slow arm:

* `checkCodeWithFuel_resetJoin_entry`: what the checker's acceptance of the join point gives
  (`checkCodeWithFuel_jp_entry` with the switch).
* `jump_fixed_entryCheck`: what the check of a jump with fixed parameter kinds compares.
* `Values.maskedSlow`: the masked projections of the slow arm keep `Values`.
* `Values.resetSlowSite`: `Values` at the checker state of the slow arm at its jump.
* `Values.resetEntry`: `Values` for `entry` at the logical state of the slow arm after the
  binding of `t f`, and at every counted state with the objects of a state that retains those of
  the counted state before the switch.
* `Holds.resetEntry_of_site`, `Tracks.resetEntry`: `Holds` for `entry` from `Holds` at the
  checker state of the slow arm at its jump, and `Tracks` for `entry` when the counted run takes
  the slow arm too.
* `KindBacked.of_persistent`, `Backed.maskedSlow`: a persistent value meets `KindBacked` for every
  kind, and the masked projections of the slow arm keep `Backed`.
* `Backed.resetEntry`: `Backed` for `entry` at the logical state of the slow arm after the binding
  of `t f`, and at every counted state that keeps the objects of the counted state before the
  switch, from `Backed` before the switch.
* `ChildrenPresent.increments`, `ChildrenPresent.referenceDecrement`: counted increments, and a
  counted `dec` of a covered heap object, keep `ChildrenPresent`.
* `RefCount.decrementNonfinal_isSome_increment`, `RefCount.isExclusive_of_decrementNonfinal`,
  `Increments.exists_of_present`: the checked increments of tagged values and present objects
  exist and keep a count whose decrement is not final, and such a count is not exclusive.
* `PresentValue.increments`, `Increments.exists_of_presentValues`, `exists_kept_of_present`:
  counted increments keep present values, the checked increments of tagged values and present
  objects exist at every count, and variables that read such values read a list of them.
* `resetSwitch_masked_field`, `Tracks.resetMasked_present`: every variable that the slow arm
  increments is recorded as a field of `x`, so with `Tracks` and present counted children it
  reads a tagged value or a present object when it is bound.
* `Exec.resetSwitch_mixed_entry`: with count 1 (the counted run takes the fast arm, the logical
  run the slow one), the runs of `Exec.resetSwitch_mixed_of_check` continue with the body of `j`
  at states where `Values` holds for `entry`.
* `Exec.maskedFields_of_increments`, `Exec.resetSwitch_of_arm`, `Exec.resetSwitch_shared_of_arm`:
  the converses of `Exec.maskedFields_increments` and `Exec.resetSwitch_arm`, which build a
  counted run of the switch from a run of its arm.
* `Exec.resetSwitch_shared_steps`: at a count whose decrement is not final, the increments and
  the decrement of the slow arm exist with no counted run, and every counted run of the body of
  `j` after them is a counted run of the switch.
* `Exec.resetSwitch_slow_steps`: the same at every count that is not exclusive, from the checker's
  acceptance of the switch, `Holds` and present counted children; at a final count the decrement
  is a release.
* `Exec.resetSwitch_entry_of_steps`: with a count that is not exclusive, from the increments and
  the decrement of the slow arm in place of a counted run, the entry states of `j` are
  `Rel`-related, `Tracks` holds for `entry` there, every counted run of the body of `j` from the
  counted entry state is the tail of a counted run of the switch, and present children and
  `Backed` carry over.
* `Exec.resetSwitch_lockstep_entry`: with a count that is not exclusive (both runs take the slow
  arm), the runs of `Exec.resetSwitch_lockstep_of_holds` continue with the body of `j` at
  `Rel`-related states where `Tracks` holds for `entry`, and every counted run of the body of `j`
  from the counted entry state is the tail of a counted run of the switch. Present children of
  `counted` carry over to the counted entry state, and `Backed` of the checker state before the
  switch carries over to `entry` at the two entry states.
* `SynchronousRelease.present_of_root`, `Decrements.exists_of_coversExcept`,
  `Decrements.exists_exclusiveArm`: from a state covering its roots outside the reuse cells, the
  release keeps the roots present, and the counted decrements of the fields that the fast arm
  releases exist at count 1, once the token's cell is a reuse cell.
* `tokensOf_maskedSlow_perm`, `ownedAddressCount_le_of_indices`, `Decrements.present_of_root`,
  `Tracks.resetFast_site`, `Tracks.resetEntry_fast`: at count 1 the tokens of the masked variables
  are fields of the cell of `x` that the fast arm keeps, so `Tracks` holds for `entry` with that
  cell as a reuse cell and a frame value, at the counted state after the decrements of the fast
  arm with the logical locals of the slow arm.
* `Decrements.locals_eq`, `Exec.releasedFields_of_decrements`, `Exec.resetSwitch_exclusive_of_arm`:
  counted decrements keep the locals, and the converse of `Exec.releasedFields_decrements` builds a
  counted run of the fast arm from the decrements of its released fields.
* `Exec.resetSwitch_fast_steps`: at count 1, the decrements of the fast arm exist with no counted
  run, and every counted run of the body of `j` with `t` bound to the reused cell after them is a
  counted run of the switch.
* `Exec.maskedFields_logical_bound`, `Exec.resetSwitch_logical_bound`: the variables that the
  slow arm increments are bound at the start of every logical run of the switch.
* `Exec.resetSwitch_fast_entry`: at count 1, from a logical run of the switch, `Tracks` holds for
  `entry` with the reused cell at the counted state after the decrements of the fast arm, which has
  the heap of the counted state at the jump, and every counted run of the body of `j` from that
  jump is a counted run of the switch.

The binding of `t` takes the entry record of `t` from `paramImplies` with no record of the
argument `◾`, that of `f` from the record of `c` (a scalar known to be `1`), and the variables of
the domain of `j` keep their values, since their names are not those of `t f c`.
-/

@[expose] public section

namespace CertiLean.Source.Ownership.Invariant

open Lean Lean.Compiler.LCNF
open CertiLean.Runtime

/-- `checkCodeWithFuel_jp_entry` when an `isShared` switch `sw` follows the join point. -/
theorem checkCodeWithFuel_resetJoin_entry {fuel : Nat} {ctx : Ctx} {state : Ownership.State}
    {decl : FunDecl .impure} {next : Code .impure} {out : Out} {sw : ResetSwitch}
    (hswitch : resetSwitchOf? fuel decl next = some sw) (hsearch : ctx.search = false)
    (h : checkCodeWithFuel (fuel + 1) ctx state (.jp decl next) = .ok out) :
    ∃ entry, ctx.entries.lookup decl.fvarId = some entry ∧
      entryDomain state decl.params.toList entry = true ∧ sw.entryKinds entry = true ∧
      (∃ outBody, checkCodeWithFuel fuel ctx entry decl.value = .ok outBody) ∧
      resetSwitch { ctx with joins := (decl.fvarId,
        ⟨decl.params.toList, state.map (·.1), entry⟩) :: ctx.joins } state decl.fvarId
        ⟨decl.params.toList, state.map (·.1), entry⟩ sw = .ok out := by
  obtain ⟨entry, hentry, hdomain, hbody, h⟩ := checkCodeWithFuel_jp_entry hsearch h
  simp only [hswitch] at h
  exact ⟨entry, hentry, hdomain, h.1, hbody, h.2⟩

/-- A jump that the checker accepts in check mode with the entry kinds of the parameters fixed
(`jump` with `fixed? = some params`): each variable of `normalize state` in the domain of `join`
has a record in the entry state that it `agrees` with, or that is `owned n` for a `box(cidx)`, and
that it `implies`, and for each parameter what the record of its argument in `state` claims (none
for an argument that is not a variable) implies its entry record (`paramImplies`). -/
theorem jump_fixed_entryCheck {ctx : Ctx} {state : Ownership.State} {target : FVarId}
    {join : Join} {args : List (Arg .impure)} {params : List Var} {out : Out}
    (hjump : jump ctx state target join args (some params) = .ok out)
    (hsearch : ctx.search = false) :
    ((Ownership.normalize state).filter fun entry => join.domain.contains entry.1).all
        (fun (x, var) => match join.entry.lookup x with
          | some entry => (var.kind.agrees entry.kind ||
              var.isBox && entry.kind matches .owned _) && var.implies entry
          | none => false) = true ∧
      ((join.params.zip args).zip (entryParams join args)).all
        (fun ((param, arg), entry) => paramImplies param (match arg with
          | .fvar x => State.get? state x
          | _ => none) entry) = true := by
  simp only [jump, Option.isSome_some, ↓reduceIte, hsearch, Bool.false_eq_true] at hjump
  obtain ⟨_, -, hjump⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp hjump
  obtain ⟨_, -, hjump⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp hjump
  obtain ⟨state', hstate', hjump⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp hjump
  obtain rfl : state = state' := Except.ok.inj hstate'
  obtain ⟨_, -, hjump⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp hjump
  obtain ⟨_, -, hjump⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp hjump
  obtain ⟨_, hall, hjump⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp hjump
  obtain ⟨_, hpairs, -⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp hjump
  refine ⟨?_, ?_⟩
  · unfold require at hall
    split at hall
    · assumption
    · cases hall
  · unfold require at hpairs
    split at hpairs
    · assumption
    · cases hpairs

variable {byteOrder : ByteOrder}

/-- The masked projections of the slow arm of `resetSwitch` (`maskedSlow`), which only get
borrowed kinds, keep `Values`. -/
theorem Values.maskedSlow {logical counted : Runtime.State} :
    ∀ (masked : List (FVarId × List FVarId × Nat × Nat)) {state : Ownership.State},
      Values byteOrder state logical counted →
      Values byteOrder (Invariant.maskedSlow state masked) logical counted
  | [], _, h => h
  | (z, backers, m, i) :: rest, state, h => by
    cases hget : state.get? z with
    | none =>
      rw [maskedSlow_cons_of_get?_eq_none hget]
      exact Values.maskedSlow rest h
    | some other =>
      rw [maskedSlow_cons_of_get? hget]
      exact Values.maskedSlow rest (h.setKind hget rfl)

/-- The checker state of the slow arm of an accepted `isShared` switch at its jump (`resetSwitch_slow`):
the masked projections get borrowed kinds, `x` gets `owned 0` and a new `c` is a scalar known to
be `1`. `Values` passes to it at the two states with `c` written to `1`. -/
theorem Values.resetSlowSite {logical counted : Runtime.State} {checked : Ownership.State}
    {sw : ResetSwitch} {var : Var} {masked : List (FVarId × List FVarId × Nat × Nat)}
    (hvalues : Values byteOrder checked logical counted) (hbelow : counted.HeapBelowNext)
    (hget : checked.get? sw.origin = some var) (hxmasked : ∀ entry ∈ masked, entry.1 ≠ sw.origin)
    (hnone : checked.get? sw.check = none) :
    Values byteOrder ((sw.check, { kind := .scalar, known? := some 1 }) ::
        (Invariant.maskedSlow checked masked).set sw.origin { var with kind := .owned 0 })
      (logical.write sw.check (.scalar (.uint8 1))) (counted.write sw.check (.scalar (.uint8 1))) :=
  ((hvalues.maskedSlow masked).setKind (kind := .owned 0)
    ((get?_maskedSlow masked checked hxmasked).trans hget) rfl).push
    (x := sw.check) (var := { kind := .scalar, known? := some 1 })
    (value := .scalar (.uint8 1)) (fun pair hpair => by
      have hkey : pair.1 ∈ checked.map (·.1) := by
        rw [← keys_maskedSlow masked checked, ← keys_set sw.origin { var with kind := .owned 0 }]
        exact List.mem_map_of_mem hpair
      obtain ⟨pair', hpair', heq⟩ := List.mem_map.mp hkey
      rw [← heq]
      exact name_ne_of_get?_eq_none hnone pair' hpair') hbelow
    ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h), fun _ h => (nomatch h),
      fun _ _ h => (nomatch h)⟩

/-- The slow arm of an `isShared` switch that the checker accepts after its `resetjp` `decl`, in
check mode: `Values` holds for the entry state `entry` of `decl` at the logical state with `c`
bound to `1` and `t f` bound to `◾` and `1` (the state of every logical run,
`Exec.resetSwitch_logical`), and at every counted state with the heap and `next` of a state
`retained` that retains the objects of the counted state before the switch. The premises are
`Values` before the switch, distinct variables of the state, distinct parameter names that no
variable of the state has, and origins of the facts of `entry` in scope (`EntryOrigins`). -/
theorem Values.resetEntry {fuel : Nat} {ctx : Ctx} {checked : Ownership.State}
    {decl : FunDecl .impure} {next : Code .impure} {out : Out} {sw : ResetSwitch}
    {entry : Source.Ownership.Entry} {logical counted retained countedEntry : Runtime.State}
    (hcheck : checkCodeWithFuel (fuel + 1) ctx checked (.jp decl next) = .ok out)
    (hsearch : ctx.search = false) (hswitch : resetSwitchOf? fuel decl next = some sw)
    (hentry : ctx.entries.lookup decl.fvarId = some entry)
    (hvalues : Values byteOrder checked logical counted) (hbelow : counted.HeapBelowNext)
    (hretains : counted.Retains retained)
    (hheap : countedEntry.heap = retained.heap) (hnext : countedEntry.next = retained.next)
    (hnodupState : (checked.map (·.1)).Nodup)
    (hnodup : (decl.params.toList.map (·.fvarId.name)).Nodup)
    (hfresh : ∀ x ∈ checked.map (·.1), ∀ param ∈ decl.params.toList,
      x.name ≠ param.fvarId.name)
    (horigins : EntryOrigins ⟨decl.params.toList, checked.map (·.1), entry⟩) :
    (∃ outBody, checkCodeWithFuel fuel ctx entry decl.value = .ok outBody) ∧
      Values byteOrder entry (((logical.write sw.check (.scalar (.uint8 1))).write sw.token
        .erased).write sw.flag (.scalar (.uint8 1))) countedEntry := by
  obtain ⟨entry', hentry', hdomain, hkinds, hbody, hreset⟩ :=
    checkCodeWithFuel_resetJoin_entry hswitch hsearch hcheck
  rw [hentry] at hentry'
  cases hentry'
  refine ⟨hbody, ?_⟩
  obtain ⟨var, masked, slowOut, hget, -, -, -, hxmasked, -, hnone, hjump⟩ :=
    resetSwitch_slow hreset
  obtain ⟨hall, hpairs⟩ := jump_fixed_entryCheck hjump hsearch
  obtain ⟨t, f, -, -, -, -, hparams, -, -, -, -, -, -, -, -, -, htoken, hflag⟩ :=
    resetSwitchOf?_eq_some hswitch
  have hcheckName := name_ne_of_get?_eq_none hnone
  have hnorm := (hvalues.resetSlowSite hbelow hget hxmasked hnone).normalize
  -- The facts of the entry state.
  have hentryKeys := mem_of_entryDomain hdomain hnodupState hnodup hfresh
  have hnodupEntry := nodup_of_entryDomain hdomain hnodupState hnodup hfresh
  have hsub := (entryDomain_required hdomain hnodupState hnodup hfresh).2.1
  have hscope : ∀ x ∈ checked.map (·.1), x ∈ entry.map (·.1) :=
    fun x hx => hsub (List.mem_append_left _ hx)
  rw [hparams] at hfresh hnodup
  have htf : t.fvarId.name ≠ f.fvarId.name := by
    simpa using hnodup
  have hfieldIn : ∀ y r, (y, r) ∈ entry → (∀ origin index, r.field? = some (origin, index) →
      origin ∈ checked.map (·.1)) ∧ (∀ origin slot, r.slot? = some (origin, slot) →
      origin ∈ checked.map (·.1)) := fun y r hmem => horigins (y, r) hmem
  intro pair hpair value hread
  obtain ⟨y, r⟩ := pair
  have hlookup : entry.lookup y = some r :=
    (get?_eq_lookup _ _).symm.trans (get?_of_mem hnodupEntry hpair)
  obtain ⟨hf, hs⟩ := hfieldIn y r hpair
  rcases hentryKeys y (List.mem_map_of_mem (f := (·.1)) hpair) with hy | hy
  · -- A variable of the domain keeps its value.
    have hyt : y.name ≠ sw.token.name := htoken ▸ hfresh y hy t (by simp)
    have hyf : y.name ≠ sw.flag.name := hflag ▸ hfresh y hy f (by simp)
    obtain ⟨pairY, hpairY, hyeq⟩ := List.mem_map.mp hy
    have hyc : y.name ≠ sw.check.name := hyeq ▸ hcheckName pairY hpairY
    rw [State.read_write_of_name_ne _ _ _ _ hyf, State.read_write_of_name_ne _ _ _ _ hyt] at hread
    have hyslow : y ∈ (Ownership.normalize ((sw.check, { kind := .scalar, known? := some 1 }) ::
        (Invariant.maskedSlow checked masked).set sw.origin { var with kind := .owned 0 })).map
        (·.1) := by
      rw [keys_normalize, List.map_cons, keys_set, keys_maskedSlow]
      exact List.mem_cons_of_mem _ hy
    obtain ⟨⟨y', v'⟩, hmem', hy'⟩ := List.mem_map.mp hyslow
    rw [show y' = y from hy'] at hmem'
    have hvis : (y, v') ∈ (Ownership.normalize ((sw.check, { kind := .scalar, known? := some 1 }) ::
        (Invariant.maskedSlow checked masked).set sw.origin { var with kind := .owned 0 })).filter
        fun entry => (checked.map (·.1)).contains entry.1 :=
      List.mem_filter.mpr ⟨hmem', by simpa using hy⟩
    have himp := implies_of_entryCheck hall y v' r hvis hlookup
    have hv := (hnorm (y, v') hmem' value hread).of_implies (keys' := checked.map (·.1))
      himp.1 himp.2 hf hs
    have hv' := (hv.mono (keys' := checked.map (·.1)) (logical' := logical.write sw.check
        (.scalar (.uint8 1))) (counted' := counted) (fun _ h => h) (fun _ _ => rfl) hbelow
      (fun _ _ => rfl) (Nat.le_refl _)).retains hretains
    refine hv'.mono hscope (fun z hz => ?_) (hretains.heapBelowNext hbelow)
      (fun address _ => by rw [hheap]) (by rw [hnext]; exact Nat.le_refl _)
    obtain ⟨pairZ, hpairZ, hzeq⟩ := List.mem_map.mp hz
    have hzc := hfresh z hz
    rw [State.read_write_of_name_ne _ _ _ _ (hflag ▸ hzc f (by simp)),
      State.read_write_of_name_ne _ _ _ _ (htoken ▸ hzc t (by simp))]
  · -- A parameter: `t` gets `◾`, `f` gets `1`.
    rw [hparams] at hy hpairs
    have hkeys : ∀ origin, origin ∈ checked.map (·.1) → origin ∈ entry.map (·.1) := hscope
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hy
    simp only [List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil,
      Bool.and_true, Bool.and_eq_true, entryParams, List.map_cons, List.map_nil] at hpairs
    unfold ResetSwitch.entryKinds at hkinds
    simp only [Bool.and_eq_true] at hkinds
    rcases hy with rfl | rfl
    · -- `t`, bound to `◾`.
      rw [State.read_write_of_name_ne _ _ _ _ (hflag ▸ htoken ▸ htf), ← htoken,
        State.read_write] at hread
      simp only [↓reduceIte, Option.some.injEq] at hread
      subst hread
      have hbeq : (r.kind == .token (some sw.flag) sw.origin sw.size) = true := by
        have := hkinds.1
        rw [htoken, hlookup] at this
        simpa using this
      rw [hlookup] at hpairs
      refine VarHolds.of_paramImplies (keys := []) (argument := none) (fun _ h => nomatch h)
        hpairs.1
        (fun hk => ?_) (fun o i h => hkeys o (hf o i h)) (fun o sl h => hkeys o (hs o sl h))
      rcases hk with hk | hk <;> rw [hk] at hbeq <;>
        first | cases hbeq | simp at hbeq | contradiction
    · -- `f`, bound to `1`.
      rw [← hflag, State.read_write] at hread
      simp only [↓reduceIte, Option.some.injEq] at hread
      subst hread
      rw [hlookup] at hpairs
      refine VarHolds.of_paramImplies (keys := []) (fun var hvar => ?_) hpairs.2
        (fun _ _ h => nomatch h) (fun o i h => hkeys o (hf o i h))
        (fun o sl h => hkeys o (hs o sl h))
      rw [get?_cons] at hvar
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hvar
      subst hvar
      exact ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h), fun _ h => (nomatch h),
        fun _ _ h => (nomatch h)⟩

/-- `Holds` for the entry state `entry` of the `resetjp` `decl` of an `isShared` switch that the
checker accepts in check mode, from `Holds` at the checker state of its slow arm at its jump: if,
for the records of `resetSwitch_slow_fields`, that checker state `Holds` with the frame `frame`
and the reuse cells `cells` at `logical` and `final` with `c` written to `1`, where `final` retains
the objects of `counted`, then `Holds` holds for `entry` with the same frame and reuse cells at
the two states after `t f` are bound to `◾` and `1` as well. The premises on names are those of
`Values.resetEntry`. -/
theorem Holds.resetEntry_of_site {fuel : Nat} {ctx : Ctx} {checked : Ownership.State}
    {decl : FunDecl .impure} {next : Code .impure} {out : Out} {sw : ResetSwitch}
    {entry : Source.Ownership.Entry} {frame : List Runtime.Value} {cells : List Address}
    {logical counted final : Runtime.State}
    (hcheck : checkCodeWithFuel (fuel + 1) ctx checked (.jp decl next) = .ok out)
    (hsearch : ctx.search = false) (hswitch : resetSwitchOf? fuel decl next = some sw)
    (hentry : ctx.entries.lookup decl.fvarId = some entry)
    (hvalues : Values byteOrder checked logical counted) (hbelow : counted.HeapBelowNext)
    (hretains : counted.Retains final)
    (hsite : ∀ (var : Var) (masked : List (FVarId × List FVarId × Nat × Nat)),
      checked.get? sw.origin = some var → var.kind.tokens = 1 → masked.map (·.1) = sw.masked →
      (masked.map (·.1)).Nodup → (∀ entry ∈ masked, entry.1 ≠ sw.origin) →
      (∀ entry ∈ masked, ∃ var, checked.get? entry.1 = some var ∧
        var.kind = .borrowed entry.2.1 entry.2.2.1 ∧ var.field? = some (sw.origin, entry.2.2.2)) →
      (masked.map (·.2.2.2) ++ sw.released.map (·.2)).Nodup →
      checked.get? sw.check = none →
      Holds ((sw.check, { kind := .scalar, known? := some 1 }) ::
          (Invariant.maskedSlow checked masked).set sw.origin { var with kind := .owned 0 })
        frame cells (logical.write sw.check (.scalar (.uint8 1)))
        (final.write sw.check (.scalar (.uint8 1))))
    (hnodupState : (checked.map (·.1)).Nodup)
    (hnodup : (decl.params.toList.map (·.fvarId.name)).Nodup)
    (hfresh : ∀ x ∈ checked.map (·.1), ∀ param ∈ decl.params.toList,
      x.name ≠ param.fvarId.name) :
    Holds entry frame cells
      (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
        (.scalar (.uint8 1)))
      (((final.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
        (.scalar (.uint8 1))) := by
  obtain ⟨entry', hentry', hdomain, hkinds, -, hreset⟩ :=
    checkCodeWithFuel_resetJoin_entry hswitch hsearch hcheck
  rw [hentry] at hentry'
  cases hentry'
  have hnodupEntry := nodup_of_entryDomain hdomain hnodupState hnodup hfresh
  have hentryKeys := mem_of_entryDomain hdomain hnodupState hnodup hfresh
  obtain ⟨t, f, -, -, -, -, hparams, -, -, -, -, -, -, -, -, -, htoken, hflag⟩ :=
    resetSwitchOf?_eq_some hswitch
  have hparamKeys : decl.params.toList.map (·.fvarId) = [sw.token, sw.flag] := by
    rw [hparams, htoken, hflag]
    rfl
  rw [hparams] at hfresh hnodup
  have hfreshName : ∀ x ∈ checked.map (·.1), x.name ≠ sw.token.name ∧ x.name ≠ sw.flag.name :=
    fun x hx => ⟨htoken ▸ hfresh x hx t (by simp), hflag ▸ hfresh x hx f (by simp)⟩
  have htf : sw.token.name ≠ sw.flag.name := by
    rw [htoken, hflag]
    simpa using hnodup
  obtain ⟨var, masked, slowOut, hget, htokens, hmap, hnodupMasked, hxmasked, hmasked, hindices,
    hnone, hjump⟩ := resetSwitch_slow_fields hreset
  -- `Holds` and `Values` at the checker state of the slow arm.
  have hslow := hsite var masked hget htokens hmap hnodupMasked hxmasked hmasked hindices hnone
  have hslowValues := (hvalues.resetSlowSite hbelow hget hxmasked hnone).normalize
  have hslowKeys : ((sw.check, ({ kind := .scalar, known? := some 1 } : Var)) ::
      (Invariant.maskedSlow checked masked).set sw.origin { var with kind := .owned 0 }).map
        (·.1) = sw.check :: checked.map (·.1) := by
    rw [List.map_cons, keys_set, keys_maskedSlow]
  generalize ((sw.check, ({ kind := .scalar, known? := some 1 } : Var)) ::
      (Invariant.maskedSlow checked masked).set sw.origin { var with kind := .owned 0 }) =
    slow at hslow hjump hslowValues hslowKeys
  obtain ⟨hall, -⟩ := jump_fixed_entryCheck hjump hsearch
  -- `Holds` at the site of the jump, with the records of the entry state.
  have hsite := (hslow.jump_fixed hjump).withEntry (entry := entry)
    (fun x v hmem hkind value hread address haddress => by
      obtain ⟨object, hobject, hrefs⟩ :=
        (hslowValues (x, v) (List.mem_filter.mp hmem).1 value hread).noCounted hkind address
          haddress
      exact ⟨object, hretains.uncounted address object hobject hrefs, hrefs⟩)
    (fun x v hmem => by
      have hxv := List.all_eq_true.mp hall (x, v) hmem
      cases hlookup : entry.lookup x with
      | none => simp only [hlookup] at hxv; exact Bool.noConfusion hxv
      | some record => simp only [hlookup] at hxv; exact tokens_of_entryCheck hxv)
  have hsiteKeys : ∀ pair ∈ Invariant.withEntry entry ((Ownership.normalize slow).filter
      fun pair => (checked.map (·.1)).contains pair.1), pair.1 ∈ checked.map (·.1) := by
    intro pair hpair
    obtain ⟨⟨y, v⟩, hmem, rfl⟩ := List.mem_map.mp hpair
    simpa using (List.mem_filter.mp hmem).2
  -- The records of `t` and `f` in the entry state hold no tokens.
  unfold ResetSwitch.entryKinds at hkinds
  simp only [Bool.and_eq_true] at hkinds
  obtain ⟨recordT, hrecordT, hkindT⟩ : ∃ record, entry.lookup sw.token = some record ∧
      record.kind.tokens = 0 := by
    cases hlookup : entry.lookup sw.token with
    | none => simp [hlookup] at hkinds
    | some record =>
      refine ⟨record, rfl, ?_⟩
      have hb := hkinds.1
      simp only [hlookup, Option.map_some] at hb
      cases hk : record.kind <;> simp only [hk] at hb <;>
        first | rfl | exact Bool.noConfusion hb | exact absurd hb (by decide +revert)
  obtain ⟨recordF, hrecordF, hkindF⟩ : ∃ record, entry.lookup sw.flag = some record ∧
      record.kind.tokens = 0 := by
    cases hlookup : entry.lookup sw.flag with
    | none => simp [hlookup] at hkinds
    | some record =>
      refine ⟨record, rfl, ?_⟩
      have hb := hkinds.2
      simp only [hlookup, Option.map_some] at hb
      cases hk : record.kind <;> simp only [hk] at hb <;>
        first | rfl | exact Bool.noConfusion hb | exact absurd hb (by decide +revert)
  have hpush := (hsite.push (x := sw.token) (var := recordT)
    (fun pair hpair => (hfreshName pair.1 (hsiteKeys pair hpair)).1) hkindT
    .erased).push (x := sw.flag) (var := recordF) (fun pair hpair => by
      rcases List.mem_cons.mp hpair with rfl | hpair
      · exact htf
      · exact (hfreshName pair.1 (hsiteKeys pair hpair)).2) hkindF
    (.scalar (.uint8 1))
  -- The state of `hpush` is a permutation of `entry`.
  have hlookupMem : ∀ {x r}, entry.lookup x = some r → x ∈ entry.map (·.1) :=
    fun hlookup => List.mem_map_of_mem (f := (·.1))
      (mem_of_get? ((get?_eq_lookup _ _).trans hlookup))
  have hkeys : ∀ x, x ∈ ((sw.flag, recordF) :: (sw.token, recordT) :: Invariant.withEntry entry
      ((Ownership.normalize slow).filter fun pair => (checked.map (·.1)).contains pair.1)).map
        (·.1) ↔ x ∈ entry.map (·.1) := by
    intro x
    simp only [List.map_cons, List.mem_cons]
    constructor
    · rintro (rfl | rfl | hw)
      · exact hlookupMem hrecordF
      · exact hlookupMem hrecordT
      · obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp hw
        obtain ⟨⟨y, v⟩, hmem, rfl⟩ := List.mem_map.mp hpair
        have hy := List.all_eq_true.mp hall (y, v) hmem
        cases hlookup : entry.lookup y with
        | none => simp [hlookup] at hy
        | some record => exact hlookupMem hlookup
    · intro hx
      rcases hentryKeys x hx with hd | hp
      · right; right
        have hxs : x ∈ (Ownership.normalize slow).map (·.1) := by
          rw [keys_normalize, hslowKeys]
          exact List.mem_cons_of_mem _ hd
        obtain ⟨⟨y, v⟩, hmem, rfl⟩ := List.mem_map.mp hxs
        exact List.mem_map.mpr ⟨(y, (entry.lookup y).getD v), List.mem_map.mpr
          ⟨(y, v), List.mem_filter.mpr ⟨hmem, by simpa using hd⟩, rfl⟩, rfl⟩
      · rw [hparamKeys] at hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact .inr (.inl rfl)
        · exact .inl rfl
  have hgetEntry : ∀ pair ∈ (sw.flag, recordF) :: (sw.token, recordT) :: Invariant.withEntry entry
      ((Ownership.normalize slow).filter fun pair => (checked.map (·.1)).contains pair.1),
      entry.get? pair.1 = some pair.2 := by
    intro pair hpair
    rw [get?_eq_lookup]
    rcases List.mem_cons.mp hpair with rfl | hpair
    · exact hrecordF
    rcases List.mem_cons.mp hpair with rfl | hpair
    · exact hrecordT
    obtain ⟨⟨y, v⟩, hmem, rfl⟩ := List.mem_map.mp hpair
    have hy := List.all_eq_true.mp hall (y, v) hmem
    cases hlookup : entry.lookup y with
    | none => simp [hlookup] at hy
    | some record => simp [hlookup]
  have hperm := (perm_of_get? hpush.nodup hnodupEntry hkeys hgetEntry).symm
  exact hpush.perm ((tokensOf_perm _ hperm).append_right frame)
    ((hperm.map (·.1)).nodup_iff.mpr hpush.nodup)

/-- The slow arm of an `isShared` switch that the checker accepts after its `resetjp` `decl`, in
check mode, from a checker state that `Tracks` the states with no reuse cells, when the counted
run takes the slow arm too: it increments the logical values `kept` of the masked variables and
then decrements the cell of `x` by `1`, at any count of the cell. Then `Tracks` holds for the
entry state `entry` of `decl` at the two states after `c` is written to `1` and `t f` are bound to
`◾` and `1`. The premises on names and origins are those of `Values.resetEntry`. -/
theorem Tracks.resetEntry {fuel : Nat} {ctx : Ctx} {checked : Ownership.State}
    {decl : FunDecl .impure} {next : Code .impure} {out : Out} {sw : ResetSwitch}
    {entry : Source.Ownership.Entry} {frame : List Runtime.Value}
    {logical counted middle final : Runtime.State} {cell : Address} {kept : List Runtime.Value}
    (hcheck : checkCodeWithFuel (fuel + 1) ctx checked (.jp decl next) = .ok out)
    (hsearch : ctx.search = false) (hswitch : resetSwitchOf? fuel decl next = some sw)
    (hentry : ctx.entries.lookup decl.fvarId = some entry)
    (htracks : Tracks byteOrder checked frame [] logical counted)
    (hx : logical.read sw.origin = some (.heap cell))
    (hkept : sw.masked.map logical.read = kept.map some)
    (hincrements : Increments kept counted middle)
    (hdecrement : ReferenceDecrement (.heap cell) 1 true false none middle final)
    (hnodup : (decl.params.toList.map (·.fvarId.name)).Nodup)
    (hfresh : ∀ x ∈ checked.map (·.1), ∀ param ∈ decl.params.toList,
      x.name ≠ param.fvarId.name)
    (horigins : EntryOrigins ⟨decl.params.toList, checked.map (·.1), entry⟩) :
    Tracks byteOrder entry frame []
      (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
        (.scalar (.uint8 1)))
      (((final.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
        (.scalar (.uint8 1))) := by
  have hretains : counted.Retains final := hincrements.retains.trans hdecrement.retains
  obtain ⟨-, hvalues⟩ := Values.resetEntry
    (countedEntry := ((final.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write
      sw.flag (.scalar (.uint8 1))) hcheck hsearch hswitch hentry htracks.values htracks.below
    hretains rfl rfl htracks.nodup hnodup hfresh horigins
  refine ⟨Holds.resetEntry_of_site hcheck hsearch hswitch hentry htracks.values htracks.below
    hretains (fun var masked hget htokens hmap hnodupMasked hxmasked hmasked _ hnone =>
      htracks.toHolds.resetSlow hget htokens hx hnodupMasked hxmasked
        (fun entry hentry => (hmasked entry hentry).imp fun _ h => ⟨h.1, h.2.1⟩)
        (by rw [← hkept, ← hmap, List.map_map]; rfl) (name_ne_of_get?_eq_none hnone) hincrements
        hdecrement) htracks.nodup hnodup hfresh, hvalues⟩

/-- A persistent value meets `KindBacked` for every kind. -/
theorem KindBacked.of_persistent {keys : List FVarId} {frame : List Runtime.Value}
    {logical counted : Runtime.State} {kind : Kind} {value : Runtime.Value}
    (h : counted.Persistent value) : KindBacked keys frame logical counted kind value := by
  cases kind with
  | borrowed _ _ => exact .inl (.persistent h)
  | token _ _ _ => exact .persistent h
  | flag => exact .persistent h
  | scalar | owned _ | persistent => trivial

/-- The masked projections of the slow arm of `resetSwitch` (`maskedSlow`), distinct variables
each with a borrowed record `.borrowed backers m`, keep `Backed`: each gets `.borrowed backers
(m + 1)`, with the same backers. -/
theorem Backed.maskedSlow {frame : List Runtime.Value} {logical counted : Runtime.State} :
    ∀ {masked : List (FVarId × List FVarId × Nat × Nat)} {state : Ownership.State},
      Backed state frame logical counted → (state.map (·.1)).Nodup → (masked.map (·.1)).Nodup →
      (∀ entry ∈ masked, ∃ var, state.get? entry.1 = some var ∧
        var.kind = .borrowed entry.2.1 entry.2.2.1) →
      Backed (Invariant.maskedSlow state masked) frame logical counted
  | [], _, h, _, _, _ => h
  | (z, backers, m, i) :: rest, state, h, hnodupState, hnodupMasked, hmasked => by
    obtain ⟨other, hget, hk⟩ := hmasked _ List.mem_cons_self
    rw [maskedSlow_cons_of_get? hget]
    simp only [List.map_cons, List.nodup_cons] at hnodupMasked
    refine Backed.maskedSlow (h.set hnodupState hget fun value hb => ?_)
      (by rw [keys_set]; exact hnodupState) hnodupMasked.2 fun entry hentry => ?_
    · rw [hk] at hb
      exact hb
    · obtain ⟨var, hvar, hvk⟩ := hmasked entry (List.mem_cons_of_mem _ hentry)
      have hne : z ≠ entry.1 := by
        rintro rfl
        exact hnodupMasked.1 (List.mem_map_of_mem (f := (·.1)) hentry)
      exact ⟨var, (get?_set_of_ne _ hne state).trans hvar, hvk⟩

/-- The slow arm of an `isShared` switch that the checker accepts after its `resetjp` `decl`, in
check mode, from a checker state `checked` that is `Backed` for the frame `frame`: the entry state
`entry` of `decl` is `Backed` for `frame` at the logical state with `c` bound to `1` and `t f`
bound to `◾` and `1`, and at every counted state that keeps the objects of the counted state
before the switch (`Keeps`). The record of a variable of `checked` in `entry` agrees with its
record at the jump of the slow arm, whose backers are variables of `checked`, hence of `entry`;
`t f` hold `◾` and `1`, which are persistent. The premises on names are those of
`Values.resetEntry`. -/
theorem Backed.resetEntry {fuel : Nat} {ctx : Ctx} {checked : Ownership.State}
    {decl : FunDecl .impure} {next : Code .impure} {out : Out} {sw : ResetSwitch}
    {entry : Source.Ownership.Entry} {frame : List Runtime.Value}
    {logical counted countedEntry : Runtime.State}
    (hcheck : checkCodeWithFuel (fuel + 1) ctx checked (.jp decl next) = .ok out)
    (hsearch : ctx.search = false) (hswitch : resetSwitchOf? fuel decl next = some sw)
    (hentry : ctx.entries.lookup decl.fvarId = some entry)
    (hbacked : Backed checked frame logical counted) (hkeep : Keeps counted countedEntry)
    (hnodupState : (checked.map (·.1)).Nodup)
    (hnodup : (decl.params.toList.map (·.fvarId.name)).Nodup)
    (hfresh : ∀ x ∈ checked.map (·.1), ∀ param ∈ decl.params.toList,
      x.name ≠ param.fvarId.name) :
    Backed entry frame (((logical.write sw.check (.scalar (.uint8 1))).write sw.token
      .erased).write sw.flag (.scalar (.uint8 1))) countedEntry := by
  obtain ⟨entry', hentry', hdomain, -, -, hreset⟩ :=
    checkCodeWithFuel_resetJoin_entry hswitch hsearch hcheck
  rw [hentry] at hentry'
  cases hentry'
  obtain ⟨var, masked, slowOut, hget, -, -, hnodupMasked, hxmasked, hmasked, hnone, hjump⟩ :=
    resetSwitch_slow hreset
  obtain ⟨hall, -⟩ := jump_fixed_entryCheck hjump hsearch
  obtain ⟨t, f, -, -, -, -, hparams, -, -, -, -, -, -, -, -, -, htoken, hflag⟩ :=
    resetSwitchOf?_eq_some hswitch
  have hcheckName := name_ne_of_get?_eq_none hnone
  -- `Backed` at the checker state of the slow arm without `c`.
  have hslow : Backed ((Invariant.maskedSlow checked masked).set sw.origin
      { var with kind := .owned 0 }) frame logical counted :=
    (hbacked.maskedSlow hnodupState hnodupMasked hmasked).set
      (by rw [keys_maskedSlow]; exact hnodupState)
      ((get?_maskedSlow masked checked hxmasked).trans hget) fun _ _ => trivial
  have hentryKeys := mem_of_entryDomain hdomain hnodupState hnodup hfresh
  have hnodupEntry := nodup_of_entryDomain hdomain hnodupState hnodup hfresh
  have hsub := (entryDomain_required hdomain hnodupState hnodup hfresh).2.1
  have hscope : ∀ x ∈ checked.map (·.1), x ∈ entry.map (·.1) :=
    fun x hx => hsub (List.mem_append_left _ hx)
  rw [hparams] at hfresh hnodup
  have htf : t.fvarId.name ≠ f.fvarId.name := by
    simpa using hnodup
  -- The variables of `checked` keep their values.
  have hcheckNe : ∀ y ∈ checked.map (·.1), y.name ≠ sw.check.name := by
    intro y hy
    obtain ⟨pairY, hpairY, hyeq⟩ := List.mem_map.mp hy
    exact hyeq ▸ hcheckName pairY hpairY
  have hreads : ∀ y ∈ checked.map (·.1), (((logical.write sw.check (.scalar (.uint8 1))).write
      sw.token .erased).write sw.flag (.scalar (.uint8 1))).read y = logical.read y := by
    intro y hy
    have hyt : y.name ≠ sw.token.name := htoken ▸ hfresh y hy t (by simp)
    have hyf : y.name ≠ sw.flag.name := hflag ▸ hfresh y hy f (by simp)
    rw [State.read_write_of_name_ne _ _ _ _ hyf, State.read_write_of_name_ne _ _ _ _ hyt,
      State.read_write_of_name_ne _ _ _ _ (hcheckNe y hy)]
  rintro ⟨y, r⟩ hpair value hread
  show KindBacked _ _ _ _ r.kind value
  have hlookup : entry.lookup y = some r :=
    (get?_eq_lookup _ _).symm.trans (get?_of_mem hnodupEntry hpair)
  rcases hentryKeys y (List.mem_map_of_mem (f := (·.1)) hpair) with hy | hy
  · -- A variable of `checked`: its entry record agrees with its record at the jump.
    rw [hreads y hy] at hread
    have hyslow : y ∈ (Ownership.normalize ((sw.check, { kind := .scalar, known? := some 1 }) ::
        (Invariant.maskedSlow checked masked).set sw.origin { var with kind := .owned 0 })).map
        (·.1) := by
      rw [keys_normalize, List.map_cons, keys_set, keys_maskedSlow]
      exact List.mem_cons_of_mem _ hy
    obtain ⟨⟨y', v'⟩, hmem', hy'⟩ := List.mem_map.mp hyslow
    rw [show y' = y from hy'] at hmem'
    have hvis : (y, v') ∈ (Ownership.normalize ((sw.check, { kind := .scalar, known? := some 1 }) ::
        (Invariant.maskedSlow checked masked).set sw.origin { var with kind := .owned 0 })).filter
        fun entry => (checked.map (·.1)).contains entry.1 :=
      List.mem_filter.mpr ⟨hmem', by simpa using hy⟩
    have hagree := List.all_eq_true.mp hall _ hvis
    simp only [hlookup, Bool.and_eq_true, Bool.or_eq_true] at hagree
    have hsite : (∃ n, v'.kind = .owned n) ∨ (y, v') ∈ (Invariant.maskedSlow checked masked).set
        sw.origin { var with kind := .owned 0 } := by
      rcases mem_normalize hmem' with hown | hmem
      · exact .inl hown
      · rcases List.mem_cons.mp hmem with heq | hmem
        · exact absurd (congrArg (fun pair : FVarId × Var => pair.1.name) heq) (hcheckNe y hy)
        · exact .inr hmem
    cases hk : r.kind with
    | borrowed backers n =>
      rw [hk] at hagree
      rcases hagree.1 with hag | ⟨-, hm⟩
      · obtain ⟨backers', hvk, hsame⟩ := Kind.borrowed_of_agrees hag
        rcases hsite with ⟨n', hown⟩ | hmem
        · rw [hvk] at hown
          cases hown
        · have hb := hslow _ hmem value hread
          simp only [hvk, KindBacked] at hb
          rcases hb with hbacks | ⟨b, hb, hbk, bv, hbr, hd⟩
          · exact .inl (hbacks.keep hkeep)
          · rw [keys_set, keys_maskedSlow] at hbk
            exact .inr ⟨b, mem_of_sameElements hsame hb, hscope b hbk, bv,
              (hreads b hbk).trans hbr, hd.keep hkeep⟩
      · simp at hm
    | token flag origin size =>
      rw [hk] at hagree
      rcases hagree.1 with hag | ⟨-, hm⟩
      · rcases hsite with ⟨n', hown⟩ | hmem
        · rw [hown] at hag
          exact Bool.noConfusion hag
        · exact (KindBacked.backs_of_agrees hag rfl (hslow _ hmem value hread)).keep hkeep
      · simp at hm
    | flag =>
      rw [hk] at hagree
      rcases hagree.1 with hag | ⟨-, hm⟩
      · rcases hsite with ⟨n', hown⟩ | hmem
        · rw [hown] at hag
          exact Bool.noConfusion hag
        · exact (KindBacked.backs_of_agrees hag rfl (hslow _ hmem value hread)).keep hkeep
      · simp at hm
    | owned _ | scalar | persistent => trivial
  · -- A parameter: `t` holds `◾` and `f` holds `1`, both persistent.
    rw [hparams] at hy
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hy
    refine KindBacked.of_persistent ?_
    rcases hy with rfl | rfl
    · rw [State.read_write_of_name_ne _ _ _ _ (hflag ▸ htoken ▸ htf), ← htoken,
        State.read_write] at hread
      simp only [↓reduceIte, Option.some.injEq] at hread
      subst hread
      exact fun _ h => by cases h
    · rw [← hflag, State.read_write] at hread
      simp only [↓reduceIte, Option.some.injEq] at hread
      subst hread
      exact fun _ h => by cases h

/-- Counted increments keep `ChildrenPresent`. -/
theorem ChildrenPresent.increments {values : List Value} {state final : Runtime.State}
    (hchildren : ChildrenPresent state) (h : Increments values state final) :
    ChildrenPresent final := by
  induction h with
  | nil => exact hchildren
  | cons hfirst _ ih => exact ih (hchildren.increment hfirst)

/-- A counted `dec` of a heap object (not persistent, with no known object count) from a state
whose objects lie below `next` and that covers `roots` and the queued object keeps
`ChildrenPresent`. -/
theorem ChildrenPresent.referenceDecrement {roots : List Value} {address : Address}
    {check : Bool} {state final : Runtime.State} (hchildren : ChildrenPresent state)
    (hbelow : state.HeapBelowNext) (hcovers : state.Covers roots [.heap address])
    (h : ReferenceDecrement (.heap address) 1 check false none state final) :
    ChildrenPresent final := by
  cases h with
  | genericHeap _ hrelease => exact hrelease.childrenPresent hbelow hcovers hchildren

/-- An increment keeps a count whose decrement is not final. -/
theorem _root_.CertiLean.Runtime.RefCount.decrementNonfinal_isSome_increment
    {references : RefCount} (count : Nat) (h : references.decrementNonfinal.isSome) :
    (references.increment count).decrementNonfinal.isSome := by
  cases references with
  | uncounted => rfl
  | stuck => rfl
  | singleThreaded current =>
      rcases current with _ | _ | current
      · simp [RefCount.decrementNonfinal] at h
      · simp [RefCount.decrementNonfinal] at h
      · simp only [RefCount.increment]
        split
        · rw [show current + 1 + 1 + count = current + count + 2 by omega]; rfl
        · rfl
  | multiThreaded current =>
      rcases current with _ | _ | current
      · simp [RefCount.decrementNonfinal] at h
      · simp [RefCount.decrementNonfinal] at h
      · simp only [RefCount.increment]
        split
        · rw [show current + 1 + 1 + count = current + count + 2 by omega]; rfl
        · rfl

/-- A count whose decrement is not final is not exclusive. -/
theorem _root_.CertiLean.Runtime.RefCount.isExclusive_of_decrementNonfinal
    {references : RefCount} (h : references.decrementNonfinal.isSome) :
    references.isExclusive = false := by
  cases references with
  | singleThreaded current =>
      rcases current with _ | _ | current
      · rfl
      · simp [RefCount.decrementNonfinal] at h
      · rfl
  | _ => rfl

/-- Counted increments keep tagged values and present objects present. -/
theorem PresentValue.increments {values : List Value} {state final : Runtime.State}
    {value : Value} (hpresent : PresentValue state value) (h : Increments values state final) :
    PresentValue final value := by
  induction h with
  | nil => exact hpresent
  | cons hfirst _ ih => exact ih (hpresent.increment hfirst)

/-- The checked increments of tagged values and present objects exist, at every count. -/
theorem Increments.exists_of_presentValues {state : Runtime.State} :
    ∀ {values : List Value}, (∀ value ∈ values, PresentValue state value) →
      ∃ final, Increments values state final := by
  intro values
  induction values generalizing state with
  | nil => exact fun _ => ⟨state, .nil state⟩
  | cons value values ih =>
      intro hpresent
      have hrest : ∀ middle, Increment value 1 true false state middle →
          ∀ value' ∈ values, PresentValue middle value' := fun _ hstep value' hmem =>
        (hpresent value' (List.mem_cons_of_mem _ hmem)).increment hstep
      cases value with
      | tagged payload =>
          obtain ⟨final, h⟩ := ih (hrest _ (.taggedChecked payload 1 state))
          exact ⟨final, .cons (.taggedChecked payload 1 state) h⟩
      | heap address =>
          obtain ⟨found, hfound⟩ := Option.isSome_iff_exists.mp
            (show (state.heap address).isSome from hpresent _ List.mem_cons_self)
          have hstep : Increment (.heap address) 1 true false state _ := .heap hfound
          obtain ⟨final, h⟩ := ih (hrest _ hstep)
          exact ⟨final, .cons hstep h⟩
      | scalar scalar => exact absurd (hpresent _ List.mem_cons_self) id

/-- Variables that read tagged values or present objects read the values of a list `kept` of
tagged values and present objects. -/
theorem exists_kept_of_present {counted : Runtime.State} :
    ∀ {masked : List FVarId}, (∀ z ∈ masked, ∃ value, counted.read z = some value ∧
      PresentValue counted value) → ∃ kept : List Value, masked.map counted.read = kept.map some ∧
      ∀ value ∈ kept, PresentValue counted value := by
  intro masked hpresent
  induction masked with
  | nil => exact ⟨[], rfl, fun _ h => by cases h⟩
  | cons z zs ih =>
      obtain ⟨value, hread, hvalue⟩ := hpresent z List.mem_cons_self
      obtain ⟨kept, hmap, hkept⟩ := ih fun z' hz' => hpresent z' (List.mem_cons_of_mem _ hz')
      refine ⟨value :: kept, by simp [hread, hmap], fun value' hmem => ?_⟩
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact hvalue
      · exact hkept value' hmem

/-- The checked increments of tagged values and present objects exist, and they keep the object
at `cell` with a count whose decrement is not final. -/
theorem Increments.exists_of_present {values : List Value} {state : Runtime.State}
    {cell : Address} {object : HeapObject}
    (hpresent : ∀ value ∈ values, PresentValue state value)
    (hlookup : state.heap cell = some object)
    (hnonfinal : object.header.references.decrementNonfinal.isSome) :
    ∃ (final : Runtime.State) (object' : HeapObject), Increments values state final ∧
      final.heap cell = some object' ∧ object'.header.references.decrementNonfinal.isSome := by
  induction values generalizing state object with
  | nil => exact ⟨state, object, .nil state, hlookup, hnonfinal⟩
  | cons value values ih =>
      have hrest : ∀ middle, Increment value 1 true false state middle →
          ∀ value' ∈ values, PresentValue middle value' := fun _ hstep value' hmem =>
        (hpresent value' (List.mem_cons_of_mem _ hmem)).increment hstep
      cases value with
      | tagged payload =>
          obtain ⟨final, object', hincrements, hcell, hnonfinal'⟩ :=
            ih (hrest _ (.taggedChecked payload 1 state)) hlookup hnonfinal
          exact ⟨final, object', .cons (.taggedChecked payload 1 state) hincrements, hcell,
            hnonfinal'⟩
      | heap address =>
          obtain ⟨found, hfound⟩ := Option.isSome_iff_exists.mp
            (show (state.heap address).isSome from hpresent _ List.mem_cons_self)
          have hstep : Increment (.heap address) 1 true false state _ := .heap hfound
          by_cases hsame : cell = address
          · subst hsame
            rw [hlookup] at hfound
            cases hfound
            obtain ⟨final, object', hincrements, hcell, hnonfinal'⟩ :=
              ih (object := object.withReferences (object.header.references.increment 1))
                (hrest _ hstep) (by simp [State.replaceObject])
                (RefCount.decrementNonfinal_isSome_increment 1 hnonfinal)
            exact ⟨final, object', .cons hstep hincrements, hcell, hnonfinal'⟩
          · obtain ⟨final, object', hincrements, hcell, hnonfinal'⟩ :=
              ih (hrest _ hstep)
                (by simpa [State.replaceObject, Heap.insert_other _ _ _ _ hsame] using hlookup)
                hnonfinal
            exact ⟨final, object', .cons hstep hincrements, hcell, hnonfinal'⟩
      | scalar scalar => exact absurd (hpresent _ List.mem_cons_self) id

/-- Every variable `z` that the slow arm of an accepted `isShared` switch increments is a
projection of `x`: the checker state has a record of `z` with the field `(x, index)` for some
`index`. -/
theorem resetSwitch_masked_field {ctx : Ctx} {state : Ownership.State} {target : FVarId}
    {join : Join} {sw : ResetSwitch} {out : Out}
    (h : resetSwitch ctx state target join sw = .ok out) :
    ∀ z ∈ sw.masked, ∃ (var : Var) (index : Nat), state.get? z = some var ∧
      var.field? = some (sw.origin, index) := by
  have hfresh := resetSwitch_namesFresh h
  unfold resetSwitch at h
  simp only [hfresh, require, lookup, ite_true, bind, Except.bind] at h
  cases hget : Ownership.State.get? state sw.origin with
  | none =>
    simp only [hget] at h
    cases h
  | some var =>
  simp only [hget] at h
  cases htd : (var.kind.tokens == 1 && var.definite)
  · simp only [htd] at h
    cases h
  simp only [htd, ite_true] at h
  split at h
  · rename_i masked hmapM
    obtain ⟨hmap, hentries⟩ := mapM_eq_some_map (g := (·.1))
      (P := fun entry => ∃ var, Ownership.State.get? state entry.1 = some var ∧
        var.field? = some (sw.origin, entry.2.2.2))
      (fun z entry hentry => by
        split at hentry
        · rename_i backers m definite ctor? y i slot? known? hz
          split at hentry
          · rename_i hcond
            cases hentry
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            exact ⟨rfl, _, hz, by rw [hcond.1]⟩
          · cases hentry
        · cases hentry) hmapM
    intro z hz
    rw [← hmap] at hz
    obtain ⟨entry, hentry, rfl⟩ := List.mem_map.mp hz
    obtain ⟨v, hv, hfield⟩ := hentries entry hentry
    exact ⟨v, entry.2.2.2, hv, hfield⟩
  · cases h

/-- Every variable that the slow arm of an accepted `isShared` switch increments holds a tagged
value or an object present in the counted state, when it is bound: the checker records it as the
field `index` of `x` (`resetSwitch_masked_field`), `Tracks` gives that its value is the object
field `index` of the cell of `x`, and the counted state has present children. -/
theorem Tracks.resetMasked_present {byteOrder : ByteOrder} {ctx : Ctx}
    {checked : Ownership.State} {frame : List Runtime.Value} {cells : List Address}
    {logical counted : Runtime.State} {target : FVarId} {join : Join} {sw : ResetSwitch}
    {out : Out} {cell : Address} {object : HeapObject}
    (htracks : Tracks byteOrder checked frame cells logical counted)
    (hchildren : ChildrenPresent counted)
    (hreset : resetSwitch ctx checked target join sw = .ok out)
    (hx : counted.read sw.origin = some (.heap cell)) (hlookup : counted.heap cell = some object)
    (hbound : ∀ z ∈ sw.masked, (logical.read z).isSome) :
    ∀ z ∈ sw.masked, ∃ value, counted.read z = some value ∧ PresentValue counted value := by
  intro z hz
  obtain ⟨var, index, hget, hfield⟩ := resetSwitch_masked_field hreset z hz
  obtain ⟨value, hread⟩ := Option.isSome_iff_exists.mp (hbound z hz)
  obtain ⟨-, address, horigin, hfieldAt⟩ :=
    (htracks.values (z, var) (mem_of_get? hget) value hread).field sw.origin index hfield
  rw [← htracks.rel.read, hx] at horigin
  obtain rfl : cell = address := Runtime.Value.heap.inj (Option.some.inj horigin)
  obtain ⟨objectFields, usizeFields, scalarBytes, hpayload, hindex⟩ := hfieldAt.2 object hlookup
  obtain ⟨children, hsync, hpresent⟩ := hchildren cell object hlookup
  rw [hpayload] at hsync
  change some objectFields = some children at hsync
  obtain rfl := Option.some.inj hsync
  exact ⟨value, (htracks.rel.read z).trans hread, hpresent value (List.mem_of_getElem? hindex)⟩

/-- A release from a state that covers `roots` and the worklist outside the reuse cells `cells`,
whose objects lie below `next` and whose roots own every reuse cell, keeps every present root
value present: it frees no object that a root points to. -/
theorem SynchronousRelease.present_of_root {worklist worklist' : List Runtime.Value}
    {state state' : Runtime.State} {cells : List Address} {roots : List Runtime.Value}
    {value : Runtime.Value}
    (hrelease : SynchronousRelease worklist state worklist' state')
    (hbelow : state.HeapBelowNext) (hcovers : state.CoversExcept cells roots worklist)
    (hcells : state.CellsOwnedBy cells roots) (hmem : value ∈ roots)
    (hpresent : PresentValue state value) : PresentValue state' value := by
  induction hrelease with
  | refl => exact hpresent
  | tail hstep _ ih =>
      obtain ⟨hcovers', hsame⟩ := hstep.coversExcept hbelow hcovers hcells
      refine ih (hstep.preserves_heapBelowNext hbelow) hcovers' (hcells.congr hsame) ?_
      cases hstep with
      | tagged => exact hpresent
      | uncounted => exact hpresent
      | nonfinal hlookup hdecrement =>
        exact hpresent.mono fun _ h => State.replaceObject_isSome _ _ _ h
      | final hlookup hfinal hchildren =>
          refine hpresent.eraseObject ?_
          intro target hvalue htarget
          subst hvalue
          subst htarget
          have h := hcovers _ _ 1 hlookup (RefCount.Final_count? _ hfinal)
          have hpos := ownedAddressCount_pos_of_mem hmem
          simp only [ownedAddressCount_cons, Value.ownedAddressCount_heap_self] at h
          omega

/-- The counted decrements of `values` (count 1, checked, not persistent, no known object count)
exist from a state whose objects lie below `next`, that covers `values ++ roots` outside the reuse
cells `cells`, whose roots own every reuse cell, whose objects outside `cells` have present
synchronous children, and in which every entry of `values` is a tagged value or a present
object. -/
theorem Decrements.exists_of_coversExcept {cells : List Address} {roots : List Runtime.Value} :
    ∀ {values : List Runtime.Value} {state : Runtime.State}, state.HeapBelowNext →
      state.CoversExcept cells (values ++ roots) [] → state.CellsOwnedBy cells roots →
      (∀ address object, address ∉ cells → state.heap address = some object →
        ∃ children, object.payload.synchronousChildren? = some children ∧
          ∀ value ∈ children, PresentValue state value) →
      (∀ value ∈ values, PresentValue state value) →
      ∃ final, Decrements values state final := by
  intro values
  induction values with
  | nil => exact fun {state} _ _ _ _ _ => ⟨state, .nil state⟩
  | cons value rest ih =>
      intro state hbelow hcovers hcells hchildren hvalues
      have hcells' : state.CellsOwnedBy cells (rest ++ roots) :=
        hcells.of_count fun address => by
          rw [ownedAddressCount_append]
          omega
      have hready : ReleasableExcept state cells (rest ++ roots) [value] :=
        ⟨hbelow, hcovers.queue, hcells', hchildren, fun value' hmem => by
          rw [List.mem_singleton.mp hmem]
          exact hvalues value List.mem_cons_self⟩
      obtain ⟨middle, hdecrement, hchildren', hvalues'⟩ :
          ∃ middle, ReferenceDecrement value 1 true false none state middle ∧
            (∀ address object, address ∉ cells → middle.heap address = some object →
              ∃ children, object.payload.synchronousChildren? = some children ∧
                ∀ value ∈ children, PresentValue middle value) ∧
            ∀ value ∈ rest, PresentValue middle value := by
        cases value with
        | heap address =>
            obtain ⟨middle, hrelease, hdone⟩ := hready.exists_release
            exact ⟨middle, .genericHeap rfl hrelease, hdone.children, fun value' hmem =>
              SynchronousRelease.present_of_root hrelease hbelow hcovers.queue hcells'
                (List.mem_append_left _ hmem)
                (hvalues value' (List.mem_cons_of_mem _ hmem))⟩
        | tagged payload =>
            exact ⟨state, .taggedChecked payload 1 rfl state, hchildren, fun value' hmem =>
              hvalues value' (List.mem_cons_of_mem _ hmem)⟩
        | scalar => exact (hvalues _ List.mem_cons_self).elim
      obtain ⟨hcovers', hsame, hbelow', -⟩ :=
        State.CoversExcept.referenceDecrement hdecrement hbelow hcovers hcells'
      obtain ⟨final, hrest⟩ := ih hbelow' hcovers' (hcells.congr hsame) hchildren' hvalues'
      exact ⟨final, .cons hdecrement hrest⟩

/-- The decrements of the fast arm of the `isShared` switch exist: at count 1, for a cell below
`next` outside the reuse cells, from a state whose objects have present children. -/
theorem Decrements.exists_exclusiveArm {state : Runtime.State} {cells : List Address}
    {roots fields kept dropped : List Runtime.Value} {cell : Address} {object : HeapObject}
    (hcovers : state.CoversExcept cells (.heap cell :: roots) [])
    (hbelow : state.HeapBelowNext) (hcells : state.CellsOwnedBy cells roots)
    (hlookup : state.heap cell = some object)
    (hexclusive : object.header.references = .singleThreaded 1)
    (hchildren : object.payload.synchronousChildren? = some fields)
    (hfields : fields.Perm (dropped ++ kept)) (hfresh : cell ∉ cells)
    (hpresent : ChildrenPresent state) :
    ∃ final, Decrements dropped state final := by
  obtain ⟨hmoved, hcells'⟩ :=
    hcovers.toReuseCell hbelow hcells hlookup hexclusive hchildren hfields hfresh
  obtain ⟨fields', hfields', hfieldsPresent⟩ := hpresent cell object hlookup
  rw [hchildren] at hfields'
  cases hfields'
  exact Decrements.exists_of_coversExcept hbelow hmoved hcells'
    (fun address object' _ hlookup' => hpresent address object' hlookup')
    (fun value hmem => hfieldsPresent value (hfields.symm.subset (List.mem_append_left _ hmem)))


/-- For a state with distinct names and distinct variables `z` of `masked`, each found in `state`
borrowed with the backers and count of its entry and each reading the logical value at its place
in `values`, the tokens of `maskedSlow state masked`, where each `z` holds one more borrowed token,
are a permutation of `values` followed by the tokens of `state`. -/
theorem tokensOf_maskedSlow_perm {logical : Runtime.State} :
    ∀ {masked : List (FVarId × List FVarId × Nat × Nat)} {values : List Runtime.Value}
      {state : Ownership.State}, (state.map (·.1)).Nodup → (masked.map (·.1)).Nodup →
      (∀ entry ∈ masked, ∃ var, state.get? entry.1 = some var ∧
        var.kind = .borrowed entry.2.1 entry.2.2.1) →
      masked.map (fun entry => logical.read entry.1) = values.map some →
      (tokensOf logical (Invariant.maskedSlow state masked)).Perm
        (values ++ tokensOf logical state)
  | [], values, state, _, _, _, hvalues => by
      obtain rfl : values = [] := by
        cases values with
        | nil => rfl
        | cons _ _ => cases hvalues
      exact .refl _
  | (z, backers, m, i) :: rest, values, state, hnodupState, hnodup, hmasked, hvalues => by
      obtain ⟨value, values', rfl, hread, hvalues'⟩ : ∃ value values', values = value :: values' ∧
          logical.read z = some value ∧
          rest.map (fun entry => logical.read entry.1) = values'.map some := by
        cases values with
        | nil => cases hvalues
        | cons value values' =>
            simp only [List.map_cons, List.cons.injEq] at hvalues
            exact ⟨value, values', rfl, hvalues.1, hvalues.2⟩
      obtain ⟨var, hget, hkind⟩ := hmasked _ List.mem_cons_self
      rw [List.map_cons, List.nodup_cons] at hnodup
      rw [maskedSlow_cons_of_get? hget]
      have hnodupSet :
          ((state.set z { var with kind := .borrowed backers (m + 1) }).map (·.1)).Nodup := by
        rw [keys_set]
        exact hnodupState
      have hrest : ∀ entry ∈ rest, ∃ var',
          (state.set z { var with kind := .borrowed backers (m + 1) }).get? entry.1 = some var' ∧
            var'.kind = .borrowed entry.2.1 entry.2.2.1 := by
        intro entry hentry
        obtain ⟨var', hget', hkind'⟩ := hmasked entry (List.mem_cons_of_mem _ hentry)
        have hne : z ≠ entry.1 := fun heq =>
          hnodup.1 (heq ▸ List.mem_map_of_mem (f := (·.1)) hentry)
        exact ⟨var', (get?_set_of_ne _ hne state).trans hget', hkind'⟩
      obtain ⟨others, hbefore, hafter⟩ :=
        tokensOf_set logical z { var with kind := .borrowed backers (m + 1) } hnodupState hget
      have hkind' : var.kind = .borrowed backers m := hkind
      have hfinal : (values' ++ (varTokens logical z
          { var with kind := .borrowed backers (m + 1) } ++ others)).Perm
          ((value :: values') ++ (varTokens logical z var ++ others)) := by
        simp only [varTokens, hread, hkind', Kind.tokens, List.replicate_succ, List.cons_append]
        exact List.perm_middle
      exact (tokensOf_maskedSlow_perm hnodupSet hnodup.2 hrest hvalues').trans
        ((hafter.append_left values').trans (hfinal.trans (hbefore.append_left _).symm))

/-- The values `values` that distinct indices read in `fields` own every address at most as many
times as `fields` does. -/
theorem ownedAddressCount_le_of_indices (address : Address) :
    ∀ {indices : List Nat} {fields values : List Runtime.Value}, indices.Nodup →
      indices.map (fun index => fields[index]?) = values.map some →
      ownedAddressCount address values ≤ ownedAddressCount address fields
  | [], _, values, _, hvalues => by
      cases values with
      | nil => exact Nat.zero_le _
      | cons _ _ => cases hvalues
  | index :: rest, fields, values, hnodup, hvalues => by
      cases values with
      | nil => cases hvalues
      | cons value values =>
          simp only [List.map_cons, List.cons.injEq] at hvalues
          rw [List.nodup_cons] at hnodup
          have hrest : rest.map (fun index' => (fields.set index Runtime.Value.erased)[index']?) =
              values.map some := by
            rw [← hvalues.2]
            exact List.map_congr_left fun index' hmem =>
              List.getElem?_set_ne (fun h : index = index' => hnodup.1 (h ▸ hmem))
          have ih := ownedAddressCount_le_of_indices address hnodup.2 hrest
          rw [ownedAddressCount_set_erased fields index value address hvalues.1,
            ownedAddressCount_cons]
          omega

/-- The counted decrements of the front `values` of the roots, from a state that covers the roots
outside the reuse cells `cells`, whose objects lie below `next` and whose other roots own every
reuse cell, keep every present value of the other roots present. -/
theorem Decrements.present_of_root {values : List Runtime.Value} {state final : Runtime.State}
    {cells : List Address} {roots : List Runtime.Value} {value : Runtime.Value}
    (hdecrements : Decrements values state final) (hbelow : state.HeapBelowNext)
    (hcovers : state.CoversExcept cells (values ++ roots) [])
    (hcells : state.CellsOwnedBy cells roots) (hmem : value ∈ roots)
    (hpresent : PresentValue state value) : PresentValue final value := by
  induction hdecrements with
  | nil => exact hpresent
  | @cons first values state middle final hfirst _ ih =>
      have hcells' : state.CellsOwnedBy cells (values ++ roots) :=
        hcells.of_count fun address => by
          rw [ownedAddressCount_append]
          omega
      obtain ⟨hcovers', hsame, hbelow', -⟩ :=
        State.CoversExcept.referenceDecrement hfirst hbelow hcovers hcells'
      refine ih hbelow' hcovers' (hcells.congr hsame) ?_
      cases hfirst with
      | taggedChecked => exact hpresent
      | genericHeap _ hrelease =>
          exact SynchronousRelease.present_of_root hrelease hbelow hcovers.queue hcells'
            (List.mem_append_right _ hmem) hpresent

/-- The fast arm of an accepted `isShared` switch, at count 1, for the checker state of its slow
arm: from `Tracks` with no reuse cells, `x` reads the cell `cell` with count 1 in the counted run,
the fields of `cell` are the values `dropped` at the indices of `sw.released` and the rest `kept`,
the counted run decrements `dropped` to `final`, the objects of `counted` have present children,
and the masked variables are bound in the logical run. Then the checker state of the slow arm at
its jump, with the records of `resetSwitch_slow_fields` (`x` at no token, the masked variables at
one more borrowed token each and `c` known to be `1`), `Holds` with the frame `.heap cell :: frame`
and the reuse cell `cell` at `logical` and `final`, both with `c` written to `1`: the token of `x`
moves to the frame, and the tokens of the masked variables are fields of `cell` in `kept`. -/
theorem Tracks.resetFast_site {checked : Ownership.State} {frame : List Runtime.Value}
    {logical counted final : Runtime.State} {sw : ResetSwitch} {cell : Address}
    {object : HeapObject} {objectFields : List Runtime.Value} {usizeFields : List UInt64}
    {scalarBytes : List UInt8} {dropped kept : List Runtime.Value} {var : Var}
    {masked : List (FVarId × List FVarId × Nat × Nat)}
    (htracks : Tracks byteOrder checked frame [] logical counted)
    (hchildren : ChildrenPresent counted)
    (hx : counted.read sw.origin = some (.heap cell)) (hlookup : counted.heap cell = some object)
    (hpayload : object.payload = .constructor objectFields usizeFields scalarBytes)
    (hexclusive : object.header.references = .singleThreaded 1)
    (hdropped : sw.released.map (fun p => objectFields[p.2]?) = dropped.map some)
    (hfields : objectFields.Perm (dropped ++ kept))
    (hdecrements : Decrements dropped counted final)
    (hbound : ∀ z ∈ sw.masked, (logical.read z).isSome)
    (hget : checked.get? sw.origin = some var) (htokens : var.kind.tokens = 1)
    (hmap : masked.map (·.1) = sw.masked) (hnodupMasked : (masked.map (·.1)).Nodup)
    (hxmasked : ∀ entry ∈ masked, entry.1 ≠ sw.origin)
    (hmasked : ∀ entry ∈ masked, ∃ var, checked.get? entry.1 = some var ∧
      var.kind = .borrowed entry.2.1 entry.2.2.1 ∧ var.field? = some (sw.origin, entry.2.2.2))
    (hindices : (masked.map (·.2.2.2) ++ sw.released.map (·.2)).Nodup)
    (hnone : checked.get? sw.check = none) :
    Holds ((sw.check, { kind := .scalar, known? := some 1 }) ::
        (Invariant.maskedSlow checked masked).set sw.origin { var with kind := .owned 0 })
      (.heap cell :: frame) [cell] (logical.write sw.check (.scalar (.uint8 1)))
      (final.write sw.check (.scalar (.uint8 1))) := by
  have hxl : logical.read sw.origin = some (.heap cell) :=
    (htracks.rel.read sw.origin).symm.trans hx
  -- The masked projections read object fields of `cell` at their indices.
  have hvalue : ∀ entry ∈ masked, ∃ value, logical.read entry.1 = some value ∧
      objectFields[entry.2.2.2]? = some value := by
    intro entry hentry
    obtain ⟨v, hv, -, hfield⟩ := hmasked entry hentry
    obtain ⟨value, hread⟩ := Option.isSome_iff_exists.mp
      (hbound entry.1 (hmap ▸ List.mem_map_of_mem (f := (·.1)) hentry))
    obtain ⟨-, address, horigin, hfieldAt⟩ :=
      (htracks.values (entry.1, v) (mem_of_get? hv) value hread).field sw.origin entry.2.2.2
        hfield
    rw [← htracks.rel.read, hx] at horigin
    obtain rfl : cell = address := Runtime.Value.heap.inj (Option.some.inj horigin)
    obtain ⟨objectFields', usizeFields', scalarBytes', hpayload', hindex⟩ :=
      hfieldAt.2 object hlookup
    rw [hpayload] at hpayload'
    cases hpayload'
    exact ⟨value, hread, hindex⟩
  have hlist : ∀ l : List (FVarId × List FVarId × Nat × Nat), (∀ e ∈ l, e ∈ masked) →
      ∃ values : List Runtime.Value, l.map (fun e => logical.read e.1) = values.map some ∧
        (l.map (·.2.2.2)).map (fun i => objectFields[i]?) = values.map some := by
    intro l hl
    induction l with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons e l ih =>
        obtain ⟨value, hread, hindex⟩ := hvalue e (hl e List.mem_cons_self)
        obtain ⟨values, h1, h2⟩ := ih fun e' he' => hl e' (List.mem_cons_of_mem _ he')
        refine ⟨value :: values, ?_, ?_⟩
        · simp only [List.map_cons, hread, h1]
        · simp only [List.map_cons, hindex, h2]
  obtain ⟨maskedValues, hmaskedRead, hmaskedIndex⟩ := hlist masked fun _ h => h
  have hall : ((masked.map (·.2.2.2)) ++ sw.released.map (·.2)).map
      (fun i => objectFields[i]?) = (maskedValues ++ dropped).map some := by
    rw [List.map_append, List.map_append, hmaskedIndex, List.map_map]
    exact congrArg (maskedValues.map some ++ ·) hdropped
  have hle : ∀ address, ownedAddressCount address maskedValues ≤
      ownedAddressCount address kept := by
    intro address
    have h := ownedAddressCount_le_of_indices address hindices hall
    rw [ownedAddressCount_perm hfields, ownedAddressCount_append, ownedAddressCount_append] at h
    omega
  -- The fast arm from the token of `x`.
  obtain ⟨others, hperm, hcovers, -⟩ := htracks.toHolds.coversExcept_token hget htokens hxl
  have hnil : counted.CellsOwnedBy [] others := fun _ h => by cases h
  have hsync : object.payload.synchronousChildren? = some objectFields := by
    rw [hpayload]
    rfl
  have hnotin : cell ∉ ([] : List Address) := by simp
  obtain ⟨hmoved, hcells'⟩ :=
    hcovers.toReuseCell htracks.below hnil hlookup hexclusive hsync hfields hnotin
  obtain ⟨hcoversFinal, -, -, hbelowFinal, hnextFinal⟩ :=
    hcovers.exclusiveArm htracks.below hnil hlookup hexclusive hsync hfields hnotin hdecrements
  have hheapPresent : ∀ address, Runtime.Value.heap address ∈ kept ++ .heap cell :: others →
      (final.heap address).isSome := by
    intro address hmem
    refine Decrements.present_of_root (value := .heap address) hdecrements htracks.below hmoved
      hcells' hmem ?_
    rcases List.mem_append.mp hmem with hkept | hrest
    · obtain ⟨children, hchildrenSync, hchildrenPresent⟩ := hchildren cell object hlookup
      rw [hsync] at hchildrenSync
      cases hchildrenSync
      exact hchildrenPresent _ (hfields.symm.subset (List.mem_append_right _ hkept))
    · exact htracks.live address (hperm.symm.subset hrest)
  -- The tokens of the checker state of the slow arm.
  have hnodupSlow : ((Invariant.maskedSlow checked masked).map (·.1)).Nodup := by
    rw [keys_maskedSlow]
    exact htracks.nodup
  have hgetSlow : (Invariant.maskedSlow checked masked).get? sw.origin = some var :=
    (get?_maskedSlow masked checked hxmasked).trans hget
  obtain ⟨others', hbeforeSet, hafterSet⟩ :=
    tokensOf_set logical sw.origin { var with kind := .owned 0 } hnodupSlow hgetSlow
  have hvarTokens : varTokens logical sw.origin var = [.heap cell] := by
    simp [varTokens, hxl, htokens]
  have hvarTokens' : varTokens logical sw.origin { var with kind := .owned 0 } = [] := by
    simp [varTokens, hxl, Kind.tokens]
  rw [hvarTokens] at hbeforeSet
  rw [hvarTokens', List.nil_append] at hafterSet
  have hmaskedPerm := tokensOf_maskedSlow_perm (logical := logical) htracks.nodup hnodupMasked
    (fun entry hentry => (hmasked entry hentry).imp fun _ h => ⟨h.1, h.2.1⟩) hmaskedRead
  have hcount : ∀ address, ownedAddressCount address (tokensOf logical
      ((Invariant.maskedSlow checked masked).set sw.origin { var with kind := .owned 0 }) ++
        .heap cell :: frame) ≤ ownedAddressCount address (kept ++ .heap cell :: others) := by
    intro address
    have h1 := ownedAddressCount_perm (address := address) hafterSet
    have h2 := ownedAddressCount_perm (address := address) hbeforeSet
    have h3 := ownedAddressCount_perm (address := address) hmaskedPerm
    have h4 := ownedAddressCount_perm (address := address) hperm
    have h5 := hle address
    simp only [ownedAddressCount_append, ownedAddressCount_cons] at h1 h2 h3 h4 ⊢
    omega
  have hS : Holds ((Invariant.maskedSlow checked masked).set sw.origin
      { var with kind := .owned 0 }) (.heap cell :: frame) [cell] logical final := by
    refine ⟨⟨hdecrements.countErasure.trans htracks.rel.erasure,
      hnextFinal.trans htracks.rel.next⟩, hbelowFinal,
      fun address object' references hlookup' hreferences => ?_, fun address hmem => ?_, ?_⟩
    · have hcovered := hcoversFinal address object' references hlookup' hreferences
      have := hcount address
      omega
    · refine hheapPresent address (Classical.byContradiction fun hnot => ?_)
      have h0 := ownedAddressCount_eq_zero hnot
      have hpos := ownedAddressCount_pos_of_mem hmem
      have := hcount address
      omega
    · rw [keys_set, keys_maskedSlow]
      exact htracks.nodup
  have hfresh := name_ne_of_get?_eq_none hnone
  refine hS.push (fun entry hentry => ?_) rfl _
  have hkey : entry.1 ∈ checked.map (·.1) := by
    rw [← keys_maskedSlow masked checked, ← keys_set sw.origin { var with kind := .owned 0 }]
    exact List.mem_map_of_mem hentry
  obtain ⟨entry', hentry', heq⟩ := List.mem_map.mp hkey
  rw [← heq]
  exact hfresh entry' hentry'

/-- With count 1 (the counted run takes the fast arm, the logical run the slow one): from `Tracks`
with no reuse cells before an `isShared` switch that the checker accepts after its `resetjp`
`decl` in check mode, with the premises of `Tracks.resetFast_site` on the cell `cell` of `x`, its
fields and the counted decrements of the released fields `dropped`, `Tracks` holds for the entry
state `entry` of `decl` with the frame `.heap cell :: frame` and the reuse cell `cell` at the
logical entry state of the slow arm and at the counted state after the decrements with the same
locals `c t f` (`1`, `◾` and `1`): the counted heap of the fast arm with the logical locals of the
slow arm. The premises on names and origins are those of `Values.resetEntry`. -/
theorem Tracks.resetEntry_fast {fuel : Nat} {ctx : Ctx} {checked : Ownership.State}
    {decl : FunDecl .impure} {next : Code .impure} {out : Out} {sw : ResetSwitch}
    {entry : Source.Ownership.Entry} {frame : List Runtime.Value}
    {logical counted final : Runtime.State} {cell : Address} {object : HeapObject}
    {objectFields : List Runtime.Value} {usizeFields : List UInt64} {scalarBytes : List UInt8}
    {dropped kept : List Runtime.Value}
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
    (horigins : EntryOrigins ⟨decl.params.toList, checked.map (·.1), entry⟩) :
    Tracks byteOrder entry (.heap cell :: frame) [cell]
      (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
        (.scalar (.uint8 1)))
      (((final.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
        (.scalar (.uint8 1))) := by
  have hretains : counted.Retains final := hdecrements.retains
  obtain ⟨-, hvalues⟩ := Values.resetEntry
    (countedEntry := ((final.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write
      sw.flag (.scalar (.uint8 1))) hcheck hsearch hswitch hentry htracks.values htracks.below
    hretains rfl rfl htracks.nodup hnodup hfresh horigins
  refine ⟨Holds.resetEntry_of_site hcheck hsearch hswitch hentry htracks.values htracks.below
    hretains (fun var masked hget htokens hmap hnodupMasked hxmasked hmasked hindices hnone =>
      Tracks.resetFast_site htracks hchildren hx hlookup hpayload hexclusive hdropped hfields
        hdecrements hbound hget htokens hmap hnodupMasked hxmasked hmasked hindices hnone)
    htracks.nodup hnodup hfresh, hvalues⟩

end CertiLean.Source.Ownership.Invariant

namespace CertiLean

open Lean Lean.Compiler.LCNF Source.Ownership Source.Ownership.Invariant CertiLean.Runtime

/-- The case of `Exec.resetSwitch_mixed_of_check` (count 1: the counted run takes the fast arm,
every logical run the slow one) from the checker's acceptance of `jp decl next` in check mode,
from a checker state that `Tracks` the states with no reuse cells: both runs continue with the
body of `decl`, the states are related outside the names of the switch (`RelOutside`), the checker
accepts the body from the entry state `entry` of the witness, and `Values` holds for `entry` at
the two states (`Values.resetEntry`, with the counted state of the fast arm, which retains the
objects of the counted state before the switch); the object at `cell` is unchanged at the jump. -/
theorem Exec.resetSwitch_mixed_entry {primitives logicalPrimitives : Runtime.Primitives}
    {byteOrder : ByteOrder} {joins logicalJoins : JoinEnv} {fuel : Nat} {decl : FunDecl .impure}
    {next : Code .impure} {sw : ResetSwitch} {logical counted : Runtime.State}
    {result : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)}
    {logicalResult : ExecResult (logicalModel logicalPrimitives)}
    {frame kept dropped : List Value} {cell : Address} {object : HeapObject}
    {objectFields : List Value} {usizeFields : List UInt64} {scalarBytes : List UInt8}
    {ctx : Ctx} {checked : Source.Ownership.State} {out : Out} {entry : Source.Ownership.Entry}
    (hcheck : checkCodeWithFuel (fuel + 1) ctx checked (.jp decl next) = .ok out)
    (hsearch : ctx.search = false) (hswitch : resetSwitchOf? fuel decl next = some sw)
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
    (horigins : EntryOrigins ⟨decl.params.toList, checked.map (·.1), entry⟩) :
    ∃ atJump : Runtime.State,
      Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl)
        ((atJump.write sw.token (.heap cell)).write sw.flag (.scalar (.uint8 0))) decl.value
        result ∧
      Exec (logicalModel logicalPrimitives) (logicalJoins.insert decl)
        (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1))) decl.value logicalResult ∧
      RelOutside (sw.flag.name :: sw.token.name :: sw.check.name :: sw.released.map (·.1.name))
        (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1)))
        ((atJump.write sw.token (.heap cell)).write sw.flag (.scalar (.uint8 0))) ∧
      (∃ outBody, checkCodeWithFuel fuel ctx entry decl.value = .ok outBody) ∧
      Values byteOrder entry
        (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1)))
        ((atJump.write sw.token (.heap cell)).write sw.flag (.scalar (.uint8 0))) ∧
      atJump.heap cell = some object := by
  obtain ⟨entry', hentry', -, -, -, hreset⟩ :=
    checkCodeWithFuel_resetJoin_entry hswitch hsearch hcheck
  rw [hentry] at hentry'
  cases hentry'
  obtain ⟨-, atJump, -, -, -, hdecrements, -, -, hcell, -, hbody, hlogical', hrel⟩ :=
    Exec.resetSwitch_mixed_of_check hswitch htracks.toHolds hexec hlogical hreset hx hlookup
      hpayload hexclusive hdropped hfields
  obtain ⟨hcheckBody, hvalues⟩ := Values.resetEntry
    (countedEntry := (atJump.write sw.token (.heap cell)).write sw.flag (.scalar (.uint8 0)))
    hcheck hsearch hswitch hentry htracks.values
    htracks.below hdecrements.retains rfl rfl hnodupState hnodup hfresh horigins
  exact ⟨atJump, hbody, hlogical', hrel, hcheckBody, hvalues, hcell⟩

/-- The converse of `Exec.maskedFields_increments`: from a state in which `c` holds `flag`, the
increments of the values `kept` of the `z`, the decrement of the value of `x` and a run of the
body of `j` with its parameters bound to `◾` and `flag` make a run of the slow arm
`(inc z)*; dec x; jmp j ◾ c` of the `isShared` switch (`maskedFields`) in the counted model. -/
theorem Exec.maskedFields_of_increments {primitives : Primitives} {joins : JoinEnv}
    {j x c : FVarId} {flag : Value} :
    ∀ {fuel : Nat} {code : Code .impure} {zs : List FVarId} {kept : List Value}
      {state middle final atEntry : Runtime.State} {value : Value} {decl : FunDecl .impure}
      {result : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)},
      maskedFields j x c fuel code = some zs → state.read c = some flag →
      zs.map state.read = kept.map some → Increments kept state middle →
      state.read x = some value → ReferenceDecrement value 1 true false none middle final →
      joins j = some decl →
      bindParams (Runtime.model primitives.withConcreteReferenceEffects) decl.params.toList
        [.erased, flag] final = some atEntry →
      Exec (Runtime.model primitives.withConcreteReferenceEffects) joins atEntry decl.value
        result →
      Exec (Runtime.model primitives.withConcreteReferenceEffects) joins state code result
  | 0, _, _, _, _, _, _, _, _, _, _, hparse, _, _, _, _, _, _, _, _ => by
    simp [maskedFields] at hparse
  | fuel + 1, _, _, kept, state, _, _, atEntry, value, decl, _, hparse, hc, hkept, hincrements,
      hx, hdecrement, hjoin, hbind, hbody => by
    rcases maskedFields_succ_eq_some hparse with
      ⟨z, next, zs', rfl, hrest, rfl⟩ | ⟨args, rfl, hargs, rfl⟩
    · cases hincrements with
      | nil => simp at hkept
      | @cons value' kept' _ middle' _ hfirst hrest' =>
        simp only [List.map_cons, List.cons.injEq] at hkept
        obtain ⟨hread, hkept'⟩ := hkept
        have hreads : ∀ y, middle'.read y = state.read y :=
          Increment.preserves_read _ _ _ _ _ _ hfirst
        have hfun : State.read middle' = State.read state := funext hreads
        refine (Exec.increment_iff _ _ _ _ _ _ _ _ _).mpr ⟨value', middle', hread, hfirst, ?_⟩
        exact Exec.maskedFields_of_increments hrest ((hreads c).trans hc) (hfun ▸ hkept')
          hrest' ((hreads x).trans hx) hdecrement hjoin hbind hbody
    · have hnil : kept = [] := by
        cases kept with
        | nil => rfl
        | cons _ _ => simp at hkept
      subst hnil
      cases hincrements
      refine (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).mpr ⟨value, _, hx, hdecrement, ?_⟩
      refine (Exec.jump_iff _ _ _ _ _ _).mpr ⟨decl, [.erased, flag], atEntry, hjoin, ?_, hbind,
        hbody⟩
      rw [hargs]
      exact .cons .erased (.cons (.fvar ((hdecrement.preserves_read c).trans hc)) .nil)

/-- Counted decrements keep the locals. -/
theorem Decrements.locals_eq {values : List Value} {state final : Runtime.State}
    (h : Decrements values state final) : final.locals = state.locals := by
  induction h with
  | nil => rfl
  | cons hfirst _ ih => exact ih.trans (funext fun y => hfirst.preserves_read y)

/-- Counted decrements keep the allocation frontier `next`. -/
theorem Decrements.preserves_next {values : List Value} {state final : Runtime.State}
    (h : Decrements values state final) : final.next = state.next := by
  induction h with
  | nil => rfl
  | cons hfirst _ ih =>
    refine ih.trans ?_
    cases hfirst with
    | taggedChecked => rfl
    | genericHeap _ hrelease => exact hrelease.preserves_next

/-- The converse of `Exec.releasedFields_decrements`: from a state in which `x` holds `.heap cell`
of a reuse cell with the object fields `objectFields`, whose entries at the indices of `pairs`
are `dropped`, and `c` holds `flag`, the decrements of `dropped` give the state `atJump` at the
jump of the fast arm (with the locals of `state` it is the state after the decrements), the
locals at the jump other than the `u` are those of `state`, and every run of the body of `j` with
its parameters bound to `.heap cell` and `flag` at `atJump` is a run of the fast arm. -/
theorem Exec.releasedFields_of_decrements {primitives : Primitives} {joins : JoinEnv}
    {j x c : FVarId} {flag : Value} {cells : List Address} {roots : List Value}
    {cell : Address} {object : HeapObject} {objectFields : List Value}
    {usizeFields : List UInt64} {scalarBytes : List UInt8} {decl : FunDecl .impure}
    (hpayload : object.payload = .constructor objectFields usizeFields scalarBytes)
    (hcell : cell ∈ cells) (hjoin : joins j = some decl) :
    ∀ {fuel : Nat} {code : Code .impure} {pairs : List (FVarId × Nat)} {dropped : List Value}
      {state final : Runtime.State},
      releasedFields j x c fuel code = some pairs →
      (∀ p ∈ pairs, p.1.name ≠ x.name ∧ p.1.name ≠ c.name) →
      state.read x = some (.heap cell) → state.read c = some flag →
      state.heap cell = some object →
      pairs.map (fun p => objectFields[p.2]?) = dropped.map some →
      state.CoversExcept cells (dropped ++ roots) [] → state.CellsOwnedBy cells roots →
      state.HeapBelowNext → Decrements dropped state final →
      ∃ atJump : Runtime.State, { atJump with locals := state.locals } = final ∧
        (∀ y : FVarId, (∀ p ∈ pairs, p.1.name ≠ y.name) → atJump.read y = state.read y) ∧
        ∀ {atEntry : Runtime.State}
          {result : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)},
          bindParams (Runtime.model primitives.withConcreteReferenceEffects) decl.params.toList
            [.heap cell, flag] atJump = some atEntry →
          Exec (Runtime.model primitives.withConcreteReferenceEffects) joins atEntry decl.value
            result →
          Exec (Runtime.model primitives.withConcreteReferenceEffects) joins state code result
  | 0, _, _, _, _, _, hparse, _, _, _, _, _, _, _, _, _ => by simp [releasedFields] at hparse
  | fuel + 1, _, _, dropped, state, final, hparse, hnames, hx, hc, hlookup, hdropped,
      hcovers, hcells, hbelow, hdecrements => by
    rcases releasedFields_succ_eq_some hparse with
      ⟨u, i, next, pairs', rfl, hvalue, hrest, rfl⟩ | ⟨args, rfl, hargs, rfl⟩
    · cases dropped with
      | nil => simp at hdropped
      | cons d dropped' =>
        simp only [List.map_cons, List.cons.injEq] at hdropped
        obtain ⟨hd, hdropped'⟩ := hdropped
        cases hdecrements with
        | @cons _ _ _ middle _ hfirst hrestD =>
        have hux : x.name ≠ u.fvarId.name := (hnames _ List.mem_cons_self).1.symm
        have huc : c.name ≠ u.fvarId.name := (hnames _ List.mem_cons_self).2.symm
        have hcells' : state.CellsOwnedBy cells (dropped' ++ roots) :=
          hcells.of_count fun address => by rw [ownedAddressCount_append]; omega
        obtain ⟨hcovers', hsame, hbelow', -⟩ :=
          State.CoversExcept.referenceDecrement hfirst hbelow hcovers hcells'
        have hfirst' : ReferenceDecrement d 1 true false none (state.write u.fvarId d)
            { middle with locals := (state.write u.fvarId d).locals } :=
          hfirst.withLocals (state.write u.fvarId d).locals
        obtain ⟨atJump, hfinal, hreads, hjump⟩ :=
          Exec.releasedFields_of_decrements (primitives := primitives) hpayload hcell hjoin
            (state := { middle with locals := (state.write u.fvarId d).locals }) hrest
            (fun p hp => hnames p (List.mem_cons_of_mem _ hp))
            ((State.read_write_of_name_ne _ _ _ _ hux).trans hx)
            ((State.read_write_of_name_ne _ _ _ _ huc).trans hc)
            ((hsame cell hcell).trans hlookup) hdropped' hcovers' (hcells.congr hsame) hbelow'
            (hrestD.withLocals (state.write u.fvarId d).locals)
        have hloc : final.locals = state.locals :=
          (Decrements.locals_eq (.cons hfirst hrestD))
        refine ⟨atJump, ?_, fun y hy => ?_, fun hbind hbody => ?_⟩
        · have h2 := congrArg
            (fun s : Runtime.State => ({ s with locals := state.locals } : Runtime.State)) hfinal
          have h3 : ({ final with locals := state.locals } : Runtime.State) = final := by
            rw [← hloc]
          exact h2.trans h3
        · rw [hreads y (fun p hp => hy p (List.mem_cons_of_mem _ hp))]
          exact State.read_write_of_name_ne _ _ _ _ (hy _ List.mem_cons_self).symm
        · refine (Exec.let_iff _ _ _ _ _ _).mpr ⟨state, d, ?_, ?_⟩
          · rw [hvalue]
            exact (EvalLet.objectProjection_iff _ _ _ _ _ _ _).mpr
              ⟨_, hx, .constructor hlookup hpayload hd⟩
          · refine (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).mpr
              ⟨d, _, ?_, hfirst', hjump hbind hbody⟩
            change (state.write u.fvarId d).read u.fvarId = some d
            simp [State.read, State.write]
    · cases dropped with
      | cons => simp at hdropped
      | nil =>
        cases hdecrements
        refine ⟨state, rfl, fun _ _ => rfl, fun hbind hbody => ?_⟩
        refine (Exec.jump_iff _ _ _ _ _ _).mpr ⟨decl, [.heap cell, flag], _, hjoin, ?_, hbind,
          hbody⟩
        rw [hargs]
        exact .cons (.fvar hx) (.cons (.fvar hc) .nil)

/-- The converse of `Exec.resetSwitch_arm`: from a state in which `x` holds the token
`.heap cell` of the object `object`, a run of the fast arm (an exclusive `object`) or of the slow
arm (a shared `object`) from the state with `c` holding the flag
`object.header.references.sharedFlag` is a run of the `isShared` switch
`let c := isShared x; cases c` that `resetSwitchOf?` reads off the continuation of the join point
`decl`, in the counted model. -/
theorem Exec.resetSwitch_of_arm {primitives : Primitives} {joins : JoinEnv} {fuel : Nat}
    {decl : FunDecl .impure} {next : Code .impure} {sw : ResetSwitch} {state : Runtime.State}
    {cell : Address} {object : HeapObject}
    (hswitch : resetSwitchOf? fuel decl next = some sw)
    (hx : state.read sw.origin = some (.heap cell)) (hlookup : state.heap cell = some object) :
    ∃ fast slow : Code .impure,
      releasedFields decl.fvarId sw.origin sw.check fuel fast = some sw.released ∧
      maskedFields decl.fvarId sw.origin sw.check fuel slow = some sw.masked ∧
      ∀ {result : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)},
        Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl)
          (state.write sw.check (.scalar (.uint8 object.header.references.sharedFlag)))
          (if object.header.references.isExclusive then fast else slow) result →
        Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl) state
          next result := by
  obtain ⟨_, _, letDecl, cases, fast, slow, -, rfl, hcheck, hvalue, hdiscr, -, hfast, hslow,
    hreleased, hmasked, -, -⟩ := resetSwitchOf?_eq_some hswitch
  refine ⟨fast, slow, hreleased, hmasked, fun hbody => ?_⟩
  refine (Exec.let_iff _ _ _ _ _ _).mpr
    ⟨state, .scalar (.uint8 object.header.references.sharedFlag), ?_, ?_⟩
  · rw [hvalue]
    exact (EvalLet.isShared_iff _ _ _ _ _ _).mpr
      ⟨_, hx, (show Runtime.IsShared _ _ _ _ from .heap hlookup)⟩
  · change Exec (Runtime.model primitives.withConcreteReferenceEffects) _
      (state.write letDecl.fvarId _) _ _
    rw [hcheck]
    refine (Exec.cases_iff _ _ _ _ _).mpr
      ⟨.scalar (.uint8 object.header.references.sharedFlag),
        object.header.references.sharedFlag.toNat, _, ?_, ?_, ?_, hbody⟩
    · rw [hdiscr]
      change (state.write sw.check _).read sw.check = some _
      simp [State.read, State.write]
    · simp only [Runtime.model, Runtime.Value.readTag?_uint8]
    · cases hexclusive : object.header.references.isExclusive
      · simpa [RefCount.sharedFlag, hexclusive] using hslow
      · simpa [RefCount.sharedFlag, hexclusive] using hfast

/-- A run of the `isShared` switch at a shared count from its slow arm: from a state in which
`x` holds the token `.heap cell` of an object that is not exclusive, the increments of the values
`kept` of the masked variables after `c := 1`, the decrement of `.heap cell` and a run of the
body of `decl` with `t f` bound to `◾` and `1` make a run of the switch in the counted model. -/
theorem Exec.resetSwitch_shared_of_arm {primitives : Primitives} {joins : JoinEnv} {fuel : Nat}
    {decl : FunDecl .impure} {next : Code .impure} {sw : ResetSwitch}
    {counted middle final : Runtime.State} {cell : Address} {object : HeapObject}
    {kept : List Value}
    {result : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)}
    (hswitch : resetSwitchOf? fuel decl next = some sw)
    (hx : counted.read sw.origin = some (.heap cell)) (hlookup : counted.heap cell = some object)
    (hshared : object.header.references.isExclusive = false)
    (hmasked : ∀ z ∈ sw.masked, z.name ≠ sw.check.name)
    (hkept : sw.masked.map counted.read = kept.map some)
    (hincrements : Increments kept (counted.write sw.check (.scalar (.uint8 1))) middle)
    (hdecrement : ReferenceDecrement (.heap cell) 1 true false none middle final)
    (hbody : Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl)
      ((final.write sw.token .erased).write sw.flag (.scalar (.uint8 1))) decl.value result) :
    Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl) counted next
      result := by
  obtain ⟨_, _, _, _, _, _, -, -, -, -, -, hne, -, -, -, -, -, -⟩ := resetSwitchOf?_eq_some hswitch
  obtain ⟨_, slow, -, hparse, hrun⟩ :=
    Exec.resetSwitch_of_arm (primitives := primitives) (joins := joins) hswitch hx hlookup
  have hflag : object.header.references.sharedFlag = 1 := by
    simp [RefCount.sharedFlag, hshared]
  apply hrun
  rw [hshared, hflag]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hname : sw.origin.name ≠ sw.check.name := fun h => hne (congrArg FVarId.mk h).symm
  have hc : (counted.write sw.check (.scalar (.uint8 1))).read sw.check =
      some (.scalar (.uint8 1)) := by
    simp [State.read, State.write]
  have hjoin : (joins.insert decl) decl.fvarId = some decl := by simp [JoinEnv.insert]
  have hkept' : sw.masked.map (counted.write sw.check (.scalar (.uint8 1))).read =
      kept.map some := by
    rw [← hkept]
    exact List.map_congr_left fun z hz => State.read_write_of_name_ne _ _ _ _ (hmasked z hz)
  exact Exec.maskedFields_of_increments hparse hc hkept' hincrements
    ((State.read_write_of_name_ne _ _ _ _ hname).trans hx) hdecrement hjoin
    (bindParams_of_resetSwitchOf? hswitch _ _ _) hbody

/-- A run of the `isShared` switch at an exclusive count from its fast arm: from a state in which
`x` holds the token `.heap cell` of an exclusive object with the object fields `objectFields`,
whose entries at the indices of the released pairs are `dropped`, the decrements of `dropped`
after `c := 0` give the state `atJump` at the jump, and every run of the body of `decl` with
`t f` bound to `.heap cell` and `0` at `atJump` is a run of the switch in the counted model. -/
theorem Exec.resetSwitch_exclusive_of_arm {primitives : Primitives} {joins : JoinEnv} {fuel : Nat}
    {decl : FunDecl .impure} {next : Code .impure} {sw : ResetSwitch}
    {counted final : Runtime.State} {cells : List Address} {roots dropped : List Value}
    {cell : Address} {object : HeapObject}
    {objectFields : List Value} {usizeFields : List UInt64} {scalarBytes : List UInt8}
    (hswitch : resetSwitchOf? fuel decl next = some sw)
    (hx : counted.read sw.origin = some (.heap cell)) (hlookup : counted.heap cell = some object)
    (hpayload : object.payload = .constructor objectFields usizeFields scalarBytes)
    (hexclusive : object.header.references.isExclusive = true)
    (hnames : ∀ p ∈ sw.released, p.1.name ≠ sw.origin.name ∧ p.1.name ≠ sw.check.name)
    (hdropped : sw.released.map (fun p => objectFields[p.2]?) = dropped.map some)
    (hcell : cell ∈ cells) (hcovers : counted.CoversExcept cells (dropped ++ roots) [])
    (hcells : counted.CellsOwnedBy cells roots) (hbelow : counted.HeapBelowNext)
    (hdecrements : Decrements dropped (counted.write sw.check (.scalar (.uint8 0))) final) :
    ∃ atJump : Runtime.State,
      { atJump with locals := (counted.write sw.check (.scalar (.uint8 0))).locals } = final ∧
      (∀ y : FVarId, (∀ p ∈ sw.released, p.1.name ≠ y.name) →
        atJump.read y = (counted.write sw.check (.scalar (.uint8 0))).read y) ∧
      ∀ {atEntry : Runtime.State}
        {result : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)},
        bindParams (Runtime.model primitives.withConcreteReferenceEffects) decl.params.toList
          [.heap cell, .scalar (.uint8 0)] atJump = some atEntry →
        Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl) atEntry
          decl.value result →
        Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl) counted
          next result := by
  obtain ⟨_, _, _, _, _, _, -, -, -, -, -, hne, -, -, -, -, -, -⟩ := resetSwitchOf?_eq_some hswitch
  obtain ⟨_, _, hparse, -, hrun⟩ :=
    Exec.resetSwitch_of_arm (primitives := primitives) (joins := joins) hswitch hx hlookup
  have hflag : object.header.references.sharedFlag = 0 := by
    simp [RefCount.sharedFlag, hexclusive]
  have hname : sw.origin.name ≠ sw.check.name := fun h => hne (congrArg FVarId.mk h).symm
  have hjoin : (joins.insert decl) decl.fvarId = some decl := by simp [JoinEnv.insert]
  have hc : (counted.write sw.check (.scalar (.uint8 0))).read sw.check =
      some (.scalar (.uint8 0)) := by
    simp [State.read, State.write]
  obtain ⟨atJump, hfinal, hreads, hjump⟩ :=
    Exec.releasedFields_of_decrements (primitives := primitives) hpayload hcell hjoin hparse hnames
      ((State.read_write_of_name_ne _ _ _ _ hname).trans hx) hc hlookup hdropped hcovers hcells
      hbelow hdecrements
  refine ⟨atJump, hfinal, hreads, fun hbind hbody => hrun ?_⟩
  rw [hexclusive, hflag]
  simp only [↓reduceIte]
  exact hjump hbind hbody

/-- The slow arm of the `isShared` switch at a count whose decrement is not final, with no counted
run: from a state in which `x` holds the token `.heap cell` of such an object and the masked
variables read tagged values or present objects, the increments of their values `kept` after
`c := 1` and the decrement of `.heap cell` exist, and every counted run of the body of `decl` from
the state after them with `t f` bound to `◾` and `1` is a counted run of the switch
(`Exec.resetSwitch_shared_of_arm`). -/
theorem Exec.resetSwitch_shared_steps {primitives : Primitives} {joins : JoinEnv} {fuel : Nat}
    {decl : FunDecl .impure} {next : Code .impure} {sw : ResetSwitch} {counted : Runtime.State}
    {cell : Address} {object : HeapObject}
    (hswitch : resetSwitchOf? fuel decl next = some sw)
    (hx : counted.read sw.origin = some (.heap cell)) (hlookup : counted.heap cell = some object)
    (hnonfinal : object.header.references.decrementNonfinal.isSome)
    (hmasked : ∀ z ∈ sw.masked, z.name ≠ sw.check.name)
    (hpresent : ∀ z ∈ sw.masked, ∃ value, counted.read z = some value ∧
      PresentValue counted value) :
    ∃ (kept : List Value) (middle final : Runtime.State),
      sw.masked.map counted.read = kept.map some ∧
      Increments kept (counted.write sw.check (.scalar (.uint8 1))) middle ∧
      ReferenceDecrement (.heap cell) 1 true false none middle final ∧
      ∀ {result : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)},
        Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl)
          ((final.write sw.token .erased).write sw.flag (.scalar (.uint8 1))) decl.value result →
        Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl) counted
          next result := by
  obtain ⟨kept, hmap, hkeptPresent⟩ := exists_kept_of_present hpresent
  obtain ⟨middle, object', hincrements, hcell, hnonfinal'⟩ :=
    Increments.exists_of_present (state := counted.write sw.check (.scalar (.uint8 1)))
      hkeptPresent hlookup hnonfinal
  obtain ⟨references, hreferences⟩ := Option.isSome_iff_exists.mp hnonfinal'
  have hdecrement := ReferenceDecrement.nonfinal (check := true) hcell hreferences
  exact ⟨kept, middle, _, hmap, hincrements, hdecrement, fun hbody =>
    Exec.resetSwitch_shared_of_arm hswitch hx hlookup
      (RefCount.isExclusive_of_decrementNonfinal hnonfinal) hmasked hmap hincrements hdecrement
      hbody⟩

/-- The slow arm of the `isShared` switch at every count that is not exclusive, with no counted
run: from the checker's acceptance of the switch, from `Holds` with no reuse cells at a counted
state with present children in which `x` holds the token `.heap cell` and the masked variables
read tagged values or present objects, the increments of their values `kept` after `c := 1` and
the decrement of `.heap cell` exist, and every counted run of the body of `decl` from the state
after them with `t f` bound to `◾` and `1` is a counted run of the switch. At a final count the
decrement is a release (`Entry.exists_decrement`). -/
theorem Exec.resetSwitch_slow_steps {primitives : Primitives} {joins : JoinEnv} {fuel : Nat}
    {decl : FunDecl .impure} {next : Code .impure} {sw : ResetSwitch}
    {checked : Source.Ownership.State} {frame : List Value} {logical counted : Runtime.State}
    {cell : Address} {object : HeapObject} {ctx : Ctx} {target : FVarId} {join : Join} {out : Out}
    (hswitch : resetSwitchOf? fuel decl next = some sw)
    (hholds : Holds checked frame [] logical counted) (hchildren : ChildrenPresent counted)
    (hreset : resetSwitch ctx checked target join sw = .ok out)
    (hx : counted.read sw.origin = some (.heap cell)) (hlookup : counted.heap cell = some object)
    (hshared : object.header.references.isExclusive = false)
    (hpresent : ∀ z ∈ sw.masked, ∃ value, counted.read z = some value ∧
      PresentValue counted value) :
    ∃ (kept : List Value) (middle final : Runtime.State),
      sw.masked.map counted.read = kept.map some ∧
      Increments kept (counted.write sw.check (.scalar (.uint8 1))) middle ∧
      ReferenceDecrement (.heap cell) 1 true false none middle final ∧
      ∀ {result : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)},
        Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl)
          ((final.write sw.token .erased).write sw.flag (.scalar (.uint8 1))) decl.value result →
        Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl) counted
          next result := by
  have hnames := (ResetSwitch.namesFresh_spec (resetSwitch_namesFresh hreset)).2
  obtain ⟨var, hget, htokens⟩ := resetSwitch_origin_tokens hreset
  obtain ⟨others, hperm, hcovers, -⟩ :=
    hholds.coversExcept_token hget htokens ((hholds.rel.read sw.origin).symm.trans hx)
  obtain ⟨kept, hmap, hkept⟩ := exists_kept_of_present hpresent
  obtain ⟨middle, hincrements⟩ :=
    Increments.exists_of_presentValues (state := counted.write sw.check (.scalar (.uint8 1))) hkept
  obtain ⟨hcoversM, hbelowM, -⟩ := hincrements.coversExcept hholds.below hcovers
  have hlive : ∀ address, Value.heap address ∈ Value.heap cell :: (kept ++ others) →
      (middle.heap address).isSome := by
    intro address hmem
    have hstart : PresentValue (counted.write sw.check (.scalar (.uint8 1))) (.heap address) := by
      rcases List.mem_cons.mp hmem with h | hmem
      · cases h
        show (counted.heap cell).isSome
        simp [hlookup]
      rcases List.mem_append.mp hmem with hmem | hmem
      · exact hkept _ hmem
      · exact hholds.live address (hperm.mem_iff.mpr (List.mem_cons_of_mem _ hmem))
    exact PresentValue.increments hstart hincrements
  have hentry : Entry (.heap cell :: (kept ++ others)) middle middle :=
    Entry.refl hbelowM (hcoversM.perm List.perm_middle).covers_of_nil hlive
  obtain ⟨final, hdecrement, -⟩ := Entry.exists_decrement (check := true) hentry
    ((hchildren.write sw.check (.scalar (.uint8 1))).increments hincrements) trivial
    (fun _ h => by cases h)
  exact ⟨kept, middle, final, hmap, hincrements, hdecrement, fun hbody =>
    Exec.resetSwitch_shared_of_arm hswitch hx hlookup hshared hnames hmap hincrements hdecrement
      hbody⟩

/-- The fast arm of the `isShared` switch at count 1 with no counted run: from the checker's
acceptance of the switch (`resetSwitch`), `Holds` and present counted children, when `x` holds
`.heap cell` of an object at count `.singleThreaded 1` whose object fields are `dropped ++ kept` up
to order, with `dropped` the fields that the fast arm releases, the decrements of `dropped` after
`c := 0` exist, the variables other than the released ones read at the jump what they read after
`c := 0`, and every counted run of the body of `j` with `t f` bound to `.heap cell` and `0` at the
state at the jump is a counted run of the switch. -/
theorem Exec.resetSwitch_fast_steps {primitives : Primitives} {joins : JoinEnv} {fuel : Nat}
    {decl : FunDecl .impure} {next : Code .impure} {sw : ResetSwitch}
    {checked : Source.Ownership.State} {frame : List Value} {logical counted : Runtime.State}
    {cell : Address} {object : HeapObject} {ctx : Ctx} {target : FVarId} {join : Join} {out : Out}
    {objectFields : List Value} {usizeFields : List UInt64} {scalarBytes : List UInt8}
    {dropped kept : List Value}
    (hswitch : resetSwitchOf? fuel decl next = some sw)
    (hholds : Holds checked frame [] logical counted) (hchildren : ChildrenPresent counted)
    (hreset : resetSwitch ctx checked target join sw = .ok out)
    (hx : counted.read sw.origin = some (.heap cell)) (hlookup : counted.heap cell = some object)
    (hpayload : object.payload = .constructor objectFields usizeFields scalarBytes)
    (hexclusive : object.header.references = .singleThreaded 1)
    (hdropped : sw.released.map (fun p => objectFields[p.2]?) = dropped.map some)
    (hfields : objectFields.Perm (dropped ++ kept)) :
    ∃ final : Runtime.State,
      Decrements dropped (counted.write sw.check (.scalar (.uint8 0))) final ∧
      ∃ atJump : Runtime.State,
        { atJump with locals := (counted.write sw.check (.scalar (.uint8 0))).locals } = final ∧
        (∀ y : FVarId, (∀ p ∈ sw.released, p.1.name ≠ y.name) →
          atJump.read y = (counted.write sw.check (.scalar (.uint8 0))).read y) ∧
        ∀ {atEntry : Runtime.State}
          {result : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)},
          bindParams (Runtime.model primitives.withConcreteReferenceEffects) decl.params.toList
            [.heap cell, .scalar (.uint8 0)] atJump = some atEntry →
          Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl) atEntry
            decl.value result →
          Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl) counted
            next result := by
  have hnames := (ResetSwitch.namesFresh_spec (resetSwitch_namesFresh hreset)).1
  obtain ⟨var, hget, htokens⟩ := resetSwitch_origin_tokens hreset
  obtain ⟨others, -, hcovers, -⟩ :=
    hholds.coversExcept_token hget htokens ((hholds.rel.read sw.origin).symm.trans hx)
  have hnil : counted.CellsOwnedBy [] others := fun _ h => by cases h
  have hsync : object.payload.synchronousChildren? = some objectFields := by
    rw [hpayload]
    rfl
  have hfresh : cell ∉ ([] : List Address) := by simp
  obtain ⟨hmoved, hcells'⟩ :=
    hcovers.toReuseCell hholds.below hnil hlookup hexclusive hsync hfields hfresh
  obtain ⟨final, hdecrements⟩ :=
    Source.Ownership.Invariant.Decrements.exists_exclusiveArm hcovers hholds.below hnil hlookup
      hexclusive hsync hfields hfresh hchildren
  have hdecrements' : Decrements dropped (counted.write sw.check (.scalar (.uint8 0)))
      { final with locals := (counted.write sw.check (.scalar (.uint8 0))).locals } :=
    hdecrements.withLocals (counted.write sw.check (.scalar (.uint8 0))).locals
  exact ⟨_, hdecrements', Exec.resetSwitch_exclusive_of_arm hswitch hx hlookup hpayload
    (by rw [hexclusive]; rfl) (fun p hp => ⟨(hnames p hp).1, (hnames p hp).2.1⟩) hdropped
    (List.mem_singleton_self cell) hmoved hcells' hholds.below hdecrements'⟩

/-- The entry of the `resetjp` `decl` after the slow arm of the `isShared` switch, from the steps of
that arm in place of a counted run: from the checker's acceptance of `jp decl next` in check mode,
from a checker state that `Tracks` the states with no reuse cells, at a count that is not exclusive,
with the increments `hincrements` of the values `kept` of the masked variables after `c := 1` and
the decrement `hdecrement` of `x`. The entry states are `Rel`-related, the checker accepts the body
from the entry state `entry` of the witness, and `Tracks` holds for `entry` at the two entry states
with the frame `frame` and no reuse cells (`Tracks.resetEntry`). Every counted run of the body of
`decl` from the counted entry state, with any result, makes a counted run of the switch
(`Exec.resetSwitch_shared_of_arm`). Present children of `counted` carry over to the counted entry
state, and when `checked` is `Backed` for `frame` at the two states before the switch, `entry` is
`Backed` for `frame` at the two entry states (`Backed.resetEntry`). `Exec.resetSwitch_shared_steps`
gives the steps with no counted run, `Exec.resetSwitch_lockstep_of_holds` from a counted run. -/
theorem Exec.resetSwitch_entry_of_steps {primitives : Runtime.Primitives} {byteOrder : ByteOrder}
    {joins : JoinEnv} {fuel : Nat} {decl : FunDecl .impure} {next : Code .impure}
    {sw : ResetSwitch} {logical counted middle final : Runtime.State} {frame kept : List Value}
    {cell : Address} {object : HeapObject}
    {ctx : Ctx} {checked : Source.Ownership.State} {out : Out} {entry : Source.Ownership.Entry}
    (hcheck : checkCodeWithFuel (fuel + 1) ctx checked (.jp decl next) = .ok out)
    (hsearch : ctx.search = false) (hswitch : resetSwitchOf? fuel decl next = some sw)
    (hentry : ctx.entries.lookup decl.fvarId = some entry)
    (htracks : Tracks byteOrder checked frame [] logical counted)
    (hx : counted.read sw.origin = some (.heap cell)) (hlookup : counted.heap cell = some object)
    (hshared : object.header.references.isExclusive = false)
    (hkept : sw.masked.map counted.read = kept.map some)
    (hincrements : Increments kept (counted.write sw.check (.scalar (.uint8 1))) middle)
    (hdecrement : ReferenceDecrement (.heap cell) 1 true false none middle final)
    (hnodup : (decl.params.toList.map (·.fvarId.name)).Nodup)
    (hfresh : ∀ x ∈ checked.map (·.1), ∀ param ∈ decl.params.toList,
      x.name ≠ param.fvarId.name)
    (horigins : EntryOrigins ⟨decl.params.toList, checked.map (·.1), entry⟩) :
    Rel (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
        (.scalar (.uint8 1)))
      ((final.write sw.token .erased).write sw.flag (.scalar (.uint8 1))) ∧
    (∃ outBody, checkCodeWithFuel fuel ctx entry decl.value = .ok outBody) ∧
    Tracks byteOrder entry frame []
      (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
        (.scalar (.uint8 1)))
      ((final.write sw.token .erased).write sw.flag (.scalar (.uint8 1))) ∧
    (ChildrenPresent counted →
      ChildrenPresent ((final.write sw.token .erased).write sw.flag (.scalar (.uint8 1)))) ∧
    (Backed checked frame logical counted → Backed entry frame
      (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
        (.scalar (.uint8 1)))
      ((final.write sw.token .erased).write sw.flag (.scalar (.uint8 1)))) ∧
    ∀ {result : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)},
      Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl)
        ((final.write sw.token .erased).write sw.flag (.scalar (.uint8 1))) decl.value result →
      Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl) counted
        next result := by
  obtain ⟨entry', hentry', -, -, hcheckBody, hreset⟩ :=
    checkCodeWithFuel_resetJoin_entry hswitch hsearch hcheck
  rw [hentry] at hentry'
  cases hentry'
  -- The increments and the decrement with the locals of `counted`, which they do not read.
  have hfinal : { final with locals := counted.locals }.write sw.check (.scalar (.uint8 1)) =
      final := by
    have hlocals := (hincrements.retains.trans hdecrement.retains).locals
    show { final with locals := (counted.write sw.check (.scalar (.uint8 1))).locals } = final
    rw [← hlocals]
  have htracksEntry := Tracks.resetEntry (middle := { middle with locals := counted.locals })
    hcheck hsearch hswitch hentry htracks ((htracks.rel.read _).symm.trans hx)
    (by rw [← hkept]; exact List.map_congr_left fun z _ => (htracks.rel.read z).symm)
    (hincrements.withLocals counted.locals) (hdecrement.withLocals counted.locals) hnodup hfresh
    horigins
  rw [hfinal] at htracksEntry
  -- Present children along the counted increments and the decrement of the shared cell, which
  -- stays covered with the kept fields as roots.
  have hchildrenEntry : ChildrenPresent counted →
      ChildrenPresent ((final.write sw.token .erased).write sw.flag (.scalar (.uint8 1))) := by
    intro hchildrenC
    obtain ⟨var, hget, htokens⟩ := resetSwitch_origin_tokens hreset
    obtain ⟨others, -, hcovers, -⟩ := htracks.toHolds.coversExcept_token hget htokens
      ((htracks.rel.read _).symm.trans hx)
    obtain ⟨hcovers', hbelow', -⟩ := hincrements.coversExcept htracks.toHolds.below hcovers
    have hfinalC : ChildrenPresent final := ChildrenPresent.referenceDecrement
      ((hchildrenC.write sw.check (.scalar (.uint8 1))).increments hincrements) hbelow'
      (hcovers'.perm List.perm_middle).queue.covers_of_nil hdecrement
    exact (hfinalC.write sw.token .erased).write sw.flag (.scalar (.uint8 1))
  -- `Backed` along the write of `c`, the increments, the decrement and the binding of `t f`.
  have hkeepCheck : Keeps counted (counted.write sw.check (.scalar (.uint8 1))) := .of_heap rfl rfl
  have hkeepParams : Keeps final
      ((final.write sw.token .erased).write sw.flag (.scalar (.uint8 1))) := .of_heap rfl rfl
  have hkeep := (hkeepCheck.trans (.retains (hincrements.retains.trans hdecrement.retains))).trans
    hkeepParams
  exact ⟨htracksEntry.rel, hcheckBody, htracksEntry, hchildrenEntry,
    fun hbacked => Backed.resetEntry hcheck hsearch hswitch hentry hbacked hkeep htracks.nodup
      hnodup hfresh, fun hbody =>
    Exec.resetSwitch_shared_of_arm hswitch hx hlookup hshared
      (ResetSwitch.namesFresh_spec (resetSwitch_namesFresh hreset)).2 hkept hincrements hdecrement
      hbody⟩

/-- The case of `Exec.resetSwitch_lockstep_of_holds` (a count that is not exclusive, `stuck` and
`uncounted` included: both runs take the slow arm) from the checker's acceptance of `jp decl next`
in check mode, from a checker state that `Tracks` the states with no reuse cells: both runs
continue with the body of `decl` from `Rel`-related states, the checker accepts the body from the
entry state `entry` of the witness, and `Tracks` holds for `entry` at the two states with the frame
`frame` and no reuse cells (`Tracks.resetEntry`, with the counted state after the increments of
the masked projections and the decrement of `x`). Every counted run of the body of `decl` from the
counted entry state, with any result, makes a counted run of the switch
(`Exec.resetSwitch_shared_of_arm`). Present children of `counted` carry over to the counted entry
state, and when `checked` is `Backed` for `frame` at the two states before the switch, `entry` is
`Backed` for `frame` at the two entry states (`Backed.resetEntry`). The steps of the slow arm come
from the counted run (`Exec.resetSwitch_lockstep_of_holds`), the rest from
`Exec.resetSwitch_entry_of_steps`. -/
theorem Exec.resetSwitch_lockstep_entry {primitives logicalPrimitives : Runtime.Primitives}
    {byteOrder : ByteOrder} {joins logicalJoins : JoinEnv} {fuel : Nat} {decl : FunDecl .impure}
    {next : Code .impure} {sw : ResetSwitch} {logical counted : Runtime.State}
    {result : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)}
    {logicalResult : ExecResult (logicalModel logicalPrimitives)}
    {frame : List Value} {cell : Address} {object : HeapObject}
    {ctx : Ctx} {checked : Source.Ownership.State} {out : Out} {entry : Source.Ownership.Entry}
    (hcheck : checkCodeWithFuel (fuel + 1) ctx checked (.jp decl next) = .ok out)
    (hsearch : ctx.search = false) (hswitch : resetSwitchOf? fuel decl next = some sw)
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
    (horigins : EntryOrigins ⟨decl.params.toList, checked.map (·.1), entry⟩) :
    ∃ final : Runtime.State,
      Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl)
        ((final.write sw.token .erased).write sw.flag (.scalar (.uint8 1))) decl.value result ∧
      Exec (logicalModel logicalPrimitives) (logicalJoins.insert decl)
        (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1))) decl.value logicalResult ∧
      Rel (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1)))
        ((final.write sw.token .erased).write sw.flag (.scalar (.uint8 1))) ∧
      (∃ outBody, checkCodeWithFuel fuel ctx entry decl.value = .ok outBody) ∧
      Tracks byteOrder entry frame []
        (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1)))
        ((final.write sw.token .erased).write sw.flag (.scalar (.uint8 1))) ∧
      (ChildrenPresent counted →
        ChildrenPresent ((final.write sw.token .erased).write sw.flag (.scalar (.uint8 1)))) ∧
      (Backed checked frame logical counted → Backed entry frame
        (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1)))
        ((final.write sw.token .erased).write sw.flag (.scalar (.uint8 1)))) ∧
      ∀ {result' : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)},
        Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl)
          ((final.write sw.token .erased).write sw.flag (.scalar (.uint8 1))) decl.value result' →
        Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl) counted
          next result' := by
  obtain ⟨entry', hentry', -, -, -, hreset⟩ :=
    checkCodeWithFuel_resetJoin_entry hswitch hsearch hcheck
  rw [hentry] at hentry'
  cases hentry'
  obtain ⟨-, kept, final, -, hkept, -, -, -, ⟨middle, hincrements, hdecrement⟩, hbody, hlogical',
    -⟩ := Exec.resetSwitch_lockstep_of_holds hswitch htracks.toHolds
      (State.cellsOwnedBy_nil _ _) hexec hlogical hreset hx hlookup hshared List.not_mem_nil
  obtain ⟨hrel, hcheckBody, htracksEntry, hchildrenEntry, hbackedEntry, hrun⟩ :=
    Exec.resetSwitch_entry_of_steps (primitives := primitives) (joins := joins) hcheck hsearch
      hswitch hentry htracks hx hlookup hshared hkept hincrements hdecrement hnodup hfresh
      horigins
  exact ⟨final, hbody, hlogical', hrel, hcheckBody, htracksEntry, hchildrenEntry, hbackedEntry,
    hrun⟩

/-- Every variable that the slow arm `(inc z)*; dec x; jmp j ◾ c` (`maskedFields`) increments is
bound at the start of a run of it in the logical model. -/
theorem Exec.maskedFields_logical_bound {primitives : Runtime.Primitives} {joins : JoinEnv}
    {j x c : FVarId} :
    ∀ {fuel : Nat} {code : Code .impure} {zs : List FVarId} {state : Runtime.State}
      {result : ExecResult (logicalModel primitives)},
      maskedFields j x c fuel code = some zs →
      Exec (logicalModel primitives) joins state code result →
      ∀ z ∈ zs, (state.read z).isSome
  | 0, _, _, _, _, hparse, _ => by simp [maskedFields] at hparse
  | fuel + 1, _, _, state, _, hparse, hexec => by
    rcases maskedFields_succ_eq_some hparse with
      ⟨z, next, zs', rfl, hrest, rfl⟩ | ⟨args, rfl, hargs, rfl⟩
    · obtain ⟨_, middle, hread, hincrement, hnext⟩ :=
        (Exec.increment_iff _ _ _ _ _ _ _ _ _).mp hexec
      change middle = state at hincrement
      subst hincrement
      intro z' hz'
      rcases List.mem_cons.mp hz' with rfl | hz'
      · exact Option.isSome_iff_exists.mpr ⟨_, hread⟩
      · exact Exec.maskedFields_logical_bound hrest hnext z' hz'
    · intro z hz
      cases hz

/-- Every variable that the slow arm of the `isShared` switch increments, when its name is not that
of `c`, is bound at the start of every run of the switch in the logical model, which takes the
slow arm (`Exec.resetSwitch_logical`). -/
theorem Exec.resetSwitch_logical_bound {primitives : Runtime.Primitives} {joins : JoinEnv}
    {fuel : Nat} {decl : FunDecl .impure} {next : Code .impure} {sw : ResetSwitch}
    {state : Runtime.State} {result : ExecResult (logicalModel primitives)}
    (hswitch : resetSwitchOf? fuel decl next = some sw)
    (hexec : Exec (logicalModel primitives) (joins.insert decl) state next result)
    (hnames : ∀ z ∈ sw.masked, z.name ≠ sw.check.name) :
    ∀ z ∈ sw.masked, (state.read z).isSome := by
  obtain ⟨_, _, letDecl, cases, _, slow, -, rfl, hc, hvalue, hdiscr, -, -, hslow,
    -, hmasked, -, -⟩ := resetSwitchOf?_eq_some hswitch
  obtain ⟨_, _, heval, hnext⟩ := (Exec.let_iff _ _ _ _ _ _).mp hexec
  rw [hvalue] at heval
  obtain ⟨_, _, hshared⟩ := (EvalLet.isShared_iff _ _ _ _ _ _).mp heval
  cases hshared with
  | heap _ =>
    obtain ⟨_, _, _, hdiscrRead, htag, hselect, hbody⟩ := (Exec.cases_iff _ _ _ _ _).mp hnext
    rw [hdiscr, hc] at hdiscrRead
    rw [hc] at hbody
    change (state.write sw.check _).read sw.check = some _ at hdiscrRead
    simp only [State.read, State.write, ↓reduceIte] at hdiscrRead
    obtain rfl := Option.some.inj hdiscrRead
    obtain rfl := Option.some.inj ((Runtime.Value.readTag?_uint8 _ _ _).symm.trans htag)
    obtain rfl := Option.some.inj (hselect.symm.trans hslow)
    intro z hz
    have hbound : ((state.write sw.check (.scalar (.uint8 1))).read z).isSome :=
      Exec.maskedFields_logical_bound hmasked hbody z hz
    simpa [State.read, State.write, hnames z hz] using hbound

/-- The entry of the `resetjp` `decl` after the fast arm of the `isShared` switch, from the steps of
that arm: from the checker's acceptance of `jp decl next` in check mode, from a checker state that
`Tracks` the states with no reuse cells, with a logical run of `next` (which takes the slow arm,
`Exec.resetSwitch_logical_bound`) and the premises of `Exec.resetSwitch_fast_steps` on the cell
`cell` of `x` at count 1. The checker accepts the body from the entry state `entry` of the witness,
and the counted decrements of the released fields `dropped` reach a state `final` such that `Tracks`
holds for `entry` with the frame `.heap cell :: frame` and the reuse cell `cell` at the logical
entry state of the slow arm and at `final` with `c t f` bound to `1`, `◾` and `1`
(`Tracks.resetEntry_fast`). The counted state at the jump of the fast arm has the heap and the next
address of `final`, its variables other than the released ones read what they read after `c := 0`,
and every counted run of the body of `decl` from it with `t f` bound to `.heap cell` and `0` is a
counted run of the switch. -/
theorem Exec.resetSwitch_fast_entry {primitives logicalPrimitives : Runtime.Primitives}
    {byteOrder : ByteOrder} {joins logicalJoins : JoinEnv} {fuel : Nat} {decl : FunDecl .impure}
    {next : Code .impure} {sw : ResetSwitch} {logical counted : Runtime.State}
    {logicalResult : ExecResult (logicalModel logicalPrimitives)} {frame dropped kept : List Value}
    {cell : Address} {object : HeapObject} {objectFields : List Value}
    {usizeFields : List UInt64} {scalarBytes : List UInt8} {ctx : Ctx}
    {checked : Source.Ownership.State} {out : Out} {entry : Source.Ownership.Entry}
    (hcheck : checkCodeWithFuel (fuel + 1) ctx checked (.jp decl next) = .ok out)
    (hsearch : ctx.search = false) (hswitch : resetSwitchOf? fuel decl next = some sw)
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
    (horigins : EntryOrigins ⟨decl.params.toList, checked.map (·.1), entry⟩) :
    (∃ outBody, checkCodeWithFuel fuel ctx entry decl.value = .ok outBody) ∧
    ∃ final : Runtime.State, Decrements dropped counted final ∧
      Tracks byteOrder entry (.heap cell :: frame) [cell]
        (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1)))
        (((final.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1))) ∧
      ∃ atJump : Runtime.State, atJump.heap = final.heap ∧ atJump.next = final.next ∧
        (∀ y : FVarId, (∀ p ∈ sw.released, p.1.name ≠ y.name) →
          atJump.read y = (counted.write sw.check (.scalar (.uint8 0))).read y) ∧
        ∀ {atEntry : Runtime.State}
          {result : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)},
          bindParams (Runtime.model primitives.withConcreteReferenceEffects) decl.params.toList
            [.heap cell, .scalar (.uint8 0)] atJump = some atEntry →
          Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl) atEntry
            decl.value result →
          Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl) counted
            next result := by
  obtain ⟨entry', hentry', -, -, hcheckBody, hreset⟩ :=
    checkCodeWithFuel_resetJoin_entry hswitch hsearch hcheck
  rw [hentry] at hentry'
  cases hentry'
  obtain ⟨final, hdecrements, atJump, hfinal, hreads, hrun⟩ :=
    Exec.resetSwitch_fast_steps (primitives := primitives) (joins := joins) hswitch
      htracks.toHolds hchildren hreset hx hlookup hpayload hexclusive hdropped hfields
  -- The decrements with the locals of `counted`, which they do not read.
  have hdecrements' : Decrements dropped counted { final with locals := counted.locals } :=
    hdecrements.withLocals counted.locals
  have hbound := Exec.resetSwitch_logical_bound hswitch hlogical
    (ResetSwitch.namesFresh_spec (resetSwitch_namesFresh hreset)).2
  exact ⟨hcheckBody, _, hdecrements', Tracks.resetEntry_fast hcheck hsearch hswitch hentry htracks
    hchildren hx hlookup hpayload hexclusive hdropped hfields hdecrements' hbound hnodup hfresh
    horigins, atJump, congrArg (·.heap) hfinal, congrArg (·.next) hfinal, hreads, hrun⟩

/-- `Exec.resetSwitch_mixed_entry` with no counted run of `next`, from the premises of
`Exec.resetSwitch_fast_entry`: the logical run of `next` continues with the body of `decl` from the
logical state with `c` bound to `1` and `t f` bound to `◾` and `1`; there is a counted state
`atJump` at the jump of the fast arm, whose heap and `next` the decrements of the dropped fields
reach from `counted` (`Decrements`, with the locals of `counted`), such that, with `t f` bound to
`.heap cell` and `0`, it is related to that logical state outside the names of `f`, `t`, `c` and the
projected `u` (`RelOutside`), the checker accepts the body from the entry state `entry` of the
witness, `Values` holds for `entry` at the two states (`Values.resetEntry`), the object at `cell` is
unchanged at the jump (`State.CoversExcept.exclusiveArm`), and every counted run of the body of
`decl` from it is a counted run of `next` from `counted`. -/
theorem Exec.resetSwitch_mixed_entry_logical {primitives logicalPrimitives : Runtime.Primitives}
    {byteOrder : ByteOrder} {joins logicalJoins : JoinEnv} {fuel : Nat} {decl : FunDecl .impure}
    {next : Code .impure} {sw : ResetSwitch} {logical counted : Runtime.State}
    {logicalResult : ExecResult (logicalModel logicalPrimitives)}
    {frame kept dropped : List Value} {cell : Address} {object : HeapObject}
    {objectFields : List Value} {usizeFields : List UInt64} {scalarBytes : List UInt8}
    {ctx : Ctx} {checked : Source.Ownership.State} {out : Out} {entry : Source.Ownership.Entry}
    (hcheck : checkCodeWithFuel (fuel + 1) ctx checked (.jp decl next) = .ok out)
    (hsearch : ctx.search = false) (hswitch : resetSwitchOf? fuel decl next = some sw)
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
    (horigins : EntryOrigins ⟨decl.params.toList, checked.map (·.1), entry⟩) :
    ∃ atJump : Runtime.State, Decrements dropped counted { atJump with locals := counted.locals } ∧
      Exec (logicalModel logicalPrimitives) (logicalJoins.insert decl)
        (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1))) decl.value logicalResult ∧
      RelOutside (sw.flag.name :: sw.token.name :: sw.check.name :: sw.released.map (·.1.name))
        (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1)))
        ((atJump.write sw.token (.heap cell)).write sw.flag (.scalar (.uint8 0))) ∧
      (∃ outBody, checkCodeWithFuel fuel ctx entry decl.value = .ok outBody) ∧
      Values byteOrder entry
        (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1)))
        ((atJump.write sw.token (.heap cell)).write sw.flag (.scalar (.uint8 0))) ∧
      atJump.heap cell = some object ∧
      ∀ {result : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)},
        Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl)
          ((atJump.write sw.token (.heap cell)).write sw.flag (.scalar (.uint8 0))) decl.value
          result →
        Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl) counted
          next result := by
  obtain ⟨-, final, hdecrements, -, atJump, hheap, hnext, hreads, hrun⟩ :=
    Exec.resetSwitch_fast_entry (primitives := primitives) (joins := joins) hcheck hsearch hswitch
      hentry htracks hchildren hlogical hx hlookup hpayload hexclusive hdropped hfields hnodup
      hfresh horigins
  obtain ⟨hcheckBody, hvalues⟩ := Values.resetEntry
    (countedEntry := (atJump.write sw.token (.heap cell)).write sw.flag (.scalar (.uint8 0)))
    hcheck hsearch hswitch hentry htracks.values htracks.below hdecrements.retains hheap hnext
    htracks.nodup hnodup hfresh horigins
  have herasure := hdecrements.countErasure.trans htracks.rel.erasure
  obtain ⟨entry', -, -, -, -, hreset⟩ := checkCodeWithFuel_resetJoin_entry hswitch hsearch hcheck
  obtain ⟨var, hget, htokens⟩ := resetSwitch_origin_tokens hreset
  have hlx : logical.read sw.origin = some (.heap cell) := (htracks.rel.read _).symm.trans hx
  obtain ⟨others, hperm, -, -⟩ := htracks.toHolds.sole_owner hget htokens hlx hlookup hexclusive
  obtain ⟨-, -, hcell, -, -⟩ := State.CoversExcept.exclusiveArm (htracks.covers.perm hperm)
    htracks.below (State.cellsOwnedBy_nil _ _) hlookup hexclusive
    (by rw [hpayload]; rfl) hfields List.not_mem_nil hdecrements
  have hjump : ({ atJump with locals := counted.locals } : Runtime.State) =
      { final with locals := counted.locals } := by
    obtain ⟨_, _, _⟩ := atJump
    obtain ⟨_, _, _⟩ := final
    simp only at hheap hnext
    subst hheap hnext
    rfl
  refine ⟨atJump, hjump ▸ hdecrements.withLocals counted.locals,
    Exec.resetSwitch_logical hswitch hlogical, ⟨fun address object' h =>
      herasure.objects address object' (by rw [← hheap]; exact h), fun y hy => ?_,
      hnext.trans ((Decrements.preserves_next hdecrements).trans htracks.rel.next)⟩,
    hcheckBody, hvalues, hheap ▸ hcell,
    fun hbody => hrun (bindParams_of_resetSwitchOf? hswitch _ _ _) hbody⟩
  have hyf : y.name ≠ sw.flag.name := fun h => hy (by simp [h])
  have hyt : y.name ≠ sw.token.name := fun h => hy (by simp [h])
  have hyc : y.name ≠ sw.check.name := fun h => hy (by simp [h])
  have hyr : ∀ p ∈ sw.released, p.1.name ≠ y.name := fun p hp h =>
    hy (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨p, hp, h⟩))))
  rw [State.read_write_of_name_ne _ _ _ _ hyf, State.read_write_of_name_ne _ _ _ _ hyt,
    State.read_write_of_name_ne _ _ _ _ hyf, State.read_write_of_name_ne _ _ _ _ hyt,
    State.read_write_of_name_ne _ _ _ _ hyc, hreads y hyr,
    State.read_write_of_name_ne _ _ _ _ hyc]
  exact htracks.rel.read y

end CertiLean
