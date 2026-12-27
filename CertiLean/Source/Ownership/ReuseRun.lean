/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Ownership.Reuse

import all Lean.Compiler.LCNF.Basic
import all Lean.Expr

/-!
# Counted runs of the `isShared` switch

The `Exec` runs, in the counted model `Runtime.model primitives.withConcreteReferenceEffects`, of
the `isShared` switch `let c := isShared x; cases c` that `Source.Ownership.resetSwitchOf?` reads
off the continuation of a `resetjp` join point, for object fields.

* `Exec.exclusiveArm`, `Exec.sharedArm`: the run of the fast arm `releasedFields` is the
  decrements `Decrements` of the dropped fields, and the run of the slow arm `maskedFields` is
  the increments `Increments` of the kept fields and the decrement of `.heap cell`; they end in
  the states of `State.CoversExcept.exclusiveArm` and `State.CoversExcept.sharedArm`.
* `Exec.resetSwitch_exclusive`, `Exec.resetSwitch_shared`: the same for the whole switch, with
  the arm selected by the count of the cell.
* `Exec.resetSwitch_jump`: both arms jump to the `resetjp` with its parameters bound to
  `.heap cell` and `0` (`jmp j x c`) or to `◾` and `1` (`jmp j ◾ c`), from states whose locals
  other than `c` and the projected `u` are those before the switch.

* `sharedArm_reuseOutcome`: the slow arms with the allocation side conditions of
  `State.CoversExcept.reuseOutcome_slow` discharged from `ChildrenPresent`,
  `State.HeapBelowNext` and present roots (`ownedAddressCount_next_eq_zero`,
  `heapOwnedCountExcept_next_eq_zero`, `State.CellsOwnedBy.next_not_mem`).
* `State.CellsOwnedBy.of_exclusive`: reuse cells with count 1 whose tokens are roots.
* `Rel.not_reuse_allocation`: when the logical and the counted `isShared` take different arms,
  the result of the reuse is `.heap cell` in one state and `.heap next` in the other, so the
  states after the arms are not `Rel`-related.
* `RelRenamed`: `Rel` up to a renaming of logical to counted addresses, with `Rel.relRenamed`
  for the identity renaming.
* `RelRenamed.not_shared_reuse`: in the two-arm case with the logical reuse and the counted
  allocation, a second variable that reads `.heap cell` in both states excludes every renaming.

`Source/Ownership/ReuseArms.lean` relates the counted arms to the logical run, in which every
`isShared` answers `1`.

The theorems take the name conditions on the binders `u` of the fast arm and the variables `z` of
the slow arm as hypotheses. The checker (`resetSwitch`) requires them (`ResetSwitch.namesFresh`):
`resetSwitch_namesFresh` and `ResetSwitch.namesFresh_spec` derive them from an accepted check,
and `Exec.resetSwitch_jump_of_check`, `Exec.resetSwitch_exclusive_of_check` and
`Exec.resetSwitch_shared_of_check` take the check in their place; `ResetSwitch.released_name_ne`
discharges the condition on the variables `y` of the checker state in the conclusions.
`ResetSwitch.namesFresh_slow` gives the conditions of the slow arm in the checker state: no `z`
is `x`, and `c` is not a variable of the state.
-/

@[expose] public section

namespace CertiLean

open Lean Lean.Compiler.LCNF

/-- The derived Boolean equality of impure arguments decides equality. -/
instance instLawfulBEqArgImpure : LawfulBEq (Arg .impure) where
  eq_of_beq {left right} equal := by
    cases left with
    | erased => cases right with
      | erased => rfl
      | fvar _ => nomatch equal
      | type _ h => nomatch h
    | fvar leftId => cases right with
      | erased => nomatch equal
      | fvar rightId =>
          have hid : (leftId == rightId) = true := equal
          rw [eq_of_beq hid]
      | type _ h => nomatch h
    | type _ h => nomatch h
  rfl {arg} := by
    cases arg with
    | erased => rfl
    | fvar id => exact (beq_self_eq_true id : (id == id) = true)
    | type _ h => nomatch h

end CertiLean

namespace CertiLean.Runtime

/-- A synchronous release does not read the locals: it runs with any locals in place of those of
its states. -/
theorem SynchronousRelease.withLocals {worklist worklist' : List Value} {state state' : State}
    (hrelease : SynchronousRelease worklist state worklist' state')
    (locals : Lean.FVarId → Option Value) :
    SynchronousRelease worklist { state with locals } worklist' { state' with locals } := by
  induction hrelease with
  | refl => exact .refl _ _
  | tail hstep _ ih =>
      refine .tail ?_ ih
      cases hstep with
      | tagged => exact .tagged _ _ _
      | uncounted hlookup hreferences => exact .uncounted hlookup hreferences
      | nonfinal hlookup hdecrement => exact .nonfinal hlookup hdecrement
      | final hlookup hfinal hchildren => exact .final hlookup hfinal hchildren

/-- A counted decrement with no known object count runs with any locals in place of those of its
states. -/
theorem ReferenceDecrement.withLocals {value : Value} {count : Nat} {check persistent : Bool}
    {state state' : State}
    (hdecrement : ReferenceDecrement value count check persistent none state state')
    (locals : Lean.FVarId → Option Value) :
    ReferenceDecrement value count check persistent none { state with locals }
      { state' with locals } := by
  cases hdecrement with
  | persistent => exact .persistent _ _ _ _ _
  | taggedChecked _ _ hcount => exact .taggedChecked _ _ hcount _
  | genericHeap hcount hrelease => exact .genericHeap hcount (hrelease.withLocals locals)

/-- `Decrements` runs with any locals in place of those of its states. -/
theorem Decrements.withLocals {values : List Value} {state final : State}
    (hdecrements : Decrements values state final) (locals : Lean.FVarId → Option Value) :
    Decrements values { state with locals } { final with locals } := by
  induction hdecrements with
  | nil => exact .nil _
  | cons hfirst _ ih => exact .cons (hfirst.withLocals locals) ih

/-- An increment runs with any locals in place of those of its states. -/
theorem Increment.withLocals {value : Value} {count : Nat} {check persistent : Bool}
    {state state' : State} (hincrement : Increment value count check persistent state state')
    (locals : Lean.FVarId → Option Value) :
    Increment value count check persistent { state with locals } { state' with locals } := by
  cases hincrement with
  | persistent => exact .persistent _ _ _ _
  | taggedChecked => exact .taggedChecked _ _ _
  | heap hlookup => exact .heap hlookup

/-- `Increments` runs with any locals in place of those of its states. -/
theorem Increments.withLocals {values : List Value} {state final : State}
    (hincrements : Increments values state final) (locals : Lean.FVarId → Option Value) :
    Increments values { state with locals } { final with locals } := by
  induction hincrements with
  | nil => exact .nil _
  | cons hfirst _ ih => exact .cons (hfirst.withLocals locals) ih

end CertiLean.Runtime

namespace CertiLean.Source.Ownership

open Lean Lean.Compiler.LCNF

/-- The fast arm `releasedFields` with fuel `fuel + 1` is `let u := oproj[i] x; dec u` before an
arm with fuel `fuel`, or `jmp j x c`. -/
theorem releasedFields_succ_eq_some {j x c : FVarId} {fuel : Nat} {code : Code .impure}
    {pairs : List (FVarId × Nat)} (h : releasedFields j x c (fuel + 1) code = some pairs) :
    (∃ decl i next pairs', code = .let decl (.dec decl.fvarId 1 true false none next) ∧
      decl.value = .oproj i x ∧ releasedFields j x c fuel next = some pairs' ∧
      pairs = (decl.fvarId, i) :: pairs') ∨
    (∃ args, code = .jmp j args ∧ args.toList = [.fvar x, .fvar c] ∧ pairs = []) := by
  unfold releasedFields at h
  split at h
  next heq => exact absurd heq (Nat.succ_ne_zero fuel)
  next fuel' u name type i y hy u' next hu heq =>
    obtain rfl : fuel' = fuel := (Nat.succ.inj heq).symm
    split at h
    next hcond =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨rfl, rfl⟩ := hcond
      obtain ⟨pairs', hrest, rfl⟩ := Option.map_eq_some_iff.mp h
      exact Or.inl ⟨_, i, next, pairs', rfl, rfl, hrest, rfl⟩
    next => cases h
  next n j' args heq =>
    split at h
    next hcond =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨rfl, hargs⟩ := hcond
      cases h
      exact Or.inr ⟨args, rfl, hargs, rfl⟩
    next => cases h
  next => cases h

/-- The slow arm `maskedFields` with fuel `fuel + 1` is `inc z` before an arm with fuel `fuel`,
or `dec x; jmp j ◾ c`. -/
theorem maskedFields_succ_eq_some {j x c : FVarId} {fuel : Nat} {code : Code .impure}
    {zs : List FVarId} (h : maskedFields j x c (fuel + 1) code = some zs) :
    (∃ z next zs', code = .inc z 1 true false next ∧ maskedFields j x c fuel next = some zs' ∧
      zs = z :: zs') ∨
    (∃ args, code = .dec x 1 true false none (.jmp j args) ∧ args.toList = [.erased, .fvar c] ∧
      zs = []) := by
  unfold maskedFields at h
  split at h
  next heq => exact absurd heq (Nat.succ_ne_zero fuel)
  next fuel' z next hz heq =>
    obtain rfl : fuel' = fuel := (Nat.succ.inj heq).symm
    obtain ⟨zs', hrest, rfl⟩ := Option.map_eq_some_iff.mp h
    exact Or.inl ⟨z, next, zs', rfl, hrest, rfl⟩
  next n x' j' args hx heq =>
    split at h
    next hcond =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨⟨rfl, rfl⟩, hargs⟩ := hcond
      cases h
      exact Or.inr ⟨args, rfl, hargs, rfl⟩
    next => cases h
  next => cases h

/-- Inversion of `resetSwitchOf?`: the continuation is `let c := isShared x; cases c` with the
fast arm selected by tag `0` and the slow arm by tag `1`, the join point has the two parameters
`t f`, and the arms parse with `releasedFields` and `maskedFields`. -/
theorem resetSwitchOf?_eq_some {fuel : Nat} {decl : FunDecl .impure} {next : Code .impure}
    {sw : ResetSwitch} (h : resetSwitchOf? fuel decl next = some sw) :
    ∃ (t f : Param .impure) (letDecl : LetDecl .impure) (cases : Cases .impure)
      (fast slow : Code .impure),
      decl.params.toList = [t, f] ∧ next = .let letDecl (.cases cases) ∧
      letDecl.fvarId = sw.check ∧ letDecl.value = .isShared sw.origin ∧
      cases.discr = sw.check ∧ sw.check ≠ sw.origin ∧
      selectAlt? 0 cases.alts.toList = some fast ∧ selectAlt? 1 cases.alts.toList = some slow ∧
      releasedFields decl.fvarId sw.origin sw.check fuel fast = some sw.released ∧
      maskedFields decl.fvarId sw.origin sw.check fuel slow = some sw.masked ∧
      sw.token = t.fvarId ∧ sw.flag = f.fvarId := by
  unfold resetSwitchOf? at h
  split at h
  · rename_i t f c _ _ x _ _ _ _ alts hparams
    split at h
    · rename_i fastInfo fast _ slowInfo slow _ halts
      split at h
      · rename_i hcond
        split at h
        · rename_i released masked hreleased hmasked
          cases h
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hcond
          obtain ⟨⟨⟨⟨⟨⟨⟨hdiscr, hne⟩, hfast⟩, hslow⟩, _⟩, _⟩, _⟩, _⟩ := hcond
          refine ⟨t, f, _, _, fast, slow, hparams, rfl, rfl, rfl, hdiscr, hne, ?_, ?_, hreleased,
            hmasked, rfl, rfl⟩
          · show selectAlt? 0 alts.toList = some fast
            simp [selectAlt?, findCtorBody?, halts, hfast]
          · show selectAlt? 1 alts.toList = some slow
            simp [selectAlt?, findCtorBody?, halts, hfast, hslow]
        · cases h
      · cases h
    · cases h
  · cases h

end CertiLean.Source.Ownership

namespace CertiLean

open Lean Lean.Compiler.LCNF Source.Ownership CertiLean.Runtime

/-- A run of the fast arm `(let u := oproj[i] x; dec u)*; jmp j x c` of the `isShared` switch
(`releasedFields`) in the counted model, from a state in which `x` holds `.heap cell`, `c` holds
`flag`, the object at the reuse cell `cell` has the object fields `objectFields`, whose entries
at the indices of `pairs` are `dropped`, and the state covers `dropped ++ roots` with the reuse
cells `cells` owned by `roots`, when no `u` has the name of `x` or of `c`. The run is the
decrements of `dropped` (`Decrements`, from `state` to the state at the jump with the locals of
`state`), the locals at the jump other than the `u` are those of `state`, and the run continues
with the body of `j` with its parameters bound to `.heap cell` and `flag`. -/
theorem Exec.releasedFields_decrements {primitives : Primitives} {joins : JoinEnv}
    {j x c : FVarId} {flag : Value} {cells : List Address} {roots : List Value}
    {cell : Address} {object : HeapObject} {objectFields : List Value}
    {usizeFields : List UInt64} {scalarBytes : List UInt8}
    (hpayload : object.payload = .constructor objectFields usizeFields scalarBytes)
    (hcell : cell ∈ cells) :
    ∀ {fuel : Nat} {code : Code .impure} {pairs : List (FVarId × Nat)} {dropped : List Value}
      {state : Runtime.State}
      {result : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)},
      releasedFields j x c fuel code = some pairs →
      Exec (Runtime.model primitives.withConcreteReferenceEffects) joins state code result →
      (∀ p ∈ pairs, p.1.name ≠ x.name ∧ p.1.name ≠ c.name) →
      state.read x = some (.heap cell) → state.read c = some flag →
      state.heap cell = some object →
      pairs.map (fun p => objectFields[p.2]?) = dropped.map some →
      state.CoversExcept cells (dropped ++ roots) [] → state.CellsOwnedBy cells roots →
      state.HeapBelowNext →
      ∃ atJump : Runtime.State, Decrements dropped state { atJump with locals := state.locals } ∧
        (∀ y : FVarId, (∀ p ∈ pairs, p.1.name ≠ y.name) → atJump.read y = state.read y) ∧
        ∃ decl atEntry, joins j = some decl ∧
          bindParams (Runtime.model primitives.withConcreteReferenceEffects) decl.params.toList
            [.heap cell, flag] atJump = some atEntry ∧
          Exec (Runtime.model primitives.withConcreteReferenceEffects) joins atEntry decl.value
            result
  | 0, _, _, _, _, _, hparse, _, _, _, _, _, _, _, _, _ => by simp [releasedFields] at hparse
  | fuel + 1, _, _, dropped, state, _, hparse, hexec, hnames, hx, hc, hlookup, hdropped,
      hcovers, hcells, hbelow => by
    rcases releasedFields_succ_eq_some hparse with
      ⟨decl, i, next, pairs', rfl, hvalue, hrest, rfl⟩ | ⟨args, rfl, hargs, rfl⟩
    · cases dropped with
      | nil => simp at hdropped
      | cons d dropped' =>
        simp only [List.map_cons, List.cons.injEq] at hdropped
        obtain ⟨hd, hdropped'⟩ := hdropped
        obtain ⟨projected, _, heval, hnext⟩ := (Exec.let_iff _ _ _ _ _ _).mp hexec
        rw [hvalue] at heval
        obtain ⟨_, hobject, hprojection⟩ := (EvalLet.objectProjection_iff _ _ _ _ _ _ _).mp heval
        obtain rfl := Option.some.inj (hobject.symm.trans hx)
        have field := ObjectProjection.getElem?_eq_some hprojection hlookup hpayload
        have same : projected = state := ObjectProjection.preservesState hprojection
        subst projected
        obtain rfl := Option.some.inj (field.symm.trans hd)
        obtain ⟨_, _, hread, hdec, hnext'⟩ := (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).mp hnext
        change (state.write decl.fvarId _).read decl.fvarId = some _ at hread
        simp only [State.read, State.write, ↓reduceIte] at hread
        obtain rfl := Option.some.inj hread
        change ReferenceDecrement _ 1 true false none (state.write decl.fvarId _) _ at hdec
        have hux : x.name ≠ decl.fvarId.name := (hnames _ List.mem_cons_self).1.symm
        have huc : c.name ≠ decl.fvarId.name := (hnames _ List.mem_cons_self).2.symm
        have hcells' : state.CellsOwnedBy cells (dropped' ++ roots) :=
          hcells.of_count fun address => by rw [ownedAddressCount_append]; omega
        obtain ⟨hcovers', hsame, hbelow', -⟩ :=
          State.CoversExcept.referenceDecrement hdec hbelow hcovers hcells'
        obtain ⟨atJump, hdecrements, hreads, hjump⟩ :=
          Exec.releasedFields_decrements hpayload hcell hrest hnext'
            (fun p hp => hnames p (List.mem_cons_of_mem _ hp))
            ((hdec.preserves_read x).trans
              ((State.read_write_of_name_ne _ _ _ _ hux).trans hx))
            ((hdec.preserves_read c).trans
              ((State.read_write_of_name_ne _ _ _ _ huc).trans hc))
            ((hsame cell hcell).trans hlookup) hdropped' hcovers'
            (hcells.congr hsame) hbelow'
        refine ⟨atJump, .cons (hdec.withLocals state.locals)
          (hdecrements.withLocals state.locals), fun y hy => ?_, hjump⟩
        rw [hreads y (fun p hp => hy p (List.mem_cons_of_mem _ hp)),
          hdec.preserves_read y]
        exact State.read_write_of_name_ne _ _ _ _ (hy _ List.mem_cons_self).symm
    · cases dropped with
      | cons => simp at hdropped
      | nil =>
        obtain ⟨_, _, _, hjoin, hevals, hbind, hbody⟩ := (Exec.jump_iff _ _ _ _ _ _).mp hexec
        rw [hargs] at hevals
        cases hevals with
        | cons hfirst hevals =>
          cases hevals with
          | cons hsecond hnil =>
            cases hnil
            cases hfirst with
            | fvar hfirst =>
              cases hsecond with
              | fvar hsecond =>
                obtain rfl := Option.some.inj (hfirst.symm.trans hx)
                obtain rfl := Option.some.inj (hsecond.symm.trans hc)
                exact ⟨state, .nil _, fun _ _ => rfl, _, _, hjoin, hbind, hbody⟩

/-- The fast arm `(let u := oproj[i] x; dec u)*; jmp j x c` of the `isShared` switch
(`releasedFields`) in the counted model, from a state in which `x` holds the token `.heap cell` of
a cell with count 1, below `next` and outside the reuse cells `cells` (which the other roots
`roots` own), whose object fields `objectFields` are `dropped ++ kept` up to order, where
`dropped` are the fields at the indices of `pairs`, and `c` holds `flag`, when no `u` has the
name of `x` or of `c`. At the jump, the state is the state after the decrements of `dropped`
(with other locals) and the state that `State.CoversExcept.exclusiveArm` describes: `cell` is a
reuse cell with its object unchanged, `kept` are roots in front of `.heap cell`, the reuse cells
are owned by these roots, and `next` and `State.HeapBelowNext` are kept. The locals other than
the `u` are those of `state`, and the run continues with the body of `j` with its parameters
bound to `.heap cell` and `flag`. -/
theorem Exec.exclusiveArm {primitives : Primitives} {joins : JoinEnv} {j x c : FVarId}
    {flag : Value} {fuel : Nat} {code : Code .impure} {pairs : List (FVarId × Nat)}
    {state : Runtime.State}
    {result : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)}
    {cells : List Address} {roots kept dropped : List Value} {cell : Address}
    {object : HeapObject} {objectFields : List Value} {usizeFields : List UInt64}
    {scalarBytes : List UInt8}
    (hparse : releasedFields j x c fuel code = some pairs)
    (hexec : Exec (Runtime.model primitives.withConcreteReferenceEffects) joins state code result)
    (hnames : ∀ p ∈ pairs, p.1.name ≠ x.name ∧ p.1.name ≠ c.name)
    (hx : state.read x = some (.heap cell)) (hc : state.read c = some flag)
    (hcovers : state.CoversExcept cells (.heap cell :: roots) [])
    (hbelow : state.HeapBelowNext) (hcells : state.CellsOwnedBy cells roots)
    (hlookup : state.heap cell = some object)
    (hpayload : object.payload = .constructor objectFields usizeFields scalarBytes)
    (hexclusive : object.header.references = .singleThreaded 1)
    (hdropped : pairs.map (fun p => objectFields[p.2]?) = dropped.map some)
    (hfields : objectFields.Perm (dropped ++ kept)) (hfresh : cell ∉ cells) :
    ∃ atJump : Runtime.State, Decrements dropped state { atJump with locals := state.locals } ∧
      atJump.CoversExcept (cell :: cells) (kept ++ .heap cell :: roots) [] ∧
      atJump.CellsOwnedBy (cell :: cells) (kept ++ .heap cell :: roots) ∧
      atJump.heap cell = some object ∧ atJump.HeapBelowNext ∧ atJump.next = state.next ∧
      (∀ y : FVarId, (∀ p ∈ pairs, p.1.name ≠ y.name) → atJump.read y = state.read y) ∧
      ∃ decl atEntry, joins j = some decl ∧
        bindParams (Runtime.model primitives.withConcreteReferenceEffects) decl.params.toList
          [.heap cell, flag] atJump = some atEntry ∧
        Exec (Runtime.model primitives.withConcreteReferenceEffects) joins atEntry decl.value
          result := by
  have hchildren : object.payload.synchronousChildren? = some objectFields := by
    rw [hpayload]
    rfl
  obtain ⟨hmoved, hcells'⟩ :=
    hcovers.toReuseCell hbelow hcells hlookup hexclusive hchildren hfields hfresh
  obtain ⟨atJump, hdecrements, hreads, hjump⟩ :=
    Exec.releasedFields_decrements hpayload List.mem_cons_self hparse hexec hnames hx hc hlookup
      hdropped hmoved hcells' hbelow
  obtain ⟨hcovers', hcells'', hlookup', hbelow', hnext⟩ :=
    hcovers.exclusiveArm hbelow hcells hlookup hexclusive hchildren hfields hfresh hdecrements
  exact ⟨atJump, hdecrements, hcovers', hcells'', hlookup', hbelow', hnext, hreads, hjump⟩

/-- A run of the slow arm `(inc z)*; dec x; jmp j ◾ c` of the `isShared` switch
(`maskedFields`) in the counted model, from a state in which `c` holds `flag`: the run is the
increments of the values `kept` of the `z` (`Increments`) and the decrement of the value of `x`;
it keeps the locals, and continues with the body of `j` with its parameters bound to `◾` and
`flag`. -/
theorem Exec.maskedFields_increments {primitives : Primitives} {joins : JoinEnv}
    {j x c : FVarId} {flag : Value} :
    ∀ {fuel : Nat} {code : Code .impure} {zs : List FVarId} {state : Runtime.State}
      {result : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)},
      maskedFields j x c fuel code = some zs →
      Exec (Runtime.model primitives.withConcreteReferenceEffects) joins state code result →
      state.read c = some flag →
      ∃ (kept : List Value) (middle final : Runtime.State) (value : Value),
        zs.map state.read = kept.map some ∧ Increments kept state middle ∧
        state.read x = some value ∧ ReferenceDecrement value 1 true false none middle final ∧
        (∀ y : FVarId, final.read y = state.read y) ∧
        ∃ decl atEntry, joins j = some decl ∧
          bindParams (Runtime.model primitives.withConcreteReferenceEffects) decl.params.toList
            [.erased, flag] final = some atEntry ∧
          Exec (Runtime.model primitives.withConcreteReferenceEffects) joins atEntry decl.value
            result
  | 0, _, _, _, _, hparse, _, _ => by simp [maskedFields] at hparse
  | fuel + 1, _, _, state, _, hparse, hexec, hc => by
    rcases maskedFields_succ_eq_some hparse with
      ⟨z, next, zs', rfl, hrest, rfl⟩ | ⟨args, rfl, hargs, rfl⟩
    · obtain ⟨value, middle, hread, hincrement, hnext⟩ :=
        (Exec.increment_iff _ _ _ _ _ _ _ _ _).mp hexec
      change Increment value 1 true false state middle at hincrement
      have hreads : ∀ y, middle.read y = state.read y :=
        Increment.preserves_read _ _ _ _ _ _ hincrement
      obtain ⟨kept, middle', final, value', hkept, hincrements, hx, hdecrement, hfinal, hjump⟩ :=
        Exec.maskedFields_increments hrest hnext ((hreads c).trans hc)
      have hfun : State.read middle = State.read state := funext hreads
      rw [hfun] at hkept hx
      refine ⟨value :: kept, middle', final, value', ?_, .cons hincrement hincrements, hx,
        hdecrement, fun y => (hfinal y).trans (hreads y), hjump⟩
      show state.read z :: zs'.map state.read = some value :: kept.map some
      rw [hkept]
      exact congrArg (· :: kept.map some) hread
    · obtain ⟨value, final, hread, hdecrement, hnext⟩ :=
        (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).mp hexec
      change ReferenceDecrement value 1 true false none state final at hdecrement
      obtain ⟨_, _, _, hjoin, hevals, hbind, hbody⟩ := (Exec.jump_iff _ _ _ _ _ _).mp hnext
      rw [hargs] at hevals
      cases hevals with
      | cons hfirst hevals =>
        cases hevals with
        | cons hsecond hnil =>
          cases hnil
          cases hfirst
          cases hsecond with
          | fvar hsecond =>
            obtain rfl := Option.some.inj
              (hsecond.symm.trans ((hdecrement.preserves_read c).trans hc))
            exact ⟨[], state, final, value, rfl, .nil _, hread, hdecrement,
              hdecrement.preserves_read, _, _, hjoin, hbind, hbody⟩

/-- The slow arm `(inc z)*; dec x; jmp j ◾ c` of the `isShared` switch (`maskedFields`) in the
counted model, from a state in which `x` holds the token `.heap cell` and `c` holds `flag`, and
which covers `.heap cell :: roots` with the reuse cells `cells` owned by `roots`. The run is the
increments of the values `kept` of the `z` and the decrement of `.heap cell`, and ends in the
state that `State.CoversExcept.sharedArm` describes: it covers `kept ++ roots`, the reuse cells
are owned by these roots, and `next` and `State.HeapBelowNext` are kept. The locals are those of
`state`, and the run continues with the body of `j` with its parameters bound to `◾` and
`flag`. -/
theorem Exec.sharedArm {primitives : Primitives} {joins : JoinEnv} {j x c : FVarId}
    {flag : Value} {fuel : Nat} {code : Code .impure} {zs : List FVarId}
    {state : Runtime.State}
    {result : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)}
    {cells : List Address} {roots : List Value} {cell : Address}
    (hparse : maskedFields j x c fuel code = some zs)
    (hexec : Exec (Runtime.model primitives.withConcreteReferenceEffects) joins state code result)
    (hx : state.read x = some (.heap cell)) (hc : state.read c = some flag)
    (hcovers : state.CoversExcept cells (.heap cell :: roots) [])
    (hbelow : state.HeapBelowNext) (hcells : state.CellsOwnedBy cells roots) :
    ∃ (kept : List Value) (middle final : Runtime.State),
      zs.map state.read = kept.map some ∧ Increments kept state middle ∧
      ReferenceDecrement (.heap cell) 1 true false none middle final ∧
      final.CoversExcept cells (kept ++ roots) [] ∧ final.CellsOwnedBy cells (kept ++ roots) ∧
      final.HeapBelowNext ∧ final.next = state.next ∧
      (∀ y : FVarId, final.read y = state.read y) ∧
      ∃ decl atEntry, joins j = some decl ∧
        bindParams (Runtime.model primitives.withConcreteReferenceEffects) decl.params.toList
          [.erased, flag] final = some atEntry ∧
        Exec (Runtime.model primitives.withConcreteReferenceEffects) joins atEntry decl.value
          result := by
  obtain ⟨kept, middle, final, value, hkept, hincrements, hx', hdecrement, hreads, hjump⟩ :=
    Exec.maskedFields_increments hparse hexec hc
  obtain rfl := Option.some.inj (hx'.symm.trans hx)
  obtain ⟨hcovers', hcells', hbelow', hnext⟩ :=
    hcovers.sharedArm hbelow hcells hincrements hdecrement
  exact ⟨kept, middle, final, hkept, hincrements, hdecrement, hcovers', hcells', hbelow', hnext,
    hreads, hjump⟩

/-- A run of the fast arm `(let u := oproj[i] x; dec u)*; jmp j x c` of the `isShared` switch
(`releasedFields`) in the counted model, when no `u` has the name of `x` or of `c`, reaches the
jump: `x` and `c` hold values `token` and `flag` in `state`, the locals other than the `u` are
those of `state`, and the run continues with the body of `j` with its parameters bound to `token`
and `flag`. -/
theorem Exec.releasedFields_jump {primitives : Primitives} {joins : JoinEnv} {j x c : FVarId} :
    ∀ {fuel : Nat} {code : Code .impure} {pairs : List (FVarId × Nat)} {state : Runtime.State}
      {result : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)},
      releasedFields j x c fuel code = some pairs →
      Exec (Runtime.model primitives.withConcreteReferenceEffects) joins state code result →
      (∀ p ∈ pairs, p.1.name ≠ x.name ∧ p.1.name ≠ c.name) →
      ∃ (atJump : Runtime.State) (token flag : Value),
        state.read x = some token ∧ state.read c = some flag ∧
        (∀ y : FVarId, (∀ p ∈ pairs, p.1.name ≠ y.name) → atJump.read y = state.read y) ∧
        ∃ decl atEntry, joins j = some decl ∧
          bindParams (Runtime.model primitives.withConcreteReferenceEffects) decl.params.toList
            [token, flag] atJump = some atEntry ∧
          Exec (Runtime.model primitives.withConcreteReferenceEffects) joins atEntry decl.value
            result
  | 0, _, _, _, _, hparse, _, _ => by simp [releasedFields] at hparse
  | fuel + 1, _, _, state, _, hparse, hexec, hnames => by
    rcases releasedFields_succ_eq_some hparse with
      ⟨decl, i, next, pairs', rfl, hvalue, hrest, rfl⟩ | ⟨args, rfl, hargs, rfl⟩
    · obtain ⟨_, _, heval, hnext⟩ := (Exec.let_iff _ _ _ _ _ _).mp hexec
      rw [hvalue] at heval
      obtain ⟨_, _, hprojection⟩ := (EvalLet.objectProjection_iff _ _ _ _ _ _ _).mp heval
      cases hprojection with
      | constructor _ _ _ =>
        obtain ⟨_, _, _, hdec, hnext'⟩ := (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).mp hnext
        change ReferenceDecrement _ 1 true false none (state.write decl.fvarId _) _ at hdec
        have hux : x.name ≠ decl.fvarId.name := (hnames _ List.mem_cons_self).1.symm
        have huc : c.name ≠ decl.fvarId.name := (hnames _ List.mem_cons_self).2.symm
        obtain ⟨atJump, token, flag, hx, hc, hreads, hjump⟩ :=
          Exec.releasedFields_jump hrest hnext' (fun p hp => hnames p (List.mem_cons_of_mem _ hp))
        refine ⟨atJump, token, flag, ?_, ?_, fun y hy => ?_, hjump⟩
        · exact (State.read_write_of_name_ne state decl.fvarId x _ hux).symm.trans
            ((hdec.preserves_read x).symm.trans hx)
        · exact (State.read_write_of_name_ne state decl.fvarId c _ huc).symm.trans
            ((hdec.preserves_read c).symm.trans hc)
        · rw [hreads y (fun p hp => hy p (List.mem_cons_of_mem _ hp)), hdec.preserves_read y]
          exact State.read_write_of_name_ne _ _ _ _ (hy _ List.mem_cons_self).symm
    · obtain ⟨_, _, _, hjoin, hevals, hbind, hbody⟩ := (Exec.jump_iff _ _ _ _ _ _).mp hexec
      rw [hargs] at hevals
      cases hevals with
      | cons hfirst hevals =>
        cases hevals with
        | cons hsecond hnil =>
          cases hnil
          cases hfirst with
          | fvar hfirst =>
            cases hsecond with
            | fvar hsecond =>
              exact ⟨state, _, _, hfirst, hsecond, fun _ _ => rfl, _, _, hjoin, hbind, hbody⟩

/-- A run of the `isShared` switch `let c := isShared x; cases c` that `resetSwitchOf?` reads off
the continuation of the join point `decl`, in the counted model with `decl` among the join
points, from a state in which `x` holds the token `.heap cell` of the object `object`: `c` and `x`
have different names, and the run is the run of the fast arm (an exclusive `object`) or of the
slow arm (a shared `object`) from the state with `c` holding the flag
`object.header.references.sharedFlag`. -/
theorem Exec.resetSwitch_arm {primitives : Primitives} {joins : JoinEnv} {fuel : Nat}
    {decl : FunDecl .impure} {next : Code .impure} {sw : ResetSwitch} {state : Runtime.State}
    {result : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)} {cell : Address}
    {object : HeapObject}
    (hswitch : resetSwitchOf? fuel decl next = some sw)
    (hexec : Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl) state
      next result)
    (hx : state.read sw.origin = some (.heap cell)) (hlookup : state.heap cell = some object) :
    ∃ fast slow : Code .impure,
      releasedFields decl.fvarId sw.origin sw.check fuel fast = some sw.released ∧
      maskedFields decl.fvarId sw.origin sw.check fuel slow = some sw.masked ∧
      sw.check.name ≠ sw.origin.name ∧
      Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl)
        (state.write sw.check (.scalar (.uint8 object.header.references.sharedFlag)))
        (if object.header.references.isExclusive then fast else slow) result := by
  obtain ⟨_, _, letDecl, cases, fast, slow, -, rfl, hcheck, hvalue, hdiscr, hne, hfast, hslow,
    hreleased, hmasked, -, -⟩ := resetSwitchOf?_eq_some hswitch
  obtain ⟨_, _, heval, hnext⟩ := (Exec.let_iff _ _ _ _ _ _).mp hexec
  rw [hvalue] at heval
  obtain ⟨_, hread, hshared⟩ := (EvalLet.isShared_iff _ _ _ _ _ _).mp heval
  obtain rfl := Option.some.inj (hread.symm.trans hx)
  cases hshared with
  | heap hlookup' =>
    obtain rfl := Option.some.inj (hlookup.symm.trans hlookup')
    obtain ⟨_, _, _, hdiscrRead, htag, hselect, hbody⟩ := (Exec.cases_iff _ _ _ _ _).mp hnext
    rw [hdiscr, hcheck] at hdiscrRead
    rw [hcheck] at hbody
    change (state.write sw.check _).read sw.check = some _ at hdiscrRead
    simp only [State.read, State.write, ↓reduceIte] at hdiscrRead
    obtain rfl := Option.some.inj hdiscrRead
    simp only [Runtime.model, Runtime.Value.readTag?_uint8] at htag
    obtain rfl := Option.some.inj htag
    refine ⟨fast, slow, hreleased, hmasked, fun hname => hne (congrArg FVarId.mk hname), ?_⟩
    cases hexclusive : object.header.references.isExclusive
    · have hflag : object.header.references.sharedFlag = 1 := by
        simp [RefCount.sharedFlag, hexclusive]
      rw [hflag] at hselect
      obtain rfl := Option.some.inj (hselect.symm.trans hslow)
      exact hbody
    · have hflag : object.header.references.sharedFlag = 0 := by
        simp [RefCount.sharedFlag, hexclusive]
      rw [hflag] at hselect
      obtain rfl := Option.some.inj (hselect.symm.trans hfast)
      exact hbody

/-- The jump agreement of the two arms of the `isShared` switch that `resetSwitchOf?` reads off
the continuation of the join point `decl`, in the counted model with `decl` among the join
points, from a state in which `x` holds the token `.heap cell` of the object `object`, when no
`u` of the fast arm has the name of `x` or of `c`. Both arms jump to `decl`: with its parameters
`t f` bound to `.heap cell` and `0` (`jmp j x c`, an exclusive `object`) or to `◾` and `1`
(`jmp j ◾ c`, a shared `object`), from a state whose locals other than `c` and the `u` are those
of `state`. -/
theorem Exec.resetSwitch_jump {primitives : Primitives} {joins : JoinEnv} {fuel : Nat}
    {decl : FunDecl .impure} {next : Code .impure} {sw : ResetSwitch} {state : Runtime.State}
    {result : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)} {cell : Address}
    {object : HeapObject}
    (hswitch : resetSwitchOf? fuel decl next = some sw)
    (hexec : Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl) state
      next result)
    (hnames : ∀ p ∈ sw.released, p.1.name ≠ sw.origin.name ∧ p.1.name ≠ sw.check.name)
    (hx : state.read sw.origin = some (.heap cell)) (hlookup : state.heap cell = some object) :
    ∃ atJump atEntry : Runtime.State,
      bindParams (Runtime.model primitives.withConcreteReferenceEffects) decl.params.toList
        (if object.header.references.isExclusive then [.heap cell, .scalar (.uint8 0)]
          else [.erased, .scalar (.uint8 1)]) atJump = some atEntry ∧
      Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl) atEntry
        decl.value result ∧
      ∀ y : FVarId, y.name ≠ sw.check.name → (∀ p ∈ sw.released, p.1.name ≠ y.name) →
        atJump.read y = state.read y := by
  obtain ⟨fast, slow, hreleased, hmasked, hne, hbody⟩ :=
    Exec.resetSwitch_arm hswitch hexec hx hlookup
  have hjoin : (joins.insert decl) decl.fvarId = some decl := by simp [JoinEnv.insert]
  have hc : (state.write sw.check (.scalar (.uint8 object.header.references.sharedFlag))).read
      sw.check = some (.scalar (.uint8 object.header.references.sharedFlag)) := by
    simp [State.read, State.write]
  have hxc := State.read_write_of_name_ne state sw.check sw.origin
    (.scalar (.uint8 object.header.references.sharedFlag)) hne.symm
  cases hexclusive : object.header.references.isExclusive
  · have hflag : object.header.references.sharedFlag = 1 := by
      simp [RefCount.sharedFlag, hexclusive]
    rw [hexclusive] at hbody
    obtain ⟨_, _, final, _, -, -, -, -, hreads, decl', atEntry, hjoin', hbind, hbody'⟩ :=
      Exec.maskedFields_increments hmasked hbody hc
    obtain rfl := Option.some.inj (hjoin'.symm.trans hjoin)
    rw [hflag] at hbind
    exact ⟨final, atEntry, hbind, hbody', fun y hyc _ =>
      (hreads y).trans (State.read_write_of_name_ne _ _ _ _ hyc)⟩
  · have hflag : object.header.references.sharedFlag = 0 := by
      simp [RefCount.sharedFlag, hexclusive]
    rw [hexclusive] at hbody
    obtain ⟨atJump, token, flag, htoken, hflag', hreads, decl', atEntry, hjoin', hbind, hbody'⟩ :=
      Exec.releasedFields_jump hreleased hbody hnames
    obtain rfl := Option.some.inj (hjoin'.symm.trans hjoin)
    obtain rfl := Option.some.inj (htoken.symm.trans (hxc.trans hx))
    obtain rfl := Option.some.inj (hflag'.symm.trans hc)
    rw [hflag] at hbind
    exact ⟨atJump, atEntry, hbind, hbody', fun y hyc hy =>
      (hreads y hy).trans (State.read_write_of_name_ne _ _ _ _ hyc)⟩

/-- The exclusive arm of the `isShared` switch that `resetSwitchOf?` reads off the continuation
of the join point `decl`, in the counted model with `decl` among the join points, from a state
in which `x` holds the token `.heap cell` of a cell with count 1, below `next` and outside the
reuse cells `cells` (which the other roots `roots` own), whose object fields `objectFields` are
`dropped ++ kept` up to order, where `dropped` are the fields at the indices of the fast arm,
when no `u` of the fast arm has the name of `x` or of `c`. The run jumps to `decl` with its
parameters bound to `.heap cell` and `0`, from the state after the decrements of `dropped` (with
other locals) that `State.CoversExcept.exclusiveArm` describes, whose locals other than `c` and
the `u` are those of `state`. A `stuck` or uncounted object is excluded: `hexclusive` asks for the
count `.singleThreaded 1`. -/
theorem Exec.resetSwitch_exclusive {primitives : Primitives} {joins : JoinEnv} {fuel : Nat}
    {decl : FunDecl .impure} {next : Code .impure} {sw : ResetSwitch} {state : Runtime.State}
    {result : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)}
    {cells : List Address} {roots kept dropped : List Value}
    {cell : Address} {object : HeapObject} {objectFields : List Value}
    {usizeFields : List UInt64} {scalarBytes : List UInt8}
    (hswitch : resetSwitchOf? fuel decl next = some sw)
    (hexec : Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl) state
      next result)
    (hnames : ∀ p ∈ sw.released, p.1.name ≠ sw.origin.name ∧ p.1.name ≠ sw.check.name)
    (hx : state.read sw.origin = some (.heap cell))
    (hcovers : state.CoversExcept cells (.heap cell :: roots) [])
    (hbelow : state.HeapBelowNext) (hcells : state.CellsOwnedBy cells roots)
    (hlookup : state.heap cell = some object)
    (hpayload : object.payload = .constructor objectFields usizeFields scalarBytes)
    (hexclusive : object.header.references = .singleThreaded 1)
    (hdropped : sw.released.map (fun p => objectFields[p.2]?) = dropped.map some)
    (hfields : objectFields.Perm (dropped ++ kept)) (hfresh : cell ∉ cells) :
    ∃ atJump : Runtime.State, Decrements dropped state { atJump with locals := state.locals } ∧
      atJump.CoversExcept (cell :: cells) (kept ++ .heap cell :: roots) [] ∧
      atJump.CellsOwnedBy (cell :: cells) (kept ++ .heap cell :: roots) ∧
      atJump.heap cell = some object ∧ atJump.HeapBelowNext ∧ atJump.next = state.next ∧
      (∀ y : FVarId, y.name ≠ sw.check.name → (∀ p ∈ sw.released, p.1.name ≠ y.name) →
        atJump.read y = state.read y) ∧
      ∃ atEntry : Runtime.State,
        bindParams (Runtime.model primitives.withConcreteReferenceEffects) decl.params.toList
          [.heap cell, .scalar (.uint8 0)] atJump =
          some atEntry ∧
        Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl) atEntry
          decl.value result := by
  obtain ⟨fast, _, hreleased, -, hne, hbody⟩ := Exec.resetSwitch_arm hswitch hexec hx hlookup
  have hexclusive' : object.header.references.isExclusive = true := by rw [hexclusive]; rfl
  have hflag : object.header.references.sharedFlag = 0 := by
    simp [RefCount.sharedFlag, hexclusive']
  rw [hexclusive', hflag] at hbody
  have hjoin : (joins.insert decl) decl.fvarId = some decl := by simp [JoinEnv.insert]
  have hc : (state.write sw.check (.scalar (.uint8 0))).read sw.check =
      some (.scalar (.uint8 0)) := by
    simp [State.read, State.write]
  obtain ⟨atJump, hdecrements, hcovers', hcells', hlookup', hbelow', hnext, hreads, decl', atEntry,
    hjoin', hbind, hbody'⟩ :=
    Exec.exclusiveArm hreleased hbody hnames
      ((State.read_write_of_name_ne _ _ _ _ hne.symm).trans hx) hc hcovers hbelow hcells hlookup
      hpayload hexclusive hdropped hfields hfresh
  obtain rfl := Option.some.inj (hjoin'.symm.trans hjoin)
  exact ⟨atJump, hdecrements.withLocals state.locals, hcovers', hcells', hlookup', hbelow', hnext,
    fun y hyc hy => (hreads y hy).trans (State.read_write_of_name_ne _ _ _ _ hyc), atEntry,
    hbind, hbody'⟩

/-- The shared arm of the `isShared` switch that `resetSwitchOf?` reads off the continuation of
the join point `decl`, in the counted model with `decl` among the join points, from a state in
which `x` holds the token `.heap cell` of a shared object and which covers `.heap cell :: roots`
with the reuse cells `cells` owned by `roots`, when no `z` of the slow arm has the name of `c`.
A shared object is one whose count is not exclusive, `stuck` and `uncounted` included: they are
accepted, and the coverings bound only objects with a counted count (`count?`).
The run is the increments of the values `kept` of the `z` and the decrement of `.heap cell` (with
other locals), and jumps to `decl` with its parameters bound to `◾` and `1`, from the state that
`State.CoversExcept.sharedArm` describes, whose locals other than `c` are those of `state`. -/
theorem Exec.resetSwitch_shared {primitives : Primitives} {joins : JoinEnv} {fuel : Nat}
    {decl : FunDecl .impure} {next : Code .impure} {sw : ResetSwitch} {state : Runtime.State}
    {result : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)}
    {cells : List Address} {roots : List Value} {cell : Address}
    {object : HeapObject}
    (hswitch : resetSwitchOf? fuel decl next = some sw)
    (hexec : Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl) state
      next result)
    (hmasked : ∀ z ∈ sw.masked, z.name ≠ sw.check.name)
    (hx : state.read sw.origin = some (.heap cell))
    (hcovers : state.CoversExcept cells (.heap cell :: roots) [])
    (hbelow : state.HeapBelowNext) (hcells : state.CellsOwnedBy cells roots)
    (hlookup : state.heap cell = some object)
    (hshared : object.header.references.isExclusive = false) :
    ∃ (kept : List Value) (middle final : Runtime.State),
      sw.masked.map state.read = kept.map some ∧
      Increments kept state { middle with locals := state.locals } ∧
      ReferenceDecrement (.heap cell) 1 true false none { middle with locals := state.locals }
        { final with locals := state.locals } ∧
      final.CoversExcept cells (kept ++ roots) [] ∧ final.CellsOwnedBy cells (kept ++ roots) ∧
      final.HeapBelowNext ∧ final.next = state.next ∧
      (∀ y : FVarId, y.name ≠ sw.check.name → final.read y = state.read y) ∧
      ∃ atEntry : Runtime.State,
        bindParams (Runtime.model primitives.withConcreteReferenceEffects) decl.params.toList
          [.erased, .scalar (.uint8 1)] final = some atEntry ∧
        Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl) atEntry
          decl.value result := by
  obtain ⟨_, slow, -, hparse, hne, hbody⟩ := Exec.resetSwitch_arm hswitch hexec hx hlookup
  have hflag : object.header.references.sharedFlag = 1 := by
    simp [RefCount.sharedFlag, hshared]
  rw [hshared, hflag] at hbody
  have hjoin : (joins.insert decl) decl.fvarId = some decl := by simp [JoinEnv.insert]
  have hc : (state.write sw.check (.scalar (.uint8 1))).read sw.check =
      some (.scalar (.uint8 1)) := by
    simp [State.read, State.write]
  obtain ⟨kept, middle, final, hkept, hincrements, hdecrement, hcovers', hcells', hbelow', hnext,
    hreads, decl', atEntry, hjoin', hbind, hbody'⟩ :=
    Exec.sharedArm hparse hbody ((State.read_write_of_name_ne _ _ _ _ hne.symm).trans hx) hc
      hcovers hbelow hcells
  obtain rfl := Option.some.inj (hjoin'.symm.trans hjoin)
  refine ⟨kept, middle, final, ?_, hincrements.withLocals state.locals,
    hdecrement.withLocals state.locals, hcovers', hcells', hbelow', hnext,
    fun y hyc => (hreads y).trans (State.read_write_of_name_ne _ _ _ _ hyc), atEntry, hbind,
    hbody'⟩
  rw [← hkept]
  exact List.map_congr_left fun z hz => (State.read_write_of_name_ne _ _ _ _ (hmasked z hz)).symm

end CertiLean

namespace CertiLean.Runtime

/-- The state after `Increments` is a `State.CountErasure` of the state before. -/
theorem Increments.countErasure {values : List Value} {state final : State}
    (hincrements : Increments values state final) : final.CountErasure state := by
  induction hincrements with
  | nil => exact .refl _
  | cons hfirst _ ih => exact ih.trans hfirst.countErasure

/-- The state after `Decrements` is a `State.CountErasure` of the state before. -/
theorem Decrements.countErasure {values : List Value} {state final : State}
    (hdecrements : Decrements values state final) : final.CountErasure state := by
  induction hdecrements with
  | nil => exact .refl _
  | cons hfirst _ ih => exact ih.trans hfirst.countErasure

/-- `State.CellsOwnedBy` holds for no reuse cells. -/
theorem State.cellsOwnedBy_nil (state : State) (roots : List Value) :
    state.CellsOwnedBy [] roots :=
  fun _ hmem => nomatch hmem

/-- `State.CellsOwnedBy` holds when each reuse cell holds an object with count 1 and its token
is among the roots. -/
theorem State.CellsOwnedBy.of_exclusive {state : State} {cells : List Address}
    {roots : List Value}
    (hcells : ∀ cell ∈ cells, ∃ object, state.heap cell = some object ∧
      object.header.references = .singleThreaded 1 ∧ Value.heap cell ∈ roots) :
    state.CellsOwnedBy cells roots := fun cell hmem => by
  obtain ⟨object, hlookup, hreferences, hroot⟩ := hcells cell hmem
  refine ⟨object, hlookup, fun count hcount => ?_⟩
  rw [hreferences] at hcount
  cases hcount
  exact ownedAddressCount_pos_of_mem hroot

/-- Under `State.HeapBelowNext`, `next` is not a reuse cell of `State.CellsOwnedBy`. -/
theorem State.CellsOwnedBy.next_not_mem {state : State} {cells : List Address}
    {roots : List Value} (hcells : state.CellsOwnedBy cells roots)
    (hbelow : state.HeapBelowNext) : state.next ∉ cells := fun hmem => by
  obtain ⟨object, hlookup, _⟩ := hcells _ hmem
  exact Nat.lt_irrefl _ (hbelow _ _ hlookup)

end CertiLean.Runtime

namespace CertiLean.Source.Ownership.Invariant

open CertiLean.Runtime

/-- Under `State.HeapBelowNext`, values whose objects are present own no reference to `next`. -/
theorem ownedAddressCount_next_eq_zero {state : Runtime.State} {values : List Runtime.Value}
    (hbelow : state.HeapBelowNext)
    (hlive : ∀ address, Runtime.Value.heap address ∈ values → (state.heap address).isSome) :
    ownedAddressCount state.next values = 0 := by
  refine ownedAddressCount_eq_zero fun hmem => ?_
  obtain ⟨object, hlookup⟩ := Option.isSome_iff_exists.mp (hlive _ hmem)
  exact Nat.lt_irrefl _ (hbelow _ _ hlookup)

/-- No heap edge into `next`: when `state` has `ChildrenPresent` and `State.HeapBelowNext`, a
state `final` with the same `next` whose objects are those of `state` up to counts
(`State.CountErasure`) has no edge into `next` from outside any `cells`. -/
theorem heapOwnedCountExcept_next_eq_zero {state final : Runtime.State}
    (hchildren : ChildrenPresent state) (hbelow : state.HeapBelowNext)
    (herasure : final.CountErasure state) (hnext : final.next = state.next)
    (cells : List Address) : final.heapOwnedCountExcept cells final.next = 0 := by
  unfold Runtime.State.heapOwnedCountExcept
  rw [hnext]
  suffices h : ∀ bound, final.heap.ownedCountUpToExcept cells bound state.next = 0 from h _
  intro bound
  induction bound with
  | zero => rfl
  | succ bound ih =>
    simp only [Heap.ownedCountUpToExcept, ih, Nat.zero_add]
    split
    · rfl
    · unfold Heap.ownedContribution
      split
      · rfl
      · rename_i object hlookup
        obtain ⟨references, hlookup'⟩ := herasure.objects _ _ hlookup
        obtain ⟨children, hchildren', hpresent⟩ := hchildren _ _ hlookup'
        unfold HeapObject.synchronousOwnedCount
        have hpayload : (object.withReferences references).payload = object.payload := rfl
        rw [← hpayload, hchildren']
        refine ownedAddressCount_next_eq_zero hbelow fun address hmem => ?_
        exact hpresent _ hmem

/-- The slow arms of the `isShared` switch and of the reuse switch, with the side conditions of
`State.CoversExcept.reuseOutcome_slow` discharged. From a state with `ChildrenPresent` and
`State.HeapBelowNext` that covers `.heap cell :: roots` with the reuse cells `cells` owned by
`roots`, whose values `kept ++ roots` point to present objects: after the increments of `kept`,
the decrement of `.heap cell` and the allocation of `info` with the object fields `args`
(`kept ++ stored` up to order, with `stored ++ rest` the roots up to order), the state is a
`State.ReuseOutcome` for the new cell. -/
theorem sharedArm_reuseOutcome {state middle final : Runtime.State} {cells : List Address}
    {roots kept stored rest args : List Runtime.Value} {cell : Address}
    {info : Lean.Compiler.LCNF.CtorInfo}
    (hcovers : state.CoversExcept cells (.heap cell :: roots) [])
    (hbelow : state.HeapBelowNext) (hcells : state.CellsOwnedBy cells roots)
    (hchildren : ChildrenPresent state)
    (hlive : ∀ address, Runtime.Value.heap address ∈ kept ++ roots →
      (state.heap address).isSome)
    (hincrements : Increments kept state middle)
    (hdecrement : ReferenceDecrement (.heap cell) 1 true false none middle final)
    (hroots : roots.Perm (stored ++ rest)) (hargs : args.Perm (kept ++ stored)) :
    (final.allocateConstructor info args).1.ReuseOutcome cells args rest final.next := by
  obtain ⟨hcovers', -, -, hnext⟩ := hcovers.sharedArm hbelow hcells hincrements hdecrement
  have hperm : (args ++ rest).Perm (kept ++ roots) := by
    refine (hargs.append_right rest).trans ?_
    rw [List.append_assoc]
    exact hroots.symm.append_left kept
  refine hcovers'.reuseOutcome_slow hroots hargs ?_ ?_
    (heapOwnedCountExcept_next_eq_zero hchildren hbelow
      (hdecrement.countErasure.trans hincrements.countErasure) hnext cells)
  · rw [hnext]
    exact hcells.next_not_mem hbelow
  · rw [hnext]
    exact ownedAddressCount_next_eq_zero hbelow fun address hmem =>
      hlive address (hperm.mem_iff.mp hmem)

/-! ### Runs whose `isShared` arms differ

The logical run (`ghostRC`) keeps the counts of the logical objects, so its `isShared` may take
the other arm than the counted one. Then one run reuses the cell `cell` and the other allocates
at `next`, and the result of the reuse is `.heap cell` in one state and `.heap next` in the
other. -/

/-- Under `Rel` and `State.HeapBelowNext` of the counted state, a counted object at `cell` is not
at the next address of either state. -/
theorem Rel.reuseCell_ne_next {logical counted : Runtime.State} {cell : Address}
    {object : HeapObject} (hrel : Rel logical counted) (hbelow : counted.HeapBelowNext)
    (hlookup : counted.heap cell = some object) :
    cell ≠ counted.next ∧ cell ≠ logical.next := by
  have hlt := hbelow _ _ hlookup
  exact ⟨Nat.ne_of_lt hlt, hrel.next ▸ Nat.ne_of_lt hlt⟩

/-- States that bind a variable to different values are not `Rel`-related. -/
theorem Rel.not_write_of_ne {logical counted : Runtime.State} {r : Lean.FVarId}
    {logicalValue countedValue : Runtime.Value} (hne : logicalValue ≠ countedValue) :
    ¬ Rel (logical.write r logicalValue) (counted.write r countedValue) := fun hrel => by
  have h := hrel.read r
  change (counted.write r countedValue).locals r = (logical.write r logicalValue).locals r at h
  simp only [Runtime.State.write, ↓reduceIte] at h
  exact hne (Option.some.inj h).symm

/-- The two-arm case: from `Rel logical counted` with a counted object at `cell` below `next`,
no states in which the result `r` of the reuse is `.heap cell` on one side and the fresh
`.heap next` on the other are `Rel`-related, in either direction. A relation for these runs has to
rename `cell` and `next`. -/
theorem Rel.not_reuse_allocation {logical counted : Runtime.State} {cell : Address}
    {object : HeapObject} (hrel : Rel logical counted) (hbelow : counted.HeapBelowNext)
    (hlookup : counted.heap cell = some object) (logical' counted' : Runtime.State)
    (r : Lean.FVarId) :
    ¬ Rel (logical'.write r (.heap cell)) (counted'.write r (.heap counted.next)) ∧
      ¬ Rel (logical'.write r (.heap logical.next)) (counted'.write r (.heap cell)) := by
  obtain ⟨hcounted, hlogical⟩ := hrel.reuseCell_ne_next hbelow hlookup
  exact ⟨Rel.not_write_of_ne fun h => hcounted (Runtime.Value.heap.inj h),
    Rel.not_write_of_ne fun h => hlogical (Runtime.Value.heap.inj h).symm⟩

end CertiLean.Source.Ownership.Invariant

/-! ### Address renaming

The relation that the two-arm case needs relates logical and counted states up to a renaming of
heap addresses. -/

namespace CertiLean.Runtime

/-- The value with its heap address renamed by `rename`; tagged and scalar values are unchanged. -/
def Value.rename (rename : Address → Address) : Value → Value
  | .heap address => .heap (rename address)
  | value => value

/-- The task state with its address and values renamed by `rename`. -/
def TaskState.rename (rename : Address → Address) : TaskState → TaskState
  | .queued closureValue => .queued (closureValue.rename rename)
  | .waiting dependency closureValue => .waiting (rename dependency) (closureValue.rename rename)
  | .finished value => .finished (value.rename rename)
  | taskState => taskState

/-- The payload with its addresses and values renamed by `rename`. -/
def Payload.rename (rename : Address → Address) : Payload → Payload
  | .constructor objectFields usizeFields scalarBytes =>
    .constructor (objectFields.map (Value.rename rename)) usizeFields scalarBytes
  | .promise address => .promise (rename address)
  | .closure function arity fixedArgs =>
    .closure function arity (fixedArgs.map (Value.rename rename))
  | .array size capacity elements => .array size capacity (elements.map (Value.rename rename))
  | .thunk value thunkClosure =>
    .thunk (value.map (Value.rename rename)) (thunkClosure.map (Value.rename rename))
  | .task taskState => .task (taskState.rename rename)
  | .ref value => .ref (value.map (Value.rename rename))
  | payload => payload

/-- The object with its payload renamed by `rename`; the header is unchanged. -/
def HeapObject.rename (rename : Address → Address) (object : HeapObject) : HeapObject :=
  { object with payload := object.payload.rename rename }

/-- Renaming by the identity leaves every value unchanged. -/
@[simp] theorem Value.rename_id : Value.rename id = id :=
  funext fun value => by cases value <;> rfl

/-- Renaming by the identity leaves every task state unchanged. -/
@[simp] theorem TaskState.rename_id : TaskState.rename id = id :=
  funext fun state => by cases state <;> simp [TaskState.rename]

/-- Renaming by the identity leaves every payload unchanged. -/
@[simp] theorem Payload.rename_id : Payload.rename id = id :=
  funext fun payload => by cases payload <;> simp [Payload.rename]

/-- Renaming by the identity leaves every heap object unchanged. -/
@[simp] theorem HeapObject.rename_id : HeapObject.rename id = id :=
  funext fun object => by simp [HeapObject.rename]

end CertiLean.Runtime

namespace CertiLean.Source.Ownership.Invariant

open CertiLean.Runtime

/-- `Rel` up to the renaming `rename` of logical addresses to counted addresses: the counted
locals are the logical locals renamed; each counted object at `address` is, up to its count, the
renamed logical object at an address that `rename` sends to `address`; and the allocations
correspond, `rename (logical.next + k) = counted.next + k`. -/
structure RelRenamed (rename : Address → Address) (logical counted : Runtime.State) : Prop where
  locals : ∀ fvarId, counted.read fvarId = (logical.read fvarId).map (Runtime.Value.rename rename)
  objects : ∀ address object, counted.heap address = some object →
    ∃ source references, rename source = address ∧
      (logical.heap source).map (HeapObject.rename rename) = some (object.withReferences references)
  next : ∀ k, rename (logical.next + k) = counted.next + k

/-- `Rel` is `RelRenamed` for the identity renaming. -/
theorem Rel.relRenamed {logical counted : Runtime.State} (hrel : Rel logical counted) :
    RelRenamed id logical counted where
  locals fvarId := by simpa using hrel.read fvarId
  objects address object hlookup := by
    obtain ⟨references, hlogical⟩ := hrel.erasure.objects address object hlookup
    exact ⟨address, references, rfl, by simp [hlogical]⟩
  next k := by simp [hrel.next]

/-- The two-arm case with the logical reuse of `cell` and the counted allocation at `next`: when
`cell ≠ next` and a variable `y` other than the result `r` reads `.heap cell` in both states, no
renaming relates the states after the write of `r`. -/
theorem RelRenamed.not_shared_reuse {rename : Address → Address} {logical' counted' : Runtime.State}
    {cell next : Address} {r y : Lean.FVarId} (hne : cell ≠ next) (hname : y.name ≠ r.name)
    (hlogical : logical'.read y = some (.heap cell))
    (hcounted : counted'.read y = some (.heap cell)) :
    ¬ RelRenamed rename (logical'.write r (.heap cell)) (counted'.write r (.heap next)) := by
  intro hrel
  have hresult := hrel.locals r
  have hother := hrel.locals y
  simp only [Runtime.State.read, Runtime.State.write, ↓reduceIte, hname, Option.map_some,
    Runtime.Value.rename, Option.some.injEq, Runtime.Value.heap.injEq] at hresult hother
  change counted'.locals y = some (.heap cell) at hcounted
  change logical'.locals y = some (.heap cell) at hlogical
  rw [hcounted, hlogical] at hother
  simp only [Option.map_some, Runtime.Value.rename, Option.some.injEq,
    Runtime.Value.heap.injEq] at hother
  exact hne (hother.trans hresult.symm)

end CertiLean.Source.Ownership.Invariant

/-! ### The name conditions from the checker

`resetSwitch` accepts a switch only with `ResetSwitch.namesFresh`, which gives the name conditions
that `Exec.resetSwitch_jump`, `Exec.resetSwitch_exclusive` and `Exec.resetSwitch_shared` take. -/

namespace CertiLean.Source.Ownership

open Lean Lean.Compiler.LCNF

/-- An accepted `resetSwitch` has `ResetSwitch.namesFresh`. -/
theorem resetSwitch_namesFresh {ctx : Ctx} {state : State} {target : FVarId} {join : Join}
    {sw : ResetSwitch} {out : Out} (h : resetSwitch ctx state target join sw = .ok out) :
    sw.namesFresh state = true := by
  unfold resetSwitch at h
  cases hfresh : sw.namesFresh state
  · simp only [hfresh, require] at h
    cases h
  · rfl

/-- `ResetSwitch.namesFresh`: the name of every variable `u` of the fast arm differs from those
of `x` and `c` and `u` is not a variable of `state`, and the name of every variable `z` of the
slow arm differs from that of `c`. -/
theorem ResetSwitch.namesFresh_spec {sw : ResetSwitch} {state : State}
    (h : sw.namesFresh state = true) :
    (∀ p ∈ sw.released, p.1.name ≠ sw.origin.name ∧ p.1.name ≠ sw.check.name ∧
      State.get? state p.1 = none) ∧
    ∀ z ∈ sw.masked, z.name ≠ sw.check.name := by
  simp only [ResetSwitch.namesFresh, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq,
    Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨hreleased, hmasked⟩, -⟩, -⟩ := h
  refine ⟨fun p hp => ?_, fun z hz hname => hmasked z hz (congrArg FVarId.mk hname)⟩
  obtain ⟨⟨hx, hc⟩, hnone⟩ := hreleased p hp
  exact ⟨fun hname => hx (congrArg FVarId.mk hname), fun hname => hc (congrArg FVarId.mk hname),
    hnone⟩

/-- `ResetSwitch.namesFresh` for the slow arm: every variable `z` of the slow arm differs from
`x`, and `c` is not a variable of `state`. -/
theorem ResetSwitch.namesFresh_slow {sw : ResetSwitch} {state : State}
    (h : sw.namesFresh state = true) :
    (∀ z ∈ sw.masked, z ≠ sw.origin) ∧ State.get? state sw.check = none := by
  simp only [ResetSwitch.namesFresh, Bool.and_eq_true, List.all_eq_true, bne_iff_ne,
    Option.isNone_iff_eq_none] at h
  exact ⟨h.1.2, h.2⟩

/-- Under `ResetSwitch.namesFresh`, no variable `u` of the fast arm has the name of a variable
`y` of `state`. -/
theorem ResetSwitch.released_name_ne {sw : ResetSwitch} {state : State}
    (h : sw.namesFresh state = true) {y : FVarId} (hy : (State.get? state y).isSome) :
    ∀ p ∈ sw.released, p.1.name ≠ y.name := fun p hp hname => by
  have hnone := ((ResetSwitch.namesFresh_spec h).1 p hp).2.2
  have hpy : p.1 = y := congrArg FVarId.mk hname
  rw [hpy] at hnone
  rw [hnone] at hy
  cases hy

end CertiLean.Source.Ownership

namespace CertiLean

open Lean Lean.Compiler.LCNF Source.Ownership CertiLean.Runtime

/-- `Exec.resetSwitch_jump` for a switch that `resetSwitch` accepts in a checker state `checked`:
the name conditions come from the check (`ResetSwitch.released_name_ne` discharges the condition
on the read variables `y` of `checked`). -/
theorem Exec.resetSwitch_jump_of_check {primitives : Primitives} {joins : JoinEnv}
    {fuel : Nat} {decl : FunDecl .impure} {next : Code .impure} {sw : ResetSwitch}
    {state : Runtime.State}
    {result : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)} {cell : Address}
    {object : HeapObject}
    {ctx : Ctx} {checked : Source.Ownership.State} {target : FVarId} {join : Join} {out : Out}
    (hswitch : resetSwitchOf? fuel decl next = some sw)
    (hexec : Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl) state
      next result)
    (hcheck : resetSwitch ctx checked target join sw = .ok out)
    (hx : state.read sw.origin = some (.heap cell)) (hlookup : state.heap cell = some object) :
    ∃ atJump atEntry : Runtime.State,
      bindParams (Runtime.model primitives.withConcreteReferenceEffects) decl.params.toList
        (if object.header.references.isExclusive then [.heap cell, .scalar (.uint8 0)]
          else [.erased, .scalar (.uint8 1)]) atJump = some atEntry ∧
      Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl) atEntry
        decl.value result ∧
      ∀ y : FVarId, y.name ≠ sw.check.name → (∀ p ∈ sw.released, p.1.name ≠ y.name) →
        atJump.read y = state.read y := by
  have hnames := ResetSwitch.namesFresh_spec (resetSwitch_namesFresh hcheck)
  exact Exec.resetSwitch_jump hswitch hexec
    (fun p hp => ⟨(hnames.1 p hp).1, (hnames.1 p hp).2.1⟩) hx hlookup

/-- `Exec.resetSwitch_exclusive` for a switch that `resetSwitch` accepts in a checker state
`checked`: the name conditions come from the check. A `stuck` or uncounted object is excluded
(`hexclusive`). -/
theorem Exec.resetSwitch_exclusive_of_check {primitives : Primitives} {joins : JoinEnv}
    {fuel : Nat} {decl : FunDecl .impure} {next : Code .impure} {sw : ResetSwitch}
    {state : Runtime.State}
    {result : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)}
    {cells : List Address} {roots kept dropped : List Value}
    {cell : Address} {object : HeapObject} {objectFields : List Value}
    {usizeFields : List UInt64} {scalarBytes : List UInt8}
    {ctx : Ctx} {checked : Source.Ownership.State} {target : FVarId} {join : Join} {out : Out}
    (hswitch : resetSwitchOf? fuel decl next = some sw)
    (hexec : Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl) state
      next result)
    (hcheck : resetSwitch ctx checked target join sw = .ok out)
    (hx : state.read sw.origin = some (.heap cell))
    (hcovers : state.CoversExcept cells (.heap cell :: roots) [])
    (hbelow : state.HeapBelowNext) (hcells : state.CellsOwnedBy cells roots)
    (hlookup : state.heap cell = some object)
    (hpayload : object.payload = .constructor objectFields usizeFields scalarBytes)
    (hexclusive : object.header.references = .singleThreaded 1)
    (hdropped : sw.released.map (fun p => objectFields[p.2]?) = dropped.map some)
    (hfields : objectFields.Perm (dropped ++ kept)) (hfresh : cell ∉ cells) :
    ∃ atJump : Runtime.State, Decrements dropped state { atJump with locals := state.locals } ∧
      atJump.CoversExcept (cell :: cells) (kept ++ .heap cell :: roots) [] ∧
      atJump.CellsOwnedBy (cell :: cells) (kept ++ .heap cell :: roots) ∧
      atJump.heap cell = some object ∧ atJump.HeapBelowNext ∧ atJump.next = state.next ∧
      (∀ y : FVarId, y.name ≠ sw.check.name → (∀ p ∈ sw.released, p.1.name ≠ y.name) →
        atJump.read y = state.read y) ∧
      ∃ atEntry : Runtime.State,
        bindParams (Runtime.model primitives.withConcreteReferenceEffects) decl.params.toList
          [.heap cell, .scalar (.uint8 0)] atJump =
          some atEntry ∧
        Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl) atEntry
          decl.value result := by
  have hnames := ResetSwitch.namesFresh_spec (resetSwitch_namesFresh hcheck)
  exact Exec.resetSwitch_exclusive hswitch hexec
    (fun p hp => ⟨(hnames.1 p hp).1, (hnames.1 p hp).2.1⟩) hx hcovers hbelow hcells hlookup
    hpayload hexclusive hdropped hfields hfresh

/-- `Exec.resetSwitch_shared` for a switch that `resetSwitch` accepts in a checker state
`checked`: the name conditions come from the check. A `stuck` or uncounted object is accepted, as
in `Exec.resetSwitch_shared`. -/
theorem Exec.resetSwitch_shared_of_check {primitives : Primitives} {joins : JoinEnv}
    {fuel : Nat} {decl : FunDecl .impure} {next : Code .impure} {sw : ResetSwitch}
    {state : Runtime.State}
    {result : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)}
    {cells : List Address} {roots : List Value} {cell : Address}
    {object : HeapObject}
    {ctx : Ctx} {checked : Source.Ownership.State} {target : FVarId} {join : Join} {out : Out}
    (hswitch : resetSwitchOf? fuel decl next = some sw)
    (hexec : Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl) state
      next result)
    (hcheck : resetSwitch ctx checked target join sw = .ok out)
    (hx : state.read sw.origin = some (.heap cell))
    (hcovers : state.CoversExcept cells (.heap cell :: roots) [])
    (hbelow : state.HeapBelowNext) (hcells : state.CellsOwnedBy cells roots)
    (hlookup : state.heap cell = some object)
    (hshared : object.header.references.isExclusive = false) :
    ∃ (kept : List Value) (middle final : Runtime.State),
      sw.masked.map state.read = kept.map some ∧
      Increments kept state { middle with locals := state.locals } ∧
      ReferenceDecrement (.heap cell) 1 true false none { middle with locals := state.locals }
        { final with locals := state.locals } ∧
      final.CoversExcept cells (kept ++ roots) [] ∧ final.CellsOwnedBy cells (kept ++ roots) ∧
      final.HeapBelowNext ∧ final.next = state.next ∧
      (∀ y : FVarId, y.name ≠ sw.check.name → final.read y = state.read y) ∧
      ∃ atEntry : Runtime.State,
        bindParams (Runtime.model primitives.withConcreteReferenceEffects) decl.params.toList
          [.erased, .scalar (.uint8 1)] final = some atEntry ∧
        Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl) atEntry
          decl.value result := by
  exact Exec.resetSwitch_shared hswitch hexec
    (ResetSwitch.namesFresh_spec (resetSwitch_namesFresh hcheck)).2 hx hcovers hbelow hcells
    hlookup hshared

end CertiLean
