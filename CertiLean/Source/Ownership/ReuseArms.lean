/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Source.Ownership.ReuseRun
import CertiLean.Source.Ownership.Values

/-!
# The two arms of the `isShared` switch in the logical and the counted run

The `isShared` switch `let c := isShared x; cases c` that `Source.Ownership.resetSwitchOf?` reads
off the continuation of a `resetjp` join point takes the fast arm in the counted run when the
object of `x` has count 1. The logical run keeps the counts of `ghostRC` frozen, so its counts
do not decide the arm.

* Checked ownership facts. `resetSwitch` requires one token on `x`
  (`resetSwitch_origin_tokens`). From `Holds`, when the counted object of `x` has count 1,
  `x` is its only owner: no other token of the checker state or of the frame points to it and no
  heap edge outside the reuse cells does (`Holds.sole_owner`).
  Two variables with tokens on the same object make the counted object shared, so the counted run
  takes the slow arm (`Holds.isExclusive_eq_false`).
* The logical model. `logicalModel` is `ghostRC (Runtime.model primitives)` with an `isShared`
  that answers `1` on every heap object (`Runtime.IsSharedLogical`). Every
  logical run of the switch is the slow arm (`Exec.resetSwitch_logical`), so the logical run
  never takes the fast arm.
* The two cases. When the counted object is shared, both runs take the slow arm and the states
  at the entry of the `resetjp` are `Rel`-related (`Exec.resetSwitch_lockstep`); the counted
  state there is the one after the increments of the masked variables and the decrement of `x`
  (`Increments`, `ReferenceDecrement`), so it retains the objects of the counted state before the
  switch (`Increments.retains`, `Decrements.retains`). When it has
  count 1, the counted run takes the fast arm and the states at the entry are related outside the
  names `t`, `f`, `c` and the projected `u` (`RelOutside`, `Exec.resetSwitch_mixed`), with
  `t f` bound to `.heap cell` and `0` in the counted state and to `◾` and `1` in the logical
  state. The `_of_check` forms take the name conditions from an accepted `resetSwitch`.
  `Exec.resetSwitch_lockstep_of_holds` takes the covering from `Holds` at every count that is not
  exclusive (`Holds.coversExcept_token`), with reuse cells that the tokens own
  (`State.CellsOwnedBy`). A shared count here includes `stuck` and `uncounted`, which are
  accepted: the coverings bound only counted counts.
* `State.CellsOwnedBy` beyond count 1: `Holds` bounds the counts only from below, so it does not
  give `State.CellsOwnedBy` by itself. A balanced state gives it at every count for cells with
  no heap edge and no queued decrement (`State.OwnershipBalanced.cellsOwnedBy`), and so does
  `Holds` once the surplus references count as tokens (`Holds.cellsOwnedBy_surplus`). `stuck`
  and uncounted cells are accepted with no bound.
* The slow arm of the checker in `Holds` (`Holds.resetSlow`): the counted increments of the
  masked projections and the decrement of `x` keep `Holds` for the checker state of the slow arm
  of `resetSwitch` (`maskedSlow`, `x` with no token, `c` known to be `1`), with no reuse cells and
  at every count of the cell of `x`. `Holds.resetSlow_of_check` takes the conditions on the checker
  state from an accepted `resetSwitch` (`resetSwitch_slow`, and `resetSwitch_slow_fields` with
  the field records of the masked variables): the state is the one in which the check accepts the
  jump of the slow arm. `Holds.resetSlow_site_of_check` adds `Holds` at the
  site of that jump, for the variables in the domain of the join point (`Holds.jump_fixed`). The
  binding of the parameters `t f` of the `resetjp` is not covered.
* No relation over all locals holds after mixed arms: the flag `f` reads `0` and `1`, and
  `RelRenamed.not_of_read_scalar_ne` excludes every renaming.
-/

namespace CertiLean.Runtime

/-- An exclusive count is the single-threaded count 1. -/
theorem RefCount.eq_of_isExclusive {references : RefCount}
    (h : references.isExclusive = true) : references = .singleThreaded 1 := by
  unfold RefCount.isExclusive at h
  split at h
  · rfl
  · cases h

/-- In a state that covers `.heap address :: roots`, an object at `address` with count 1 has no
other owner: `roots`, the heap edges of the objects outside `cells` and the worklist hold no
reference to it. A `stuck` or uncounted object is excluded (`hexclusive`). -/
theorem State.CoversExcept.sole_owner {state : State} {cells : List Address}
    {roots worklist : List Value} {address : Address} {object : HeapObject}
    (hcovers : state.CoversExcept cells (.heap address :: roots) worklist)
    (hlookup : state.heap address = some object)
    (hexclusive : object.header.references = .singleThreaded 1) :
    ownedAddressCount address roots = 0 ∧ state.heapOwnedCountExcept cells address = 0 ∧
      ownedAddressCount address worklist = 0 := by
  have h := hcovers address object 1 hlookup (by rw [hexclusive]; rfl)
  rw [ownedAddressCount_cons, Value.ownedAddressCount_heap_self] at h
  omega

/-- In a covering state, an object that the roots own twice is not exclusive. -/
theorem State.CoversExcept.isExclusive_eq_false {state : State} {cells : List Address}
    {roots worklist : List Value} {address : Address} {object : HeapObject}
    (hcovers : state.CoversExcept cells roots worklist)
    (hlookup : state.heap address = some object)
    (htwo : 2 ≤ ownedAddressCount address roots) :
    object.header.references.isExclusive = false := by
  cases hexclusive : object.header.references.isExclusive
  · rfl
  · have h := hcovers address object 1 hlookup
      (by rw [RefCount.eq_of_isExclusive hexclusive]; rfl)
    omega

/-- The `isShared` of the logical run: every heap object reads as shared, with flag `1`. -/
inductive IsSharedLogical : Value → State → State → Value → Prop where
  | heap {address : Address} {object : HeapObject} {state : State}
      (hlookup : state.heap address = some object) :
      IsSharedLogical (.heap address) state state (.scalar (.uint8 1))

/-- `State.CellsOwnedBy` from a balanced state, at every count: in a state balanced for `roots`
and `worklist` (`State.OwnershipBalanced`, where each counted count equals its owners), the counted
count of each reuse cell is at most its owners among `roots` when the cell holds an object, no
heap edge points to it and no queued decrement is for it. A cell whose count is `stuck` or
uncounted is accepted with no bound. -/
theorem State.OwnershipBalanced.cellsOwnedBy {state : State} {cells : List Address}
    {roots worklist : List Value} (hbalanced : state.OwnershipBalanced roots worklist)
    (hcells : ∀ cell ∈ cells, (state.heap cell).isSome ∧ state.heapOwnedCount cell = 0 ∧
      ownedAddressCount cell worklist = 0) :
    state.CellsOwnedBy cells roots := fun cell hmem => by
  obtain ⟨hsome, hedges, hqueued⟩ := hcells cell hmem
  obtain ⟨object, hlookup⟩ := Option.isSome_iff_exists.mp hsome
  refine ⟨object, hlookup, fun references hreferences => ?_⟩
  have h := hbalanced cell object references hlookup hreferences
  omega

/-- `State.CellsOwnedBy` from a covering, at every count, with the surplus references as roots:
in a state that covers `roots` with no queued decrements and whose objects lie below `next`,
the counted count of each reuse cell is at most its owners among `roots` and the surplus
references `State.surplusUpTo` (the references that `roots` and the heap edges do not account
for), when the cell holds an object and no heap edge points to it. A cell whose count is `stuck`
or uncounted is accepted with no bound. -/
theorem State.Covers.cellsOwnedBy_surplus {state : State} {cells : List Address}
    {roots : List Value} (hcovers : state.Covers roots []) (hbelow : state.HeapBelowNext)
    (hcells : ∀ cell ∈ cells, (state.heap cell).isSome ∧ state.heapOwnedCount cell = 0) :
    state.CellsOwnedBy cells (roots ++ state.surplusUpTo roots [] state.next) :=
  (hcovers.ownershipBalanced_surplus hbelow).cellsOwnedBy fun cell hmem =>
    ⟨(hcells cell hmem).1, (hcells cell hmem).2, rfl⟩

/-- `State.CellsOwnedBy` passes from the roots `.heap address :: roots` to `roots` when
`address` is not a reuse cell. -/
theorem State.CellsOwnedBy.of_cons_heap {state : State} {cells : List Address}
    {roots : List Value} {address : Address}
    (hcells : state.CellsOwnedBy cells (.heap address :: roots)) (hfresh : address ∉ cells) :
    state.CellsOwnedBy cells roots := fun cell hmem => by
  obtain ⟨object, hlookup, hle⟩ := hcells cell hmem
  have hne : address ≠ cell := fun h => hfresh (h ▸ hmem)
  refine ⟨object, hlookup, fun references hreferences => ?_⟩
  have h := hle references hreferences
  rwa [ownedAddressCount_cons, Value.ownedAddressCount_heap_other _ _ hne, Nat.zero_add] at h

/-- Counted increments that are not persistent retain the objects. -/
theorem Increments.retains {values : List Value} {state final : State}
    (h : Increments values state final) : state.Retains final := by
  induction h with
  | nil state => exact .refl state
  | cons hfirst _ ih => exact hfirst.retains.trans ih

/-- Counted decrements that are not persistent and have no known object count retain the
objects. -/
theorem Decrements.retains {values : List Value} {state final : State}
    (h : Decrements values state final) : state.Retains final := by
  induction h with
  | nil state => exact .refl state
  | cons hfirst _ ih => exact hfirst.retains.trans ih

end CertiLean.Runtime

namespace CertiLean.Source.Ownership

open Lean Lean.Compiler.LCNF

/-- The logical model: `ghostRC (Runtime.model primitives)` (`inc`, `dec` and `del` keep the
state) with an `isShared` that answers `1` on every heap object (`Runtime.IsSharedLogical`). -/
def logicalModel (primitives : Runtime.Primitives) : RuntimeModel :=
  { ghostRC (Runtime.model primitives) with isShared := Runtime.IsSharedLogical }

/-- An accepted `resetSwitch` finds `x` in the checker state with one token. -/
theorem resetSwitch_origin_tokens {ctx : Ctx} {state : State} {target : FVarId} {join : Join}
    {sw : ResetSwitch} {out : Out} (h : resetSwitch ctx state target join sw = .ok out) :
    ∃ var, State.get? state sw.origin = some var ∧ var.kind.tokens = 1 := by
  have hfresh := resetSwitch_namesFresh h
  unfold resetSwitch at h
  simp only [hfresh, require, lookup] at h
  cases hget : State.get? state sw.origin with
  | none =>
    simp only [hget] at h
    cases h
  | some var =>
    refine ⟨var, rfl, ?_⟩
    simp only [hget] at h
    by_cases htokens : var.kind.tokens = 1
    · exact htokens
    · simp [htokens, bind, Except.bind] at h

/-- Binding the two parameters `t f` of a `resetjp` that `resetSwitchOf?` reads writes `t` and
then `f`. -/
theorem bindParams_of_resetSwitchOf? {rt : RuntimeModel} {fuel : Nat} {decl : FunDecl .impure}
    {next : Code .impure} {sw : ResetSwitch} (hswitch : resetSwitchOf? fuel decl next = some sw)
    (token flag : rt.Value) (state : rt.State) :
    bindParams rt decl.params.toList [token, flag] state =
      some (rt.write (rt.write state sw.token token) sw.flag flag) := by
  obtain ⟨t, f, _, _, _, _, hparams, -, -, -, -, -, -, -, -, -, htoken, hflag⟩ :=
    resetSwitchOf?_eq_some hswitch
  rw [hparams, htoken, hflag]
  rfl

end CertiLean.Source.Ownership

namespace CertiLean.Source.Ownership.Invariant

open Lean Lean.Compiler.LCNF
open CertiLean.Runtime

/-- The tokens of a variable of the checker state are among the tokens of the state. -/
theorem ownedAddressCount_varTokens_le (logical : Runtime.State) (address : Address) {y : FVarId}
    {var : Var} :
    ∀ {state : Ownership.State}, state.get? y = some var →
      ownedAddressCount address (varTokens logical y var) ≤
        ownedAddressCount address (tokensOf logical state)
  | [], hget => by simp [Ownership.State.get?] at hget
  | (z, w) :: rest, hget => by
    rw [get?_cons] at hget
    rw [tokensOf_cons, ownedAddressCount_append]
    cases hz : (z == y)
    · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hget
      have := ownedAddressCount_varTokens_le logical address hget
      omega
    · simp only [hz, ↓reduceIte, Option.some.injEq] at hget
      subst hget
      obtain rfl := (fvarId_beq_iff z y).mp hz
      omega

/-- The tokens of two different variables of the checker state are among the tokens of the
state. -/
theorem ownedAddressCount_varTokens_add_le (logical : Runtime.State) (address : Address)
    {x y : FVarId} {varX varY : Var} (hne : x ≠ y) :
    ∀ {state : Ownership.State}, state.get? x = some varX → state.get? y = some varY →
      ownedAddressCount address (varTokens logical x varX) +
          ownedAddressCount address (varTokens logical y varY) ≤
        ownedAddressCount address (tokensOf logical state)
  | [], hget, _ => by simp [Ownership.State.get?] at hget
  | (z, w) :: rest, hx, hy => by
    rw [get?_cons] at hx hy
    rw [tokensOf_cons, ownedAddressCount_append]
    cases hzx : (z == x)
    · simp only [hzx, Bool.false_eq_true, ↓reduceIte] at hx
      cases hzy : (z == y)
      · simp only [hzy, Bool.false_eq_true, ↓reduceIte] at hy
        have := ownedAddressCount_varTokens_add_le logical address hne hx hy
        omega
      · simp only [hzy, ↓reduceIte, Option.some.injEq] at hy
        subst hy
        obtain rfl := (fvarId_beq_iff z y).mp hzy
        have := ownedAddressCount_varTokens_le logical address hx
        omega
    · simp only [hzx, ↓reduceIte, Option.some.injEq] at hx
      subst hx
      obtain rfl := (fvarId_beq_iff z x).mp hzx
      have hzy : (z == y) = false := by
        cases hb : (z == y)
        · rfl
        · exact absurd ((fvarId_beq_iff z y).mp hb) hne
      simp only [hzy, Bool.false_eq_true, ↓reduceIte] at hy
      have := ownedAddressCount_varTokens_le logical address hy
      omega

/-- `x` is the only owner of an object with count 1: when `x` holds one token in the checker
state and reads `.heap cell` in the logical state, and the counted object at `cell` has count 1,
the tokens of the checker state and the frame are `.heap cell` and tokens `others` none of which
is `.heap cell`, and no object outside the reuse cells has an edge to `cell`. A `stuck` or
uncounted object is excluded: `hexclusive` asks for the count `.singleThreaded 1`. -/
theorem Holds.sole_owner {state : Ownership.State} {frame : List Runtime.Value}
    {cells : List Address} {logical counted : Runtime.State} {x : FVarId} {var : Var}
    {cell : Address} {object : HeapObject} (h : Holds state frame cells logical counted)
    (hget : state.get? x = some var) (htokens : var.kind.tokens = 1)
    (hx : logical.read x = some (.heap cell)) (hlookup : counted.heap cell = some object)
    (hexclusive : object.header.references = .singleThreaded 1) :
    ∃ others : List Runtime.Value,
      (tokensOf logical state ++ frame).Perm (.heap cell :: others) ∧
        ownedAddressCount cell others = 0 ∧ counted.heapOwnedCountExcept cells cell = 0 := by
  obtain ⟨others, hperm, -⟩ := tokensOf_set logical x var h.nodup hget
  have hvar : varTokens logical x var = [.heap cell] := by simp [varTokens, hx, htokens]
  rw [hvar] at hperm
  have hperm' : (tokensOf logical state ++ frame).Perm (.heap cell :: (others ++ frame)) :=
    hperm.append_right frame
  obtain ⟨hroots, hedges, -⟩ := (h.covers.perm hperm').sole_owner hlookup hexclusive
  exact ⟨others ++ frame, hperm', hroots, hedges⟩

/-- The token of `x` in front of the other tokens, at every count: when `x` holds one token in the
checker state and reads `.heap cell` in the logical state, the tokens of the checker state and
the frame are `.heap cell` and tokens `others`, the counted state covers `.heap cell` in front of
`others` with the reuse cells `cells`, and the counted heap has an object at `cell`. The object may
have any count, `stuck` and `uncounted` included; the covering bounds only objects with a counted
count (`count?`). -/
theorem Holds.coversExcept_token {state : Ownership.State} {frame : List Runtime.Value}
    {cells : List Address} {logical counted : Runtime.State} {x : FVarId} {var : Var}
    {cell : Address} (h : Holds state frame cells logical counted)
    (hget : state.get? x = some var) (htokens : var.kind.tokens = 1)
    (hx : logical.read x = some (.heap cell)) :
    ∃ others : List Runtime.Value,
      (tokensOf logical state ++ frame).Perm (.heap cell :: others) ∧
        counted.CoversExcept cells (.heap cell :: others) [] ∧
        ∃ object, counted.heap cell = some object := by
  obtain ⟨others, hperm, -⟩ := tokensOf_set logical x var h.nodup hget
  have hvar : varTokens logical x var = [.heap cell] := by simp [varTokens, hx, htokens]
  rw [hvar] at hperm
  have hperm' : (tokensOf logical state ++ frame).Perm (.heap cell :: (others ++ frame)) :=
    hperm.append_right frame
  have hlive := h.live cell (hperm'.mem_iff.mpr (List.mem_cons_self ..))
  obtain ⟨object, hobject⟩ := Option.isSome_iff_exists.mp hlive
  exact ⟨others ++ frame, hperm', h.covers.perm hperm', object, hobject⟩

/-- `State.CellsOwnedBy` from `Holds` with no reuse cells, at every count, for cells `cells` that
hold an object with no heap edge to it: their counted counts are at most their owners among the
tokens of the checker state, the frame and the surplus references of the counted state
(`State.Covers.cellsOwnedBy_surplus`). Without the surplus references this fails beyond count 1,
since `Holds` bounds the counts only from below. A cell whose count is `stuck` or uncounted is
accepted with no bound. -/
theorem Holds.cellsOwnedBy_surplus {state : Ownership.State} {frame : List Runtime.Value}
    {logical counted : Runtime.State} (h : Holds state frame [] logical counted)
    {cells : List Address}
    (hcells : ∀ cell ∈ cells, (counted.heap cell).isSome ∧ counted.heapOwnedCount cell = 0) :
    counted.CellsOwnedBy cells ((tokensOf logical state ++ frame) ++
      counted.surplusUpTo (tokensOf logical state ++ frame) [] counted.next) :=
  h.covers.covers_of_nil.cellsOwnedBy_surplus h.below hcells

/-- `Holds` with no reuse cells gives `Holds` with every list of reuse cells `cells`: leaving out
the heap edges of `cells` only lowers the owners that the covering bounds. -/
theorem Holds.of_cells_nil {state : Ownership.State} {frame : List Runtime.Value}
    {logical counted : Runtime.State} (h : Holds state frame [] logical counted)
    (cells : List Address) : Holds state frame cells logical counted :=
  ⟨h.rel, h.below, h.covers.covers_of_nil.coversExcept cells, h.live,
    h.nodup⟩

/-- Two different variables with tokens in the checker state that read `.heap cell` in the
logical state make the counted object at `cell` not exclusive. -/
theorem Holds.isExclusive_eq_false {state : Ownership.State} {frame : List Runtime.Value}
    {cells : List Address} {logical counted : Runtime.State} {x y : FVarId} {varX varY : Var}
    {cell : Address} {object : HeapObject} (h : Holds state frame cells logical counted)
    (hne : x ≠ y) (hgetX : state.get? x = some varX) (hgetY : state.get? y = some varY)
    (htokensX : 1 ≤ varX.kind.tokens) (htokensY : 1 ≤ varY.kind.tokens)
    (hx : logical.read x = some (.heap cell)) (hy : logical.read y = some (.heap cell))
    (hlookup : counted.heap cell = some object) :
    object.header.references.isExclusive = false := by
  apply h.covers.isExclusive_eq_false hlookup
  have hle := ownedAddressCount_varTokens_add_le logical cell hne hgetX hgetY
  simp only [varTokens, hx, hy, ownedAddressCount_replicate, Value.ownedAddressCount_heap_self,
    Nat.mul_one] at hle
  rw [ownedAddressCount_append]
  omega

/-- `Rel` outside the names `dead`: every counted object is, up to its count, the logical object
at the same address; the locals whose names are not in `dead` agree; and both states allocate
next at the same address. -/
structure RelOutside (dead : List Name) (logical counted : Runtime.State) : Prop where
  objects : ∀ address object, counted.heap address = some object →
    ∃ references, logical.heap address = some (object.withReferences references)
  read : ∀ y : FVarId, y.name ∉ dead → counted.read y = logical.read y
  next : counted.next = logical.next

/-- A local that reads two different scalars in the logical and in the counted state excludes
every renaming. -/
theorem RelRenamed.not_of_read_scalar_ne {rename : Address → Address}
    {logical counted : Runtime.State} {y : Lean.FVarId} {a b : Scalar} (hne : a ≠ b)
    (hlogical : logical.read y = some (.scalar a)) (hcounted : counted.read y = some (.scalar b)) :
    ¬ RelRenamed rename logical counted := fun hrel => by
  have h := hrel.locals y
  rw [hlogical, hcounted] at h
  simp only [Option.map_some, Runtime.Value.rename, Option.some.injEq,
    Runtime.Value.scalar.injEq] at h
  exact hne h.symm

/-! ## The slow arm of the checker in `Holds` -/

/-- Setting `x` leaves the record of every other variable `y`. -/
theorem get?_set_of_ne {x y : FVarId} (var' : Var) (hne : x ≠ y) :
    ∀ state : Ownership.State, (state.set x var').get? y = state.get? y
  | [] => rfl
  | (z, w) :: rest => by
      have ih := get?_set_of_ne var' hne rest
      rw [set_cons]
      cases hz : (z == x)
      · simp only [Bool.false_eq_true, ↓reduceIte, get?_cons, ih]
      · obtain rfl := (fvarId_beq_iff z x).mp hz
        have hzy : (z == y) = false := by
          cases hb : (z == y)
          · rfl
          · exact absurd ((fvarId_beq_iff z y).mp hb) hne
        simp only [↓reduceIte, get?_cons, hzy, Bool.false_eq_true, ih]

/-- The checker state of the slow arm of `resetSwitch` before `x` and `c` are set: each masked
projection `(z, backers, m, i)` gets the borrowed kind `.borrowed backers (m + 1)`, one token more
than the `.borrowed backers m` that `resetSwitch` requires. -/
def maskedSlow (state : Ownership.State) (masked : List (FVarId × List FVarId × Nat × Nat)) :
    Ownership.State :=
  masked.foldl (init := state) fun state (z, backers, m, _) =>
    match Ownership.State.get? state z with
    | some other => Ownership.State.set state z { other with kind := .borrowed backers (m + 1) }
    | none => state

/-- `maskedSlow` at a masked projection `z` with a record. -/
theorem maskedSlow_cons_of_get? {state : Ownership.State} {z : FVarId} {other : Var}
    (hget : state.get? z = some other) (backers : List FVarId) (m i : Nat)
    (rest : List (FVarId × List FVarId × Nat × Nat)) :
    maskedSlow state ((z, backers, m, i) :: rest) =
      maskedSlow (state.set z { other with kind := .borrowed backers (m + 1) }) rest := by
  change List.foldl _ (match state.get? z with
    | some other => state.set z { other with kind := .borrowed backers (m + 1) }
    | none => state) rest = _
  rw [hget]
  rfl

/-- `maskedSlow` at a masked projection `z` without a record. -/
theorem maskedSlow_cons_of_get?_eq_none {state : Ownership.State} {z : FVarId}
    (hget : state.get? z = none) (backers : List FVarId) (m i : Nat)
    (rest : List (FVarId × List FVarId × Nat × Nat)) :
    maskedSlow state ((z, backers, m, i) :: rest) = maskedSlow state rest := by
  change List.foldl _ (match state.get? z with
    | some other => state.set z { other with kind := .borrowed backers (m + 1) }
    | none => state) rest = _
  rw [hget]
  rfl

/-- `maskedSlow` keeps the variables of the state. -/
theorem keys_maskedSlow :
    ∀ (masked : List (FVarId × List FVarId × Nat × Nat)) (state : Ownership.State),
      (maskedSlow state masked).map (·.1) = state.map (·.1)
  | [], _ => rfl
  | (z, backers, m, i) :: rest, state => by
      cases hget : state.get? z with
      | none =>
          rw [maskedSlow_cons_of_get?_eq_none hget]
          exact keys_maskedSlow rest state
      | some other =>
          rw [maskedSlow_cons_of_get? hget]
          exact (keys_maskedSlow rest _).trans (keys_set _ _ state)

/-- `maskedSlow` leaves the record of every variable that is not masked. -/
theorem get?_maskedSlow {y : FVarId} :
    ∀ (masked : List (FVarId × List FVarId × Nat × Nat)) (state : Ownership.State),
      (∀ entry ∈ masked, entry.1 ≠ y) → (maskedSlow state masked).get? y = state.get? y
  | [], _, _ => rfl
  | (z, backers, m, i) :: rest, state, hne => by
      have hrest : ∀ entry ∈ rest, entry.1 ≠ y :=
        fun entry hentry => hne entry (List.mem_cons_of_mem _ hentry)
      cases hget : state.get? z with
      | none =>
          rw [maskedSlow_cons_of_get?_eq_none hget]
          exact get?_maskedSlow rest state hrest
      | some other =>
          rw [maskedSlow_cons_of_get? hget]
          exact (get?_maskedSlow rest _ hrest).trans
            (get?_set_of_ne _ (hne _ List.mem_cons_self) state)

/-- The counted increments of the values `kept` of the masked projections `masked` (distinct
variables, each with a borrowed record `.borrowed backers m`) keep `Holds` for the checker state
`maskedSlow state masked`, in which each has one borrowed token more. -/
theorem Holds.maskedSlow {frame : List Runtime.Value} {cells : List Address}
    {logical : Runtime.State} :
    ∀ {masked : List (FVarId × List FVarId × Nat × Nat)} {kept : List Runtime.Value}
      {state : Ownership.State} {counted counted' : Runtime.State},
      Holds state frame cells logical counted → (masked.map (·.1)).Nodup →
      (∀ entry ∈ masked, ∃ var, state.get? entry.1 = some var ∧
        var.kind = .borrowed entry.2.1 entry.2.2.1) →
      masked.map (fun entry => logical.read entry.1) = kept.map some →
      Increments kept counted counted' →
      Holds (Invariant.maskedSlow state masked) frame cells logical counted'
  | [], kept, _, _, _, h, _, _, hkept, hincrements => by
      obtain rfl : kept = [] := by
        cases kept with
        | nil => rfl
        | cons _ _ => cases hkept
      cases hincrements
      exact h
  | (z, backers, m, i) :: rest, kept, state, counted, counted', h, hnodup, hmasked, hkept,
      hincrements => by
      obtain ⟨value, kept', rfl, hread, hkept'⟩ : ∃ value kept', kept = value :: kept' ∧
          logical.read z = some value ∧
          rest.map (fun entry => logical.read entry.1) = kept'.map some := by
        cases kept with
        | nil => cases hkept
        | cons value kept' =>
            simp only [List.map_cons, List.cons.injEq] at hkept
            exact ⟨value, kept', rfl, hkept.1, hkept.2⟩
      cases hincrements with
      | cons hfirst hrest =>
        obtain ⟨var, hget, hkind⟩ := hmasked _ List.mem_cons_self
        rw [List.map_cons, List.nodup_cons] at hnodup
        have h' := h.increment (var' := { var with kind := .borrowed backers (m + 1) }) hget
          (by simp only at hkind ⊢; rw [hkind]; rfl) hread hfirst
        rw [maskedSlow_cons_of_get? hget]
        refine Holds.maskedSlow h' hnodup.2 (fun entry hentry => ?_) hkept' hrest
        obtain ⟨var', hget', hkind'⟩ := hmasked entry (List.mem_cons_of_mem _ hentry)
        have hne : z ≠ entry.1 := fun heq =>
          hnodup.1 (heq ▸ List.mem_map_of_mem (f := (·.1)) hentry)
        exact ⟨var', (get?_set_of_ne _ hne state).trans hget', hkind'⟩

/-- The slow arm of `resetSwitch` in `Holds`, with no reuse cells: from `Holds` for `state`, where
`x` has the record `var` with one token and reads `.heap cell` in the logical state, and the
masked projections `masked` (distinct variables other than `x`, each with a borrowed record
`.borrowed backers m`) read the values `kept` in the logical state, the counted increments of
`kept` and then the counted decrement of `.heap cell` give `Holds` for the checker state of the
slow arm: `maskedSlow state masked` with `x` set to `owned 0`, and a new variable `c` known to be
`1` in front, after both states write `1` to `c`. The logical state is the one of the logical
run, where `inc` and `dec` keep the state. The object at `cell` may have any count, `stuck` and
uncounted included: the decrement keeps `Holds` at every count, and `Holds` bounds only counted
counts. -/
theorem Holds.resetSlow {state : Ownership.State} {frame : List Runtime.Value}
    {logical counted middle final : Runtime.State} (h : Holds state frame [] logical counted)
    {x c : FVarId} {var : Var} {cell : Address}
    {masked : List (FVarId × List FVarId × Nat × Nat)} {kept : List Runtime.Value}
    (hget : state.get? x = some var) (htokens : var.kind.tokens = 1)
    (hx : logical.read x = some (.heap cell))
    (hnodup : (masked.map (·.1)).Nodup) (hxmasked : ∀ entry ∈ masked, entry.1 ≠ x)
    (hmasked : ∀ entry ∈ masked, ∃ var, state.get? entry.1 = some var ∧
      var.kind = .borrowed entry.2.1 entry.2.2.1)
    (hkept : masked.map (fun entry => logical.read entry.1) = kept.map some)
    (hfresh : ∀ entry ∈ state, entry.1.name ≠ c.name)
    (hincrements : Increments kept counted middle)
    (hdecrement : ReferenceDecrement (.heap cell) 1 true false none middle final) :
    Holds ((c, { kind := .scalar, known? := some 1 }) ::
        (Invariant.maskedSlow state masked).set x { var with kind := .owned 0 }) frame []
      (logical.write c (.scalar (.uint8 1))) (final.write c (.scalar (.uint8 1))) := by
  have hslow := h.maskedSlow hnodup hmasked hkept hincrements
  have hgetSlow : (Invariant.maskedSlow state masked).get? x = some var :=
    (get?_maskedSlow masked state hxmasked).trans hget
  have hdec := hslow.decrement (var' := { var with kind := .owned 0 }) hgetSlow
    (by rw [htokens]; rfl) hx hdecrement
  refine hdec.push (fun entry hentry => ?_) rfl _
  have hkey : entry.1 ∈ state.map (·.1) := by
    rw [← keys_maskedSlow masked state, ← keys_set x { var with kind := .owned 0 }]
    exact List.mem_map_of_mem hentry
  obtain ⟨entry', hentry', heq⟩ := List.mem_map.mp hkey
  rw [← heq]
  exact hfresh entry' hentry'

/-- A list that `List.mapM f` maps to `bs`: when every `b` that `f a` returns satisfies `P` and
has `g b = a`, then `bs.map g = as` and every element of `bs` satisfies `P`. -/
theorem mapM_eq_some_map {α β : Type} {f : α → Option β} {g : β → α} {P : β → Prop}
    (hf : ∀ a b, f a = some b → g b = a ∧ P b) :
    ∀ {as : List α} {bs : List β}, as.mapM f = some bs → bs.map g = as ∧ ∀ b ∈ bs, P b
  | [], bs, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun _ hb => nomatch hb⟩
  | a :: as, bs, h => by
    rw [List.mapM_cons] at h
    cases hfa : f a with
    | none => simp [hfa] at h
    | some b =>
      cases hrest : as.mapM f with
      | none => simp [hfa, hrest] at h
      | some rest =>
        simp only [hfa, hrest, Option.bind_eq_bind, Option.bind_some, pure,
          Option.some.injEq] at h
        subst h
        obtain ⟨hgb, hpb⟩ := hf a b hfa
        obtain ⟨hmap, hrestP⟩ := mapM_eq_some_map hf hrest
        refine ⟨by rw [List.map_cons, hgb, hmap], fun b' hb' => ?_⟩
        rcases List.mem_cons.mp hb' with rfl | hb'
        · exact hpb
        · exact hrestP b' hb'

/-- `l.map f` has no duplicates when `l.map g` has none and `f a = f b` gives `g a = g b` on
`l`. -/
theorem nodup_map_of_nodup_map {α β γ : Type} {f : α → β} {g : α → γ} :
    ∀ {l : List α}, (∀ a ∈ l, ∀ b ∈ l, f a = f b → g a = g b) → (l.map g).Nodup →
      (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, hfg, hg => by
    rw [List.map_cons, List.nodup_cons] at hg ⊢
    refine ⟨fun hmem => hg.1 ?_, nodup_map_of_nodup_map (fun b hb b' hb' =>
      hfg b (List.mem_cons_of_mem a hb) b' (List.mem_cons_of_mem a hb')) hg.2⟩
    obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hmem
    rw [hfg a List.mem_cons_self b (List.mem_cons_of_mem a hb) hfb.symm]
    exact List.mem_map_of_mem hb

/-- The checker's `distinct` holds only of lists with no duplicates. -/
theorem nodup_of_distinct : ∀ {indices : List Nat}, distinct indices = true → indices.Nodup
  | [], _ => List.nodup_nil
  | i :: rest, h => by
    simp only [distinct, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨fun hmem => ?_, nodup_of_distinct h.2⟩
    have := h.1
    rw [List.contains_iff_mem.mpr hmem] at this
    cases this

/-- An accepted `resetSwitch` checks its slow arm from `maskedSlow`: `x` is found in `state` with
one token, and there is a list `masked` of the incremented variables `z`, each with its backers,
its count of borrowed tokens and its field index, such that the names of `masked` are
`sw.masked`, distinct and different from `x`, every `z` is found in `state` borrowed with these
backers and count and recorded as the field of `x` at its index, the field indices of `masked` and
the indices of `sw.released` are distinct, `c` is not a variable of `state`, and the check accepts
the jump of the slow arm from `maskedSlow state masked` with `x` at no token and `c` known to be
`1`. -/
theorem resetSwitch_slow_fields {ctx : Ctx} {state : Ownership.State} {target : FVarId}
    {join : Join} {sw : ResetSwitch} {out : Out}
    (h : resetSwitch ctx state target join sw = .ok out) :
    ∃ (var : Var) (masked : List (FVarId × List FVarId × Nat × Nat)) (slowOut : Out),
      state.get? sw.origin = some var ∧ var.kind.tokens = 1 ∧
      masked.map (·.1) = sw.masked ∧ (masked.map (·.1)).Nodup ∧
      (∀ entry ∈ masked, entry.1 ≠ sw.origin) ∧
      (∀ entry ∈ masked, ∃ var, state.get? entry.1 = some var ∧
        var.kind = .borrowed entry.2.1 entry.2.2.1 ∧ var.field? = some (sw.origin, entry.2.2.2)) ∧
      (masked.map (·.2.2.2) ++ sw.released.map (·.2)).Nodup ∧
      state.get? sw.check = none ∧
      jump ctx ((sw.check, { kind := .scalar, known? := some 1 }) ::
          (Invariant.maskedSlow state masked).set sw.origin { var with kind := .owned 0 })
        target join [.erased, .fvar sw.check]
        (some [{ kind := .token (some sw.flag) sw.origin sw.size }, { kind := .flag }]) =
        .ok slowOut := by
  have hfresh := resetSwitch_namesFresh h
  obtain ⟨hxmasked, hcheck⟩ := ResetSwitch.namesFresh_slow hfresh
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
    cases hidx : ((distinct (List.map (fun x => x.snd.snd.snd) masked ++
        List.map (fun x => x.snd) sw.released) &&
        (List.map (fun x => x.snd.snd.snd) masked ++ List.map (fun x => x.snd) sw.released).all
          fun x => decide (x < sw.size)) && Option.all (fun x => x.size == sw.size) var.ctor?)
    · simp only [hidx] at h
      cases h
    simp only [hidx, ite_true] at h
    split at h
    · cases h
    split at h
    · cases h
    rename_i slowOut hslowOut
    obtain ⟨hmap, hentries⟩ := mapM_eq_some_map (g := (·.1))
      (P := fun entry => ∃ var, Ownership.State.get? state entry.1 = some var ∧
        var.kind = .borrowed entry.2.1 entry.2.2.1 ∧ var.field? = some (sw.origin, entry.2.2.2))
      (fun z entry hentry => by
        split at hentry
        · rename_i backers m definite ctor? y i slot? known? hz
          split at hentry
          · rename_i hcond
            cases hentry
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            exact ⟨rfl, _, hz, rfl, by rw [hcond.1]⟩
          · cases hentry
        · cases hentry) hmapM
    simp only [Bool.and_eq_true, beq_iff_eq] at htd hidx
    have hnodupAll := nodup_of_distinct hidx.1.1
    have hnodupIdx := hnodupAll.sublist (List.sublist_append_left _ _)
    refine ⟨var, masked, slowOut, rfl, htd.1, hmap, ?_, fun entry hentry => ?_, hentries,
      hnodupAll, hcheck, hslowOut⟩
    · refine nodup_map_of_nodup_map (fun e he e' he' heq => ?_) hnodupIdx
      obtain ⟨v, hv, -, hfield⟩ := hentries e he
      obtain ⟨v', hv', -, hfield'⟩ := hentries e' he'
      rw [heq, hv'] at hv
      cases hv
      rw [hfield] at hfield'
      exact (Prod.mk.inj (Option.some.inj hfield')).2
    · exact hxmasked entry.1 (hmap ▸ List.mem_map_of_mem (f := (·.1)) hentry)
  · cases h

/-- `resetSwitch_slow_fields` without the field records of the masked variables and the
distinct indices. -/
theorem resetSwitch_slow {ctx : Ctx} {state : Ownership.State} {target : FVarId} {join : Join}
    {sw : ResetSwitch} {out : Out} (h : resetSwitch ctx state target join sw = .ok out) :
    ∃ (var : Var) (masked : List (FVarId × List FVarId × Nat × Nat)) (slowOut : Out),
      state.get? sw.origin = some var ∧ var.kind.tokens = 1 ∧
      masked.map (·.1) = sw.masked ∧ (masked.map (·.1)).Nodup ∧
      (∀ entry ∈ masked, entry.1 ≠ sw.origin) ∧
      (∀ entry ∈ masked, ∃ var, state.get? entry.1 = some var ∧
        var.kind = .borrowed entry.2.1 entry.2.2.1) ∧
      state.get? sw.check = none ∧
      jump ctx ((sw.check, { kind := .scalar, known? := some 1 }) ::
          (Invariant.maskedSlow state masked).set sw.origin { var with kind := .owned 0 })
        target join [.erased, .fvar sw.check]
        (some [{ kind := .token (some sw.flag) sw.origin sw.size }, { kind := .flag }]) =
        .ok slowOut := by
  obtain ⟨var, masked, slowOut, hget, htokens, hmap, hnodup, hxmasked, hmasked, -, hnone, hjump⟩ :=
    resetSwitch_slow_fields h
  exact ⟨var, masked, slowOut, hget, htokens, hmap, hnodup, hxmasked, fun entry hentry =>
    (hmasked entry hentry).imp fun _ h => ⟨h.1, h.2.1⟩, hnone, hjump⟩

/-- A variable that `state` does not have differs by name from every variable of `state`. -/
theorem name_ne_of_get?_eq_none {state : Ownership.State} {c : FVarId}
    (hnone : state.get? c = none) : ∀ entry ∈ state, entry.1.name ≠ c.name := by
  intro entry hentry hname
  have hfind : state.find? (·.1 == c) = none := by
    unfold Ownership.State.get? at hnone
    cases hf : state.find? (·.1 == c) with
    | none => rfl
    | some _ =>
      rw [hf] at hnone
      cases hnone
  have hbeq := List.find?_eq_none.mp hfind entry hentry
  apply hbeq
  rw [fvarId_beq_iff]
  cases e : entry.1
  cases c
  simp only [e] at hname
  rw [hname]

/-- The slow arm of an accepted `resetSwitch` keeps `Holds` with no reuse cells: `x` holds
`.heap cell` in the logical run, and the counted run increments the logical values `kept` of the
incremented variables `z` and then decrements the cell of `x` by `1` (at any count of the cell,
`stuck` and uncounted included). Then the check accepts the jump of the slow arm from a checker
state `slow` in which `Holds` holds with `c` written to `1` in both runs. -/
theorem Holds.resetSlow_of_check {ctx : Ctx} {state : Ownership.State} {target : FVarId}
    {join : Join} {sw : ResetSwitch} {out : Out}
    (hcheck : resetSwitch ctx state target join sw = .ok out) {frame : List Runtime.Value}
    {logical counted middle final : Runtime.State} {cell : Address} {kept : List Runtime.Value}
    (h : Holds state frame [] logical counted)
    (hx : logical.read sw.origin = some (.heap cell))
    (hkept : sw.masked.map logical.read = kept.map some)
    (hincrements : Increments kept counted middle)
    (hdecrement : ReferenceDecrement (.heap cell) 1 true false none middle final) :
    ∃ (slow : Ownership.State) (slowOut : Out),
      jump ctx slow target join [.erased, .fvar sw.check]
          (some [{ kind := .token (some sw.flag) sw.origin sw.size }, { kind := .flag }]) =
        .ok slowOut ∧
      Holds slow frame [] (logical.write sw.check (.scalar (.uint8 1)))
        (final.write sw.check (.scalar (.uint8 1))) := by
  obtain ⟨var, masked, slowOut, hget, htokens, hmap, hnodup, hxmasked, hmasked, hfresh, hjump⟩ :=
    resetSwitch_slow hcheck
  refine ⟨_, slowOut, hjump, h.resetSlow hget htokens hx hnodup hxmasked hmasked ?_
    (name_ne_of_get?_eq_none hfresh) hincrements hdecrement⟩
  rw [← hkept, ← hmap, List.map_map]
  rfl

/-- A jump that the checker accepts with the entry kinds `params` of the parameters fixed (`jump`
with `fixed? = some params`, in search or in check mode) leaves no tokens on the variables of
`normalize state` outside the domain of `join`. -/
theorem jump_fixed_noTokens {ctx : Ctx} {state : Ownership.State} {target : FVarId}
    {join : Join} {args : List (Arg .impure)} {params : List Var} {out : Out}
    (hjump : jump ctx state target join args (some params) = .ok out) :
    noTokens ((Ownership.normalize state).filter fun entry =>
      !join.domain.contains entry.1) = true := by
  simp only [jump, Option.isSome_some, ↓reduceIte] at hjump
  obtain ⟨_, -, hjump⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp hjump
  obtain ⟨_, -, hjump⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp hjump
  obtain ⟨state', hstate', hjump⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp hjump
  obtain rfl : state = state' := Except.ok.inj hstate'
  obtain ⟨_, -, hjump⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp hjump
  obtain ⟨_, hleak, -⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp hjump
  unfold require at hleak
  split at hleak
  · assumption
  · cases hleak

/-- A jump that the checker accepts with the entry kinds of the parameters fixed, from a state for
which `Holds` holds: `Holds` holds, with the same frame, for the variables of `normalize state` in
the domain of `join`. -/
theorem Holds.jump_fixed {ctx : Ctx} {state : Ownership.State} {frame : List Runtime.Value}
    {cells : List Address} {logical counted : Runtime.State}
    (h : Holds state frame cells logical counted) {target : FVarId} {join : Join}
    {args : List (Arg .impure)} {params : List Var} {out : Out}
    (hjump : jump ctx state target join args (some params) = .ok out) :
    Holds ((Ownership.normalize state).filter fun entry => join.domain.contains entry.1) frame
      cells logical counted :=
  h.normalize.filter _ (jump_fixed_noTokens hjump)

/-- The slow arm of an accepted `resetSwitch` keeps `Holds` up to its jump: under the conditions
of `Holds.resetSlow_of_check`, the check accepts the jump of the slow arm from a checker state
`slow` in which `Holds` holds, and `Holds` holds for the variables of `normalize slow` in the
domain of `join`, with the same frame. -/
theorem Holds.resetSlow_site_of_check {ctx : Ctx} {state : Ownership.State} {target : FVarId}
    {join : Join} {sw : ResetSwitch} {out : Out}
    (hcheck : resetSwitch ctx state target join sw = .ok out) {frame : List Runtime.Value}
    {logical counted middle final : Runtime.State} {cell : Address} {kept : List Runtime.Value}
    (h : Holds state frame [] logical counted)
    (hx : logical.read sw.origin = some (.heap cell))
    (hkept : sw.masked.map logical.read = kept.map some)
    (hincrements : Increments kept counted middle)
    (hdecrement : ReferenceDecrement (.heap cell) 1 true false none middle final) :
    ∃ (slow : Ownership.State) (slowOut : Out),
      jump ctx slow target join [.erased, .fvar sw.check]
          (some [{ kind := .token (some sw.flag) sw.origin sw.size }, { kind := .flag }]) =
        .ok slowOut ∧
      Holds slow frame [] (logical.write sw.check (.scalar (.uint8 1)))
        (final.write sw.check (.scalar (.uint8 1))) ∧
      Holds ((Ownership.normalize slow).filter fun entry => join.domain.contains entry.1) frame []
        (logical.write sw.check (.scalar (.uint8 1)))
        (final.write sw.check (.scalar (.uint8 1))) := by
  obtain ⟨slow, slowOut, hjump, hslow⟩ :=
    h.resetSlow_of_check hcheck hx hkept hincrements hdecrement
  exact ⟨slow, slowOut, hjump, hslow, hslow.jump_fixed hjump⟩

end CertiLean.Source.Ownership.Invariant

namespace CertiLean

open Lean Lean.Compiler.LCNF Source.Ownership Source.Ownership.Invariant CertiLean.Runtime

/-- A run of the slow arm `(inc z)*; dec x; jmp j ◾ c` of the `isShared` switch
(`maskedFields`) in the logical model keeps the state and continues with the body of `j` with its
parameters bound to `◾` and the value `flag` of `c`. -/
theorem Exec.maskedFields_logical {primitives : Runtime.Primitives} {joins : JoinEnv}
    {j x c : FVarId} :
    ∀ {fuel : Nat} {code : Code .impure} {zs : List FVarId} {state : Runtime.State}
      {result : ExecResult (logicalModel primitives)},
      maskedFields j x c fuel code = some zs →
      Exec (logicalModel primitives) joins state code result →
      ∃ (decl : FunDecl .impure) (flag : Runtime.Value) (atEntry : Runtime.State),
        joins j = some decl ∧ state.read c = some flag ∧
        bindParams (logicalModel primitives) decl.params.toList [Runtime.Value.erased, flag]
          state = some atEntry ∧
        Exec (logicalModel primitives) joins atEntry decl.value result
  | 0, _, _, _, _, hparse, _ => by simp [maskedFields] at hparse
  | fuel + 1, _, _, state, _, hparse, hexec => by
    rcases maskedFields_succ_eq_some hparse with
      ⟨z, next, zs', rfl, hrest, rfl⟩ | ⟨args, rfl, hargs, rfl⟩
    · obtain ⟨_, middle, _, hincrement, hnext⟩ :=
        (Exec.increment_iff _ _ _ _ _ _ _ _ _).mp hexec
      change middle = state at hincrement
      subst hincrement
      exact Exec.maskedFields_logical hrest hnext
    · obtain ⟨_, final, _, hdecrement, hnext⟩ :=
        (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).mp hexec
      change final = state at hdecrement
      subst hdecrement
      obtain ⟨decl, _, _, hjoin, hevals, hbind, hbody⟩ := (Exec.jump_iff _ _ _ _ _ _).mp hnext
      rw [hargs] at hevals
      cases hevals with
      | cons hfirst hevals =>
        cases hevals with
        | cons hsecond hnil =>
          cases hnil
          cases hfirst
          cases hsecond with
          | fvar hsecond => exact ⟨decl, _, _, hjoin, hsecond, hbind, hbody⟩

/-- Every run of the `isShared` switch that `resetSwitchOf?` reads off the continuation of the
join point `decl`, in the logical model with `decl` among the join points, is the run of the
slow arm: it continues with the body of `decl` from the state with `c` bound to `1` and the
parameters `t f` bound to `◾` and `1`. -/
theorem Exec.resetSwitch_logical {primitives : Runtime.Primitives} {joins : JoinEnv} {fuel : Nat}
    {decl : FunDecl .impure} {next : Code .impure} {sw : ResetSwitch} {state : Runtime.State}
    {result : ExecResult (logicalModel primitives)}
    (hswitch : resetSwitchOf? fuel decl next = some sw)
    (hexec : Exec (logicalModel primitives) (joins.insert decl) state next result) :
    Exec (logicalModel primitives) (joins.insert decl)
      (((state.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
        (.scalar (.uint8 1))) decl.value result := by
  obtain ⟨_, _, letDecl, cases, _, slow, -, rfl, hcheck, hvalue, hdiscr, -, -, hslow,
    -, hmasked, -, -⟩ := resetSwitchOf?_eq_some hswitch
  obtain ⟨_, _, heval, hnext⟩ := (Exec.let_iff _ _ _ _ _ _).mp hexec
  rw [hvalue] at heval
  obtain ⟨_, _, hshared⟩ := (EvalLet.isShared_iff _ _ _ _ _ _).mp heval
  cases hshared with
  | heap _ =>
    obtain ⟨_, _, _, hdiscrRead, htag, hselect, hbody⟩ := (Exec.cases_iff _ _ _ _ _).mp hnext
    rw [hdiscr, hcheck] at hdiscrRead
    rw [hcheck] at hbody
    change (state.write sw.check _).read sw.check = some _ at hdiscrRead
    simp only [State.read, State.write, ↓reduceIte] at hdiscrRead
    obtain rfl := Option.some.inj hdiscrRead
    change some _ = some _ at htag
    obtain rfl := Option.some.inj htag
    obtain rfl := Option.some.inj (hselect.symm.trans hslow)
    obtain ⟨decl', flag, atEntry, hjoin', hc, hbind, hbody'⟩ :=
      Exec.maskedFields_logical hmasked hbody
    have hjoin : (joins.insert decl) decl.fvarId = some decl := by simp [JoinEnv.insert]
    obtain rfl := Option.some.inj (hjoin'.symm.trans hjoin)
    have hc' : (state.write sw.check (.scalar (.uint8 1))).read sw.check =
        some (.scalar (.uint8 1)) := by
      simp [State.read, State.write]
    obtain rfl := Option.some.inj (hc.symm.trans hc')
    obtain rfl := Option.some.inj (hbind.symm.trans
      (bindParams_of_resetSwitchOf? (rt := logicalModel primitives) hswitch _ _ _))
    exact hbody'

/-- The case with a shared counted object: from `Rel logical counted`, when `x` reads
`.heap cell` and the counted object at `cell` is not exclusive, the counted run takes the slow
arm (`Exec.resetSwitch_shared`) and so does every logical run (`Exec.resetSwitch_logical`); both
continue with the body of `decl` from `Rel`-related states with `t f` bound to `◾` and `1`. A
count that is not exclusive includes `stuck` and `uncounted`: `isShared` answers `1` for them, the
counted `dec x` keeps them, and the covering at the jump bounds only objects with a counted count
(`count?`), so such cells are accepted with no bound. -/
theorem Exec.resetSwitch_lockstep {primitives logicalPrimitives : Runtime.Primitives}
    {joins logicalJoins : JoinEnv} {fuel : Nat} {decl : FunDecl .impure} {next : Code .impure}
    {sw : ResetSwitch} {logical counted : Runtime.State}
    {result : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)}
    {logicalResult : ExecResult (logicalModel logicalPrimitives)}
    {cells : List Address} {roots : List Value} {cell : Address} {object : HeapObject}
    (hswitch : resetSwitchOf? fuel decl next = some sw) (hrel : Rel logical counted)
    (hexec : Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl)
      counted next result)
    (hlogical : Exec (logicalModel logicalPrimitives) (logicalJoins.insert decl) logical next
      logicalResult)
    (hmasked : ∀ z ∈ sw.masked, z.name ≠ sw.check.name)
    (hx : counted.read sw.origin = some (.heap cell))
    (hcovers : counted.CoversExcept cells (.heap cell :: roots) [])
    (hbelow : counted.HeapBelowNext) (hcells : counted.CellsOwnedBy cells roots)
    (hlookup : counted.heap cell = some object)
    (hshared : object.header.references.isExclusive = false) :
    ∃ (kept : List Value) (final : Runtime.State),
      sw.masked.map counted.read = kept.map some ∧
      final.CoversExcept cells (kept ++ roots) [] ∧ final.CellsOwnedBy cells (kept ++ roots) ∧
      final.HeapBelowNext ∧
      (∃ middle, Increments kept (counted.write sw.check (.scalar (.uint8 1))) middle ∧
        ReferenceDecrement (.heap cell) 1 true false none middle final) ∧
      Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl)
        ((final.write sw.token .erased).write sw.flag (.scalar (.uint8 1))) decl.value result ∧
      Exec (logicalModel logicalPrimitives) (logicalJoins.insert decl)
        (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1))) decl.value logicalResult ∧
      Rel (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1)))
        ((final.write sw.token .erased).write sw.flag (.scalar (.uint8 1))) := by
  obtain ⟨_, slow, -, hparse, hne, hbody⟩ := Exec.resetSwitch_arm hswitch hexec hx hlookup
  have hflag : object.header.references.sharedFlag = 1 := by
    simp [RefCount.sharedFlag, hshared]
  rw [hshared, hflag] at hbody
  have hjoin : (joins.insert decl) decl.fvarId = some decl := by simp [JoinEnv.insert]
  have hc : (counted.write sw.check (.scalar (.uint8 1))).read sw.check =
      some (.scalar (.uint8 1)) := by
    simp [State.read, State.write]
  obtain ⟨kept, middle, final, hkept, hincrements, hdecrement, hcovers', hcells', hbelow', hnext,
    -, decl', atEntry, hjoin', hbind, hbody'⟩ :=
    Exec.sharedArm hparse hbody ((State.read_write_of_name_ne _ _ _ _ hne.symm).trans hx) hc
      hcovers hbelow hcells
  obtain rfl := Option.some.inj (hjoin'.symm.trans hjoin)
  obtain rfl := Option.some.inj (hbind.symm.trans (bindParams_of_resetSwitchOf?
    (rt := Runtime.model primitives.withConcreteReferenceEffects) hswitch _ _ _))
  have herasure : final.CountErasure (logical.write sw.check (.scalar (.uint8 1))) :=
    (hdecrement.countErasure.trans hincrements.countErasure).trans (hrel.erasure.write _ _)
  refine ⟨kept, final, ?_, hcovers', hcells', hbelow', ⟨middle, hincrements, hdecrement⟩, hbody',
    Exec.resetSwitch_logical hswitch hlogical, ⟨(herasure.write _ _).write _ _, ?_⟩⟩
  · rw [← hkept]
    exact List.map_congr_left fun z hz =>
      (State.read_write_of_name_ne _ _ _ _ (hmasked z hz)).symm
  · exact hnext.trans hrel.next

/-- The case with a counted object with count 1: from `Rel logical counted`, under the
hypotheses of `Exec.resetSwitch_exclusive`, the counted run takes the fast arm and every logical
run takes the slow arm. The counted run continues with the body of `decl` from the state after
the decrements of the dropped fields with `t f` bound to `.heap cell` and `0`, and the logical
run from the logical state with `c` bound to `1` and `t f` bound to `◾` and `1`. These states are
related outside the names of `f`, `t`, `c` and the projected `u` (`RelOutside`), and the counted
state has the facts of `Exec.resetSwitch_exclusive`. A `stuck` or uncounted object is excluded:
`hexclusive` asks for the count `.singleThreaded 1`. -/
theorem Exec.resetSwitch_mixed {primitives logicalPrimitives : Runtime.Primitives}
    {joins logicalJoins : JoinEnv} {fuel : Nat} {decl : FunDecl .impure} {next : Code .impure}
    {sw : ResetSwitch} {logical counted : Runtime.State}
    {result : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)}
    {logicalResult : ExecResult (logicalModel logicalPrimitives)}
    {cells : List Address} {roots kept dropped : List Value}
    {cell : Address} {object : HeapObject} {objectFields : List Value}
    {usizeFields : List UInt64} {scalarBytes : List UInt8}
    (hswitch : resetSwitchOf? fuel decl next = some sw) (hrel : Rel logical counted)
    (hexec : Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl)
      counted next result)
    (hlogical : Exec (logicalModel logicalPrimitives) (logicalJoins.insert decl) logical next
      logicalResult)
    (hnames : ∀ p ∈ sw.released, p.1.name ≠ sw.origin.name ∧ p.1.name ≠ sw.check.name)
    (hx : counted.read sw.origin = some (.heap cell))
    (hcovers : counted.CoversExcept cells (.heap cell :: roots) [])
    (hbelow : counted.HeapBelowNext) (hcells : counted.CellsOwnedBy cells roots)
    (hlookup : counted.heap cell = some object)
    (hpayload : object.payload = .constructor objectFields usizeFields scalarBytes)
    (hexclusive : object.header.references = .singleThreaded 1)
    (hdropped : sw.released.map (fun p => objectFields[p.2]?) = dropped.map some)
    (hfields : objectFields.Perm (dropped ++ kept)) (hfresh : cell ∉ cells) :
    ∃ atJump : Runtime.State, Decrements dropped counted { atJump with locals := counted.locals } ∧
      atJump.CoversExcept (cell :: cells) (kept ++ .heap cell :: roots) [] ∧
      atJump.CellsOwnedBy (cell :: cells) (kept ++ .heap cell :: roots) ∧
      atJump.heap cell = some object ∧ atJump.HeapBelowNext ∧
      Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl)
        ((atJump.write sw.token (.heap cell)).write sw.flag (.scalar (.uint8 0))) decl.value
        result ∧
      Exec (logicalModel logicalPrimitives) (logicalJoins.insert decl)
        (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1))) decl.value logicalResult ∧
      RelOutside (sw.flag.name :: sw.token.name :: sw.check.name :: sw.released.map (·.1.name))
        (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1)))
        ((atJump.write sw.token (.heap cell)).write sw.flag (.scalar (.uint8 0))) := by
  obtain ⟨atJump, hdecrements, hcovers', hcells', hlookup', hbelow', hnext, hreads, atEntry,
    hbind, hbody⟩ :=
    Exec.resetSwitch_exclusive hswitch hexec hnames hx hcovers hbelow hcells hlookup hpayload
      hexclusive hdropped hfields hfresh
  obtain rfl := Option.some.inj (hbind.symm.trans (bindParams_of_resetSwitchOf?
    (rt := Runtime.model primitives.withConcreteReferenceEffects) hswitch _ _ _))
  have herasure := hdecrements.countErasure.trans hrel.erasure
  refine ⟨atJump, hdecrements, hcovers', hcells', hlookup', hbelow', hbody,
    Exec.resetSwitch_logical hswitch hlogical, ⟨herasure.objects, fun y hy => ?_,
      hnext.trans hrel.next⟩⟩
  simp only [List.mem_cons, List.mem_map, not_or, not_exists, not_and] at hy
  obtain ⟨hyf, hyt, hyc, hyr⟩ := hy
  rw [State.read_write_of_name_ne _ _ _ _ hyf, State.read_write_of_name_ne _ _ _ _ hyt,
    State.read_write_of_name_ne _ _ _ _ hyf, State.read_write_of_name_ne _ _ _ _ hyt,
    State.read_write_of_name_ne _ _ _ _ hyc, hreads y hyc hyr]
  exact hrel.read y

/-- `Exec.resetSwitch_lockstep` for a switch that `resetSwitch` accepts in a checker state
`checked`: the name condition comes from the check. A `stuck` or uncounted object is accepted, as
in `Exec.resetSwitch_lockstep`. -/
theorem Exec.resetSwitch_lockstep_of_check {primitives logicalPrimitives : Runtime.Primitives}
    {joins logicalJoins : JoinEnv} {fuel : Nat} {decl : FunDecl .impure} {next : Code .impure}
    {sw : ResetSwitch} {logical counted : Runtime.State}
    {result : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)}
    {logicalResult : ExecResult (logicalModel logicalPrimitives)}
    {cells : List Address} {roots : List Value} {cell : Address} {object : HeapObject}
    {ctx : Ctx} {checked : Source.Ownership.State} {target : FVarId} {join : Join} {out : Out}
    (hswitch : resetSwitchOf? fuel decl next = some sw) (hrel : Rel logical counted)
    (hexec : Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl)
      counted next result)
    (hlogical : Exec (logicalModel logicalPrimitives) (logicalJoins.insert decl) logical next
      logicalResult)
    (hcheck : resetSwitch ctx checked target join sw = .ok out)
    (hx : counted.read sw.origin = some (.heap cell))
    (hcovers : counted.CoversExcept cells (.heap cell :: roots) [])
    (hbelow : counted.HeapBelowNext) (hcells : counted.CellsOwnedBy cells roots)
    (hlookup : counted.heap cell = some object)
    (hshared : object.header.references.isExclusive = false) :
    ∃ (kept : List Value) (final : Runtime.State),
      sw.masked.map counted.read = kept.map some ∧
      final.CoversExcept cells (kept ++ roots) [] ∧ final.CellsOwnedBy cells (kept ++ roots) ∧
      final.HeapBelowNext ∧
      (∃ middle, Increments kept (counted.write sw.check (.scalar (.uint8 1))) middle ∧
        ReferenceDecrement (.heap cell) 1 true false none middle final) ∧
      Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl)
        ((final.write sw.token .erased).write sw.flag (.scalar (.uint8 1))) decl.value result ∧
      Exec (logicalModel logicalPrimitives) (logicalJoins.insert decl)
        (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1))) decl.value logicalResult ∧
      Rel (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1)))
        ((final.write sw.token .erased).write sw.flag (.scalar (.uint8 1))) :=
  Exec.resetSwitch_lockstep hswitch hrel hexec hlogical
    (ResetSwitch.namesFresh_spec (resetSwitch_namesFresh hcheck)).2 hx hcovers hbelow hcells
    hlookup hshared

/-- `Exec.resetSwitch_mixed` for a switch that `resetSwitch` accepts in a checker state
`checked` that `Holds` relates to the logical and the counted state with no reuse cells: the
name conditions come from the check, and the covering of `.heap cell` in front of the other
tokens `others` comes from `Holds.sole_owner` and the covering of `Holds` with the token of `x`
that the check requires (`resetSwitch_origin_tokens`). No token of `others` and no heap edge points to `cell`.
A `stuck` or uncounted object is excluded (`hexclusive`). -/
theorem Exec.resetSwitch_mixed_of_check {primitives logicalPrimitives : Runtime.Primitives}
    {joins logicalJoins : JoinEnv} {fuel : Nat} {decl : FunDecl .impure} {next : Code .impure}
    {sw : ResetSwitch} {logical counted : Runtime.State}
    {result : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)}
    {logicalResult : ExecResult (logicalModel logicalPrimitives)}
    {frame kept dropped : List Value} {cell : Address} {object : HeapObject}
    {objectFields : List Value} {usizeFields : List UInt64} {scalarBytes : List UInt8}
    {ctx : Ctx} {checked : Source.Ownership.State} {target : FVarId} {join : Join} {out : Out}
    (hswitch : resetSwitchOf? fuel decl next = some sw)
    (hholds : Holds checked frame [] logical counted)
    (hexec : Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl)
      counted next result)
    (hlogical : Exec (logicalModel logicalPrimitives) (logicalJoins.insert decl) logical next
      logicalResult)
    (hcheck : resetSwitch ctx checked target join sw = .ok out)
    (hx : counted.read sw.origin = some (.heap cell)) (hlookup : counted.heap cell = some object)
    (hpayload : object.payload = .constructor objectFields usizeFields scalarBytes)
    (hexclusive : object.header.references = .singleThreaded 1)
    (hdropped : sw.released.map (fun p => objectFields[p.2]?) = dropped.map some)
    (hfields : objectFields.Perm (dropped ++ kept)) :
    ∃ (others : List Value) (atJump : Runtime.State),
      (tokensOf logical checked ++ frame).Perm (.heap cell :: others) ∧
      ownedAddressCount cell others = 0 ∧ counted.heapOwnedCountExcept [] cell = 0 ∧
      Decrements dropped counted { atJump with locals := counted.locals } ∧
      atJump.CoversExcept [cell] (kept ++ .heap cell :: others) [] ∧
      atJump.CellsOwnedBy [cell] (kept ++ .heap cell :: others) ∧
      atJump.heap cell = some object ∧ atJump.HeapBelowNext ∧
      Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl)
        ((atJump.write sw.token (.heap cell)).write sw.flag (.scalar (.uint8 0))) decl.value
        result ∧
      Exec (logicalModel logicalPrimitives) (logicalJoins.insert decl)
        (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1))) decl.value logicalResult ∧
      RelOutside (sw.flag.name :: sw.token.name :: sw.check.name :: sw.released.map (·.1.name))
        (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1)))
        ((atJump.write sw.token (.heap cell)).write sw.flag (.scalar (.uint8 0))) := by
  obtain ⟨var, hget, htokens⟩ := resetSwitch_origin_tokens hcheck
  have hlx : logical.read sw.origin = some (.heap cell) := (hholds.rel.read _).symm.trans hx
  obtain ⟨others, hperm, hothers, hedges⟩ :=
    hholds.sole_owner hget htokens hlx hlookup hexclusive
  have hnames := ResetSwitch.namesFresh_spec (resetSwitch_namesFresh hcheck)
  obtain ⟨atJump, hdecrements, hcovers', hcells', hlookup', hbelow', hbody, hlogical', hrel'⟩ :=
    Exec.resetSwitch_mixed hswitch hholds.rel hexec hlogical
      (fun p hp => ⟨(hnames.1 p hp).1, (hnames.1 p hp).2.1⟩) hx (hholds.covers.perm hperm)
      hholds.below (State.cellsOwnedBy_nil _ _) hlookup hpayload hexclusive hdropped hfields
      List.not_mem_nil
  exact ⟨others, atJump, hperm, hothers, hedges, hdecrements, hcovers', hcells', hlookup',
    hbelow', hbody, hlogical', hrel'⟩

/-- `Exec.resetSwitch_lockstep` for a switch that `resetSwitch` accepts in a checker state
`checked` that `Holds` relates to the logical and the counted state with the reuse cells `cells`,
at every count of the object at `cell` that is not exclusive, `stuck` and `uncounted` included
(they are accepted, with no bound in the covering at the jump), when `cell` is not a reuse cell
and the tokens of `checked` and the frame own the reuse cells (`State.CellsOwnedBy`, which bounds
only counted counts; `State.CellsOwnedBy.of_exclusive` gives it at count 1, and
`Holds.cellsOwnedBy_surplus` at every count with the surplus references as extra tokens): the
name conditions come from the check, the covering of `.heap cell` in front of the other tokens
`others` comes from `Holds.coversExcept_token` with the token of `x` that the check requires
(`resetSwitch_origin_tokens`), and `others` own the reuse cells since `cell` is not one. At the
jump the counted state covers `kept ++ others` with the same reuse cells, which `kept ++ others`
own. -/
theorem Exec.resetSwitch_lockstep_of_holds {primitives logicalPrimitives : Runtime.Primitives}
    {joins logicalJoins : JoinEnv} {fuel : Nat} {decl : FunDecl .impure} {next : Code .impure}
    {sw : ResetSwitch} {logical counted : Runtime.State}
    {result : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)}
    {logicalResult : ExecResult (logicalModel logicalPrimitives)}
    {frame : List Value} {cells : List Address} {cell : Address} {object : HeapObject}
    {ctx : Ctx} {checked : Source.Ownership.State} {target : FVarId} {join : Join} {out : Out}
    (hswitch : resetSwitchOf? fuel decl next = some sw)
    (hholds : Holds checked frame cells logical counted)
    (hcells : counted.CellsOwnedBy cells (tokensOf logical checked ++ frame))
    (hexec : Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl)
      counted next result)
    (hlogical : Exec (logicalModel logicalPrimitives) (logicalJoins.insert decl) logical next
      logicalResult)
    (hcheck : resetSwitch ctx checked target join sw = .ok out)
    (hx : counted.read sw.origin = some (.heap cell)) (hlookup : counted.heap cell = some object)
    (hshared : object.header.references.isExclusive = false) (hfresh : cell ∉ cells) :
    ∃ (others kept : List Value) (final : Runtime.State),
      (tokensOf logical checked ++ frame).Perm (.heap cell :: others) ∧
      sw.masked.map counted.read = kept.map some ∧
      final.CoversExcept cells (kept ++ others) [] ∧ final.CellsOwnedBy cells (kept ++ others) ∧
      final.HeapBelowNext ∧
      (∃ middle, Increments kept (counted.write sw.check (.scalar (.uint8 1))) middle ∧
        ReferenceDecrement (.heap cell) 1 true false none middle final) ∧
      Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl)
        ((final.write sw.token .erased).write sw.flag (.scalar (.uint8 1))) decl.value result ∧
      Exec (logicalModel logicalPrimitives) (logicalJoins.insert decl)
        (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1))) decl.value logicalResult ∧
      Rel (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1)))
        ((final.write sw.token .erased).write sw.flag (.scalar (.uint8 1))) := by
  obtain ⟨var, hget, htokens⟩ := resetSwitch_origin_tokens hcheck
  have hlx : logical.read sw.origin = some (.heap cell) := (hholds.rel.read _).symm.trans hx
  obtain ⟨others, hperm, hcovers, -⟩ := hholds.coversExcept_token hget htokens hlx
  have hcellsOthers : counted.CellsOwnedBy cells others :=
    (hcells.of_count fun _ => Nat.le_of_eq (ownedAddressCount_perm hperm)).of_cons_heap hfresh
  obtain ⟨kept, final, hkept, hcovers', hcells', hbelow', harm, hbody, hlogical', hrel'⟩ :=
    Exec.resetSwitch_lockstep_of_check hswitch hholds.rel hexec hlogical hcheck hx hcovers
      hholds.below hcellsOthers hlookup hshared
  exact ⟨others, kept, final, hperm, hkept, hcovers', hcells', hbelow', harm, hbody,
    hlogical', hrel'⟩

end CertiLean
