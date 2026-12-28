/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Source.Claim.RefCall

/-!
# Access to a published reference

A persistent reference is a cell with an uncounted header and a mutable value slot.
The successful actions below describe one calling thread at the read or exchange,
without intervening writes. They do not assert that an empty cell ever becomes full.
The cell outlives each call, but its contents need not be persistent.

In Lean 4.37.0, io.cpp:1519–1543 and 1589–1598 select the shared branches of `lean_st_ref_get` and `lean_st_ref_swap` for
these cells. A read takes a reference to the old value and puts the same value back.
An exchange runs `lean_mark_mt` on the incoming value, writes it at the same
address, and transfers the old value without incrementing it. In the multithreaded runtime the sharing traversal
(object.cpp:680–742) has precisely the domain of `ShareRun`, in particular it rejects a frozen count.
-/

@[expose] public section

open CertiLean.Runtime

namespace CertiLean.Source.Model.PersistentRef

/-- Execute at most `fuel` visits of the runtime sharing traversal. -/
def mark? : Nat → State → List Value → Option State
  | _, s, [] => some s
  | 0, _, _ :: _ => none
  | _ + 1, _, .scalar _ :: _ => none
  | fuel + 1, s, .tagged _ :: vs => mark? fuel s vs
  | fuel + 1, s, .heap a :: vs =>
    match s.heap a with
    | none => none
    | some o =>
      match o.header.references with
      | .uncounted | .multiThreaded _ => mark? fuel s vs
      | .stuck => none
      | .singleThreaded _ =>
        match o.payload.sharedChildren? with
        | none => none
        | some children => mark? fuel (s.replaceObject a o.share) (children.reverse ++ vs)

/-- Every successful traversal follows the runtime loop, including the order of children. -/
theorem mark?_sound {fuel : Nat} {s t : State} {vs : List Value}
    (run : mark? fuel s vs = some t) : ShareRun s vs t := by
  induction fuel generalizing s vs with
  | zero =>
    cases vs with
    | nil => cases run; exact .done
    | cons => cases run
  | succ fuel ih =>
    cases vs with
    | nil => cases run; exact .done
    | cons v vs =>
      cases v with
      | scalar => cases run
      | tagged => exact .tagged (ih run)
      | heap a =>
        rw [mark?] at run
        split at run
        · cases run
        next o found =>
          split at run
          next persistent => exact .skip found (.inl persistent) (ih run)
          next n shared => exact .skip found (.inr ⟨n, shared⟩) (ih run)
          · cases run
          next n single =>
            split at run
            · cases run
            next children held => exact .mark found single held (ih run)

/-- A finite sharing derivation supplies enough fuel for the traversal. -/
theorem mark?_complete {s t : State} {vs : List Value} (run : ShareRun s vs t) :
    ∃ fuel, mark? fuel s vs = some t := by
  induction run with
  | done => exact ⟨0, rfl⟩
  | tagged _ ih =>
    obtain ⟨fuel, h⟩ := ih
    exact ⟨fuel + 1, h⟩
  | skip found shared _ ih =>
    obtain ⟨fuel, h⟩ := ih
    refine ⟨fuel + 1, ?_⟩
    rcases shared with rc | ⟨_, rc⟩ <;> simp [mark?, found, rc, h]
  | mark found single held _ ih =>
    obtain ⟨fuel, h⟩ := ih
    exact ⟨fuel + 1, by simp [mark?, found, single, held, h]⟩

/-- A read borrows the slot and retains its contents using the checked increment. -/
def retain? (s : State) : Value → Option State
  | .tagged _ => some s
  | .scalar _ => none
  | .heap a => (s.heap a).map fun o =>
    s.replaceObject a (o.withReferences (o.header.references.increment 1))

/-- The executable retain is exactly the ownership action used at a read. -/
theorem retain?_iff {v : Value} {s t : State} :
    retain? s v = some t ↔ Increment v 1 true false s t := by
  constructor
  · intro h
    cases v with
    | scalar => cases h
    | tagged => cases h; exact .taggedChecked _ _ _
    | heap a =>
      obtain ⟨o, found, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .heap found
  · intro inc
    cases inc with
    | taggedChecked => rfl
    | heap found => simp [retain?, found]

/-- A filled persistent receiver at address `a`. The old value is a Lean object. -/
structure Cell (s : State) (a : Address) (o : HeapObject) (old : Value) : Prop where
  found : s.heap a = some o
  persistent : o.header.references = .uncounted
  payload : o.payload = .ref (some old)
  object : old.IsObject

/-- The receiver and all its aliases survive the marking pass, even if visited. -/
theorem Cell.mark {s t : State} {a : Address} {o : HeapObject} {old : Value}
    (cell : Cell s a o old) {vs : List Value} (run : ShareRun s vs t) : Cell t a o old := by
  refine { cell with found := ?_ }
  rcases run.keeps.2.2 a with kept | ⟨_, _, found, one, -⟩
  · exact kept.trans cell.found
  · cases Option.some.inj (cell.found.symm.trans found)
    exact nomatch cell.persistent.symm.trans one

/-- Accesses to a full cell. The state token and types are erased in C. -/
inductive Action where
  | get
  | swap (value : Value)

/-- Use the existing external names and prototypes. -/
def Action.op : Action → RefOp
  | .get => .get
  | .swap _ => .swap

/-- Object arguments after erasure of the type arguments and state token. -/
def Action.args (a : Address) : Action → List Value
  | .get => [.heap a]
  | .swap v => [.heap a, v]

/-- A returning read retains the contents. An exchange consumes its argument and
transfers the old contents to the caller. Both borrow the receiver. -/
inductive Step (a : Address) : Action → State → State → Value → Prop
  | get {s t : State} {o : HeapObject} {old : Value} (cell : Cell s a o old)
      (inc : Increment old 1 true false s t) : Step a .get s t old
  | swap {s u : State} {o : HeapObject} {old v : Value} (cell : Cell s a o old)
      (object : v.IsObject) (share : Shares v s u) :
      Step a (.swap v) s (u.replaceObject a {o with payload := .ref (some v)}) old

/-- Runtime object values exclude unboxed scalar arguments. -/
def isObject : Value → Bool
  | .tagged _ | .heap _ => true
  | .scalar _ => false

/-- Checking the shape of an argument tests exactly the object-value condition. -/
theorem isObject_iff {v : Value} : isObject v = true ↔ v.IsObject := by
  cases v <;> simp [isObject, Value.IsObject]

/-- Look up an uncounted receiver with a full, object-valued slot. -/
def cell? (s : State) (a : Address) : Option (HeapObject × Value) := do
  let o ← s.heap a
  let .uncounted := o.header.references | none
  let .ref (some v) := o.payload | none
  if isObject v then some (o, v) else none

/-- Successful lookup checks all the hypotheses of a receiver and its old value. -/
theorem cell?_iff {s : State} {a : Address} {o : HeapObject} {v : Value} :
    cell? s a = some (o, v) ↔ Cell s a o v := by
  constructor
  · intro h
    unfold cell? at h
    obtain ⟨x, found, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    next persistent =>
      split at h
      next old payload =>
        split at h
        next valid =>
          cases h
          exact ⟨found, persistent, payload, isObject_iff.mp valid⟩
        · cases h
      · cases h
    · cases h
  · intro cell
    simp [cell?, cell.found, cell.persistent, cell.payload, isObject_iff.mpr cell.object]

/-- Execute one returning action. Only the sharing traversal uses fuel. -/
def run? (fuel : Nat) (a : Address) (action : Action) (s : State) : Option (State × Value) := do
  let (o, old) ← cell? s a
  match action with
  | .get => (retain? s old).map fun t => (t, old)
  | .swap v =>
    if isObject v then
      (mark? fuel s [v]).map fun u => (u.replaceObject a {o with payload := .ref (some v)}, old)
    else none

/-- Sound and complete domain of the executable step, for arbitrary heaps and aliases. -/
theorem run?_iff {a : Address} {action : Action} {s t : State} {old : Value} :
    (∃ fuel, run? fuel a action s = some (t, old)) ↔ Step a action s t old := by
  constructor
  · rintro ⟨fuel, h⟩
    unfold run? at h
    obtain ⟨⟨o, prev⟩, found, h⟩ := Option.bind_eq_some_iff.mp h
    have cell := cell?_iff.mp found
    cases action with
    | get =>
      obtain ⟨u, inc, he⟩ := Option.map_eq_some_iff.mp h
      cases he
      exact .get cell (retain?_iff.mp inc)
    | swap v =>
      change (if isObject v then _ else none) = some _ at h
      split at h
      next valid =>
        obtain ⟨u, shared, he⟩ := Option.map_eq_some_iff.mp h
        cases he
        exact .swap cell (isObject_iff.mp valid) (mark?_sound shared)
      · cases h
  · intro step
    cases step with
    | get cell inc => exact ⟨0, by simp [run?, cell?_iff.mpr cell, retain?_iff.mpr inc]⟩
    | swap cell object shared =>
      obtain ⟨fuel, h⟩ := mark?_complete shared
      exact ⟨fuel, by simp [run?, cell?_iff.mpr cell, isObject_iff.mpr object, h]⟩

/-- No two executions disagree about the updated state or the transferred value. -/
theorem Step.unique {a : Address} {action : Action} {s t t' : State} {old old' : Value}
    (left : Step a action s t old) (right : Step a action s t' old') :
    t = t' ∧ old = old' := by
  cases left with
  | get cell inc =>
    cases right with
    | get cell' inc' =>
      cases Option.some.inj ((cell?_iff.mpr cell).symm.trans (cell?_iff.mpr cell'))
      exact ⟨Option.some.inj ((retain?_iff.mpr inc).symm.trans (retain?_iff.mpr inc')), rfl⟩
  | swap cell _ shared =>
    cases right with
    | swap cell' _ shared' =>
      cases Option.some.inj ((cell?_iff.mpr cell).symm.trans (cell?_iff.mpr cell'))
      cases ShareRun.unique shared shared'
      exact ⟨rfl, rfl⟩

/-- A read leaves the persistent receiver unchanged, even when it contains itself. -/
theorem Cell.retain {a : Address} {o : HeapObject} {v : Value} {s t : State}
    (cell : Cell s a o v) (inc : Increment v 1 true false s t) : Cell t a o v := by
  refine { cell with found := ?_ }
  cases inc with
  | taggedChecked => exact cell.found
  | @heap x b _ _ _ found =>
    by_cases eq : a = b
    · subst b
      cases Option.some.inj (cell.found.symm.trans found)
      simp only [State.replaceObject, Heap.insert_self, cell.persistent, RefCount.increment]
      rw [← cell.persistent]
      rfl
    · simpa [State.replaceObject, Heap.insert, eq] using cell.found

/-- Every alias sees the new value through the same receiver after an exchange. -/
theorem Step.exchanged {a : Address} {v old : Value} {s t : State}
    (step : Step a (.swap v) s t old) :
    ∃ o, Cell s a o old ∧ Cell t a {o with payload := .ref (some v)} v := by
  cases step with
  | swap cell object shared =>
    exact ⟨_, cell, Heap.insert_self .., cell.persistent, rfl, object⟩

/-- The two exported returning operations whose reference is borrowed. -/
inductive Op where
  | get
  | swap
  deriving DecidableEq

/-- Retain the exact external operation identity, including its erasure mask. -/
def Op.base : Op → RefOp
  | .get => .get
  | .swap => .swap

/-- Insert the type arguments and state token in the original source positions. -/
def Action.full (a : Address) (σ α world : Value) : Action → List Value
  | .get => [σ, α, .heap a, world]
  | .swap v => [σ, α, .heap a, v, world]

/-- A full call names the original parameters. Only the ABI object parameters survive erasure. -/
def Op.step (op : Op) (args : List Value) (s t : State) (old : Value) : Prop :=
  ∃ a action σ α world, op.base = action.op ∧ args = Action.full a σ α world action ∧
    Step a action s t old

/-- The actual `ST.Prim.Ref` declarations and C symbols, with the persistent-cell domain. -/
def table : CallTable Op where
  name op := op.base.name
  symbol op := op.base.symbol
  dropped op := op.base.dropped
  Step := Op.step
  name_inj := by
    intro op op' eq
    cases op <;> cases op' <;> first | rfl | cases RefOp.name_inj eq

/-- Each operation returns an object value, including a tagged immediate. -/
theorem Step.object {a : Address} {action : Action} {s t : State} {old : Value}
    (run : Step a action s t old) : old.IsObject := by
  cases run with
  | get cell _ | swap cell _ _ => exact cell.object

end CertiLean.Source.Model.PersistentRef
