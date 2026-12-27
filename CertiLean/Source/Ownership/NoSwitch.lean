/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Ownership.Final

/-!
# States whose flags have no token

The ownership checker reads `cases f` on a variable `f` of kind `flag` as the reuse switch of a
`resetjp`, which needs the token of `f` in the state (`State.tokenOf?`, `reuseSwitch`). After that
switch the flag stays in the entry states of the join points in scope while its token is gone,
so no later `cases` on it is accepted. This module states that situation for every state and
every program:

* `NoSwitch state`: no flag of `state` has a token in `state`. It holds when `state` has no flag
  (`NoSwitch.of_noFlags`).
* `NoSwitch.plain`: from a state with `NoSwitch`, the checker accepts a `cases` only on a
  variable that is not a flag.
* `NoSwitch.of_kinds` and its instances `NoSwitch.cons`, `NoSwitch.set`, `NoSwitch.refineAlt`,
  `NoSwitch.forgetSlots`, `NoSwitch.consume`, `NoSwitch.consumeArgs` and `NoSwitch.letValue`
  (every `let` the checker accepts): the checker's steps that add no flag and no token of a flag
  (`switchKind`) keep `NoSwitch`.
-/

@[expose] public section

namespace CertiLean.Source.Ownership.Invariant

open Lean Lean.Compiler.LCNF

/-- The kinds of a reuse switch: a flag, and a token of a flag. -/
def switchKind : Kind → Bool
  | .flag | .token (some _) _ _ => true
  | _ => false

/-- No flag of `state` has a token in `state`. -/
def NoSwitch (state : Ownership.State) : Prop :=
  ∀ entry ∈ state, (entry.2.kind == .flag) = true → State.tokenOf? state entry.1 = none

/-- A flag is a kind of a reuse switch. -/
theorem switchKind_of_flag {kind : Kind} (h : (kind == .flag) = true) : switchKind kind = true := by
  cases kind <;> first | rfl | exact nomatch h

/-- A kind that holds references is not one of a reuse switch. -/
theorem switchKind_of_takesToken {kind : Kind} (h : takesToken kind = true) :
    switchKind kind = false := by
  cases kind <;> first | rfl | exact nomatch h

/-- The kind of a fresh variable is not one of a reuse switch. -/
theorem switchKind_freshVar (type : Expr) : switchKind (freshVar type).kind = false := by
  unfold freshVar
  split <;> rfl

/-- `State.tokenOf? state f` is `none` exactly when no variable of `state` is a token of `f`. -/
theorem tokenOf?_eq_none {state : Ownership.State} {f : FVarId} :
    State.tokenOf? state f = none ↔
      ∀ entry ∈ state, ∀ origin size, entry.2.kind ≠ .token (some f) origin size := by
  unfold State.tokenOf?
  rw [List.findSome?_eq_none_iff]
  constructor
  · intro h entry hmem origin size hkind
    have h' := h entry hmem
    obtain ⟨x, var⟩ := entry
    dsimp only at hkind h'
    rw [hkind] at h'
    simp at h'
  · intro h entry hmem
    obtain ⟨x, var⟩ := entry
    dsimp only
    split
    · rename_i flag origin size hk
      split
      · rename_i hb
        exact absurd ((fvarId_beq_iff _ _).mp hb ▸ hk) (h _ hmem origin size)
      · rfl
    · rfl

/-- A state without flags has `NoSwitch`. -/
theorem NoSwitch.of_noFlags {state : Ownership.State}
    (h : ∀ entry ∈ state, (entry.2.kind == .flag) = false) : NoSwitch state :=
  fun entry hmem hflag => by rw [h entry hmem] at hflag; cases hflag

/-- `NoSwitch` passes to a state whose flags and tokens of flags are, with their keys and kinds,
variables of `state`. -/
theorem NoSwitch.of_kinds {state state' : Ownership.State} (h : NoSwitch state)
    (hkinds : ∀ entry ∈ state', switchKind entry.2.kind = true →
      ∃ entry' ∈ state, entry'.1 = entry.1 ∧ entry'.2.kind = entry.2.kind) :
    NoSwitch state' := by
  intro entry hmem hflag
  obtain ⟨entry', hmem', hkey, hkind⟩ := hkinds entry hmem (switchKind_of_flag hflag)
  have hnone := h entry' hmem' (by rw [hkind]; exact hflag)
  rw [hkey, tokenOf?_eq_none] at hnone
  rw [tokenOf?_eq_none]
  intro other hother origin size hk
  obtain ⟨other', hother', -, hk'⟩ := hkinds other hother (by rw [hk]; rfl)
  exact hnone other' hother' origin size (hk'.trans hk)

/-- A new variable whose kind is not one of a reuse switch keeps `NoSwitch`. -/
theorem NoSwitch.cons {state : Ownership.State} {x : FVarId} {var : Var} (h : NoSwitch state)
    (hvar : switchKind var.kind = false) : NoSwitch ((x, var) :: state) :=
  h.of_kinds fun entry hmem hswitch => by
    rcases List.mem_cons.mp hmem with rfl | hmem
    · rw [hvar] at hswitch
      cases hswitch
    · exact ⟨entry, hmem, rfl, rfl⟩

/-- Setting a variable to a record whose kind is not one of a reuse switch, or is the kind it
has, keeps `NoSwitch`. -/
theorem NoSwitch.set {state : Ownership.State} {x : FVarId} {var' : Var} (h : NoSwitch state)
    (hvar : switchKind var'.kind = false ∨ ∃ var, state.get? x = some var ∧ var.kind = var'.kind) :
    NoSwitch (state.set x var') :=
  h.of_kinds fun entry hmem hswitch => by
    rcases mem_set hmem with hmem | rfl
    · exact ⟨entry, hmem, rfl, rfl⟩
    · rcases hvar with hvar | ⟨var, hget, hkind⟩
      · rw [hvar] at hswitch
        cases hswitch
      · obtain ⟨entry, hfind, rfl⟩ := Option.map_eq_some_iff.mp hget
        have hb : (entry.1 == x) = true := by
          have := List.find?_some hfind
          simpa using this
        exact ⟨entry, List.mem_of_find?_eq_some hfind, (fvarId_beq_iff _ _).mp hb, hkind⟩

/-- `refineAlt` keeps `NoSwitch`. -/
theorem NoSwitch.refineAlt {state : Ownership.State} (h : NoSwitch state) (discr : FVarId)
    (alt : Alt .impure) : NoSwitch (Ownership.refineAlt state discr alt) := by
  unfold Ownership.refineAlt
  split
  · split
    · rename_i var hget
      split
      · exact h.set (.inr ⟨var, hget, rfl⟩)
      · split
        · exact h.set (.inr ⟨var, hget, rfl⟩)
        · exact h.set (.inl rfl)
    · exact h
  · exact h
  · contradiction

/-- `State.forgetSlots` keeps `NoSwitch`. -/
theorem NoSwitch.forgetSlots {state : Ownership.State} (h : NoSwitch state) :
    NoSwitch state.forgetSlots :=
  h.of_kinds fun entry hmem _ => by
    obtain ⟨entry', hmem', rfl⟩ := List.mem_map.mp hmem
    exact ⟨entry', hmem', rfl, rfl⟩

/-- The checker's `consume` keeps `NoSwitch`. -/
theorem NoSwitch.consume {state state' : Ownership.State} {x : FVarId} (h : NoSwitch state)
    (hconsume : Ownership.consume state x = .ok state') : NoSwitch state' := by
  obtain ⟨var, -, ⟨-, -, rfl⟩ | ⟨var', -, -, htakes', rfl⟩⟩ := consume_eq_ok hconsume
  · exact h
  · exact h.set (.inl (switchKind_of_takesToken htakes'))

/-- `consumeArgs` keeps `NoSwitch`. -/
theorem NoSwitch.consumeArgs :
    ∀ {args : List (Arg .impure)} {state state' : Ownership.State}, NoSwitch state →
      Ownership.consumeArgs state args = .ok state' → NoSwitch state'
  | [], _, _, h, hconsume => by
      cases hconsume
      exact h
  | .fvar x :: args, state, state', h, hconsume => by
      simp only [Ownership.consumeArgs, bind, Except.bind] at hconsume
      split at hconsume
      · cases hconsume
      · exact NoSwitch.consumeArgs (h.consume ‹_›) hconsume
  | .erased :: args, _, _, h, hconsume => NoSwitch.consumeArgs (args := args) h hconsume
  | .type _ _ :: args, _, _, h, hconsume => NoSwitch.consumeArgs (args := args) h hconsume

/-- `consumeArgs` from a state without repeated variables keeps which variables have kinds that
hold references. -/
theorem takesTokenAt_consumeArgs :
    ∀ {args : List (Arg .impure)} {state state' : Ownership.State},
      Ownership.consumeArgs state args = .ok state' → (state.map (·.1)).Nodup →
      ∀ y, takesTokenAt state' y = takesTokenAt state y
  | [], _, _, hconsume, _ => by
      cases hconsume
      exact fun _ => rfl
  | .fvar x :: args, state, state', hconsume, hnodup => by
      simp only [Ownership.consumeArgs, bind, Except.bind] at hconsume
      split at hconsume
      · cases hconsume
      · next middle hmiddle =>
          have hnodup' : (middle.map (·.1)).Nodup := by
            rw [keys_consume hmiddle]
            exact hnodup
          exact fun y => (takesTokenAt_consumeArgs hconsume hnodup' y).trans
            (takesTokenAt_consume hnodup hmiddle y)
  | .erased :: args, _, _, hconsume, hnodup => takesTokenAt_consumeArgs (args := args) hconsume
      hnodup
  | .type _ _ :: args, _, _, hconsume, hnodup => takesTokenAt_consumeArgs (args := args)
      hconsume hnodup

/-- Every `let` that the checker accepts keeps `NoSwitch`: the new variable is owned, borrowed,
persistent, a scalar or the token of a `reset`, and the variables the `let` changes keep their
kinds or get kinds that hold references. -/
theorem NoSwitch.letValue {ctx : Ctx} {state state' : Ownership.State} {decl : LetDecl .impure}
    (h : NoSwitch state) (hlet : Ownership.letValue ctx state decl = .ok state') :
    NoSwitch state' := by
  unfold Ownership.letValue at hlet
  split at hlet
  all_goals simp only [bind, Except.bind, pure, Except.pure] at hlet
  all_goals (repeat' split at hlet)
  all_goals try (cases hlet; done)
  all_goals (try cases hlet)
  all_goals first
    | exact h.cons (switchKind_freshVar _)
    | exact h.cons rfl
    | exact (h.consumeArgs ‹_›).cons (switchKind_freshVar _)
    | exact (h.consumeArgs ‹_›).cons rfl
    | exact (h.consumeArgs (consumeArgs_of_call ‹_›)).cons (switchKind_freshVar _)
    | exact (h.consume ‹_›).cons rfl
    | exact ((h.set (.inl rfl)).consumeArgs ‹_›).cons (switchKind_freshVar _)
    | (have hget := get?_of_requireAlive ‹_›
       apply NoSwitch.cons
       · exact h.set (.inr ⟨_, hget, rfl⟩)
       · first | rfl | exact switchKind_freshVar _)

/-- From a state with `NoSwitch`, the checker accepts `cases x` only when `x` is not a flag: a
flag is the reuse switch, which needs the token of the flag. -/
theorem NoSwitch.plain {fuel : Nat} {ctx : Ctx} {state : Ownership.State}
    {cases : Cases .impure} {out : Out} (h : NoSwitch state)
    (hcheck : checkCodeWithFuel (fuel + 1) ctx state (.cases cases) = .ok out) :
    ∀ var, state.get? cases.discr = some var → (var.kind == .flag) = false := by
  intro var hget
  cases hk : (var.kind == .flag) with
  | false => rfl
  | true =>
    obtain ⟨entry, hfind, rfl⟩ := Option.map_eq_some_iff.mp hget
    have hb : (entry.1 == cases.discr) = true := by
      have := List.find?_some hfind
      simpa using this
    have hnone := h entry (List.mem_of_find?_eq_some hfind) hk
    rw [(fvarId_beq_iff _ _).mp hb] at hnone
    simp only [checkCodeWithFuel, bind, Except.bind] at hcheck
    split at hcheck
    · cases hcheck
    · rename_i var' halive
      obtain rfl : var' = entry.2 :=
        Option.some.inj ((get?_of_requireAlive halive).symm.trans hget)
      simp only [hk, ↓reduceIte, reuseSwitch, hnone] at hcheck
      cases hcheck

end CertiLean.Source.Ownership.Invariant
