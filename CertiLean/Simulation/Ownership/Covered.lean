/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.Covered.Check
public import CertiLean.Source.Ownership.Decrement

/-!
# The checker state of an owned list

The covered route's body check keeps the variables a body owns as a list with repetitions: an id
occurs once per reference the body holds, and the results of `unbox` and of literals, which are
scalars, occur in it too. `ownedListState types owned` is the state of the ownership checker
(`Source/Ownership/Check.lean`) for such a list: every id of `owned` once, of kind `owned n` with
`n` its number of occurrences when `types` gives it a reference type, and of kind `scalar`
otherwise. For every list and every typing:

* `ownedListState_get?`: an id of the list has exactly that kind;
* `ownedListState_nodup`: no id occurs twice in the state, as `Holds.of_entry` needs;
* `tokensOf_ownedListState`: its tokens in a logical state are, up to order, the values of the
  ids of the list at a reference type, one per occurrence (`varTokens_listVar` per id);
* `consume_ownedListState`: the checker's `consume` of an id of the list succeeds, and the tokens
  after it are, up to order, those of `ownedListState types (owned.erase x)`;
* `consume_ownedListState_of_consumeOwned`: the same for the list `kept` that the covered route's
  `Runtime.consumeOwned [x] owned` returns;
* `Holds.of_ownedList`: `Entry` for those values and a frame gives `Holds` for the checker state of
  the list;
* `nodup_eraseDups`: `List.eraseDups` has no repeated element (for any type with a lawful `BEq`).
-/

@[expose] public section

namespace CertiLean.Source.Ownership.Invariant

open Lean Lean.Compiler.LCNF

/-- The kind of an id that occurs `n` times in an owned list, by its type `type`: `owned n` at a
reference type, `scalar` otherwise. -/
def listVar (type : Option Expr) (n : Nat) : Var :=
  match type.bind refType with
  | some definite => { kind := .owned n, definite }
  | none => { kind := .scalar }

/-- The checker state of an owned list: each id of `owned` once, with as many tokens as it occurs
in `owned` when its type is a reference. -/
def ownedListState (types : FVarId → Option Expr) (owned : List FVarId) : Ownership.State :=
  owned.eraseDups.map fun x => (x, listVar (types x) (owned.count x))

/-- `List.eraseDups` has no repeated element. -/
theorem nodup_eraseDups {α : Type} [BEq α] [LawfulBEq α] : ∀ (l : List α), l.eraseDups.Nodup
  | [] => by simp [List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop]
  | a :: as => by
    rw [List.eraseDups_cons]
    refine List.nodup_cons.2 ⟨?_, nodup_eraseDups _⟩
    simp [List.mem_eraseDups, List.mem_filter]
termination_by l => l.length
decreasing_by simp_wf; exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- An id of the list has, in `ownedListState`, the kind of its type and its number of
occurrences. -/
theorem ownedListState_get? (types : FVarId → Option Expr) {owned : List FVarId} {x : FVarId}
    (hx : x ∈ owned) :
    (ownedListState types owned).get? x = some (listVar (types x) (owned.count x)) := by
  have hmem : x ∈ owned.eraseDups := List.mem_eraseDups.2 hx
  simp only [ownedListState, State.get?, List.find?_map]
  obtain ⟨y, hy⟩ : ∃ y, List.find? (fun y => y == x) owned.eraseDups = some y := by
    cases hfind : List.find? (fun y => y == x) owned.eraseDups with
    | none =>
        rw [List.find?_eq_none] at hfind
        exact absurd (beq_self_eq_true x) (hfind x hmem)
    | some y => exact ⟨y, rfl⟩
  have hyx : y = x := by simpa using List.find?_some hy
  subst hyx
  simp [Function.comp_def, hy]

/-- No id occurs twice in `ownedListState`. -/
theorem ownedListState_nodup (types : FVarId → Option Expr) (owned : List FVarId) :
    ((ownedListState types owned).map (·.1)).Nodup := by
  simpa [ownedListState, List.map_map, Function.comp_def] using nodup_eraseDups owned

/-- The tokens of an id with `n` occurrences: `n` copies of its value at a reference type. -/
theorem varTokens_listVar (logical : Runtime.State) (types : FVarId → Option Expr) (a : FVarId)
    (n : Nat) :
    varTokens logical a (listVar (types a) n) =
      ((List.replicate n a).filter fun x => ((types x).bind refType).isSome).filterMap
        logical.read := by
  rw [List.filter_replicate, varTokens]
  cases h : (types a).bind refType <;> cases hread : logical.read a <;>
    simp [listVar, h, hread, Kind.tokens]

/-- The tokens of `ownedListState` are, up to order, the values of the ids of the list at a
reference type, one per occurrence. -/
theorem tokensOf_ownedListState (logical : Runtime.State) (types : FVarId → Option Expr) :
    ∀ owned : List FVarId, (tokensOf logical (ownedListState types owned)).Perm
      ((owned.filter fun x => ((types x).bind refType).isSome).filterMap logical.read)
  | [] => by
    simp [ownedListState, List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop, tokensOf]
  | a :: as => by
    have hrest := tokensOf_ownedListState logical types (as.filter fun b => !b == a)
    have hmap : ((as.filter fun b => !b == a).eraseDups.map fun x =>
        (x, listVar (types x) ((a :: as).count x))) =
        ownedListState types (as.filter fun b => !b == a) := by
      unfold ownedListState
      apply List.map_congr_left
      intro x hx
      have hxa : (!x == a) = true := (List.mem_filter.1 (List.mem_eraseDups.1 hx)).2
      rw [List.count_cons, List.count_filter (p := fun b => !b == a) hxa]
      have hne : x ≠ a := by simpa using hxa
      simp [Ne.symm hne]
    have hsplit : (a :: as).Perm
        (List.replicate ((a :: as).count a) a ++ as.filter fun b => !b == a) := by
      have := List.filter_append_perm (fun b => b == a) (a :: as)
      rw [List.filter_beq] at this
      simpa using this.symm
    rw [ownedListState, List.eraseDups_cons, List.map_cons, tokensOf_cons, hmap]
    refine List.Perm.trans ?_ ((hsplit.filter _).filterMap _).symm
    rw [List.filter_append, List.filterMap_append, varTokens_listVar]
    exact List.Perm.append_left _ hrest
termination_by owned => owned.length
decreasing_by simp_wf; exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- `consume` of an id of the list takes one of its occurrences: it succeeds, and the tokens of the
state after it are, up to order, those of the state of the list without that occurrence. -/
theorem consume_ownedListState (logical : Runtime.State) (types : FVarId → Option Expr)
    {owned : List FVarId} {x : FVarId} (hx : x ∈ owned) :
    ∃ state', consume (ownedListState types owned) x = .ok state' ∧
      (tokensOf logical state').Perm (tokensOf logical (ownedListState types (owned.erase x))) := by
  have hget := ownedListState_get? types hx
  have hnodup := ownedListState_nodup types owned
  obtain ⟨c, hc⟩ : ∃ c, owned.count x = c + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (List.count_pos_iff.2 hx)).symm⟩
  rw [hc] at hget
  obtain ⟨others, hbefore, hafter⟩ := tokensOf_set logical x (listVar (types x) c) hnodup hget
  have hlookup : lookup (ownedListState types owned) x = .ok (listVar (types x) (c + 1)) := by
    simp [lookup, hget]
  have hsplit := ((List.perm_cons_erase hx).filter
    (fun y => ((types y).bind refType).isSome)).filterMap logical.read
  have hall := tokensOf_ownedListState logical types owned
  have hkept := tokensOf_ownedListState logical types (owned.erase x)
  have hvar : varTokens logical x (listVar (types x) (c + 1)) =
      (([x].filter fun y => ((types y).bind refType).isSome).filterMap logical.read) ++
        varTokens logical x (listVar (types x) c) := by
    rw [varTokens_listVar, varTokens_listVar, List.replicate_succ, ← List.singleton_append,
      List.filter_append, List.filterMap_append]
  have hcons : ((x :: owned.erase x).filter fun y => ((types y).bind refType).isSome).filterMap
      logical.read = (([x].filter fun y => ((types y).bind refType).isSome).filterMap
        logical.read) ++ ((owned.erase x).filter fun y =>
          ((types y).bind refType).isSome).filterMap logical.read := by
    rw [← List.singleton_append, List.filter_append, List.filterMap_append]
  have key : (tokensOf logical ((ownedListState types owned).set x (listVar (types x) c))).Perm
      (tokensOf logical (ownedListState types (owned.erase x))) := by
    have h1 := (hbefore.symm.trans (hall.trans hsplit))
    rw [hvar, hcons, List.append_assoc] at h1
    exact hafter.trans (((List.perm_append_left_iff _).1 h1).trans hkept.symm)
  cases hR : (types x).bind refType with
  | some definite =>
      refine ⟨_, ?_, key⟩
      simp only [consume, hlookup, listVar, hR, bind, Except.bind]
      rfl
  | none =>
      have hzero : ∀ n, varTokens logical x (listVar (types x) n) = [] := by
        intro n
        unfold varTokens
        split <;> simp [listVar, hR, Kind.tokens]
      refine ⟨_, ?_, (hbefore.trans (by simpa [hzero] using hafter.symm)).trans key⟩
      simp only [consume, hlookup, listVar, hR, bind, Except.bind]
      rfl


/-- When the covered route's `consumeOwned [x] owned` keeps `kept`, the checker's `consume` of `x`
succeeds, and the tokens after it are, up to order, those of `ownedListState types kept`. -/
theorem consume_ownedListState_of_consumeOwned (logical : Runtime.State)
    (types : FVarId → Option Expr) {owned kept : List FVarId} {x : FVarId}
    (h : Runtime.consumeOwned [x] owned = some kept) :
    ∃ state', consume (ownedListState types owned) x = .ok state' ∧
      (tokensOf logical state').Perm (tokensOf logical (ownedListState types kept)) := by
  unfold Runtime.consumeOwned at h
  rw [CertiLean.EmitC.Utf8.FVarId.bytesBEq_eq] at h
  split at h
  · rename_i present
    simp only [Runtime.consumeOwned, Option.some.injEq] at h
    subst h
    exact consume_ownedListState logical types (by simpa using present)
  · cases h


/-- `Entry` for the values of the ids of an owned list at a reference type, one per occurrence, and
a frame gives `Holds` for the checker state of the list, with no reuse cells. -/
theorem Holds.of_ownedList {types : FVarId → Option Expr} {owned : List FVarId}
    {frame : List Runtime.Value} {logical counted : Runtime.State}
    (hentry : Entry (((owned.filter fun x => ((types x).bind refType).isSome).filterMap
      logical.read) ++ frame) logical counted) :
    Holds (ownedListState types owned) frame [] logical counted :=
  Holds.of_entry
    (hentry.perm ((tokensOf_ownedListState logical types owned).symm.append_right frame))
    (ownedListState_nodup types owned)

end CertiLean.Source.Ownership.Invariant
