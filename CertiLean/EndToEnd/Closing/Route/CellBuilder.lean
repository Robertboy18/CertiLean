module

public import CertiLean.EndToEnd.Closing.Route.RunCells

/-! # Initializers that build closures

Each initializer runs at the arities recorded for its own partial applications (`replay`). Before the result is
published, the replay checks that the objects of the static heap are persistent and that every closure which the
publication can reach has a number of fixed arguments that fits in its field in C (`widths`).
-/

@[expose] public section

namespace CertiLean.EndToEnd.CellBuilder

open Lean Lean.Compiler.LCNF CertiLean.Runtime CertiLean.Source
open CertiLean.CompCert.V318.Concrete.Runtime (CellUnit RouteConfig MarkReach)
open CellReplay (Stored)
open CellReplay.Stored

/-- Inspect the objects reachable from a result before publishing it. The walk
checks all children, even below uncounted objects, as required by `MarkReach`. -/
def widths (heap : Heap) : Nat → Value → Bool
  | 0, _ => false
  | n + 1, .heap a =>
    (heap a).all fun o =>
      (match o.payload with
       | .closure _ _ fixed => decide (fixed.length < 2 ^ 16)
       | _ => true) &&
      (o.payload.persistentChildren?.getD []).all (widths heap n)
  | _ + 1, _ => true

/-- A checked path from the root includes the width check for each object on that path. -/
private theorem checkedAt {heap : Heap} {v : Value} {fuel a : Nat}
    (ok : widths heap fuel v = true) (reach : MarkReach heap [v] a) :
    ∃ n, widths heap (n+1) (.heap a) = true := by
  induction reach with
  | root h =>
    obtain rfl := List.mem_singleton.mp h
    cases fuel with
    | zero => contradiction
    | succ n => exact ⟨n, ok⟩
  | child _ lookup pushed member ih =>
    obtain ⟨n, checked⟩ := ih
    simp only [widths, lookup, Option.all_some, pushed, Option.getD_some] at checked
    have next := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 _ member
    cases n with
    | zero => contradiction
    | succ n => exact ⟨n, next⟩

/-- Old objects remain persistent, and the publication walk can mark each
counted object it might visit. It does not inspect unrelated heap objects. -/
theorem marksOfWidths {need : RouteConfig} {s : State} {start fuel : Nat} {v : Value}
    (all : need.MarksAll) (ok : widths s.heap fuel v = true)
    (kept : ∀ a, a < start → s.Persistent (.heap a)) : need.MarksFrom start [v] s := by
  intro a o reach found counted
  refine ⟨Nat.not_lt.mp fun h => ?_, ?_⟩
  · obtain ⟨_, lookup, frozen⟩ := kept a h a rfl
    cases found.symm.trans lookup
    exact counted frozen
  · cases payload : o.payload with
    | closure =>
      obtain ⟨n, checked⟩ := checkedAt ok reach
      simp only [widths, found, Option.all_some, payload] at checked
      exact ⟨all.2.2.1, of_decide_eq_true (Bool.and_eq_true_iff.mp checked).1⟩
    | array => exact all.1
    | scalarArray | string => exact all.2.1
    | task state => cases state <;> first | exact all.2.2.2 | trivial
    | _ => trivial

variable {σ : Type} [Stored σ]

/-- The normal persistence check on the original static addresses. -/
def oldObjects (s : State) (start : Nat) : Bool :=
  (List.range start).all fun a => CellReplay.persistent s (.heap a)

/-- Check one changed location, rejecting both deletion and a live reference count. -/
def retained (o : Option HeapObject) : Bool :=
  o.any fun obj => CellReplay.uncounted obj.header.references

/-- Use the same base check at every step so the kernel can reuse its reduction.
Check changed entries in the tree. An absent or counted base entry may have been
repaired, so retain the full scan in that case. -/
noncomputable def keeps (s : CellReplay.Cached) (start : Nat) : Bool :=
  s.rec fun _ base tree _ =>
    if (List.range start).all (fun a => retained (base a)) then
      tree.allBelow retained start
    else oldObjects s.view start

/-- The tree check preserves the full scan, including missing entries and deletions. -/
theorem keeps_eq (s : CellReplay.Cached) (start : Nat) :
    keeps s start = (List.range start).all (fun a => CellReplay.persistent s.view (.heap a)) := by
  have unfoldKeeps : keeps s start = if (List.range start).all
      (fun a => retained (s.base a)) then s.tree.allBelow retained start
    else oldObjects s.view start := by
    cases s
    rfl
  rw [unfoldKeeps]
  split
  · rename_i frozen
    rw [Bool.eq_iff_iff, CellReplay.Tree.allBelow_iff, List.all_eq_true]
    constructor
    · intro checked a mem
      have base := List.all_eq_true.mp frozen a mem
      have entry := checked a (List.mem_range.mp mem)
      change retained (s.look a) = true
      unfold CellReplay.Cached.look
      cases h : s.tree.find a <;> rw [h] at entry
      · exact base
      · exact entry
    · intro checked a lt
      have heap := checked a (List.mem_range.mpr lt)
      change retained (s.look a) = true at heap
      unfold CellReplay.Cached.look at heap
      cases h : s.tree.find a
      · rfl
      · rw [h] at heap
        exact heap
  · rfl

/-- Each primitive evaluator uses the same recorded arities, local calls
and checks of heap persistence and closure widths before publication. -/
def withPrefix (check : σ → Nat → Bool)
    (leaf : Bool → (Name → Option Value) → CellReplay.Handler σ)
    (start fuel : Nat) (arities : CellUnit → GlobalInfo) : CellReplay.Evaluator σ :=
  fun u stored state => do
    let (last, v) ← CellReplay.bodyAt u (arities u) stored
      (CellReplay.invokeUsing u (arities u) stored (leaf u.externs.on stored)
        (max fuel u.calls.length)) state u.code
    if check last start && widths (view last).heap fuel v then some (last, v) else none

/-- Replay with the ordinary check on a represented state. -/
def replayUsing (leaf : Bool → (Name → Option Value) → CellReplay.Handler σ)
    (start fuel : Nat) (arities : CellUnit → GlobalInfo) : CellReplay.Evaluator σ :=
  withPrefix (fun s => oldObjects (view s)) leaf start fuel arities

/-- Reuse the same heap prefix check across the cached steps of a replay. -/
noncomputable def cachedUsing
    (leaf : Bool → (Name → Option Value) → CellReplay.Handler CellReplay.Cached)
    (start fuel : Nat) (arities : CellUnit → GlobalInfo) : CellReplay.Evaluator CellReplay.Cached :=
  withPrefix keeps leaf start fuel arities

/-- Cached and ordinary evaluators agree on all states and source programs. -/
theorem cachedUsing_eq (leaf : Bool → (Name → Option Value) → CellReplay.Handler CellReplay.Cached)
    (start fuel : Nat) (arities : CellUnit → GlobalInfo) :
    cachedUsing leaf start fuel arities = replayUsing leaf start fuel arities := by
  have same : keeps = fun s => oldObjects (view s) := funext fun s => funext (keeps_eq s)
  rw [cachedUsing, same]
  rfl

/-- Replay an initializer at its own arities, with a check of its heap before the publication. -/
def replay (start fuel : Nat) (arities : CellUnit → GlobalInfo) : CellReplay.Evaluator σ :=
  replayUsing CellReplay.primitiveAt start fuel arities

/-- The heap and width checks do not depend on which proved evaluator
performs the primitive calls. -/
theorem replayOver (b : CellReplay.Basis) {start fuel : Nat} {arities : CellUnit → GlobalInfo} {u : CellUnit}
    {stored : Name → Option Value} {s t : σ} {v : Value}
    {leaf : Bool → (Name → Option Value) → CellReplay.Handler σ}
    (valid : b.Sound u (arities u) stored (leaf u.externs.on stored))
    (ran : replayUsing leaf start fuel arities u stored s = some (t, v)) :
    Exec (b.machine u (arities u) stored) .empty (view s) u.code (.returned v (view t)) ∧
      (∀ a, a < start → (view t).Persistent (.heap a)) ∧ widths (view t).heap fuel v = true := by
  obtain ⟨⟨_, _⟩, executed, check⟩ := Option.bind_eq_some_iff.mp ran
  dsimp only at check
  split at check <;> try contradiction
  rename_i ok
  cases check
  obtain ⟨old, bounded⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨b.body (b.invoke valid _) executed, fun _ below =>
    CellReplay.persistent_sound (List.all_eq_true.mp old _ (List.mem_range.mpr below)), bounded⟩

/-- Specialize a replay to the ordinary primitive calls. -/
theorem replayUsing_sound {start fuel : Nat} {arities : CellUnit → GlobalInfo} {u : CellUnit}
    {stored : Name → Option Value} {s t : σ} {v : Value}
    {leaf : Bool → (Name → Option Value) → CellReplay.Handler σ}
    (valid : CellReplay.SoundAt u (arities u) stored (leaf u.externs.on stored))
    (ran : replayUsing leaf start fuel arities u stored s = some (t, v)) :
    Exec (CellReplay.machineAt u (arities u) stored) .empty (view s) u.code (.returned v (view t)) ∧
      (∀ a, a < start → (view t).Persistent (.heap a)) ∧ widths (view t).heap fuel v = true :=
  replayOver CellReplay.portable valid ran

/-- A successful replay is a source execution at the same arities. The objects of the static heap stay
persistent, and the fixed arguments of each reachable closure fit in C. -/
theorem replay_sound {start fuel : Nat} {arities : CellUnit → GlobalInfo} {u : CellUnit}
    {stored : Name → Option Value} {s t : σ} {v : Value}
    (ran : replay start fuel arities u stored s = some (t, v)) :
    Exec (CellReplay.machineAt u (arities u) stored) .empty (view s) u.code (.returned v (view t)) ∧
      (∀ a, a < start → (view t).Persistent (.heap a)) ∧ widths (view t).heap fuel v = true :=
  replayUsing_sound (fun _ _ _ _ _ => CellReplay.primitiveAt_sound) ran

end CertiLean.EndToEnd.CellBuilder
