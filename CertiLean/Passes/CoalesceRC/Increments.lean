/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Passes.CoalesceRC
public import CertiLean.Passes.JoinCongruence
public import CertiLean.Runtime.Ownership

import all Lean.Compiler.LCNF.Basic

/-!
# Coalescing runs of reference-count increments

Lean's `coalesceRC` emits the sum at the first increment of each local.
The following validator compares a proposed output with that normal form.
Only increments with equal flags merge. Moving past another increment is
sound even when the two locals alias or the counter saturates.
-/

@[expose] public section

namespace CertiLean.Runtime

/-- A heap pointer takes the same increment step with or without a tag check. -/
private theorem recheck {x : Address} {n : Nat} {c : Bool} {s t : State}
    (step : Increment (.heap x) n c false s t) (d : Bool) :
    Increment (.heap x) n d false s t := by
  cases step with | heap h => exact .heap h

/-- Swap two steps while preserving the final heap. In the alias case additivity
and commutativity of the sum handle both saturation thresholds. -/
theorem Increment.swap {v w : Value} {n m : Nat} {c p d q : Bool} {s t u : State}
    (first : Increment v n c p s t) (second : Increment w m d q t u) :
    ∃ middle, Increment w m d q s middle ∧ Increment v n c p middle u := by
  cases first with
  | persistent => exact ⟨_, second, .persistent ..⟩
  | taggedChecked => exact ⟨_, second, .taggedChecked ..⟩
  | @heap a x _ _ _ hx =>
    cases second with
    | persistent => exact ⟨_, .persistent .., .heap hx⟩
    | taggedChecked => exact ⟨_, .taggedChecked .., .heap hx⟩
    | @heap b y _ _ _ hy =>
      by_cases alias : x = y
      · subst y
        have both := Increment.combine (.heap x) n m c false s _ _ (.heap hx) (.heap hy)
        rw [Nat.add_comm] at both
        obtain ⟨_, l, r⟩ := Increment.split _ _ _ _ _ _ _ both
        exact ⟨_, recheck l d, r⟩
      · have before : s.heap y = some b := by
          simpa [State.replaceObject, Heap.insert, Ne.symm alias] using hy
        refine ⟨_, .heap before, ?_⟩
        rw [State.replaceObject_comm _ _ _ _ _ alias]
        exact .heap (by simpa [State.replaceObject, Heap.insert, alias] using hx)

end CertiLean.Runtime

namespace CertiLean.CoalesceRC
open Lean Lean.Compiler.LCNF

variable {prim : Runtime.Primitives} {joins : JoinEnv} {s : (Runtime.model prim).State}
  {r : ExecResult (Runtime.model prim)} {x y : FVarId} {n m : Nat} {c p d q : Bool}
  {k : Code .impure}

/-- Each step preserves local bindings, so the two reads are valid in either order. -/
private theorem swapExec
    (h : Exec (Runtime.model prim) joins s (.inc x n c p (.inc y m d q k)) r) :
    Exec (Runtime.model prim) joins s (.inc y m d q (.inc x n c p k)) r := by
  rw [Exec.increment_iff] at h ⊢
  obtain ⟨v, t, hx, first, rest⟩ := h
  obtain ⟨w, u, hy, second, tail⟩ := (Exec.increment_iff ..).mp rest
  obtain ⟨mid, left, right⟩ := Runtime.Increment.swap first second
  have keep := (Runtime.model_incrementAdditive prim).preservesRead
  exact ⟨w, mid, (keep _ _ _ _ _ _ first y).symm.trans hy, left,
    .increment ((keep _ _ _ _ _ _ left x).trans hx) right tail⟩

/-- Execute either order, with the same continuation and observable result. -/
theorem swap (prim : Runtime.Primitives) (joins : JoinEnv) (s : (Runtime.model prim).State)
    (x y : FVarId) (n m : Nat) (c p d q : Bool) (k : Code .impure)
    (r : ExecResult (Runtime.model prim)) :
    Exec (Runtime.model prim) joins s (.inc x n c p (.inc y m d q k)) r ↔
    Exec (Runtime.model prim) joins s (.inc y m d q (.inc x n c p k)) r :=
  ⟨swapExec, swapExec⟩

/-- Collect matching increments up to the next non-increment. Preserve the order
and flags of all other operations. An equality check on the emitted code will
reject any further motion across a potentially observable operation. -/
def gather (x : FVarId) (c p : Bool) (n : Nat) : Code .impure → Nat × Code .impure
  | .inc y m d q k _ =>
    if x.name = y.name ∧ c = d ∧ p = q then gather x c p (n + m) k
    else
      let rest := gather x c p n k
      (rest.1, .inc y m d q rest.2)
  | k => (n, k)

/-- Lift equivalence through the initial increment, including any stuck input. -/
private theorem underInc {a b : Code .impure}
    (h : ∀ t, Exec (Runtime.model prim) joins t a r ↔ Exec (Runtime.model prim) joins t b r) :
    Exec (Runtime.model prim) joins s (.inc x n c p a) r ↔
    Exec (Runtime.model prim) joins s (.inc x n c p b) r := by
  simp only [Exec.increment_iff, h]

/-- Collecting one local has exactly the effect of its original increments. -/
theorem gather_iff (prim : Runtime.Primitives) (joins : JoinEnv)
    (r : ExecResult (Runtime.model prim)) (x : FVarId) (c p : Bool)
    (n : Nat) (k : Code .impure) (s : (Runtime.model prim).State) :
    Exec (Runtime.model prim) joins s (.inc x n c p k) r ↔
    Exec (Runtime.model prim) joins s
      (.inc x (gather x c p n k).1 c p (gather x c p n k).2) r := by
  cases k with
  | inc y m d q tail =>
    rw [gather]
    split
    · next h =>
        obtain ⟨eq, rfl, rfl⟩ := h
        have same : x = y := by cases x; cases y; exact congrArg FVarId.mk eq
        subst y
        exact (Exec.adjacentIncrements_iff (Runtime.model_incrementAdditive prim)
          joins s x n m _ _ tail r).trans (gather_iff prim joins r x _ _ (n + m) tail s)
    · exact (swap prim joins s x y n m c p d q tail r).trans
        ((underInc (gather_iff prim joins r x c p n tail)).trans
          (swap prim joins s y x m _ d q c p _ r))
  | _ => rfl

/-- Rewrite only arm bodies, keeping constructor tags and order fixed. -/
def mapArm (f : Code .impure → Code .impure) : Alt .impure → Alt .impure
  | .ctorAlt info body => .ctorAlt info (f body)
  | .default body => .default (f body)

/-- The same constructor or default arm wins after rewriting. -/
theorem select_map (tag : Nat) (f : Code .impure → Code .impure)
    (arms : List (Alt .impure)) :
    selectAlt? tag (arms.map (mapArm f)) = (selectAlt? tag arms).map f := by
  have both : findCtorBody? tag (arms.map (mapArm f)) = (findCtorBody? tag arms).map f ∧
      findDefaultBody? (arms.map (mapArm f)) = (findDefaultBody? arms).map f := by
    induction arms with
    | nil => exact ⟨rfl, rfl⟩
    | cons arm rest ih =>
      cases arm with
      | alt _ _ _ h => cases h
      | default => exact ⟨ih.1, rfl⟩
      | ctorAlt info body =>
        refine ⟨?_, ih.2⟩
        by_cases h : info.cidx = tag <;> simp [mapArm, findCtorBody?, h, ih.1]
  unfold selectAlt?
  rw [both.1, both.2]
  cases findCtorBody? tag arms <;> rfl

/-- Normalize each increment run from right to left, including runs inside case
arms, join bodies and their continuations.
No increment crosses a decrement, binding, call, store or control-flow edge.
Exhaustion leaves the remaining subtree untouched. -/
def normalize : Nat → Code .impure → Code .impure
  | 0, code => code
  | fuel + 1, code =>
    match code with
    | .inc x n c p tail _ =>
      let rest := gather x c p n (normalize fuel tail)
      .inc x rest.1 c p rest.2
    | .let d tail => .let d (normalize fuel tail)
    | .jp d tail =>
      .jp (.mk d.fvarId d.binderName d.params d.type (normalize fuel d.value)) (normalize fuel tail)
    | .cases cs => .cases (.mk cs.typeName cs.resultType cs.discr (cs.alts.map (mapArm (normalize fuel))))
    | .oset x i a tail _ => .oset x i a (normalize fuel tail)
    | .uset x i v tail _ => .uset x i v (normalize fuel tail)
    | .sset x i o v ty tail _ => .sset x i o v ty (normalize fuel tail)
    | .setTag x tag tail _ => .setTag x tag (normalize fuel tail)
    | .dec x n c p objs tail _ => .dec x n c p objs (normalize fuel tail)
    | .del x tail _ => .del x (normalize fuel tail)
    | .return .. | .unreach .. | .jmp .. => code

/-- Every complete execution, including its final state, is preserved and
reflected. No input well-formedness or non-aliasing premise is needed. -/
theorem normalize_iff (prim : Runtime.Primitives) (fuel : Nat)
    (joins : JoinEnv) (s : (Runtime.model prim).State) (code : Code .impure)
    (r : ExecResult (Runtime.model prim)) :
    Exec (Runtime.model prim) joins s (normalize fuel code) r ↔
      Exec (Runtime.model prim) joins s code r := by
  induction fuel generalizing joins s code r with
  | zero => rfl
  | succ fuel ih =>
    cases code with
    | inc x n c p tail =>
      exact (gather_iff prim joins r x c p n (normalize fuel tail) s).symm.trans
        (underInc fun t => ih joins t tail r)
    | cases cs =>
      simp only [normalize, Exec.cases_iff, Cases.alts, Cases.discr, Array.toList_map, select_map, Option.map_eq_some_iff]
      constructor
      · rintro ⟨v, tag, _, read, hv, ⟨body, sel, rfl⟩, run⟩
        exact ⟨v, tag, body, read, hv, sel, (ih joins s body r).mp run⟩
      · rintro ⟨v, tag, body, read, hv, sel, run⟩
        exact ⟨v, tag, _, read, hv, ⟨body, sel, rfl⟩, (ih joins s body r).mpr run⟩
    | «fun» _ _ h => cases h
    | «let» => simp only [normalize, Exec.let_iff, ih]
    | jp d tail =>
      simp only [normalize]
      exact Exec.joinPoint_congr (d := .mk d.fvarId d.binderName d.params d.type (normalize fuel d.value))
        (e := d) rfl rfl (fun j t u => ih j t d.value u)
        (fun j t u => ih j t tail u) joins s r
    | dec => simp only [normalize, Exec.decrement_iff, ih]
    | del => simp only [normalize, Exec.delete_iff, ih]
    | oset => simp only [normalize, Exec.objectSet_iff, ih]
    | uset => simp only [normalize, Exec.usizeSet_iff, ih]
    | sset => simp only [normalize, Exec.scalarSet_iff, ih]
    | setTag => simp only [normalize, Exec.setTag_iff, ih]
    | «return» | unreach | jmp => rfl

/-- A validation certificate compares the original code to the actual output.
Any further optimization must be justified separately. -/
def Validated (before after : Code .impure) : Prop :=
  normalize (codeFuel before) before = after

/-- A certificate can be applied at arbitrary primitives, join bindings and entry states. -/
theorem Validated.exec {before after : Code .impure} (checked : Validated before after) :
    Exec (Runtime.model prim) joins s before r ↔ Exec (Runtime.model prim) joins s after r := by
  unfold Validated at checked
  subst after
  exact (normalize_iff prim _ joins s before r).symm

end CertiLean.CoalesceRC
