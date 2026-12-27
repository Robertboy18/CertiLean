/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Passes.CoalesceRC.Motion

import all Lean.Compiler.LCNF.Basic

/-!
# Checking coalescing across releases

Compute the output and a sufficient reference-count budget together. The
budget follows projections, increments, releases and branch selection.
An unsupported operation ends the scan on that path. Equality with the
actual compiler output rejects any optimization the scan missed.
-/

@[expose] public section

namespace CertiLean.CoalesceRC
open Lean Lean.Compiler.LCNF CertiLean.Runtime

/-- Reading a field changes only the local environment. -/
private theorem Room.projection {pr : Primitives} {s t : State} {n i : Nat}
    {x : FVarId} {d : LetDecl .impure} {v : Value}
    (h : Room n s) (eq : d.value = .oproj i x)
    (step : EvalLet (model pr) s d.type d.value t v) :
    Room n ((model pr).write t d.fvarId v) := by
  rw [eq] at step
  obtain ⟨_, _, proj⟩ := (EvalLet.objectProjection_iff ..).mp step
  cases ObjectProjection.preservesState proj
  exact fun pos a o read => h pos a o read

/-- Branches are mutually exclusive, so their demands do not add. -/
private def armBudget (cost : Code .impure → Nat) : List (Alt .impure) → Nat
  | [] => 0
  | arm :: rest => max (cost arm.getCode) (armBudget cost rest)

/-- The selected arm can use the budget reserved for the entire split. -/
private theorem arm_le (cost : Code .impure → Nat) {tag arms body}
    (sel : selectAlt? tag arms = some body) : cost body ≤ armBudget cost arms := by
  obtain ⟨a, mem, rfl⟩ := selectAlt?_mem sel
  clear sel
  induction arms with
  | nil => cases mem
  | cons b bs ih =>
    rcases List.mem_cons.mp mem with rfl | h
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih h) (Nat.le_max_right ..)

/-- A local rewrite carries its own simulation for every continuation and join table. -/
structure Rewrite (input : Code .impure) where
  output : Code .impure
  need : Nat
  sound : ∀ {pr : Primitives} {j : JoinEnv} {s : State} {r : ExecResult (model pr)},
    pr.decrement = ReferenceDecrement → Room need s →
    Exec (model pr) j s input r → Exec (model pr) j s output r

/-- Stop at unsupported instructions without changing the remaining subtree. -/
private def unchanged (input : Code .impure) : Rewrite input where
  output := input
  need := 0
  sound _ _ run := run

/-- A successful search extracts one increment and records the exact
continuation left when moving it. -/
private structure Pull (x : FVarId) (c : Bool) (input : Code .impure) where
  count : Nat
  rest : Code .impure
  need : Nat
  sound : ∀ {pr : Primitives} {j : JoinEnv} {s : State} {r : ExecResult (model pr)},
    pr.decrement = ReferenceDecrement → Room need s →
    Exec (model pr) j s input r → Exec (model pr) j s (.inc x count c false rest) r

/-- Follow a straight-line segment to the next matching increment. Arbitrary
calls, stores, branches and projections that overwrite the target end the search. -/
private def pull (x : FVarId) (c : Bool) :
    (input : Code .impure) → Option (Pull x c input)
  | .inc y m d q k _ =>
    if h : x.name = y.name ∧ c = d ∧ q = false then
      some { count := m, rest := k, need := 0
             sound := by
               obtain ⟨eq, rfl, rfl⟩ := h
               have same : x = y := by cases x; cases y; exact congrArg FVarId.mk eq
               subst y
               exact fun {_ _ _ _} _ _ run => run }
    else
      (pull x c k).map fun later =>
        { count := later.count, rest := .inc y m d q later.rest
          need := charge m later.need
          sound := by
            intro pr j s r concrete safe run
            obtain ⟨v, t, read, step, rest⟩ := (Exec.increment_iff ..).mp run
            exact (swap pr j s y x m later.count d q c false later.rest r).mp
              (.increment read step (later.sound concrete (safe.increment step) rest)) }
  | .dec y m d q objs k _ =>
    (pull x c k).map fun later =>
      { count := later.count, rest := .dec y m d q objs later.rest
        need := max (max 1 later.count) later.need

        sound := by
          intro pr j s r concrete safe run
          obtain ⟨v, t, read, step, rest⟩ := (Exec.decrement_iff ..).mp run
          have dec : ReferenceDecrement v m d q objs s t := by
            change pr.decrement v m d q objs s t at step
            rwa [concrete] at step
          exact beforeRelease concrete (safe.mono (Nat.le_max_left ..))
            (.decrement read step (later.sound concrete ((safe.mono (Nat.le_max_right ..)).decrement dec) rest)) }

  | .let decl k =>
    if fresh : x.name ≠ decl.fvarId.name then
      match eq : decl.value with
      | .oproj i y _ =>
        (pull x c k).map fun later =>
          { count := later.count, rest := .let decl later.rest
            need := later.need

            sound := by
              intro pr j s r concrete safe run
              obtain ⟨t, v, step, rest⟩ := (Exec.let_iff ..).mp run
              exact acrossProjection eq fresh
                (.letStep step (later.sound concrete (safe.projection eq step) rest)) }
      | _ => none
    else none
  | _ => none

/-- Only move an increment when it can merge with the first one. -/
private def fuse (x : FVarId) (n : Nat) (c p : Bool) (k : Code .impure) :
    Rewrite (.inc x n c p k) :=
  if hp : p = false then
    match pull x c k with
    | none => unchanged _
    | some later =>
      { output := .inc x (n + later.count) c false later.rest
        need := charge n later.need
        sound := by
          subst p
          intro pr j s r concrete safe run
          obtain ⟨v, t, read, step, rest⟩ := (Exec.increment_iff ..).mp run
          exact (Exec.adjacentIncrements_iff (model_incrementAdditive pr) j s x n later.count
            c false later.rest r).mp
            (.increment read step (later.sound concrete (safe.increment step) rest)) }
  else unchanged _

/-- First rewrite the suffix at its original entry state. Then apply the local
rule without making any assumption about states in the optimized suffix. -/
private def underIncrement (x : FVarId) (n : Nat) (c p : Bool)
    {tail : Code .impure} (next : Rewrite tail) : Rewrite (.inc x n c p tail) where
  output := (fuse x n c p next.output).output
  need := max (fuse x n c p next.output).need (charge n next.need)

  sound := by
    intro pr j s r concrete safe run
    obtain ⟨v, t, read, step, rest⟩ := (Exec.increment_iff ..).mp run
    exact (fuse x n c p next.output).sound concrete (safe.mono (Nat.le_max_left ..))
      (.increment read step (next.sound concrete ((safe.mono (Nat.le_max_right ..)).increment step) rest))

/-- Traverse projections and RC instructions. Branches share the maximum
budget. Join declarations keep the unconditional transformation only. -/

@[no_expose] def plan : Nat → (input : Code .impure) → Rewrite input
  | 0, input => unchanged input
  | fuel + 1, .inc x n c p k _ => underIncrement x n c p (plan fuel k)
  | fuel + 1, .let d k =>
    match eq : d.value with
    | .oproj .. =>
      { output := .let d (plan fuel k).output
        need := (plan fuel k).need
        sound := by
          intro pr j s r concrete safe run
          obtain ⟨t, v, step, rest⟩ := (Exec.let_iff ..).mp run
          exact .letStep step ((plan fuel k).sound concrete (safe.projection eq step) rest) }
    | _ => unchanged _

  | fuel + 1, .dec y n d p objs k _ =>
    { output := .dec y n d p objs (plan fuel k).output
      need := (plan fuel k).need

      sound := by
        intro pr j s r concrete safe run
        obtain ⟨v, t, read, step, rest⟩ := (Exec.decrement_iff ..).mp run
        have dec : ReferenceDecrement v n d p objs s t := by
          change pr.decrement v n d p objs s t at step
          rwa [concrete] at step
        exact .decrement read step ((plan fuel k).sound concrete (safe.decrement dec) rest) }
  | fuel + 1, .jp decl k =>
    { output := .jp decl (plan fuel k).output
      need := (plan fuel k).need
      sound := by
        intro pr j s r concrete safe run
        exact .joinPoint ((plan fuel k).sound concrete safe ((Exec.joinPoint_iff ..).mp run)) }
  | fuel + 1, .cases cs =>
    { output := .cases (.mk cs.typeName cs.resultType cs.discr
        (cs.alts.map (mapArm fun body => (plan fuel body).output)))
      need := armBudget (fun body => (plan fuel body).need) cs.alts.toList

      sound := by
        intro pr j s r concrete safe run
        obtain ⟨v, tag, body, read, head, sel, rest⟩ := (Exec.cases_iff ..).mp run
        apply (Exec.cases_iff ..).mpr
        refine ⟨v, tag, _, read, head, ?_,
          (plan fuel body).sound concrete (safe.mono (arm_le (fun b => (plan fuel b).need) sel)) rest⟩
        simp only [Cases.alts] at sel ⊢
        simp only [Array.toList_map, select_map, sel, Option.map_some] }
  | _ + 1, input => unchanged input

/-- The original, unconditional normalizer handles interleaved increments and
recursive join definitions before the release-specific traversal. -/
def prepare (input : Code .impure) : Rewrite input :=
  let fuel := codeFuel input
  let next := plan fuel (normalize fuel input)
  { output := next.output
    need := next.need
    sound := fun {pr j s r} concrete safe run =>
      next.sound concrete safe ((normalize_iff pr fuel j s input r).mpr run) }

/-- Syntactic agreement alone is insufficient for release motion. -/
def ReleaseMatch (input actual : Code .impure) : Prop :=
  (prepare input).output = actual

/-- Transport a terminating execution to the actual pass output after checking
the runtime implementation and the memory conditions at the affected sites. -/
theorem ReleaseMatch.exec {input actual : Code .impure} {pr : Primitives}
    {j : JoinEnv} {s : State} {r : ExecResult (model pr)}
    (matched : ReleaseMatch input actual) (concrete : pr.decrement = ReferenceDecrement)
    (safe : Room (prepare input).need s) (run : Exec (model pr) j s input r) :
    Exec (model pr) j s actual r := by
  unfold ReleaseMatch at matched
  subst actual
  exact (prepare input).sound concrete safe run

end CertiLean.CoalesceRC
