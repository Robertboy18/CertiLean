/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Passes.CoalesceRC.Headroom
public import CertiLean.Passes.CoalesceRC.Increments

/-!
# Moving a later increment to the front of a block

Search stops at operations that might observe a reference count, including
arbitrary calls. At a release the proof needs headroom just before that
release, allowing intervening increments to refer to the same object.
-/

@[expose] public section

namespace CertiLean.CoalesceRC
open Lean Lean.Compiler.LCNF CertiLean.Runtime

/-- An increment changes only a header. All projected fields are preserved
even when the increment targets the very object being read. -/
private theorem projectAfter {s t : State} {v w field : Value} {n i : Nat} {c : Bool}
    (inc : Increment v n c false s t) (proj : ObjectProjection i w s s field) :
    ObjectProjection i w t t field := by
  cases inc with
  | taggedChecked => exact proj
  | @heap obj a _ _ _ read =>
    cases proj with
    | constructor lookup payload slot =>
      rename_i _ _ b _ _
      by_cases eq : b = a
      · subst b
        rw [read] at lookup
        cases lookup
        exact .constructor (object := obj.withReferences (obj.header.references.increment n))
          (by simp [State.replaceObject, Heap.insert]) payload slot
      · exact .constructor (by simpa [State.replaceObject, Heap.insert, eq] using lookup) payload slot

/-- A projection may not shadow the local being moved. Its source may alias it. -/
theorem acrossProjection {pr : Primitives} {j : JoinEnv} {s : State} {d : LetDecl .impure}
    {x y : FVarId} {i n : Nat} {c : Bool} {tail : Code .impure} {r : ExecResult (model pr)}
    (projection : d.value = .oproj i y) (fresh : x.name ≠ d.fvarId.name)
    (run : Exec (model pr) j s (.let d (.inc x n c false tail)) r) :
    Exec (model pr) j s (.inc x n c false (.let d tail)) r := by
  obtain ⟨t, field, step, rest⟩ := (Exec.let_iff ..).mp run
  rw [projection] at step
  obtain ⟨w, read, proj⟩ := (EvalLet.objectProjection_iff ..).mp step
  cases ObjectProjection.preservesState proj
  obtain ⟨v, u, hx, inc, finish⟩ := (Exec.increment_iff ..).mp rest
  obtain ⟨mid, earlier, eq⟩ := (Increment.after_write_iff ..).mp inc
  subst u
  refine .increment (value := v) ?_ earlier (.letStep ?_ finish)
  · exact (State.read_write_of_name_ne _ _ _ _ fresh).symm.trans hx
  · rw [projection]
    exact .objectProjection ((Increment.preserves_read _ _ _ _ _ _ earlier y).trans read)
      (projectAfter earlier proj)

/-- An actual release rules out a single-threaded zero count. Thus moving
an increment to a shared parent cannot turn it into an exclusive parent. -/
private theorem stillShared {a : Address} {s t : State} {o : HeapObject}
    (read : s.heap a = some o) (shared : o.header.references.isExclusive = false)
    (release : SynchronousRelease [.heap a] s [] t) (m : Nat) :
    (o.header.references.increment m).isExclusive = false := by
  have nz : o.header.references ≠ .singleThreaded 0 := by
    intro eq
    cases release with
    | tail step _ =>
      cases step with
      | uncounted find rc | nonfinal find rc | final find rc _ =>
        rw [find] at read
        cases read
        rw [eq] at rc
        cases rc
  cases h : o.header.references with
  | uncounted | stuck => rfl
  | multiThreaded => simp only [RefCount.increment]; split <;> rfl
  | singleThreaded k =>
    rw [h] at shared nz
    have notOne : k ≠ 1 := by intro eq; subst k; cases shared
    have notZero : k ≠ 0 := by intro eq; subst k; exact nz rfl
    simp only [RefCount.increment]
    split
    · exact RefCount.isExclusive_singleThreaded_eq_false _ (by omega)
    · rfl

/-- Even when the target aliases the parent, an exclusive release cannot
occur on a successful path because it would erase the later increment's target. -/
private theorem knownMove {v : Value} {a : Address} {s t u : State} {k m count : Nat}
    {c d p : Bool} (dec : ReferenceDecrement v k d p (some count) s t)
    (room : ∀ o, s.heap a = some o → o.header.references.IncrementFits m)
    (inc : Increment (.heap a) m c false t u) :
    ∃ mid, Increment (.heap a) m c false s mid ∧ ReferenceDecrement v k d p (some count) mid u := by
  by_cases eq : v = .heap a
  · subst v
    cases dec with
    | persistent => exact ⟨_, inc, .persistent ..⟩
    | knownExclusive =>
      cases inc with
      | heap lookup => simp [State.eraseObject, Heap.erase] at lookup
    | knownShared one read shared release =>
      obtain ⟨_, first, rest⟩ := release.beforeIncrement room inc
      refine ⟨_, first, ?_⟩
      cases first with
      | @heap obj _ _ _ _ find =>
        rw [find] at read
        cases read
        rename_i obj
        exact .knownShared one (object := obj.withReferences (obj.header.references.increment m))
          (by simp [State.replaceObject, Heap.insert]) (stillShared find shared release m) rest
  · exact dec.knownBeforeIncrement eq room inc

/-- Move an increment before one decrement without imposing any restriction
on the operations following it. -/
theorem beforeRelease {pr : Primitives} {j : JoinEnv} {s : State}
    {x y : FVarId} {m k : Nat} {objects : Option Nat} {c d p : Bool} {tail : Code .impure}
    {r : ExecResult (model pr)} (concrete : pr.decrement = ReferenceDecrement)
    (safe : Room (max 1 m) s)
    (run : Exec (model pr) j s (.dec y k d p objects (.inc x m c false tail)) r) :
    Exec (model pr) j s (.inc x m c false (.dec y k d p objects tail)) r := by
  obtain ⟨w, t, hy, dec, rest⟩ := (Exec.decrement_iff ..).mp run
  obtain ⟨v, u, read, last, finish⟩ := (Exec.increment_iff ..).mp rest
  change pr.decrement w k d p objects s t at dec
  rw [concrete] at dec
  have hx := (dec.preserves_read x).symm.trans read
  have moved : ∃ mid, Increment v m c false s mid ∧ ReferenceDecrement w k d p objects mid u := by
    change Increment v m c false t u at last
    cases last with
    | taggedChecked => exact ⟨_, .taggedChecked .., dec⟩
    | @heap obj a _ _ _ lookup =>
      have fits := fun o h => (safe (by omega) a o h).mono (Nat.le_max_right 1 m)
      cases objects with
      | none => exact dec.beforeHeapIncrement fits (.heap lookup)
      | some count => exact knownMove dec fits (.heap lookup)
  obtain ⟨_, first, later⟩ := moved
  refine .increment hx first (.decrement (value := w) ?_ ?_ finish)
  · exact (Increment.preserves_read _ _ _ _ _ _ first y).trans hy
  · change pr.decrement _ _ _ _ _ _ _
    rw [concrete]
    exact later

end CertiLean.CoalesceRC
