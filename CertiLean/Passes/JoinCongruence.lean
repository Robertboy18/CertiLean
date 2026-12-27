/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Impure.Semantics

/-!
# Replacing join bodies in impure LCNF

A jump can loop back to its own declaration. Induction on a terminating run
lets us change environments before invoking the body proof at the destination.
-/

@[expose] public section

namespace CertiLean
open Lean Lean.Compiler.LCNF

variable {rt : RuntimeModel} {src dst : JoinEnv}

/-- Every source jump still binds the same parameters and preserves executions
in any environment, including one extended by nested join declarations. -/
private def JoinEnv.SimulatesBodies (rt : RuntimeModel) (src dst : JoinEnv) : Prop :=
  ∀ x d, src x = some d → ∃ e, dst x = some e ∧ d.params = e.params ∧
    ∀ j s r, Exec rt j s d.value r → Exec rt j s e.value r

/-- Inserting a matching pair shadows exactly the same lookup in both tables. -/
private theorem JoinEnv.SimulatesBodies.insert (h : JoinEnv.SimulatesBodies rt src dst)
    {d e : FunDecl .impure} (id : d.fvarId = e.fvarId) (params : d.params = e.params)
    (body : ∀ j s r, Exec rt j s d.value r → Exec rt j s e.value r) :
    JoinEnv.SimulatesBodies rt (src.insert d) (dst.insert e) := by
  intro x a read
  unfold JoinEnv.insert at read ⊢
  rw [id] at read
  split at read
  · next lookup => cases read; exact ⟨e, ite_eq_left lookup, params, body⟩
  · next lookup => rw [ite_eq_right lookup]; exact h x a read

/-- Replay a finite execution in the new environment. Only jumps inspect the
table. The induction hypothesis handles recursive jumps before the rewrite. -/
private theorem Exec.changeJoins {s code r} (run : Exec rt src s code r)
    (h : JoinEnv.SimulatesBodies rt src dst) : Exec rt dst s code r := by
  induction run generalizing dst with
  | letStep v _ ih => exact .letStep v (ih h)
  | joinPoint _ ih => exact .joinPoint (ih (h.insert rfl rfl (fun _ _ _ run => run)))
  | jump read args bind _ ih =>
    obtain ⟨e, found, params, body⟩ := h _ _ read
    rw [params] at bind
    exact .jump found args bind (body _ _ _ (ih h))
  | cases v t a _ ih => exact .cases v t a (ih h)
  | «return» v => exact .return v
  | unreachable => exact .unreachable
  | objectSet x y z _ ih => exact .objectSet x y z (ih h)
  | usizeSet x y z _ ih => exact .usizeSet x y z (ih h)
  | scalarSet x y z _ ih => exact .scalarSet x y z (ih h)
  | setTag x y _ ih => exact .setTag x y (ih h)
  | increment x y _ ih => exact .increment x y (ih h)
  | decrement x y _ ih => exact .decrement x y (ih h)
  | delete x y _ ih => exact .delete x y (ih h)

/-- Rewrite both a join body and its continuation, even when the body recurs. -/
theorem Exec.joinPoint_congr {d e : FunDecl .impure} {k l : Code .impure}
    (id : d.fvarId = e.fvarId) (params : d.params = e.params)
    (body : ∀ j s r, Exec rt j s d.value r ↔ Exec rt j s e.value r)
    (cont : ∀ j s r, Exec rt j s k r ↔ Exec rt j s l r) :
    ∀ j s r, Exec rt j s (.jp d k) r ↔ Exec rt j s (.jp e l) r := by
  intro j s r
  have base : JoinEnv.SimulatesBodies rt j j :=
    fun _ a h => ⟨a, h, rfl, fun _ _ _ run => run⟩
  rw [Exec.joinPoint_iff, Exec.joinPoint_iff, cont]
  exact ⟨fun run => run.changeJoins (base.insert id params (fun j s r => (body j s r).mp)),
    fun run => run.changeJoins (base.insert id.symm params.symm (fun j s r => (body j s r).mpr))⟩

end CertiLean
