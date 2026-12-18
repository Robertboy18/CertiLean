/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Source.Ownership.CallsMeetAt
import CertiLean.Tactic.Axioms

/-!
# A call inside a join point meets a condition

The body `jp exit := return x; let y := g; jmp exit` declares a join point, calls `g` without
arguments and jumps to the join point, the shape of a reset block whose call runs before the jump
to its reuse join point. `body_callsMeet`: in every runtime model, every condition `S` that holds
at `g` without arguments in every state meets `CallsMeetAt` at this body, so a run of it is a run
under the calls restricted to `S` (`exec_restrictCallsAt`). The condition true at every call is
an instance. These are single examples; the theorems hold for every runtime model, condition, join
environment, state and code.
-/

open Lean Lean.Compiler.LCNF
open CertiLean
open CertiLean.Source.Ownership.Invariant

namespace CertiLeanTest.Ownership.CallsMeetAt

/-- The join point `exit` without parameters, whose body returns `x`. -/
def exitJoin : FunDecl .impure :=
  .mk ⟨`exit⟩ `exit #[] (.const `Nat []) (.return ⟨`x⟩)

/-- The call `let y := g`. -/
def callLet : LetDecl .impure :=
  { fvarId := ⟨`y⟩, binderName := `y, type := .const `Nat [], value := .fap `g #[] }

/-- `jp exit := return x; let y := g; jmp exit`. -/
def body : Code .impure :=
  .jp exitJoin (.let callLet (.jmp ⟨`exit⟩ #[]))

/-- The calls of every run of `body` meet every condition that holds at `g` without arguments. -/
theorem body_callsMeet (rt : RuntimeModel) (S : Name → List rt.Value → rt.State → Prop)
    (holds : ∀ state, S `g [] state) (joins : JoinEnv) (state : rt.State) :
    CallsMeetAt rt S joins state body := by
  refine .joinPoint (.let (fun f args value_eq values arguments => ?_) fun _ _ _ =>
    .jump fun decl _ _ join _ _ => ?_)
  · simp only [callLet, LetValue.fap.injEq] at value_eq
    obtain ⟨rfl, rfl⟩ := value_eq
    cases arguments
    exact holds _
  · have decl_eq : decl = exitJoin := by
      simp only [JoinEnv.insert, exitJoin, FunDecl.fvarId, beq_self_eq_true, ite_true,
        Option.some.injEq] at join
      exact join.symm
    subst decl_eq
    exact .return

/-- So a run of `body` is a run under the calls restricted to such a condition. -/
example (rt : RuntimeModel) (S : Name → List rt.Value → rt.State → Prop)
    (holds : ∀ state, S `g [] state) (joins : JoinEnv) (state : rt.State)
    (result : ExecResult rt) (run : Exec rt joins state body result) :
    Exec (Source.withCall rt fun f vs s s' v => rt.call f vs s s' v ∧ S f vs s) joins
      state body (Source.ExecResult.withCall rt _ result) :=
  exec_restrictCallsAt run (body_callsMeet rt S holds joins state)

/-- The condition true at every call is an instance. -/
example (rt : RuntimeModel) (joins : JoinEnv) (state : rt.State) :
    CallsMeetAt rt (fun _ _ _ => True) joins state body :=
  body_callsMeet rt _ (fun _ => trivial) joins state

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms exec_restrictCallsAt

end CertiLeanTest.Ownership.CallsMeetAt
