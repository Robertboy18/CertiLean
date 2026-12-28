/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Route.CellPublication.Stages
public import CertiLean.EndToEnd.Closing.Route.OrderedBuilder

/-! # Launching the checked sequence at its original code map -/

@[expose] public section

namespace CertiLean.EndToEnd.CellPublication

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CellReplay.Stored

/-- Recover the actual source calls and their checked Clight launch
together. Older globals and every other once cell use their existing
evaluator and mark rules. -/
theorem launch {σ : Type} [CellReplay.Stored σ] {need : RouteConfig} {codes : Name → Value}
    {arities : CellUnit → GlobalInfo}
    {base : MpzGhost → Runtime.Interface} {program : CheckedProgram}
    {ids : ProjectionHeaderClight.Identifiers} {decls : List (Decl .impure)}
    {inits pointers : List (Name × Clight.Ident)} {members : List Closing.Input}
    {filled : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {start : BlockAllocation} {heap : CertiLean.Runtime.Heap} {fuel : Nat}
    {state final : σ} {order : InitializerOrder} {value : Name → SourceValue}
    {direct : List Name}
    (all : need.MarksAll) (drops : need.drops = true)
    (globals : ∀ id block, (Global.ofProgram program.input).findSymbol id = some block →
      block.toNat < start.targetNext.toNat)
    (directs : ∀ u ∈ order.assignments, u.cell.1 ∈ direct)
    (runs : CellReplay.Replayed (prepare direct (replay start.sourceNext fuel arities)) value
      order.units state final)
    (claims : CellBuilder.Ordered need codes arities base program ids decls inits members
      pointers filled order) :
    SourceRuns arities value order (view state) (view final) ∧
    ∀ ⦃reserve w m⦄,
      let ghost := MpzGhost.withMalloc start heap
      InitializerOrder.LaunchUsing (method need drops) codes (RouteStrings program)
        ghost start start program (base ghost.headed) ids inits members value
        (base ghost.headed) pointers filled order (view state) (view final) reserve w m := by
  induction order generalizing state pointers filled with
  | done => cases runs; exact ⟨rfl, fun _ _ _ => rfl⟩
  | assign u r ih =>
    simp only [InitializerOrder.units] at runs
    obtain ⟨first, rest⟩ := claims
    cases runs with
    | @cons _ _ s last marked _ ran mark tail =>
      have one := prepare_direct (directs u List.mem_cons_self) ran
      obtain ⟨exec, _⟩ := replay_sound all one
      rw [view_enter] at exec
      rw [view_leave] at mark
      obtain ⟨source, steps⟩ := ih (fun v h => directs v (List.mem_cons_of_mem _ h)) tail rest
      refine ⟨⟨_, _, exec, mark, source⟩, fun _ _ _ => ⟨view marked, ?_, steps⟩⟩
      exact ⟨_, _, mark, CellBuilder.stepFor globals
        (fun _ _ _ _ _ => replay_sound all) one first, rfl⟩
  | fill u r ih =>
    simp only [InitializerOrder.units] at runs
    obtain ⟨first, rest⟩ := claims
    cases runs with
    | @cons _ _ s last marked _ ran mark tail =>
      rw [view_leave] at mark
      obtain ⟨last, one, published, origin⟩ := separate ran mark
      rw [view_enter] at origin
      obtain ⟨exec, _⟩ := replay_sound all one
      rw [view_enter] at exec
      obtain ⟨source, steps⟩ := ih directs tail rest
      have invoke := CellBuilder.stepFor (heap := heap) globals
        (fun _ _ _ _ _ => replay_sound all) one first
      exact ⟨⟨_, _, exec, published, origin, source⟩, fun reserve w m =>
        ⟨view marked, ⟨_, _, published, @invoke reserve w m, rfl⟩, steps⟩⟩

end CertiLean.EndToEnd.CellPublication
