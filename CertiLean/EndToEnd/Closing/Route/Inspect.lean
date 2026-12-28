/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Route.StartupFrame

/-! # Source replay at the publication point -/

@[expose] public section

namespace CertiLean.EndToEnd.CellReplay

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open Stored

/-- Observe each returned value in the source heap before it is marked. -/
abbrev Inspect := SourceValue → CertiLean.Runtime.Heap → Bool

namespace Inspect

/-- An extra source check leaves the ordinary publication walk unchanged. -/
def method (check : Inspect) (need : RouteConfig) : CellWalk need where
  source v s t := CertiLean.Runtime.MarkCell v s t ∧ check v s.heap = true
  memory := MarkCellMemory
  preserves := fun h => h.1.preserves_persistent
  walk := fun framed held ready related mark =>
    (CellWalk.ordinary need).walk framed held ready related mark.1

/-- Evaluate the initializer normally and inspect the returned heap. -/
noncomputable def evaluate (check : Inspect) (fuel : Nat) : Evaluator Cached := fun u stored s => do
  let (t, v) ← body u stored (invoke u stored (max fuel u.calls.length)) s u.code
  if check v (view t).heap then some (t, v) else none

/-- The checked evaluator gives both the original source execution and
the extra check on the exact state returned by that execution. -/
theorem evaluated {check : Inspect} {u : CellUnit} {fuel : Nat} {stored : Name → Option SourceValue}
    {s t : Cached} {v : SourceValue}
    (ran : evaluate check fuel u stored (enter s) = some (t, v)) :
    Exec (CertiLean.Runtime.model
      (((Source.Model.routePrims u.externs u.smallTags).withWarmCells stored).closeCalls u.calls))
      .empty (Source.Model.enter (view s)) u.code (.returned v (view t)) ∧
    check v (Source.Model.leave (view s) (view t)).heap = true := by
  unfold evaluate at ran
  obtain ⟨⟨last, x⟩, body, checked⟩ := Option.bind_eq_some_iff.mp ran
  dsimp only at checked
  split at checked <;> try contradiction
  rename_i on
  cases checked
  have exec := body_sound (invoke_sound _) body
  rw [view_enter] at exec
  exact ⟨exec, on⟩

/-- The same replay gives every source call and each corresponding
launch in the checked order, including mixed direct and lazy entries. -/
theorem launch {need : RouteConfig} {ghost : MpzGhost} {entry start : BlockAllocation}
    {strings : Prop} {ids : ProjectionHeaderClight.Identifiers}
    {runtime : Runtime.Interface} {program : CheckedProgram} {decls : List (Decl .impure)}
    {inits pointers : List (Name × Clight.Ident)} {members : List Closing.Input}
    {filled : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {s t : Cached} {order : InitializerOrder} {value : Name → SourceValue}
    {check : Inspect} {fuel : Nat}
    (all : need.MarksAll)
    (globals : ∀ id block, (Global.ofProgram program.input).findSymbol id = some block →
      block.toNat < start.targetNext.toNat)
    (runs : Replayed (evaluate check fuel) value order.units s t)
    (claims : InitializerOrder.Ready (WithCounts 0 (RouteTie need noCode strings ghost.headed entry))
      program runtime ids decls inits members pointers filled order) :
    InitializersRun value order.units (view s) (view t) ∧
    ∀ ⦃reserve w m⦄, InitializerOrder.LaunchUsing (method check need) noCode strings
      ghost entry start program runtime ids inits members value runtime pointers filled order
      (view s) (view t) reserve w m := by
  induction order generalizing s pointers filled with
  | done => cases runs; exact ⟨.nil, fun _ _ _ => rfl⟩
  | assign u rest ih | fill u rest ih =>
    simp only [InitializerOrder.units] at runs ⊢
    obtain ⟨first, next⟩ := claims
    cases runs with
    | @cons _ _ _ last marked _ ran mark tail =>
      obtain ⟨body, ok⟩ := evaluated ran
      rw [view_leave] at mark
      obtain ⟨source, continuation⟩ := ih tail next
      refine ⟨.cons body mark source, fun reserve w m => ⟨view marked, ?_, continuation⟩⟩
      first
      | exact ⟨_, _, mark, fun _ _ _ => first.step body all globals, rfl⟩
      | exact ⟨_, _, ⟨mark, ok⟩, first.step body all globals, rfl⟩

/-- Check both the states immediately before publication and the final
state passed to the caller, in one ordinary initialization replay. -/
noncomputable def replay (check : Inspect)
    (after : (Name → SourceValue) → CertiLean.Runtime.State → Bool) (plan : StaticPlan)
    (items : List Surface.ExternalItem) (names : List (Name × String))
    (fuel : Nat) (units : List CellUnit) : Bool :=
  (runWith (evaluate check fuel) fuel (names.map Prod.fst) (plan.value items names)
    (Cached.ofState plan.replayState) units).any fun pair => after pair.1 (view pair.2)

/-- A successful replay fixes the real initial values of all static
pointers and supplies the postcondition about its own final heap. -/
theorem replay_sound {check : Inspect}
    {after : (Name → SourceValue) → CertiLean.Runtime.State → Bool} {plan : StaticPlan}
    {items : List Surface.ExternalItem} {names : List (Name × String)}
    {fuel : Nat} {units : List CellUnit}
    (ok : replay check after plan items names fuel units = true) :
    ∃ value final, (∀ p ∈ (plan.statics items names).pointers,
      value p.1 = .heap ((plan.statics items names).address p.1)) ∧
      Replayed (evaluate check fuel) value units (Cached.ofState plan.state) final ∧
      after value (view final) = true := by
  rw [replay, StaticPlan.replayState_eq] at ok
  obtain ⟨⟨value, final⟩, ran, checked⟩ := (Option.any_eq_true _ _).mp ok
  obtain ⟨kept, runs⟩ := runWith_sound ran
  refine ⟨value, _, ?_, runs, checked⟩
  intro p mem
  obtain ⟨entry, inside, rfl⟩ := List.mem_map.mp mem
  exact kept entry.1 (List.mem_map_of_mem inside)

end Inspect
end CertiLean.EndToEnd.CellReplay
