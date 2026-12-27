/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Static.Runs
public import CertiLean.Tactic.Certify.Route.Built

/-! # Held heaps from the static objects of a program -/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation CertiLean.EmitC.ToClight

/-- Every memory built from a static plan, including the initial memory with persistent
closures, compact strings and read-only arrays, holds the heap in all required parts. -/
theorem StaticPlan.Built.heapHeld {plan : StaticPlan} {program : CheckedProgram}
    {items : List Surface.ExternalItem} {codes : Name → Value} {reserved : Block → Prop}
    {allocation : BlockAllocation} {state : CertiLean.Runtime.State} {memory : Memory.State}
    (built : plan.Built program items codes reserved allocation state memory)
    (need : RouteNeeds) (strings : Prop) :
    HeapHeld need codes strings reserved allocation state memory := by
  have ready : ∀ {a s m}, plan.Start program.input items codes reserved a s m →
      ClosureCallerReady dispatcherIds codes a s m reserved ∧
        ∀ block, reserved block → m.validBlock block := by
    rintro _ _ _ ⟨-, world, outside, rfl⟩
    exact ⟨world.closureCallerReady fun source below inside =>
      (outside _ inside).2 source below rfl, fun block inside => (outside block inside).1⟩
  have unreserved : ∀ {a s m}, plan.Start program.input items codes reserved a s m →
      ClosureCallerReady dispatcherIds codes a s m (fun _ => False) ∧
        ∀ block, False → m.validBlock block := fun start =>
    ⟨(ready start).1.mono fun _ => False.elim, fun _ => False.elim⟩
  have reached := (built.reachedFrom unreserved).mono (larger := reserved) fun _ => False.elim
  obtain ⟨⟨relation, counts, -⟩, valid⟩ := reached.ready ready
  exact TieHeld.heapHeld ⟨relation, counts,
    StaticPlan.Start.routeTie reached need strings fun _ => built.scalarHeapReady unreserved⟩ valid

end CertiLean.EndToEnd
