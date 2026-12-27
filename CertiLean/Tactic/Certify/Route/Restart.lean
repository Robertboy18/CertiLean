/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Shaped.Self
public import CertiLean.Tactic.Certify.Route.EntrySwitch

import all Lean.Compiler.LCNF.Basic

/-! # Determine the layout afresh at each invocation of a self-tail body -/

@[expose] public section

namespace CertiLean.EndToEnd.EntrySwitch

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation CertiLean.Simulation.Concrete.Heap

/-- No layout is required by any call in this module. -/
def empty : ShapeSignature := ⟨fun _ _ => none, fun _ => none⟩

/-- Only the discriminant is assigned a layout, independently at each invocation. -/
def localShape (x : FVarId) (ls : List ConstructorLayout) : ShapeSignature :=
  ⟨fun _ => shape x ls, fun _ => none⟩

/-- Check an ordinary switch at the very start of this body. -/
def begins (ctx : Direct.Context) (x : FVarId) : Code .impure → Bool
  | .cases cs => cs.discr == x && ordinary cs.alts.toList &&
      (ctx.localType x).any Direct.isObjectType
  | _ => false

/-- The actual execution at this iteration witnesses the layout. -/
theorem iteration {ctx : Direct.Context} {x : FVarId} {s : CertiLean.Runtime.State}
    {rt : CertiLean.Runtime.Primitives} {c : Code .impure} {r : ExecResult (Runtime.model rt)}
    (ok : begins ctx x c = true) (wf : s.WellFormed RuntimeLimits.lean64)
    (typed : SourceStateTyped ctx s)
    (run : Exec (Runtime.model rt) .empty s c r) :
    ∃ ls, HeapInvariant (shape x ls) s := by
  cases c <;> try cases ok
  case cases cs =>
    rcases cs with ⟨name, ty, y, ⟨alts⟩⟩
    simp only [begins, Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨rfl, good⟩, lookup⟩ := ok
    obtain ⟨_, eq, obj⟩ := (Option.any_eq_true ..).mp lookup
    obtain ⟨v, t, body, read, tag, hit, _⟩ := (Exec.cases_iff ..).mp run
    change s.read y = some v at read
    obtain ⟨ls, h⟩ := holds wf ((typed.generatedAt read eq).isObject_of_isObjectType obj)
      (Runtime.Value.caseTag?_of_readTag? (small := rt.smallTags) tag) (selected good hit)
    refine ⟨ls, wf.heapBelowNext, ?_⟩
    intro z w found
    change Shaped s.heap (shape y ls z) w
    by_cases same : z = y
    · subst z
      cases Option.some.inj (read.symm.trans found)
      simpa [shape] using Shaped.of_holds h
    · simp [shape, same, Shaped]

/-- Recheck the local layout at every tail restart under the unrestricted signature. -/
theorem restart {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {f : SelfTailCallee program runtime} {ids P primitives functions} {x : FVarId}
    (all : ∀ ls, f.ShapedModuleBody ids P (localShape x ls) primitives functions)
    (ok : begins f.callee.directContext x f.callee.code = true) :
    f.ShapedModuleBody ids P empty primitives functions := by
  intro reserved m calls cont locals root result closed refined entries restarts allocated
  intro valid avoids below fresh l temps a mem s located typed _ extendsA frame execution
  obtain ⟨ls, inv⟩ := iteration ok located.entry.invariant.state.runtime.sourceWellFormed typed execution
  exact all ls closed refined entries restarts allocated valid avoids below fresh located typed
    inv extendsA frame execution

end CertiLean.EndToEnd.EntrySwitch
