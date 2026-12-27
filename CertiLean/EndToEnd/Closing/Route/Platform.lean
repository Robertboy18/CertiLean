/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Route.RunStatic

import all CertiLean.EndToEnd.Closing.Route.CellArray
import all CertiLean.EndToEnd.Closing.Route.CellReplay
import all CertiLean.Source.Claim.NumberCall
import all CertiLean.Source.Readback

/-! # Replaying initializers that branch on an opaque platform flag

Use one Boolean consistently throughout the sequence. Checking both values
lets the kernel verify termination without knowing which platform it runs on.
-/

@[expose] public section

namespace CertiLean.EndToEnd.CellReplay

open CertiLean.EmitC CertiLean.CompCert.V318
open Lean CertiLean.Runtime CertiLean.Source.Model
open CertiLean.CompCert.V318.Concrete.Runtime (CellUnit)

/-- Evaluate an unshadowed platform query at a chosen value, respecting the
priority of cached constants and local declarations. -/
private def onFlag {σ : Type} [Stored σ] (q : PlatformFlag) (b : Bool) (u : CellUnit)
    (stored : Name → Option Value) (fuel : Nat) : Handler σ :=
  fun f vs s =>
    if f = q.name ∧ u.externs.on ∧ (stored f).isNone ∧ (u.calls.find? (·.name == f)).isNone then
      match vs with
      | [.tagged 0] => some (Stored.adopt s [] (Stored.view s), .scalar (.uint8 b.toUInt8))
      | _ => invoke u stored fuel f vs s
    else invoke u stored fuel f vs s

/-- Substituting the actual answer recovers the ordinary evaluator, for all inputs. -/
private theorem onFlag_eq {σ : Type} [Stored σ] (q : PlatformFlag) (u : CellUnit)
    (stored : Name → Option Value) (fuel : Nat) :
    onFlag (σ := σ) q q.value u stored fuel = invoke u stored fuel := by
  funext f vs s
  unfold onFlag
  split
  · rename_i h
    obtain ⟨rfl, enabled, missing, external⟩ := h
    split
    · have unbound := Option.isNone_iff_eq_none.mp missing
      have noCall := Option.isNone_iff_eq_none.mp external
      unfold invoke
      cases fuel <;> rw [invokeAt, invokeUsing] <;>
        simp only [noCall, primitiveAt, primitive, unbound, enabled] <;> cases q <;> rfl
    · rfl
  · rfl

/-- The same replay and publication checks as `fromPlan`, at one platform answer. -/
@[no_expose] noncomputable def atFlag (q : PlatformFlag) (b : Bool) (plan : StaticPlan) (items : List Surface.ExternalItem)
    (names : List (Name × String)) (fuel : Nat) (units : List CellUnit) : Bool :=
  (runWith (fun u stored s =>
      body u stored (onFlag q b u stored (max fuel u.calls.length)) s u.code)
    fuel (names.map Prod.fst) (plan.value items names) (Cached.ofState plan.replayState) units).isSome

/-- A successful replay for both answers is a replay at the actual platform. -/
theorem fromPlan_of_both (q : PlatformFlag) (plan : StaticPlan) (items : List Surface.ExternalItem)
    (names : List (Name × String)) (fuel : Nat) (units : List CellUnit)
    (no : atFlag q false plan items names fuel units = true)
    (yes : atFlag q true plan items names fuel units = true) :
    fromPlan plan items names fuel units = true := by
  have actual : atFlag q q.value plan items names fuel units = true := by
    cases q.value
    · exact no
    · exact yes
  simpa only [atFlag, onFlag_eq, fromPlan, run] using actual

end CertiLean.EndToEnd.CellReplay
